/-
Directions of the ribbons at the coupons of a ribbon diagram are invariant under isotopy.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.Turn
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Directions of ribbons at coupons under isotopy

At a base of a coupon an attached ribbon is directed upwards or downwards. An isotopy carries
every coupon of a diagram onto a coupon of the same colour, base onto base, and a ribbon
attached to a base onto a ribbon attached to the same base with the same direction there.

## Main results

* `RibbonGraphB.Diagram.legDirections`: the set of all triples of the colour of a coupon, a side
  of it and the direction of a ribbon attached to that side.
* `RibbonGraphB.Diagram.Isomorphic.legDirections_eq`: isomorphic diagrams have the same such
  triples.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The directions of the ribbons at the coupons of a diagram: the set of all triples formed by
the colour of a coupon, a side of the coupon (`true` for its top base) and the direction at the
coupon of a ribbon attached to that side (`true` for upwards). -/
def legDirections (D : Diagram A B) : Set (Arrow C × Bool × Bool) :=
  {w | ∃ c top, ∃ b ∈ D.graph.legs c top,
    w = (Arrow.mk (D.colouring.coupon c), top, D.graph.upward b (!top))}

/-- Every base attached to a base of a coupon is attached at some point of that base. -/
theorem exists_isLegAt (D : Diagram A B) {c : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} (hb : b ∈ D.graph.legs c top) :
    ∃ x ∈ Ioo (0 : ℝ) 1, IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x := by
  obtain ⟨xs, -, hxs, h⟩ := D.legs_attached c top
  have key : ∀ (l : List (Fin D.graph.ribbons × Bool)) (ys : List ℝ),
      List.Forall₂ (fun b x => IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x)
        l ys → b ∈ l →
      ∃ x ∈ ys, IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x := by
    intro l ys hl
    induction hl with
    | nil => intro h; simp at h
    | cons hab _ ih =>
      intro h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨x, hx, hx'⟩ := ih h
        exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
  obtain ⟨x, hx, hx'⟩ := key _ _ h hb
  exact ⟨x, hxs x hx, hx'⟩

theorem level_inj {e e' : Bool} (h : level e = level e') : e = e' := by
  cases e <;> cases e' <;> simp [level] at h ⊢

theorem level_mem (e : Bool) : level e ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [level]

theorem mem_unitSquare_level {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (top : Bool) :
    (x, level top) ∈ unitSquare :=
  ⟨⟨hx.1.le, hx.2.le⟩, level_mem top⟩

/-- The derivative of a differentiable map of the plane, in terms of its two partial
derivatives. -/
theorem fderiv_apply_eq_add {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (q u : ℝ × ℝ) :
    fderiv ℝ κ q u = u.1 • fderiv ℝ κ q (1, 0) + u.2 • fderiv ℝ κ q (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- If a differentiable map of space carries a coupon onto a coupon, as parametrised squares,
and a ribbon attached to a base of the first onto a ribbon attached to the same base of the
second at the same point, keeping the direction of the velocity, then the two ribbons have the
same direction with respect to the attached ends. -/
theorem beq_dir_eq_of_isLegAt {D D' : Diagram A B} {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hh : Differentiable ℝ h) {c : Fin D.graph.coupons} {c' : Fin D'.graph.coupons}
    {top : Bool} (hκ : ∀ q ∈ unitSquare, D'.plaque c' q = h (D.plaque c q))
    {r : Fin D.graph.ribbons} {e : Bool} {r' : Fin D'.graph.ribbons} {e' : Bool} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (hleg : IsLegAt (D.strand r) (D.framing r) (D.plaque c) e top x)
    (hleg' : IsLegAt (D'.strand r') (D'.framing r') (D'.plaque c') e' top x)
    {α α' : ℝ} (hα : 0 < α) (hα' : 0 < α')
    (hτ : fderiv ℝ h (D.strand r (level e))
        ((α * outward (D.graph.dir r)) • deriv (D.strand r) (level e)) =
      (α' * outward (D'.graph.dir r')) • deriv (D'.strand r') (level e')) :
    (e == D.graph.dir r) = (e' == D'.graph.dir r') := by
  have hq : (x, level top) ∈ unitSquare := mem_unitSquare_level hx top
  have hκd : DifferentiableAt ℝ (D.plaque c) (x, level top) :=
    ((D.plaque_contDiff c).differentiable (by simp)).differentiableAt
  have hκd' : DifferentiableAt ℝ (D'.plaque c') (x, level top) :=
    ((D'.plaque_contDiff c').differentiable (by simp)).differentiableAt
  have hU : UniqueDiffWithinAt ℝ unitSquare (x, level top) :=
    (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
  -- the differential of the second coupon is the image of the differential of the first
  have hd : fderiv ℝ (D'.plaque c') (x, level top) =
      (fderiv ℝ h (D.plaque c (x, level top))).comp (fderiv ℝ (D.plaque c) (x, level top)) := by
    have h1 : fderivWithin ℝ (D'.plaque c') unitSquare (x, level top) =
        fderivWithin ℝ (h ∘ D.plaque c) unitSquare (x, level top) :=
      fderivWithin_congr (fun y hy => hκ y hy) (hκ _ hq)
    rw [hκd'.fderivWithin hU, (hh.differentiableAt.comp _ hκd).fderivWithin hU,
      fderiv_comp _ hh.differentiableAt hκd] at h1
    exact h1
  obtain ⟨hp, ⟨a, b, hb, hv⟩, -⟩ := hleg
  obtain ⟨-, ⟨a', b', hb', hv'⟩, -⟩ := hleg'
  have hoe : ∀ ε : Bool, outward ε * outward ε = 1 := by
    intro ε
    cases ε <;> simp [outward]
  -- the velocities at the attached ends, as images of vectors of the plane
  have hγ : deriv (D.strand r) (level e) = fderiv ℝ (D.plaque c) (x, level top)
      (-outward e * a, -outward e * (b * outward top)) := by
    rw [fderiv_apply_eq_add]
    have : deriv (D.strand r) (level e) =
        (-outward e) • (-outward e • deriv (D.strand r) (level e)) := by
      rw [smul_smul, neg_mul_neg, hoe, one_smul]
    rw [this, hv, smul_add, smul_smul, smul_smul]
  have hγ' : deriv (D'.strand r') (level e') = fderiv ℝ (D'.plaque c') (x, level top)
      (-outward e' * a', -outward e' * (b' * outward top)) := by
    rw [fderiv_apply_eq_add]
    have : deriv (D'.strand r') (level e') =
        (-outward e') • (-outward e' • deriv (D'.strand r') (level e')) := by
      rw [smul_smul, neg_mul_neg, hoe, one_smul]
    rw [this, hv', smul_add, smul_smul, smul_smul]
  rw [hγ, hγ', hp, map_smul, ← ContinuousLinearMap.comp_apply, ← hd, ← map_smul, ← map_smul]
    at hτ
  have h2 := congrArg Prod.snd (D'.plaque_immersion c' _ hq hτ)
  simp only [Prod.smul_mk, smul_eq_mul] at h2
  have h3 : (α * b) * (outward (D.graph.dir r) * outward e) =
      (α' * b') * (outward (D'.graph.dir r') * outward e') := by
    have h4 : outward top ≠ 0 := by cases top <;> simp [outward]
    apply mul_right_cancel₀ h4
    apply neg_injective
    linear_combination h2
  have h5 : 0 < α * b := mul_pos hα hb
  have h6 : 0 < α' * b' := mul_pos hα' hb'
  clear hτ h2 hγ hγ' hv hv' hp hκ hd
  generalize D.graph.dir r = d at h3 ⊢
  generalize D'.graph.dir r' = d' at h3 ⊢
  cases e <;> cases e' <;> cases d <;> cases d' <;>
    simp only [outward, if_true] at h3 <;>
    first | rfl | (exfalso; simp at h3; nlinarith)

/-- A differentiable map of space that is injective on a diagram and carries its figure onto the
figure of a second diagram keeps the directions of the ribbons at the coupons. -/
theorem legDirections_eq_of_figure_eq_map {D D' : Diagram A B} {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hh : Differentiable ℝ h) (hinj : InjOn h D.support) (hfig : D'.figure = D.figure.map h) :
    D.legDirections = D'.legDirections := by
  have hfig1 : D'.strandFigure = (D.figure.map h).1 := congrArg Prod.fst hfig
  have hfig2 : D'.couponFigure = (D.figure.map h).2 := congrArg Prod.snd hfig
  ext w
  constructor
  · rintro ⟨c, top, ⟨r, e⟩, hb, rfl⟩
    -- the image of the coupon
    have h1 : ((fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => (h ∘ w.1, w.2))
        (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c))) ∈
        (D.figure.map h).2 := mem_image_of_mem _ ⟨c, rfl⟩
    rw [← hfig2] at h1
    obtain ⟨c', hc'⟩ := h1
    have hκ : ∀ q ∈ unitSquare, D'.plaque c' q = h (D.plaque c q) := fun q hq =>
      congrFun (congrArg Prod.fst hc') ⟨q, hq⟩
    have hcol : Arrow.mk (D'.colouring.coupon c') = Arrow.mk (D.colouring.coupon c) :=
      congrArg Prod.snd hc'
    obtain ⟨x, hx, hleg⟩ := D.exists_isLegAt hb
    have hq : (x, level top) ∈ unitSquare := mem_unitSquare_level hx top
    -- the image of the attached end
    have h2 : ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (h z.1, fderiv ℝ h z.1 z.2.1, fderiv ℝ h z.1 z.2.2.1, z.2.2.2))
        (D.strand r (level e), (1 * outward (D.graph.dir r)) • deriv (D.strand r) (level e),
          (1 : ℝ) • D.framing r (level e) + (0 : ℝ) • deriv (D.strand r) (level e),
          D.colouring.ribbon r)) ∈ (D.figure.map h).1 :=
      mem_image_of_mem _ ⟨r, level e, level_mem e, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [← hfig1] at h2
    obtain ⟨r', s', hs', a', ha', b', -, c'', heq⟩ := h2
    have hpt : h (D.strand r (level e)) = D'.strand r' s' := congrArg Prod.fst heq
    have hvel : fderiv ℝ h (D.strand r (level e))
        ((1 * outward (D.graph.dir r)) • deriv (D.strand r) (level e)) =
        (a' * outward (D'.graph.dir r')) • deriv (D'.strand r') s' :=
      congrArg (fun z => z.2.1) heq
    have h3 : D'.strand r' s' = D'.plaque c' (x, level top) := by
      rw [← hpt, hleg.1, hκ _ hq]
    obtain ⟨e', top', hb', rfl, htop⟩ := D'.strand_plaque r' c' s' _ hs' hq h3
    have htop' : top' = top := (level_inj htop).symm
    subst htop'
    obtain ⟨x', hx', hleg'⟩ := D'.exists_isLegAt hb'
    have hxx : x' = x := by
      have h4 : D'.plaque c' (x', level top') = D'.plaque c' (x, level top') := by
        rw [← hleg'.1, h3]
      exact congrArg Prod.fst
        (D'.plaque_injective c' c' _ _ (mem_unitSquare_level hx' top') hq h4).2
    subst hxx
    have h5 := beq_dir_eq_of_isLegAt hh hκ hx' hleg hleg' one_pos ha' hvel
    refine ⟨c', top', (r', e'), hb', ?_⟩
    simp only [RibbonGraphB.upward, hcol, h5]
  · rintro ⟨c', top, ⟨r', e'⟩, hb', rfl⟩
    have h1 : (unitSquare.domRestrict (D'.plaque c'), Arrow.mk (D'.colouring.coupon c')) ∈
        D'.couponFigure := ⟨c', rfl⟩
    rw [hfig2] at h1
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := h1
    have hκ : ∀ q ∈ unitSquare, D'.plaque c' q = h (D.plaque c q) := fun q hq =>
      (congrFun (congrArg Prod.fst hc) ⟨q, hq⟩).symm
    have hcol : Arrow.mk (D.colouring.coupon c) = Arrow.mk (D'.colouring.coupon c') :=
      congrArg Prod.snd hc
    obtain ⟨x', hx', hleg'⟩ := D'.exists_isLegAt hb'
    have hq' : (x', level top) ∈ unitSquare := mem_unitSquare_level hx' top
    have h2 : (D'.strand r' (level e'),
        (1 * outward (D'.graph.dir r')) • deriv (D'.strand r') (level e'),
        (1 : ℝ) • D'.framing r' (level e') + (0 : ℝ) • deriv (D'.strand r') (level e'),
        D'.colouring.ribbon r') ∈ D'.strandFigure :=
      ⟨r', level e', level_mem e', 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hfig1] at h2
    obtain ⟨_, ⟨r, s, hs, a, ha, b, -, c₀, rfl⟩, hz⟩ := h2
    have hpt : h (D.strand r s) = D'.strand r' (level e') := congrArg Prod.fst hz
    have hvel : fderiv ℝ h (D.strand r s)
        ((a * outward (D.graph.dir r)) • deriv (D.strand r) s) =
        (1 * outward (D'.graph.dir r')) • deriv (D'.strand r') (level e') :=
      congrArg (fun z => z.2.1) hz
    have h3 : D.strand r s = D.plaque c (x', level top) := by
      apply hinj (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))
        (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq'⟩))
      rw [hpt, hleg'.1, hκ _ hq']
    obtain ⟨e, top', hb, rfl, htop⟩ := D.strand_plaque r c s _ hs hq' h3
    have htop' : top' = top := (level_inj htop).symm
    subst htop'
    obtain ⟨x, hx, hleg⟩ := D.exists_isLegAt hb
    have hxx : x = x' := by
      have h4 : D.plaque c (x, level top') = D.plaque c (x', level top') := by
        rw [← hleg.1, h3]
      exact congrArg Prod.fst
        (D.plaque_injective c c _ _ (mem_unitSquare_level hx top') hq' h4).2
    subst hxx
    have h5 := beq_dir_eq_of_isLegAt hh hκ hx hleg hleg' ha one_pos hvel
    refine ⟨c, top', (r, e), hb, ?_⟩
    simp only [RibbonGraphB.upward, hcol, h5]

/-- Isotopic diagrams have the same directions of ribbons at their coupons. -/
theorem IsotopicB.legDirections_eq {D D' : Diagram A B} (h : D.IsotopicB D') :
    D.legDirections = D'.legDirections := by
  refine FurtherNotions.CouponTurn.eq_of_isotopicB (f := legDirections) (fun {H _ _} h h1 => ?_)
    (fun _ _ _ => rfl) (fun h => ?_) h
  swap
  · obtain ⟨F, rfl, rfl⟩ := h.exists_family
    rfl
  obtain ⟨hH, -, -, hstep, -⟩ := h
  have hH' : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2 := hH
  have hd : Differentiable ℝ (H 1) := by
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => H ((1 : ℝ), p).1 ((1 : ℝ), p).2 :=
      hH'.comp (contDiff_const.prodMk contDiff_id)
    exact h2.differentiable (by simp)
  exact legDirections_eq_of_figure_eq_map hd (hstep 1 ⟨zero_le_one, le_rfl⟩).1 h1

/-- Isomorphic diagrams have the same directions of ribbons at their coupons: for every coupon
of the one, coloured by `f`, and every ribbon attached to a base of it, the other has a coupon
coloured by `f` with a ribbon attached to the same base and directed the same way there. -/
theorem Isomorphic.legDirections_eq {D D' : Diagram A B} (h : D.Isomorphic D') :
    D.legDirections = D'.legDirections := by
  induction h with
  | rel D D' h => exact h.legDirections_eq
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

end Diagram

end RibbonGraphB
