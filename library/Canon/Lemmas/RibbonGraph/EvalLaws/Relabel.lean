/-
Relabelling a ribbon diagram: other numbers for the ribbons and coupons, and ribbons run the other
way.
-/
import Canon.Lemmas.RibbonGraph.LegDirection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Relabelling a ribbon diagram

A ribbon diagram can be presented in many ways: its ribbons and coupons can be numbered
differently, and a ribbon can be run the other way, with the parameter `1 - s` and the opposite
direction. A relabelling of a diagram `D` into a coloured ribbon graph `Γ` gives the numbers
and tells which ribbons are run the other way; `D.relabel R` is the diagram with the graph `Γ`
that has the same ribbons and coupons in space.

## Main definitions and results

* `RibbonGraphB.flipParam`: the parameter of a ribbon run the other way.
* `RibbonGraphB.Diagram.Relabelling`: relabellings of a diagram into a coloured ribbon graph.
* `RibbonGraphB.Diagram.relabel`: the relabelled diagram.
* `RibbonGraphB.Diagram.figure_relabel`: it has the same figure.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### Running a curve the other way -/

/-- The parameter of a ribbon that is run the other way (`f = true`): `1 - s` in place of `s`.
For `f = false` the parameter is kept. -/
def flipParam (f : Bool) (s : ℝ) : ℝ :=
  if f then 1 - s else s

@[simp]
theorem flipParam_false (s : ℝ) : flipParam false s = s :=
  rfl

@[simp]
theorem flipParam_true (s : ℝ) : flipParam true s = 1 - s :=
  rfl

@[simp]
theorem flipParam_flipParam (f : Bool) (s : ℝ) : flipParam f (flipParam f s) = s := by
  cases f <;> simp

theorem flipParam_mem_Icc {f : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    flipParam f s ∈ Icc (0 : ℝ) 1 := by
  cases f
  · exact hs
  · exact ⟨by simp only [flipParam_true]; linarith [hs.2],
      by simp only [flipParam_true]; linarith [hs.1]⟩

/-- The end of the curve run the other way that lies at a given end of the curve. -/
@[simp]
theorem flipParam_level (f e : Bool) : flipParam f (level (xor e f)) = level e := by
  cases f <;> cases e <;> simp [level]

theorem flipParam_eq_level_iff {f e : Bool} {s : ℝ} :
    flipParam f s = level e ↔ s = level (xor e f) := by
  constructor
  · intro h
    rw [← flipParam_flipParam f s, h]
    cases f <;> cases e <;> simp [level]
  · rintro rfl
    exact flipParam_level f e

theorem contDiff_flipParam (f : Bool) : ContDiff ℝ ∞ (flipParam f) := by
  cases f
  · exact contDiff_id
  · show ContDiff ℝ ∞ (fun s : ℝ => 1 - s)
    exact ContDiff.sub contDiff_const contDiff_id

/-- The sign by which the velocity changes when a curve is run the other way. -/
theorem outward_xor_mul (e f : Bool) : outward (xor e f) * outward (!f) = outward e := by
  cases e <;> cases f <;> simp [outward]

/-- The velocity of a curve run the other way is the opposite velocity. -/
theorem deriv_comp_flipParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ → E)
    (f : Bool) (s : ℝ) :
    deriv (fun s => γ (flipParam f s)) s = outward (!f) • deriv γ (flipParam f s) := by
  cases f
  · simp [outward]
  · simp only [flipParam_true, Bool.not_true, outward, Bool.false_eq_true, if_false, neg_smul,
      one_smul]
    exact deriv_comp_const_sub γ 1 s

/-- A curve attached to a base of a square is attached to it, by its other end, when it is run
the other way. -/
theorem IsLegAt.flipParam {γ ν : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {e top : Bool} {x : ℝ}
    (h : IsLegAt γ ν κ e top x) (f : Bool) :
    IsLegAt (fun s => γ (flipParam f s)) (fun s => ν (flipParam f s)) κ (xor e f) top x := by
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
  refine ⟨by simp only [flipParam_level]; exact h1, ⟨a, b, hb, ?_⟩,
    by simp only [flipParam_level]; exact h3⟩
  rw [deriv_comp_flipParam, flipParam_level, smul_smul, neg_mul, outward_xor_mul]
  exact h2

/-- A curve that ends vertically at a point of a face of the cube ends vertically there, by its
other end, when it is run the other way. -/
theorem IsVerticalEnd.flipParam {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ}
    (h : IsVerticalEnd γ ν e top p v) (f : Bool) :
    IsVerticalEnd (fun s => γ (flipParam f s)) (fun s => ν (flipParam f s)) (xor e f) top p v := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp only [flipParam_level]; exact h1, by simp only [flipParam_level]; exact h2, ?_⟩
  have ht : Tendsto (RibbonGraphB.flipParam f) (𝓝[Icc 0 1] (level (xor e f)))
      (𝓝[Icc 0 1] (level e)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((contDiff_flipParam f).continuous.tendsto (level (xor e f))).mono_left
        (nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1))
      rwa [flipParam_level] at this
    · exact eventually_mem_nhdsWithin.mono fun s hs => flipParam_mem_Icc hs
  filter_upwards [ht.eventually h3] with s hs
  simp only [flipParam_level]
  exact hs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-! ### Relabellings -/

/-- A relabelling of the diagram `D` into the ribbon graph `Γ` with the colouring `col`: new
numbers for the ribbons and for the coupons, and for every ribbon whether it is run the other
way, such that `Γ` is the graph of `D` in the new numbers, with the opposite directions for the
ribbons run the other way, and `col` is the colouring of `D`. -/
structure Relabelling (D : Diagram A B) (Γ : RibbonGraphB) (col : Γ.Colouring C) where
  /-- The new number of a ribbon. -/
  ribbon : Fin D.graph.ribbons ≃ Fin Γ.ribbons
  /-- The new number of a coupon. -/
  coupon : Fin D.graph.coupons ≃ Fin Γ.coupons
  /-- Whether a ribbon is run the other way. -/
  flip : Fin D.graph.ribbons → Bool
  annular : ∀ r, Γ.annular (ribbon r) = D.graph.annular r
  dir : ∀ r, Γ.dir (ribbon r) = xor (D.graph.dir r) (flip r)
  legs : ∀ c top, Γ.legs (coupon c) top =
    (D.graph.legs c top).map fun b => (ribbon b.1, xor b.2 (flip b.1))
  colour_ribbon : ∀ r, col.ribbon (ribbon r) = D.colouring.ribbon r
  colour_coupon : ∀ c, Arrow.mk (col.coupon (coupon c)) = Arrow.mk (D.colouring.coupon c)

namespace Relabelling

variable {D : Diagram A B} {Γ : RibbonGraphB} {col : Γ.Colouring C} (R : D.Relabelling Γ col)

/-- The new name of a base of a ribbon: the base of the ribbon with the new number at the same
point. -/
def baseMap (b : Fin D.graph.ribbons × Bool) : Fin Γ.ribbons × Bool :=
  (R.ribbon b.1, xor b.2 (R.flip b.1))

/-- The old name of a base of a ribbon. -/
def baseInv (b : Fin Γ.ribbons × Bool) : Fin D.graph.ribbons × Bool :=
  (R.ribbon.symm b.1, xor b.2 (R.flip (R.ribbon.symm b.1)))

@[simp]
theorem baseInv_baseMap (b : Fin D.graph.ribbons × Bool) : R.baseInv (R.baseMap b) = b := by
  obtain ⟨r, e⟩ := b
  simp only [baseInv, baseMap, Equiv.symm_apply_apply]
  cases e <;> cases R.flip r <;> rfl

@[simp]
theorem baseMap_baseInv (b : Fin Γ.ribbons × Bool) : R.baseMap (R.baseInv b) = b := by
  obtain ⟨r, e⟩ := b
  simp only [baseInv, baseMap, Equiv.apply_symm_apply]
  cases e <;> cases R.flip (R.ribbon.symm r) <;> rfl

theorem baseMap_injective : Function.Injective R.baseMap :=
  Function.LeftInverse.injective R.baseInv_baseMap

/-- The bases attached to a base of a coupon, in the new names. -/
theorem mem_legs_baseMap {b : Fin D.graph.ribbons × Bool} {c : Fin D.graph.coupons}
    {top : Bool} : R.baseMap b ∈ Γ.legs (R.coupon c) top ↔ b ∈ D.graph.legs c top := by
  rw [R.legs c top]
  exact List.mem_map_of_injective R.baseMap_injective

/-- A base of a ribbon is free exactly if it is free under its new name. -/
theorem isFree_baseMap (b : Fin D.graph.ribbons × Bool) :
    Γ.IsFree (R.baseMap b) ↔ D.graph.IsFree b := by
  unfold IsFree
  rw [show (R.baseMap b).1 = R.ribbon b.1 from rfl, R.annular]
  refine and_congr_right fun _ => ⟨fun h c top => ?_, fun h c top => ?_⟩
  · exact fun hb => h (R.coupon c) top (R.mem_legs_baseMap.2 hb)
  · obtain ⟨c, rfl⟩ := R.coupon.surjective c
    exact fun hb => h c top (R.mem_legs_baseMap.1 hb)

/-- A ribbon is directed upwards at a base exactly if it is so under the new names. -/
theorem upward_baseMap (b : Fin D.graph.ribbons × Bool) (below : Bool) :
    Γ.upward (R.baseMap b) below = D.graph.upward b below := by
  unfold upward
  rw [show (R.baseMap b).1 = R.ribbon b.1 from rfl, R.dir, show (R.baseMap b).2 =
    xor b.2 (R.flip b.1) from rfl]
  cases b.2 <;> cases D.graph.dir b.1 <;> cases R.flip b.1 <;> rfl

end Relabelling

/-! ### The relabelled diagram -/

/-- Two vectors stay independent when the first is multiplied by a number that is not zero. -/
theorem linearIndependent_smul_left {E : Type*} [AddCommGroup E] [Module ℝ E] {v w : E} {σ : ℝ}
    (hσ : σ ≠ 0) (h : LinearIndependent ℝ ![v, w]) : LinearIndependent ℝ ![σ • v, w] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  rw [smul_smul] at hst
  obtain ⟨h1, h2⟩ := h (s * σ) t hst
  exact ⟨(mul_eq_zero.1 h1).resolve_right hσ, h2⟩

/-- **The relabelled diagram**: the diagram `D` with its ribbons and coupons numbered as the
relabelling `R` says, and with the ribbons that `R` runs the other way parametrised by `1 - s`.
Its graph and colouring are the given ones, and it is the same figure in space. -/
@[reducible]
def relabel (D : Diagram A B) {Γ : RibbonGraphB} {col : Γ.Colouring C}
    (R : D.Relabelling Γ col) : Diagram A B where
  graph := Γ
  colouring := col
  strand r s := D.strand (R.ribbon.symm r) (flipParam (R.flip (R.ribbon.symm r)) s)
  framing r s := D.framing (R.ribbon.symm r) (flipParam (R.flip (R.ribbon.symm r)) s)
  plaque c := D.plaque (R.coupon.symm c)
  boundary_covered top a ha := by
    obtain ⟨b, hb, hp⟩ := D.boundary_covered top a ha
    refine ⟨R.baseMap b, (R.isFree_baseMap b).2 hb, ?_⟩
    show D.strand (R.ribbon.symm (R.ribbon b.1))
      (flipParam (R.flip (R.ribbon.symm (R.ribbon b.1))) (level (xor b.2 (R.flip b.1)))) = _
    rw [Equiv.symm_apply_apply, flipParam_level]
    exact hp
  plaque_upward c q hq := D.plaque_upward _ q hq
  strand_contDiff r := (D.strand_contDiff _).comp (contDiff_flipParam _)
  framing_contDiff r := (D.framing_contDiff _).comp (contDiff_flipParam _)
  plaque_contDiff c := D.plaque_contDiff _
  framing_independent r s hs := by
    have h := D.framing_independent (R.ribbon.symm r) _
      (flipParam_mem_Icc (f := R.flip (R.ribbon.symm r)) hs)
    rw [deriv_comp_flipParam]
    refine linearIndependent_smul_left ?_ h
    cases R.flip (R.ribbon.symm r) <;> simp [outward]
  plaque_immersion c q hq := D.plaque_immersion _ q hq
  annular_periodic r hr := by
    have hr' : D.graph.annular (R.ribbon.symm r) = true := by
      rw [← R.annular, Equiv.apply_symm_apply]
      exact hr
    obtain ⟨h1, h2⟩ := D.annular_periodic _ hr'
    constructor
    · intro s
      cases hf : R.flip (R.ribbon.symm r)
      · exact h1 s
      · simp only [flipParam_true]
        rw [show 1 - (s + 1) = 1 - s - 1 by ring]
        exact h1.sub_eq (1 - s)
    · intro s
      cases hf : R.flip (R.ribbon.symm r)
      · exact h2 s
      · simp only [flipParam_true]
        rw [show 1 - (s + 1) = 1 - s - 1 by ring]
        exact h2.sub_eq (1 - s)
  strand_injective r r' s s' hs hs' h := by
    obtain ⟨h1, h2⟩ := D.strand_injective _ _ _ _ (flipParam_mem_Icc hs) (flipParam_mem_Icc hs') h
    obtain rfl : r = r' := R.ribbon.symm.injective h1
    refine ⟨rfl, ?_⟩
    rcases h2 with h2 | ⟨h2, h3⟩
    · left
      have := congrArg (flipParam (R.flip (R.ribbon.symm r))) h2
      simpa using this
    · right
      refine ⟨by rw [← R.annular, Equiv.apply_symm_apply] at h2; exact h2, ?_⟩
      cases hf : R.flip (R.ribbon.symm r)
      · rw [hf] at h3
        exact h3
      · rw [hf] at h3
        simp only [flipParam_true] at h3
        rw [abs_sub_comm]
        rw [show 1 - s - (1 - s') = s' - s by ring] at h3
        exact h3
  plaque_injective c c' q q' hq hq' h := by
    obtain ⟨h1, h2⟩ := D.plaque_injective _ _ q q' hq hq' h
    exact ⟨R.coupon.symm.injective h1, h2⟩
  strand_plaque r c s q hs hq h := by
    obtain ⟨e, top, hmem, hse, hq2⟩ := D.strand_plaque _ _ _ q (flipParam_mem_Icc hs) hq h
    refine ⟨xor e (R.flip (R.ribbon.symm r)), top, ?_, flipParam_eq_level_iff.1 hse, hq2⟩
    have := R.mem_legs_baseMap.2 hmem
    simpa [Relabelling.baseMap] using this
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached (R.coupon.symm c) top
    refine ⟨xs, h1, h2, ?_⟩
    have hl := R.legs (R.coupon.symm c) top
    rw [Equiv.apply_symm_apply] at hl
    rw [hl, List.forall₂_map_left_iff]
    refine List.Forall₂.imp (fun b x hb => ?_) h3
    simp only [Equiv.symm_apply_apply]
    exact hb.flipParam _
  strand_mem_openCube r s hs h := by
    apply D.strand_mem_openCube _ _ (flipParam_mem_Icc hs)
    intro e he hse
    refine h (xor e (R.flip (R.ribbon.symm r))) ?_ (flipParam_eq_level_iff.1 hse)
    have := (R.isFree_baseMap (R.ribbon.symm r, e)).2 he
    simpa [Relabelling.baseMap] using this
  plaque_mem_openCube c q hq := D.plaque_mem_openCube _ q hq
  free_end b hb := by
    have hb' : D.graph.IsFree (R.baseInv b) := by
      rw [← R.isFree_baseMap, R.baseMap_baseInv]
      exact hb
    obtain ⟨top, a, ha, hcol, hdir, hv⟩ := D.free_end _ hb'
    refine ⟨top, a, ha, ?_, ?_, ?_⟩
    · rw [← hcol, ← R.colour_ribbon]
      simp [Relabelling.baseInv]
    · rw [hdir, ← R.upward_baseMap, R.baseMap_baseInv]
    · have := hv.flipParam (R.flip (R.ribbon.symm b.1))
      simpa [Relabelling.baseInv, Bool.xor_assoc] using this

section Relabel

variable {D : Diagram A B} {Γ : RibbonGraphB} {col : Γ.Colouring C} (R : D.Relabelling Γ col)

@[simp]
theorem relabel_graph : (D.relabel R).graph = Γ :=
  rfl

@[simp]
theorem relabel_colouring : (D.relabel R).colouring = col :=
  rfl

/-- The ribbon with the new number of a ribbon of `D` is that ribbon, run the other way if the
relabelling says so. -/
theorem relabel_strand_ribbon (r : Fin D.graph.ribbons) :
    (D.relabel R).strand (R.ribbon r) = fun s => D.strand r (flipParam (R.flip r) s) := by
  funext s
  show D.strand (R.ribbon.symm (R.ribbon r)) (flipParam (R.flip (R.ribbon.symm (R.ribbon r))) s) = _
  rw [Equiv.symm_apply_apply]

/-- The framing of the ribbon with the new number of a ribbon of `D`. -/
theorem relabel_framing_ribbon (r : Fin D.graph.ribbons) :
    (D.relabel R).framing (R.ribbon r) = fun s => D.framing r (flipParam (R.flip r) s) := by
  funext s
  show D.framing (R.ribbon.symm (R.ribbon r)) (flipParam (R.flip (R.ribbon.symm (R.ribbon r))) s) = _
  rw [Equiv.symm_apply_apply]

/-- The coupon with the new number of a coupon of `D` is that coupon. -/
theorem relabel_plaque_coupon (c : Fin D.graph.coupons) :
    (D.relabel R).plaque (R.coupon c) = D.plaque c := by
  show D.plaque (R.coupon.symm (R.coupon c)) = _
  rw [Equiv.symm_apply_apply]

/-- The velocity of the ribbon with the new number of a ribbon of `D`. -/
theorem deriv_relabel_strand_ribbon (r : Fin D.graph.ribbons) (s : ℝ) :
    deriv ((D.relabel R).strand (R.ribbon r)) s =
      outward (!R.flip r) • deriv (D.strand r) (flipParam (R.flip r) s) := by
  rw [relabel_strand_ribbon, deriv_comp_flipParam]

/-- A point of the figure of the relabelled diagram, with its tangent and framing vectors, as a
point of the figure of the diagram. -/
theorem relabel_figure_point (r : Fin D.graph.ribbons) (s a b c : ℝ) :
    ((D.relabel R).strand (R.ribbon r) s,
        (a * outward ((D.relabel R).graph.dir (R.ribbon r))) •
          deriv ((D.relabel R).strand (R.ribbon r)) s,
        b • (D.relabel R).framing (R.ribbon r) s +
          c • deriv ((D.relabel R).strand (R.ribbon r)) s,
        (D.relabel R).colouring.ribbon (R.ribbon r)) =
      (D.strand r (flipParam (R.flip r) s),
        (a * outward (D.graph.dir r)) • deriv (D.strand r) (flipParam (R.flip r) s),
        b • D.framing r (flipParam (R.flip r) s) +
          (c * outward (!R.flip r)) • deriv (D.strand r) (flipParam (R.flip r) s),
        D.colouring.ribbon r) := by
  rw [deriv_relabel_strand_ribbon, relabel_strand_ribbon, relabel_framing_ribbon]
  show (D.strand r (flipParam (R.flip r) s),
      (a * outward (Γ.dir (R.ribbon r))) • outward (!R.flip r) •
        deriv (D.strand r) (flipParam (R.flip r) s),
      b • D.framing r (flipParam (R.flip r) s) +
        c • outward (!R.flip r) • deriv (D.strand r) (flipParam (R.flip r) s),
      col.ribbon (R.ribbon r)) = _
  rw [R.dir, R.colour_ribbon, smul_smul, smul_smul, mul_assoc, outward_xor_mul]

/-- The square and the colour of the coupon with the new number of a coupon of `D`. -/
theorem relabel_coupon_point (c : Fin D.graph.coupons) :
    (unitSquare.domRestrict ((D.relabel R).plaque (R.coupon c)),
        Arrow.mk ((D.relabel R).colouring.coupon (R.coupon c))) =
      (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) :=
  Prod.ext (by rw [relabel_plaque_coupon]) (R.colour_coupon c)

/-- **The relabelled diagram has the same figure.** -/
theorem figure_relabel : (D.relabel R).figure = D.figure := by
  apply Prod.ext
  · show (D.relabel R).strandFigure = D.strandFigure
    ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨r, rfl⟩ := R.ribbon.surjective r
      rw [relabel_figure_point]
      exact ⟨r, _, flipParam_mem_Icc hs, a, ha, b, hb, _, rfl⟩
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨R.ribbon r, flipParam (R.flip r) s, flipParam_mem_Icc hs, a, ha, b, hb,
        c * outward (!R.flip r), ?_⟩
      rw [relabel_figure_point, flipParam_flipParam, mul_assoc]
      have h1 : outward (!R.flip r) * outward (!R.flip r) = 1 := by
        cases R.flip r <;> simp [outward]
      rw [h1, mul_one]
  · show (D.relabel R).couponFigure = D.couponFigure
    ext w
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨c, rfl⟩ := R.coupon.surjective c
      exact ⟨c, (relabel_coupon_point R c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨R.coupon c, relabel_coupon_point R c⟩

end Relabel

end Diagram

end RibbonGraphB
