/-
The value of a planar ribbon.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PlanarArc
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeLaws
import Canon.Lemmas.RibbonGraph.EvalLaws.Relabel
import Canon.Lemmas.RibbonGraph.Eval.Slides

/-!
# The value of a planar ribbon

A ribbon diagram without coupons between centred boundaries that consists of one ribbon from the
bottom face to the top face, with injective immersed projection to the plane of the centres and
framed towards the viewer, has an identity as value
(`RibbonGraphB.Diagram.IsPlanarStrand.freeVal_eq`): by the planar arc lemma it is isomorphic to a
diagram swept out by a point that slides in the plane of the centres, and that diagram is
monotone.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) {A B : Boundary V}

namespace Diagram.IsPlanarStrand

variable {D : Diagram A B} {r : Fin D.graph.ribbons}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A planar ribbon between centred boundaries starts in the plane of the centres. -/
theorem strand_zero_fst (h : D.IsPlanarStrand r) (hA : A.IsCentred) (hB : B.IsCentred) :
    (D.strand r 0).1 = 1 / 2 := by
  obtain ⟨top, a, ha, -, -, hv⟩ := D.free_end (r, false) (h.isFree false)
  have h0 : D.strand r 0 = (a.1.1, a.1.2, level top) := by simpa [level] using hv.1
  rw [h0]
  cases top
  · exact (hA a ha).1
  · exact (hB a ha).1

/-- **The value of a planar ribbon.** A diagram without coupons between centred boundaries that
consists of one ribbon from the bottom face to the top face, whose projection to the plane of
the centres is an injective immersion and whose framing is a positive multiple of the depth
direction up to the velocity, has an identity as value. -/
theorem freeVal_eq (h : D.IsPlanarStrand r) (hA : A.IsCentred) (hB : B.IsCentred)
    (hw : A.pointList.map Boundary.ptObj = B.pointList.map Boundary.ptObj) :
    D.freeVal hθ h.coupons hA hB = eqToHom (congrArg tensorList hw) := by
  obtain ⟨W, E, hE, hpos, hfr, hiso⟩ := h.exists_isomorphic_slide
  have hx := h.strand_zero_fst hA hB
  have hE0 : E.graph.coupons = 0 := E.coupons_eq_zero_of_figure (by rw [hE]; rfl)
  have hmono : E.IsMonotone := fun ρ s hs => E.upright_of_figure (fun z hz => by
    rw [hE] at hz
    obtain ⟨i, t, -, a, ha, b, hb, c, rfl⟩ := hz
    have hd : (deriv (W.pos i) t).1 = 0 := by
      have hc : (fun t => (W.pos i t).1) = fun _ => (1 / 2 : ℝ) :=
        funext fun t => by rw [hpos t, hx]
      have hdiff : DifferentiableAt ℝ (W.pos i) t :=
        ((W.pos_contDiff i).differentiable (by simp)).differentiableAt
      have h1 : deriv (fun t => (W.pos i t).1) t = (deriv (W.pos i) t).1 :=
        (HasFDerivAt.comp_hasDerivAt (f := W.pos i) (l := Prod.fst) t hasFDerivAt_fst
          hdiff.hasDerivAt).deriv
      rw [← h1, hc]
      simp
    refine ⟨?_, ?_, ?_⟩
    · show (W.pos i t).1 = 1 / 2
      rw [hpos t, hx]
    · show (a * outward (W.dir i)) * 1 ≠ 0
      cases W.dir i <;> simp [outward, ha.ne']
    · show 0 < b * (W.frame i t).1 + c * (deriv (W.pos i) t).1
      rw [hd, mul_zero, add_zero]
      exact mul_pos hb (hfr t).1) ρ hs
  rw [← freeVal_eq_of_isomorphic hθ hE0 hA hB hiso h.coupons]
  exact hmono.freeVal_eq hθ hE0 hA hB hw

end Diagram.IsPlanarStrand

namespace Diagram

variable {D : Diagram A B}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram without coupons whose only ribbon runs from the bottom face to the top face in a
plane of constant depth, framed by positive multiples of the depth direction up to the velocity,
satisfies the hypothesis of the planar arc lemma. -/
theorem isPlanarStrand_of_planar {r : Fin D.graph.ribbons} (h1 : D.graph.ribbons = 1)
    (h0 : D.graph.coupons = 0) (hann : D.graph.annular r = false)
    (hbot : (D.strand r 0).2.2 = 0) (htop : (D.strand r 1).2.2 = 1) {x : ℝ}
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).1 = x)
    (hfr : ∀ s ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ,
      D.framing r s = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv (D.strand r) s) :
    D.IsPlanarStrand r where
  ribbons := h1
  coupons := h0
  annular := hann
  bot := hbot
  top := htop
  depth := by rw [hx 0 ⟨le_rfl, zero_le_one⟩, hx 1 ⟨zero_le_one, le_rfl⟩]
  inj s hs s' hs' h := by
    have e : D.strand r s = D.strand r s' := Prod.ext (by rw [hx s hs, hx s' hs']) h
    rcases (D.strand_injective r r s s' hs hs' e).2 with h | ⟨h, -⟩
    · exact h
    · rw [hann] at h
      exact absurd h (by simp)
  imm s hs h := by
    have hd : DifferentiableAt ℝ (D.strand r) s :=
      (D.strand_contDiff r).differentiable (by simp) s
    have h1 : HasDerivWithinAt (fun s => (D.strand r s).1) (deriv (D.strand r) s).1
        (Icc 0 1) s :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
        hd.hasDerivAt).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun s => (D.strand r s).1) 0 (Icc 0 1) s :=
      (hasDerivWithinAt_const s (Icc (0 : ℝ) 1) x).congr (fun y hy => hx y hy) (hx s hs)
    have hz : deriv (D.strand r) s = 0 :=
      Prod.ext ((uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ h1 h2) h
    exact (D.framing_independent r s hs).ne_zero 0 (by simpa using hz)
  framing := hfr

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram without coupons run the other way: a relabelling that keeps the numbers of the
ribbons and runs every ribbon the other way. -/
def reverseRelabelling (D : Diagram A B) (h0 : D.graph.coupons = 0) :
    D.Relabelling
      { ribbons := D.graph.ribbons
        coupons := 0
        dir := fun r => !D.graph.dir r
        annular := D.graph.annular
        legs := fun c => c.elim0
        legs_nodup := fun c => c.elim0
        legs_disjoint := fun c => c.elim0
        annular_not_leg := fun _ _ c => c.elim0 }
      { ribbon := D.colouring.ribbon
        coupon := fun c => c.elim0 } where
  ribbon := Equiv.refl _
  coupon := finCongr h0
  flip _ := true
  annular _ := rfl
  dir r := by simp
  legs c := (finCongr h0 c).elim0
  colour_ribbon _ := rfl
  colour_coupon c := (finCongr h0 c).elim0

/-- **The value of a ribbon in the plane of the centres.** A diagram without coupons between
centred boundaries with one point each, whose only ribbon lies in a plane of constant depth and
is framed by positive multiples of the depth direction up to the velocity, has an identity as
value, whichever way the ribbon is run. -/
theorem freeVal_eq_of_planar (h0 : D.graph.coupons = 0) (h1 : D.graph.ribbons = 1)
    (hann : ∀ r, D.graph.annular r = false) (hA : A.IsCentred) (hB : B.IsCentred)
    (hAne : A.pts.Nonempty) (hBne : B.pts.Nonempty) {x : ℝ}
    (hx : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).1 = x)
    (hfr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ,
      D.framing r s = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv (D.strand r) s)
    (hw : A.pointList.map Boundary.ptObj = B.pointList.map Boundary.ptObj) :
    D.freeVal hθ h0 hA hB = eqToHom (congrArg tensorList hw) := by
  have hsub : ∀ r r' : Fin D.graph.ribbons, r = r' := fun r r' =>
    Fin.ext (by have := r.2; have := r'.2; omega)
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨a', ha'⟩ := hBne
  obtain ⟨b, -, hb⟩ := D.boundary_covered false a ha
  obtain ⟨b', -, hb'⟩ := D.boundary_covered true a' ha'
  obtain ⟨r, e⟩ := b
  obtain ⟨r', e'⟩ := b'
  have hb2 : (D.strand r (level e)).2.2 = 0 := by rw [hb]; simp [level]
  have hb2' : (D.strand r (level e')).2.2 = 1 := by rw [hsub r r', hb']; simp [level]
  cases e <;> cases e'
  · rw [hb2] at hb2'
    exact absurd hb2' (by norm_num)
  · have h := isPlanarStrand_of_planar h1 h0 (hann r) (by simpa [level] using hb2)
      (by simpa [level] using hb2') (hx r) (hfr r)
    exact h.freeVal_eq hθ hA hB hw
  · -- the ribbon runs from the top face to the bottom face: run it the other way
    set R := D.reverseRelabelling h0 with hR
    have hfig : (D.relabel R).figure.1 = D.figure.1 := congrArg Prod.fst (D.figure_relabel R)
    rw [← freeVal_eq_of_figure_eq hθ (D := D.relabel R) rfl hA hB hfig h0]
    have hs : ∀ s, (D.relabel R).strand r s = D.strand r (1 - s) := fun s => rfl
    have hf : ∀ s, (D.relabel R).framing r s = D.framing r (1 - s) := fun s => rfl
    have hm : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - s ∈ Icc (0 : ℝ) 1 := fun {s} hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hd : ∀ s, deriv ((D.relabel R).strand r) s = -deriv (D.strand r) (1 - s) := by
      intro s
      have e1 : (D.relabel R).strand r = fun s => D.strand r (1 - s) := funext hs
      rw [e1]
      exact deriv_comp_const_sub (D.strand r) 1 s
    have h := isPlanarStrand_of_planar (D := D.relabel R) (r := r) h1 rfl (hann r)
      (by rw [hs]; simpa [level] using hb2) (by rw [hs]; simpa [level] using hb2')
      (x := x) (fun s hs' => by rw [hs]; exact hx r _ (hm hs'))
      (fun s hs' => by
        obtain ⟨b, hb, c, hc⟩ := hfr r _ (hm hs')
        exact ⟨b, hb, -c, by rw [hf, hc, hd, neg_smul_neg]⟩)
    exact h.freeVal_eq hθ hA hB hw
  · rw [hb2] at hb2'
    exact absurd hb2' (by norm_num)

end Diagram

end RibbonGraphB
