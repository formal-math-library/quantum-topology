/-
Deformations of diagrams without coupons are motions of the cube.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.StraightFamily
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.RibbonExtension
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# Deformations of diagrams without coupons are motions of the cube

A smooth family of coloured ribbon diagrams without coupons is carried along by a family of
diffeomorphisms of the cube with compact support in the open cube.  The vertical ends of the
diagrams of the family may get shorter and shorter, so the diagrams are first squeezed into the
middle of the cube and continued by vertical lines.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.exists_supportedFamily_of_isDeformableTo`
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

universe v u

section Curves

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A family of curves that agree, near the parameters `0` and `1`, with curves that do not depend
on the time is continued by these curves beyond the parameters `0` and `1`. -/
theorem exists_continued {f : ℝ × ℝ → X} (hf : ContDiff ℝ ∞ f) {g : Bool → ℝ → X}
    (hg : ∀ e, ContDiff ℝ ∞ (g e)) (h : ∀ e t, ∀ᶠ s in 𝓝 (level e), f (t, s) = g e s) :
    ∃ Γ : ℝ × ℝ → X, ContDiff ℝ ∞ Γ ∧ (∀ t, ∀ s ∈ Icc (0 : ℝ) 1, Γ (t, s) = f (t, s)) ∧
      ∀ e t s, 0 ≤ toEnd e s → Γ (t, s) = g e s := by
  have hc : ∀ e, ContDiff ℝ ∞ fun z : ℝ × ℝ => g e z.2 := fun e => (hg e).comp contDiff_snd
  have h0 : ∀ t, f (t, 0) = g false 0 := fun t => by
    simpa [level] using (h false t).self_of_nhds
  have h1 : ∀ t, f (t, 1) = g true 1 := fun t => by
    simpa [level] using (h true t).self_of_nhds
  refine ⟨fun z => if z.2 ≤ 0 then g false z.2 else if z.2 ≤ 1 then f z else g true z.2,
    LatticeConjectures.Skein.contDiff_ite_of_eventuallyEq (hc false)
      (LatticeConjectures.Skein.contDiff_ite_of_eventuallyEq hf (hc true) isOpen_Iio
        (by rw [closure_Iio]; exact le_refl (1 : ℝ)) fun t => ?_) isOpen_Ioo
        (show (0 : ℝ) ∈ closure (Ioo 0 1) by rw [closure_Ioo zero_ne_one]; simp) fun t => ?_,
    fun t s hs => ?_, fun e t s hs => ?_⟩
  · simpa [level] using (h true t).filter_mono nhdsWithin_le_nhds
  · have := (h false t).filter_mono (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
    rw [level, if_neg Bool.false_ne_true] at this
    filter_upwards [this, self_mem_nhdsWithin] with s hs hs'
    rw [if_pos hs'.2.le, hs]
  · rcases hs.1.eq_or_lt with rfl | hs0
    · simp [h0]
    · simp [hs0.not_ge, hs.2]
  · cases e
    · have : s ≤ 0 := by simpa [toEnd, outward, level] using hs
      simp [this]
    · have : 1 ≤ s := by simpa [toEnd, outward, level] using hs
      rcases this.eq_or_lt with rfl | hs1
      · simp [h1]
      · simp [hs1.not_ge, (zero_lt_one.trans hs1).not_ge]

end Curves

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The vertical line at the end `e` of a ribbon over the point `p` of the face `top`, with the
framing `v`. -/
def endLine (e top : Bool) (p v : ℝ × ℝ) (s : ℝ) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  ((p.1, p.2, level top + outward top * toEnd e s), (v.1, v.2, 0))

/-- The ribbons of the diagram `D` and their framings, continued beyond their ends by vertical
lines. This is meant for diagrams without coupons: a ribbon that ends at a coupon has no such
continuation, since the lines start on the top or the bottom face. -/
structure IsContinued (D : Diagram A B)
    (c : Fin D.graph.ribbons → ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : Prop where
  contDiff : ∀ r, ContDiff ℝ ∞ (c r)
  eq_strand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, c r s = (D.strand r s, D.framing r s)
  eq_endLine : ∀ r, D.graph.annular r = false → ∀ e, ∃ top p v, ∀ s, 0 ≤ toEnd e s →
    c r s = endLine e top p v s

namespace IsContinued

variable {D : Diagram A B} {c : Fin D.graph.ribbons → ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}

/-- A parameter outside the interval lies beyond an end. -/
theorem exists_toEnd_pos {a : ℝ} (ha : a ∉ Icc (0 : ℝ) 1) :
    ∃ e, 0 < toEnd e a ∧ max 0 (min a 1) = level e := by
  rcases lt_or_ge a 0 with h | h
  · exact ⟨false, by simpa [toEnd, outward, level] using h, by
      rw [max_eq_left ((min_le_left _ _).trans h.le), level, if_neg Bool.false_ne_true]⟩
  · have h1 : 1 < a := not_le.1 fun h1 => ha ⟨h, h1⟩
    exact ⟨true, by simpa [toEnd, outward, level] using h1, by
      rw [min_eq_right h1.le, max_eq_right zero_le_one, level, if_pos rfl]⟩

/-- The continued ribbon is the ribbon itself after the height is put back into `[0, 1]`. -/
theorem strand_clamp (h : IsContinued D c) {r : Fin D.graph.ribbons} {a : ℝ}
    (ha : D.graph.annular r = true → a ∈ Icc (0 : ℝ) 1) :
    D.strand r (max 0 (min a 1)) =
      ((c r a).1.1, (c r a).1.2.1, max 0 (min (c r a).1.2.2 1)) := by
  by_cases haI : a ∈ Icc (0 : ℝ) 1
  · have h1 := (D.mem_openSquare_and_mem_Icc_of_mem_support (D.strand_mem_support r haI)).2
    rw [h.eq_strand r a haI, min_eq_left haI.2, max_eq_right haI.1, min_eq_left h1.2,
      max_eq_right h1.1]
  · obtain ⟨e, he, hc⟩ := exists_toEnd_pos haI
    obtain ⟨top, p, v, hl⟩ := h.eq_endLine r (Bool.eq_false_iff.2 fun hr => haI (ha hr)) e
    have h1 := (h.eq_strand r _ (level_mem_Icc e)).symm.trans (hl (level e) (toEnd_level e).ge)
    rw [hc, show D.strand r (level e) = _ from congrArg Prod.fst h1, hl a he.le]
    simp only [endLine, toEnd_level]
    cases top <;> simp [level, outward, he.le]

/-- Two parameters with the same nearest parameter in the interval agree or lie beyond the same
end. -/
theorem eq_or_toEnd_nonneg {a a' : ℝ} (h : max 0 (min a 1) = max 0 (min a' 1)) :
    a = a' ∨ ∃ e, 0 ≤ toEnd e a ∧ 0 ≤ toEnd e a' := by
  rcases le_or_gt a 0 with h0 | h0
  · refine Or.inr ⟨false, ?_⟩
    rw [max_eq_left ((min_le_left _ _).trans h0)] at h
    have h1 : min a' 1 ≤ 0 := h ▸ le_max_right _ _
    have h2 : a' ≤ 0 := (min_le_iff.1 h1).resolve_right (by norm_num)
    simpa [toEnd, outward, level] using And.intro h0 h2
  rcases le_or_gt 1 a with h1 | h1
  · refine Or.inr ⟨true, ?_⟩
    rw [min_eq_right h1, max_eq_right zero_le_one] at h
    have h2 : 1 ≤ a' := by
      by_contra hlt
      rw [min_eq_left (not_le.1 hlt).le] at h
      rcases max_choice 0 a' with h3 | h3 <;> rw [h3] at h <;> linarith
    simpa [toEnd, outward, level] using And.intro h1 h2
  · left
    rw [min_eq_left h1.le, max_eq_right h0.le] at h
    rcases max_choice 0 (min a' 1) with h3 | h3 <;> rw [h3] at h
    · linarith
    · rcases min_choice a' 1 with h4 | h4 <;> rw [h4] at h <;> linarith

/-- The continued ribbons meet only where the ends of an annulus meet. -/
theorem injective (h : IsContinued D c) {r r' : Fin D.graph.ribbons} {a a' : ℝ}
    (ha : D.graph.annular r = true → a ∈ Icc (0 : ℝ) 1)
    (ha' : D.graph.annular r' = true → a' ∈ Icc (0 : ℝ) 1) (heq : (c r a).1 = (c r' a').1) :
    r = r' ∧ (a = a' ∨ D.graph.annular r = true ∧ |a - a'| = 1) := by
  have hI : ∀ x : ℝ, max 0 (min x 1) ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  obtain ⟨rfl, h1⟩ := D.strand_injective r r' _ _ (hI a) (hI a') (by
    rw [h.strand_clamp ha, h.strand_clamp ha', heq])
  refine ⟨rfl, ?_⟩
  cases hr : D.graph.annular r
  · left
    rcases eq_or_toEnd_nonneg (h1.resolve_right fun h2 => by simp [hr] at h2) with h2 | ⟨e, h2, h3⟩
    · exact h2
    · obtain ⟨top, p, v, hl⟩ := h.eq_endLine r hr e
      rw [hl a h2, hl a' h3] at heq
      have h4 : outward top * toEnd e a = outward top * toEnd e a' := by
        simpa [endLine] using heq
      have h5 := mul_left_cancel₀ (outward_ne_zero top) h4
      rw [← fromEnd_toEnd e a, h5, fromEnd_toEnd]
  · have h2 := ha hr
    have h3 := ha' hr
    rwa [min_eq_left h2.2, max_eq_right h2.1, min_eq_left h3.2, max_eq_right h3.1, hr] at h1

/-- The continued ribbons are framed. -/
theorem linearIndependent (h : IsContinued D c) {r : Fin D.graph.ribbons} {a : ℝ}
    (ha : D.graph.annular r = true → a ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (fun s => (c r s).1) a, (c r a).2] := by
  have hd : Differentiable ℝ fun s => (c r s).1 :=
    (contDiff_fst.comp (h.contDiff r)).differentiable (by simp)
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (fun s => (c r s).1) s, (c r s).2] :=
    fun s hs => by
      rw [RibbonGraphB.deriv_eq_of_eqOn_Icc zero_lt_one (hd s)
        ((D.strand_contDiff r).differentiable (by simp) s)
        (fun t ht => congrArg Prod.fst (h.eq_strand r t ht)) hs, h.eq_strand r s hs]
      exact D.framing_independent r s hs
  by_cases haI : a ∈ Icc (0 : ℝ) 1
  · exact hI a haI
  obtain ⟨e, he, -⟩ := exists_toEnd_pos haI
  obtain ⟨top, p, v, hl⟩ := h.eq_endLine r (Bool.eq_false_iff.2 fun hr => haI (ha hr)) e
  have hline : ∀ s, HasDerivAt (fun s => (endLine e top p v s).1)
      (0, 0, outward top * outward e) s := fun s =>
    (hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk
      (((hasDerivAt_toEnd e s).const_mul _).const_add _))
  have hcv : ∀ s, 0 ≤ toEnd e s →
      deriv (fun s => (c r s).1) s = (0, 0, outward top * outward e) := fun s hs => by
    have hu : UniqueDiffOn ℝ {s | 0 ≤ toEnd e s} := by
      cases e
      · convert uniqueDiffOn_Iic (0 : ℝ) using 1
        ext
        simp [toEnd, outward, level]
      · convert uniqueDiffOn_Ici (1 : ℝ) using 1
        ext
        simp [toEnd, outward, level]
    exact (hu s hs).eq_deriv _ (hd s).hasDerivAt.hasDerivWithinAt
      ((hline s).hasDerivWithinAt.congr (fun t ht => congrArg Prod.fst (hl t ht))
        (congrArg Prod.fst (hl s hs)))
  have h1 := hI (level e) (level_mem_Icc e)
  rw [hcv _ (toEnd_level e).ge, hl _ (toEnd_level e).ge] at h1
  rw [hcv a he.le, hl a he.le]
  exact h1

end IsContinued

/-- In a diagram without coupons the ends of a ribbon that is not an annulus are free. -/
theorem isFree_of_isEmpty {Γ : RibbonGraphB} (h0 : IsEmpty (Fin Γ.coupons)) {r : Fin Γ.ribbons}
    (hr : Γ.annular r = false) (e : Bool) : Γ.IsFree (r, e) :=
  ⟨hr, fun c => h0.elim c⟩

/-- The ends of the ribbons of a family of straight diagrams do not depend on the time. -/
theorem exists_isStraightEnd (F : Diagram.Family A B univ)
    (hF : ∀ t, (F.diagram t (mem_univ t)).IsStraight) {b : Fin F.graph.ribbons × Bool}
    (hb : F.graph.IsFree b) : ∃ top p v, p ∈ openSquare ∧ ∀ t, IsStraightEnd
      (fun s => F.strand b.1 (t, s)) (fun s => F.framing b.1 (t, s)) b.2 top p v := by
  obtain ⟨top, a, ha, -, -, h⟩ := hF 0 b hb
  refine ⟨top, a.1, a.2.1, ?_, fun t => ?_⟩
  · have h1 := ((F.diagram 0 (mem_univ 0)).mem_openSquare_and_mem_Icc_of_mem_support
      (Diagram.strand_mem_support _ b.1 (level_mem_Icc b.2))).1
    rw [h.isVerticalEnd.1] at h1
    exact h1
  · obtain ⟨top', a', ha', -, -, h'⟩ := hF t b hb
    have h1 := h'.isVerticalEnd.1.symm.trans
      ((F.strand_free_eq isPreconnected_univ hb (mem_univ t) (mem_univ 0)).trans h.isVerticalEnd.1)
    simp only [Prod.mk.injEq] at h1
    obtain rfl := level_injective h1.2.2
    obtain rfl := Boundary.position_injective _ _ ha' _ ha (Prod.ext h1.1 h1.2.1)
    exact h'

/-- The ribbons of a family of straight diagrams without coupons are continued by vertical lines
that do not depend on the time. -/
theorem exists_continuedFamily (F : Diagram.Family A B univ)
    (hF : ∀ t, (F.diagram t (mem_univ t)).IsStraight) (h0 : IsEmpty (Fin F.graph.coupons)) :
    ∃ Γ : Fin F.graph.ribbons → ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), (∀ r, ContDiff ℝ ∞ (Γ r)) ∧
      (∀ t, IsContinued (F.diagram t (mem_univ t)) fun r s => Γ r (t, s)) ∧
      (∀ r, F.graph.annular r = true → ∀ t s,
        Γ r (t, s) = (F.strand r (t, s), F.framing r (t, s))) ∧
      ∀ r, F.graph.annular r = false → ∀ e, ∃ top p v, p ∈ openSquare ∧
        (∀ t s, 0 ≤ toEnd e s → Γ r (t, s) = endLine e top p v s) ∧
        ∀ t, ∀ᶠ s in 𝓝 (level e), Γ r (t, s) = endLine e top p v s := by
  have hsm : ∀ r, ContDiff ℝ ∞ fun z => (F.strand r z, F.framing r z) := fun r =>
    (contDiffOn_univ.1 (by simpa using F.strand_contDiffOn r)).prodMk
      (contDiffOn_univ.1 (by simpa using F.framing_contDiffOn r))
  have key : ∀ r, ∃ Γ : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ContDiff ℝ ∞ Γ ∧
      (∀ t, ∀ s ∈ Icc (0 : ℝ) 1, Γ (t, s) = (F.strand r (t, s), F.framing r (t, s))) ∧
      (F.graph.annular r = true → ∀ t s, Γ (t, s) = (F.strand r (t, s), F.framing r (t, s))) ∧
      (F.graph.annular r = false → ∀ e, ∃ top p v, p ∈ openSquare ∧
        (∀ t s, 0 ≤ toEnd e s → Γ (t, s) = endLine e top p v s) ∧
        ∀ t, ∀ᶠ s in 𝓝 (level e), Γ (t, s) = endLine e top p v s) := fun r => by
    cases hr : F.graph.annular r
    swap
    · exact ⟨_, hsm r, fun _ _ _ => rfl, fun _ _ _ => rfl, fun h => by simp at h⟩
    choose top p v hp hl using fun e => exists_isStraightEnd F hF (isFree_of_isEmpty h0 hr e)
    have hte : ∀ e, Tendsto (toEnd e) (𝓝 (level e)) (𝓝 0) := fun e =>
      (continuous_toEnd e).tendsto' _ _ (toEnd_level e)
    have hev : ∀ e t, ∀ᶠ s in 𝓝 (level e), (F.strand r (t, s), F.framing r (t, s)) =
        endLine e (top e) (p e) (v e) s := fun e t => by
      filter_upwards [(hte e).eventually (hl e t)] with s hs
      simp only [fromEnd_toEnd] at hs
      exact Prod.ext hs.1 hs.2
    obtain ⟨Γ, hΓ, hin, hout⟩ := exists_continued (hsm r)
      (g := fun e => endLine e (top e) (p e) (v e)) (fun e => by
        have := contDiff_toEnd e
        unfold endLine
        fun_prop) hev
    refine ⟨Γ, hΓ, hin, fun h => by simp at h, fun _ e =>
      ⟨top e, p e, v e, hp e, hout e, fun t => ?_⟩⟩
    filter_upwards [hev e t, (hte e).eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))]
      with s hs hs'
    rcases le_or_gt 0 (toEnd e s) with h1 | h1
    · exact hout e t s h1
    · rw [hin t s (by simpa only [fromEnd_toEnd] using fromEnd_mem (e := e) ⟨hs'.le, h1.le⟩), hs]
  choose Γ hΓ hin hann hend using key
  refine ⟨Γ, hΓ, fun t => ⟨fun r => (hΓ r).comp (by fun_prop), fun r => hin r t, fun r hr e => ?_⟩,
    hann, hend⟩
  obtain ⟨top, p, v, -, h, -⟩ := hend r hr e
  exact ⟨top, p, v, h t⟩

/-- The linear map that multiplies heights by `k`. -/
def shrink (k : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (k • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The coordinates of a point whose height is multiplied by `k`. -/
theorem shrink_apply (k : ℝ) (p : ℝ × ℝ × ℝ) : shrink k p = (p.1, p.2.1, k * p.2.2) := rfl

/-- The space is squeezed towards the height `1 / 2` by the factor `k`. -/
def squeeze (k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  shrink k p + (0, 0, (1 - k) / 2)

/-- The coordinates of a squeezed point. -/
theorem squeeze_apply (k : ℝ) (p : ℝ × ℝ × ℝ) :
    squeeze k p = (p.1, p.2.1, 1 / 2 + k * (p.2.2 - 1 / 2)) := by
  simp only [squeeze, shrink_apply, Prod.mk_add_mk, add_zero]
  congr 2
  ring

/-- Multiplying heights by a number other than `0` is injective. -/
theorem injective_shrink {k : ℝ} (hk : k ≠ 0) : Function.Injective (shrink k) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  simpa [shrink_apply, hk, Prod.ext_iff] using hp

/-- Squeezing by a factor other than `0` is injective. -/
theorem injective_squeeze {k : ℝ} (hk : k ≠ 0) : Function.Injective (squeeze k) := fun _ _ h =>
  injective_shrink hk (add_right_cancel h)

/-- Squeezing the cube keeps the open cube. -/
theorem squeeze_mem_openCube {k : ℝ} (hk : k ∈ Icc (1 / 3 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ openCube) : squeeze k p ∈ openCube := by
  rw [squeeze_apply]
  refine ⟨hp.1, ?_⟩
  obtain ⟨h1, h2⟩ := hp.2
  obtain ⟨h3, h4⟩ := hk
  constructor <;> nlinarith

/-- The signed distance from an end after the parameter is stretched about `1 / 2`. -/
theorem toEnd_stretch (e : Bool) (k s : ℝ) :
    toEnd e (1 / 2 + (s - 1 / 2) / k) = (toEnd e s + 1 / 2) / k - 1 / 2 := by
  cases e <;> simp only [toEnd, outward, level, Bool.false_eq_true, if_true, if_false] <;> ring

/-- Vertical lines are kept when the height is squeezed and the parameter is stretched. -/
theorem squeeze_endLine {k : ℝ} (hk : k ≠ 0) (e top : Bool) (p v : ℝ × ℝ) (s : ℝ) :
    squeeze k (endLine e top p v (1 / 2 + (s - 1 / 2) / k)).1 = (endLine e top p v s).1 ∧
      shrink k (endLine e top p v (1 / 2 + (s - 1 / 2) / k)).2 = (endLine e top p v s).2 := by
  constructor
  · simp only [squeeze_apply, endLine, toEnd_stretch]
    congr 2
    cases top <;> simp only [outward, level, Bool.false_eq_true, if_true, if_false] <;>
      field_simp <;> ring
  · simp [shrink_apply, endLine]

/-- The times at which a family of diagrams is squeezed, moved and stretched again: the diagrams
move, along the time `τ`, only while the factor `k` is `1 / 3`. -/
theorem exists_clock : ∃ τ k : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ k ∧
    (τ 0 = 0 ∧ k 0 = 1) ∧ (τ 1 = 1 ∧ k 1 = 1) ∧ (∀ u, k u ∈ Icc (1 / 3 : ℝ) 1) ∧
      ∀ u, τ u = 0 ∨ τ u = 1 ∨ k u = 1 / 3 := by
  have hS : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  refine ⟨fun u => Real.smoothTransition (3 * u - 1),
    fun u => 1 - 2 / 3 * (Real.smoothTransition (3 * u) * Real.smoothTransition (3 - 3 * u)),
    Real.smoothTransition.contDiff.comp (by fun_prop), contDiff_const.sub (contDiff_const.mul
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop)))), ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun u => ?_,
    fun u => ?_⟩
  · exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  · simp
  · exact Real.smoothTransition.one_of_one_le (by norm_num)
  · simp
  · have h1 := hS (3 * u)
    have h2 := hS (3 - 3 * u)
    constructor
    · nlinarith [mul_le_one₀ h1.2 h2.1 h2.2]
    · nlinarith [mul_nonneg h1.1 h2.1]
  · rcases le_or_gt (3 * u) 1 with h | h
    · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith))
    rcases le_or_gt 2 (3 * u) with h' | h'
    · exact Or.inr (Or.inl (Real.smoothTransition.one_of_one_le (by linarith)))
    · right
      right
      simp only
      rw [Real.smoothTransition.one_of_one_le h.le,
        Real.smoothTransition.one_of_one_le (by linarith)]
      norm_num

/-- **Isotopy extension for diagrams.**  A family of straight diagrams without coupons is carried
along by a family of diffeomorphisms with compact support in the open cube. -/
theorem exists_supportedFamily_of_family (F : Diagram.Family A B univ)
    (hF : ∀ t, (F.diagram t (mem_univ t)).IsStraight) (h0 : IsEmpty (Fin F.graph.coupons)) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily openCube Θ ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, Θ 1 (F.strand r (0, s)) = F.strand r (1, s) ∧
        fderiv ℝ (Θ 1) (F.strand r (0, s)) (F.framing r (0, s)) = F.framing r (1, s) := by
  obtain ⟨Γ, hΓ, hc, hann, hend⟩ := exists_continuedFamily F hF h0
  obtain ⟨τ, k, hτ, hk, ⟨hτ0, hk0⟩, ⟨hτ1, hk1⟩, hkI, hτk⟩ := exists_clock
  have hk' : ∀ u, k u ≠ 0 := fun u => by linarith [(hkI u).1]
  set q : Fin F.graph.ribbons → ℝ → ℝ := fun r u => if F.graph.annular r then 1 else k u with hq
  have hqc : ∀ r, ContDiff ℝ ∞ (q r) := fun r => by
    simp only [hq]
    split_ifs
    exacts [contDiff_const, hk]
  have hq0 : ∀ r u, q r u ≠ 0 := fun r u => by
    simp only [hq]
    split_ifs
    exacts [one_ne_zero, hk' u]
  set a : Fin F.graph.ribbons → ℝ → ℝ → ℝ := fun r u s => 1 / 2 + (s - 1 / 2) / q r u with ha
  have haann : ∀ r, F.graph.annular r = true → ∀ u s, a r u s = s := fun r hr u s => by
    simp [ha, hq, hr]
  have hac : ∀ r, ContDiff ℝ ∞ fun z : ℝ × ℝ => (τ z.1, a r z.1 z.2) := fun r =>
    (hτ.comp contDiff_fst).prodMk (contDiff_const.add
      ((contDiff_snd.sub contDiff_const).div ((hqc r).comp contDiff_fst) fun z => hq0 r z.1))
  have hsh : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun z => shrink (k z.1) (f z) := fun {f} hf =>
    hf.fst.prodMk (hf.snd.fst.prodMk ((hk.comp contDiff_fst).mul hf.snd.snd))
  set γ : ℝ → Fin F.graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun u r s =>
    squeeze (k u) (Γ r (τ u, a r u s)).1 with hγ
  set ν : ℝ → Fin F.graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun u r s =>
    shrink (k u) (Γ r (τ u, a r u s)).2 with hν
  have hcur : ∀ r, ContDiff ℝ ∞ fun z : ℝ × ℝ => Γ r (τ z.1, a r z.1 z.2) := fun r =>
    (hΓ r).comp (hac r)
  have hcI : ∀ r u, ∀ s ∈ Icc (0 : ℝ) 1, F.graph.annular r = true → a r u s ∈ Icc (0 : ℝ) 1 :=
    fun r u s hs hr => by rwa [haann r hr]
  have hend0 : ∀ r u, u = 0 ∨ u = 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      γ u r s = F.strand r (u, s) ∧ ν u r s = F.framing r (u, s) := fun r u hu s hs => by
    have h1 : k u = 1 ∧ τ u = u := by
      rcases hu with rfl | rfl
      exacts [⟨hk0, hτ0⟩, ⟨hk1, hτ1⟩]
    have h2 : a r u s = s := by simp [ha, hq, h1.1]
    have h3 : Γ r (u, s) = (F.strand r (u, s), F.framing r (u, s)) := (hc u).eq_strand r s hs
    simp only [hγ, hν, h1, h2, h3, squeeze_apply, shrink_apply]
    simp
  obtain ⟨Θ, hΘ, ε, hε, h⟩ := FurtherNotions.exists_supportedFamily_of_ribbons (γ := γ) (ν := ν)
    (fun r => (hsh (hcur r).fst).add (contDiff_const.prodMk (contDiff_const.prodMk
      ((contDiff_const.sub (hk.comp contDiff_fst)).div_const 2))))
    (fun r => hsh (hcur r).snd) (P := fun r => if F.graph.annular r then 1 else 0)
    (fun u r => by
      cases hr : F.graph.annular r
      · simp [Periodic]
      · obtain ⟨h1, h2⟩ := (F.diagram (τ u) (mem_univ _)).annular_periodic r hr
        have h3 : ∀ s, Γ r (τ u, s + 1) = Γ r (τ u, s) := fun s => by
          rw [hann r hr, hann r hr]
          exact Prod.ext (h1 s) (h2 s)
        simp [Periodic, hγ, hν, haann r hr, h3])
    (fun u _ r r' s hs s' hs' heq => by
      obtain ⟨rfl, h1⟩ := (hc (τ u)).injective (hcI r u s hs) (hcI r' u s' hs')
        (injective_squeeze (hk' u) heq)
      refine ⟨rfl, ?_⟩
      cases hr : F.graph.annular r
      · have h2 := h1.resolve_right fun h2 => by simp [hr] at h2
        refine ⟨0, ?_⟩
        simp only [ha, add_right_inj, div_left_inj' (hq0 r u), sub_left_inj] at h2
        simp [h2]
      · simp only [haann r hr] at h1
        rcases h1 with h1 | ⟨-, h1⟩
        · exact ⟨0, by simp [h1]⟩
        · rcases (abs_eq zero_le_one).1 h1 with h1 | h1
          · exact ⟨-1, by simp; linarith⟩
          · exact ⟨1, by simp; linarith⟩)
    (fun u _ r s hs => by
      have h1 := LinearIndependent.pair_iff.1 ((hc (τ u)).linearIndependent (hcI r u s hs))
      have h2 : HasDerivAt (fun x => a r u x) (1 / q r u) s :=
        (((hasDerivAt_id s).sub_const _).div_const _).const_add _
      have h3 : Differentiable ℝ fun x => (Γ r (τ u, x)).1 :=
        ((hΓ r).fst.comp (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => (τ u, x))).differentiable
          (by simp)
      have h4 : HasDerivAt (γ u r) _ s := ((shrink (k u)).hasFDerivAt.comp_hasDerivAt s
        ((h3 (a r u s)).hasDerivAt.scomp s h2)).add_const _
      rw [h4.deriv, LinearIndependent.pair_iff]
      intro x y hxy
      rw [← map_smul, ← map_smul, ← map_add] at hxy
      have h5 := (injective_iff_map_eq_zero _).1 (injective_shrink (hk' u)) _ hxy
      rw [smul_smul] at h5
      obtain ⟨h6, h7⟩ := h1 _ _ h5
      exact ⟨(mul_eq_zero.1 h6).resolve_right (one_div_ne_zero (hq0 r u)), h7⟩)
    (((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_Ioo.preimage continuous_snd.snd))
    (fun r s hs => by
      cases hr : F.graph.annular r
      swap
      · refine Or.inl fun u _ => squeeze_mem_openCube (hkI u) ?_
        rw [hann r hr, haann r hr]
        exact (F.diagram (τ u) (mem_univ _)).strand_mem_openCube r s hs fun e he =>
          absurd he.1 (by simp [hr])
      have hqk : ∀ u, q r u = k u := fun u => by simp [hq, hr]
      have hline : ∀ u s e top p v, Γ r (τ u, a r u s) = endLine e top p v (a r u s) →
          γ u r s = (endLine e top p v s).1 ∧ ν u r s = (endLine e top p v s).2 :=
        fun u s e top p v h => by
          simp only [hγ, hν, h]
          simpa only [ha, hqk] using squeeze_endLine (hk' u) e top p v s
      by_cases hse : ∃ e, s = level e
      · right
        obtain ⟨e, rfl⟩ := hse
        obtain ⟨top, p, v, -, h1, h2⟩ := hend r hr e
        obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 ((h2 0).and (h2 1))
        have h4 : Tendsto (toEnd e) (𝓝 (level e)) (𝓝 0) :=
          (continuous_toEnd e).tendsto' _ _ (toEnd_level e)
        have h5 : ∀ᶠ x in 𝓝 (level e), ∀ u, Γ r (τ u, a r u x) = endLine e top p v (a r u x) := by
          filter_upwards [h4.eventually (lt_mem_nhds (neg_lt_zero.2 hδ)),
            h4.eventually (lt_mem_nhds (show (-1 / 3 : ℝ) < 0 by norm_num))] with x hx hx' u
          rcases le_or_gt 0 (toEnd e (a r u x)) with h6 | h6
          · exact h1 _ _ h6
          have h7 : toEnd e (a r u x) = (toEnd e x + 1 / 2) / k u - 1 / 2 := by
            simp only [ha, hqk, toEnd_stretch]
          have h8 : toEnd e x ≤ toEnd e (a r u x) := by
            rw [h7, le_sub_iff_add_le]
            exact le_div_self (by linarith) (by linarith [(hkI u).1]) (hkI u).2
          have h9 : dist (a r u x) (level e) < δ := by
            have : |toEnd e (a r u x)| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
            rwa [toEnd, abs_mul, show |outward e| = 1 by cases e <;> simp [outward],
              one_mul] at this
          rcases hτk u with h | h | h
          · rw [h]
            exact (h3 h9).1
          · rw [h]
            exact (h3 h9).2
          · rw [h7, h] at h6
            linarith
        filter_upwards [h5] with x hx u
        exact ⟨(hline u x e top p v (hx u)).1.trans (hline 0 x e top p v (hx 0)).1.symm,
          (hline u x e top p v (hx u)).2.trans (hline 0 x e top p v (hx 0)).2.symm⟩
      · refine Or.inl fun u _ => ?_
        by_cases hea : ∃ e, 0 ≤ toEnd e (a r u s)
        · obtain ⟨e, he⟩ := hea
          obtain ⟨top, p, v, hp, h1, -⟩ := hend r hr e
          rw [(hline u s e top p v (h1 _ _ he)).1]
          refine ⟨hp, ?_⟩
          have h2 : s ≠ 0 := fun h => hse ⟨false, by simp [level, h]⟩
          have h3 : s ≠ 1 := fun h => hse ⟨true, by simp [level, h]⟩
          have h4 := lt_of_le_of_ne hs.1 h2.symm
          have h5 := lt_of_le_of_ne hs.2 h3
          cases e <;> cases top <;> simp [endLine, toEnd, level, outward, h4, h5]
        · push Not at hea
          have h1 := hea false
          have h2 := hea true
          simp only [toEnd, outward, level, Bool.false_eq_true, if_true, if_false] at h1 h2
          refine squeeze_mem_openCube (hkI u) ?_
          have h3 : a r u s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          rw [(hc (τ u)).eq_strand r _ h3]
          refine (F.diagram (τ u) (mem_univ _)).strand_mem_openCube r _ h3 fun e _ h4 => ?_
          rw [h4] at h1 h2
          cases e <;> simp [level] at h1 h2)
  refine ⟨Θ, hΘ, fun r s hs => ?_⟩
  have h1 : ∀ ρ, |ρ| ≤ ε → Θ 1 (F.strand r (0, s) + ρ • F.framing r (0, s)) =
      F.strand r (1, s) + ρ • F.framing r (1, s) := fun ρ hρ => by
    have := h r s hs ρ hρ
    rwa [(hend0 r 0 (Or.inl rfl) s hs).1, (hend0 r 0 (Or.inl rfl) s hs).2,
      (hend0 r 1 (Or.inr rfl) s hs).1, (hend0 r 1 (Or.inr rfl) s hs).2] at this
  refine ⟨by simpa using h1 0 (by simpa using hε.le), ?_⟩
  have h2 : ∀ p w : ℝ × ℝ × ℝ, HasDerivAt (fun ρ : ℝ => p + ρ • w) w 0 := fun p w => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have h3 : HasFDerivAt (Θ 1) (fderiv ℝ (Θ 1) (F.strand r (0, s)))
      (F.strand r (0, s) + (0 : ℝ) • F.framing r (0, s)) := by
    simpa using ((hΘ.contDiff 1).differentiable (by simp) (F.strand r (0, s))).hasFDerivAt
  refine (h3.comp_hasDerivAt (0 : ℝ) (h2 _ _)).unique ((h2 (F.strand r (1, s))
    (F.framing r (1, s))).congr_of_eventuallyEq ?_)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hε] with ρ hρ
  exact h1 ρ (by simpa using hρ)

/-- A smooth map of space that carries the ribbons of a family and their framings from one time to
another one carries the figure of the first diagram to that of the second, if there are no
coupons. -/
theorem figure_eq_map (F : Diagram.Family A B univ) (h0 : IsEmpty (Fin F.graph.coupons))
    {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : ContDiff ℝ ∞ Θ) {t t' : ℝ}
    (h : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, Θ (F.strand r (t, s)) = F.strand r (t', s) ∧
      fderiv ℝ Θ (F.strand r (t, s)) (F.framing r (t, s)) = F.framing r (t', s)) :
    (F.diagram t' (mem_univ t')).figure = (F.diagram t (mem_univ t)).figure.map Θ := by
  have hd : ∀ r t, Differentiable ℝ fun s => F.strand r (t, s) := fun r t =>
    ((F.diagram t (mem_univ t)).strand_contDiff r).differentiable (by simp)
  have hv : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, deriv (fun s => F.strand r (t', s)) s =
      fderiv ℝ Θ (F.strand r (t, s)) (deriv (fun s => F.strand r (t, s)) s) := fun r s hs => by
    have h1 := (hΘ.differentiable (by simp) (F.strand r (t, s))).hasFDerivAt.comp_hasDerivAt s
      (hd r t s).hasDerivAt
    rw [← h1.deriv]
    exact RibbonGraphB.deriv_eq_of_eqOn_Icc zero_lt_one (hd r t' s) h1.differentiableAt
      (fun x hx => ((h r x hx).1).symm) hs
  have key : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b c : ℝ, (Θ (F.strand r (t, s)),
      fderiv ℝ Θ (F.strand r (t, s))
        ((a * outward (F.graph.dir r)) • deriv (fun s => F.strand r (t, s)) s),
      fderiv ℝ Θ (F.strand r (t, s))
        (b • F.framing r (t, s) + c • deriv (fun s => F.strand r (t, s)) s),
      F.colouring.ribbon r) = (F.strand r (t', s),
      (a * outward (F.graph.dir r)) • deriv (fun s => F.strand r (t', s)) s,
      b • F.framing r (t', s) + c • deriv (fun s => F.strand r (t', s)) s,
      F.colouring.ribbon r) := fun r s hs a b c => by
    rw [map_add, map_smul, map_smul, map_smul, (h r s hs).1, (h r s hs).2, ← hv r s hs]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, key r s hs a b c⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, key r s hs a b c⟩
  · have h1 : ∀ t, (F.diagram t (mem_univ t)).couponFigure = ∅ := fun t =>
      range_eq_empty_iff.2 h0
    exact (h1 t').trans (by rw [Figure.map, show (Diagram.figure _).2 = ∅ from h1 t, image_empty])

/-- **Deformations without coupons are motions of the cube.**  If a coloured ribbon diagram without
coupons can be deformed into another one, then a family of diffeomorphisms with compact support in
the open cube carries the figure of the first diagram to that of the second. -/
theorem exists_supportedFamily_of_isDeformableTo {D D' : Diagram A B} (h : D.IsDeformableTo D')
    (h0 : D.figure.2 = ∅) : ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      Manifold.IsSupportedFamily openCube Θ ∧ D'.figure = D.figure.map (Θ 1) := by
  have hc : ∀ {E E' : Diagram A B}, E.IsDeformableTo E' → E.figure.2 = ∅ → E'.figure.2 = ∅ :=
    fun h h0 => image_eq_empty.1 (h.couponColours_eq ▸ image_eq_empty.2 h0)
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · refine ⟨_, Manifold.IsSupportedFamily.refl _, ?_⟩
      rw [← h]
      exact (Figure.map_id _).symm
    · obtain ⟨F, h₀, h₁⟩ := Diagram.isDeformationStep_iff_exists_family.1 h
      obtain ⟨F', hs, hf⟩ := LatticeConjectures.Skein.exists_straightFamily F
      have e0 : F.extendTime.diagram 0 trivial = E := Diagram.shape_injective
        ((congrArg F.shapeAt Real.smoothTransition.zero).trans h₀.symm)
      have e1 : F.extendTime.diagram 1 trivial = E' := Diagram.shape_injective
        ((congrArg F.shapeAt Real.smoothTransition.one).trans h₁.symm)
      have hF' : IsEmpty (Fin F'.graph.coupons) :=
        (F'.diagram 0 (mem_univ 0)).isEmpty_coupons_of_figure (by rw [hf, e0, h0])
      obtain ⟨Θ, hΘ, h2⟩ := exists_supportedFamily_of_family F' (fun t => hs t _) hF'
      refine ⟨Θ, hΘ, ?_⟩
      rw [← e0, ← e1, ← hf, ← hf]
      exact figure_eq_map F' hF' (hΘ.contDiff 1) h2
  | refl E => exact ⟨_, Manifold.IsSupportedFamily.refl _, (Figure.map_id _).symm⟩
  | symm E E' h ih =>
    obtain ⟨Θ, hΘ, h1⟩ := ih (hc h.symm h0)
    obtain ⟨Θ', hΘ', h2⟩ := hΘ.exists_inverse
    refine ⟨Θ', hΘ', ?_⟩
    rw [h1, Figure.map_map ((hΘ.contDiff 1).differentiable (by simp))
      ((hΘ'.contDiff 1).differentiable (by simp)), show Θ' 1 ∘ Θ 1 = id from
        funext fun x => (h2 1 x).1, Figure.map_id]
  | trans E E' E'' h h' ih ih' =>
    obtain ⟨Θ, hΘ, h1⟩ := ih h0
    obtain ⟨Θ', hΘ', h2⟩ := ih' (hc h h0)
    refine ⟨_, hΘ'.comp hΘ, ?_⟩
    rw [h2, h1, Figure.map_map ((hΘ.contDiff 1).differentiable (by simp))
      ((hΘ'.contDiff 1).differentiable (by simp))]
    rfl

end ComparisonTheorems.RibbonTangleFunctor

end
