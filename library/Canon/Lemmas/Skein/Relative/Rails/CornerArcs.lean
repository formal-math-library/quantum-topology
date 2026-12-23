/-
Arcs in a corner chart.
-/
import Canon.Lemmas.Skein.Relative.Rails.SubArc

/-!
# Arcs in a corner chart

In a corner chart (`Skein.IsCornerBoxChart`) the boundary arcs inside the domain of the chart
correspond to the model arcs (`Skein.IsModelArc`): smooth embedded arcs on the boundary of the
corner region of `ℝ × ℝ × ℝ` inside the box of the chart.  This file proves the two directions
of the correspondence and the symmetry of corner charts under the exchange of the first two
coordinates.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

section Tools

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H'' M']

/-- If the velocity of `g ∘ f` at a parameter does not vanish, neither does the velocity of the
curve `f`. -/
theorem mfderivWithin_ne_zero_of_comp {f : ℝ → M} {g : M → M'} {S : Set M} {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hg : MDifferentiableWithinAt J J' g S (f t))
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J f (Icc (-1) 1) t) (hmaps : MapsTo f (Icc (-1) 1) S)
    (h : mfderivWithin 𝓘(ℝ, ℝ) J' (g ∘ f) (Icc (-1) 1) t ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ) J f (Icc (-1) 1) t ≠ 0 := by
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).uniqueMDiffOn t ht
  intro h0
  apply h
  rw [mfderivWithin_comp t hg hf hmaps huniq, h0]
  exact ContinuousLinearMap.comp_zero _

/-- For a curve in a normed space, the manifold derivative within `[-1, 1]` vanishes exactly
when the derivative within `[-1, 1]` does. -/
theorem mfderivWithin_eq_zero_iff_derivWithin {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c : ℝ → F} {t : ℝ} :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c (Icc (-1) 1) t = 0 ↔ derivWithin c (Icc (-1) 1) t = 0 := by
  rw [mfderivWithin_eq_fderivWithin]
  constructor
  · intro h
    have : derivWithin c (Icc (-1) 1) t = fderivWithin ℝ c (Icc (-1) 1) t 1 := rfl
    rw [this, h]
    rfl
  · intro h
    rw [← toSpanSingleton_derivWithin, h, ContinuousLinearMap.toSpanSingleton_zero]
    rfl

end Tools

/-- The map `c : ℝ → ℝ × ℝ × ℝ`, restricted to `[-1, 1]`, is a smooth embedded arc with nowhere
vanishing velocity on the boundary of the corner region inside the open box with corners `a`
and `b`: every point of it has first or second coordinate `0`. -/
def IsModelArc (a b : ℝ × ℝ × ℝ) (c : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ContDiffOn ℝ ∞ c (Icc (-1) 1) ∧ (∀ t ∈ Icc (-1 : ℝ) 1, derivWithin c (Icc (-1) 1) t ≠ 0) ∧
  InjOn c (Icc (-1) 1) ∧
  ∀ t ∈ Icc (-1 : ℝ) 1, c t ∈ openBox a b ∩ cornerRegion ∧ ((c t).1 = 0 ∨ (c t).2.1 = 0)

namespace IsCornerBoxChart

variable {Ψ : ℝ × ℝ × ℝ → W} {Φ : W → ℝ × ℝ × ℝ} {a b : ℝ × ℝ × ℝ} {N : Set W} {X : Set W}

/-- The image of a model arc under the parametrisation of a corner chart is a boundary arc. -/
theorem isFramedArc_comp (hc : IsCornerBoxChart I Ψ Φ a b N) {c : ℝ → ℝ × ℝ × ℝ}
    (hm : IsModelArc a b c) (hX : ∀ t ∈ Icc (-1 : ℝ) 1, Ψ (c t) ∉ X) :
    IsFramedArc I X (Ψ ∘ c) := by
  have hR : MapsTo c (Icc (-1) 1) (openBox a b ∩ cornerRegion) := fun t ht => (hm.2.2.2 t ht).1
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (Ψ ∘ c) (Icc (-1) 1) :=
    hc.contMDiffOn_symm.comp (contMDiffOn_iff_contDiffOn.2 hm.1) hR
  refine ⟨hsm, fun t ht => ?_, fun t ht t' ht' h => ?_, fun t ht => ⟨?_, hX t ht⟩⟩
  · refine mfderivWithin_ne_zero_of_comp (g := Φ) (S := N) ht
      ((hc.contMDiffOn _ (hc.mapsTo_symm (hR ht))).mdifferentiableWithinAt (by simp))
      ((hsm t ht).mdifferentiableWithinAt (by simp)) (fun t ht => hc.mapsTo_symm (hR ht)) ?_
    have hcongr : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (Φ ∘ (Ψ ∘ c)) (Icc (-1) 1) t =
        mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) c (Icc (-1) 1) t :=
      mfderivWithin_congr_of_mem (fun t ht => hc.right_inv _ (hR ht)) ht
    rw [hcongr]
    exact fun h0 => hm.2.1 t ht (mfderivWithin_eq_zero_iff_derivWithin.1 h0)
  · have := congrArg Φ h
    simp only [Function.comp_apply, hc.right_inv _ (hR ht), hc.right_inv _ (hR ht')] at this
    exact hm.2.2.1 ht ht' this
  · exact (hc.boundary _ (hR ht)).2 (hm.2.2.2 t ht).2

/-- A boundary arc inside the domain of a corner chart is read as a model arc. -/
theorem isModelArc_comp (hc : IsCornerBoxChart I Ψ Φ a b N) {α : ℝ → W}
    (hα : IsFramedArc I X α) (hαN : MapsTo α (Icc (-1) 1) N) : IsModelArc a b (Φ ∘ α) := by
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (Φ ∘ α) (Icc (-1) 1) :=
    hc.contMDiffOn.comp hα.1 hαN
  have hR : MapsTo (Φ ∘ α) (Icc (-1) 1) (openBox a b ∩ cornerRegion) :=
    fun t ht => hc.mapsTo (hαN ht)
  refine ⟨contMDiffOn_iff_contDiffOn.1 hsm, fun t ht => ?_, fun t ht t' ht' h => ?_,
    fun t ht => ⟨hR ht, ?_⟩⟩
  · refine fun h0 => mfderivWithin_ne_zero_of_comp (g := Ψ) (S := openBox a b ∩ cornerRegion) ht
      ((hc.contMDiffOn_symm _ (hR ht)).mdifferentiableWithinAt (by simp))
      ((hsm t ht).mdifferentiableWithinAt (by simp)) hR ?_
      (mfderivWithin_eq_zero_iff_derivWithin.2 h0)
    have hcongr : mfderivWithin 𝓘(ℝ, ℝ) I (Ψ ∘ (Φ ∘ α)) (Icc (-1) 1) t =
        mfderivWithin 𝓘(ℝ, ℝ) I α (Icc (-1) 1) t :=
      mfderivWithin_congr_of_mem (fun t ht => hc.left_inv _ (hαN ht)) ht
    rw [hcongr]
    exact hα.2.1 t ht
  · have := congrArg Ψ h
    simp only [Function.comp_apply, hc.left_inv _ (hαN ht), hc.left_inv _ (hαN ht')] at this
    exact hα.2.2.1 ht ht' this
  · have h1 := (hc.boundary _ (hR ht)).1
    simp only [Function.comp_apply, hc.left_inv _ (hαN ht)] at h1
    exact h1 (hα.2.2.2 t ht).1

/-- Exchanging the first two coordinates of a corner chart gives a corner chart. -/
theorem swap (hc : IsCornerBoxChart I Ψ Φ a b N) :
    IsCornerBoxChart I (fun q => Ψ (q.2.1, q.1, q.2.2)) (fun w => ((Φ w).2.1, (Φ w).1, (Φ w).2.2))
      (a.2.1, a.1, a.2.2) (b.2.1, b.1, b.2.2) N := by
  have hsw : ∀ q : ℝ × ℝ × ℝ, q ∈ openBox (a.2.1, a.1, a.2.2) (b.2.1, b.1, b.2.2) ∩ cornerRegion →
      (q.2.1, q.1, q.2.2) ∈ openBox a b ∩ cornerRegion := by
    rintro ⟨x, y, z⟩ ⟨⟨hx, hy, hz⟩, h0, h1⟩
    exact ⟨⟨hy, hx, hz⟩, h1, h0⟩
  have hsw' : ∀ q : ℝ × ℝ × ℝ, q ∈ openBox a b ∩ cornerRegion →
      (q.2.1, q.1, q.2.2) ∈ openBox (a.2.1, a.1, a.2.2) (b.2.1, b.1, b.2.2) ∩ cornerRegion := by
    rintro ⟨x, y, z⟩ ⟨⟨hx, hy, hz⟩, h0, h1⟩
    exact ⟨⟨hy, hx, hz⟩, h1, h0⟩
  have hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.2.1, q.1, q.2.2) := by fun_prop
  refine ⟨hc.isOpen, ?_, ?_, fun w hw => hsw' _ (hc.mapsTo hw),
    fun q hq => hc.mapsTo_symm (hsw q hq), fun w hw => hc.left_inv w hw, fun q hq => ?_,
    fun q hq => ?_⟩
  · exact hc.contMDiffOn_symm.comp hsm.contMDiff.contMDiffOn hsw
  · exact hsm.contMDiff.comp_contMDiffOn hc.contMDiffOn
  · simp only [hc.right_inv _ (hsw q hq)]
  · rw [hc.boundary _ (hsw q hq)]
    exact or_comm

end IsCornerBoxChart

end Skein
