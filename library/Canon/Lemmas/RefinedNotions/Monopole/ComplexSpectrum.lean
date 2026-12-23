/-
The complex spectrum of a real operator between two Banach spaces.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Spectra of operators with a domain

Let `ι` be the inclusion of the domain `E` of an operator `D` with values in the Banach space `F`.
The spectrum consists of the complex numbers `z` for which `D - z ι` is not invertible on complex
vectors.  For real spaces these are pairs `(v, w)`, which stand for `v + i w`.

## Main definitions

* `RefinedNotions.complexSub D ι z`: the operator `D - z ι` on complex vectors.
* `RefinedNotions.complexSpectrum D ι`: the spectrum.

## Main results

* `RefinedNotions.ofReal_notMem_complexSpectrum`: the real numbers outside the spectrum.
* `RefinedNotions.bijective_of_denseRange`: invertible operators.
* `RefinedNotions.isCompactOperator_of_denseRange`: compact operators.
* `RefinedNotions.isFredholm_of_notMem_complexSpectrum`: the Fredholm property.
-/

noncomputable section

namespace RefinedNotions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (D ι : E →L[ℝ] F)

/-- The operator `D - z ι` on the complex vectors `v + i w`, as pairs `(v, w)`. -/
def complexSub (z : ℂ) : E × E →L[ℝ] F × F :=
  ((D - z.re • ι) ∘L .fst ℝ E E + (z.im • ι) ∘L .snd ℝ E E).prod
    ((D - z.re • ι) ∘L .snd ℝ E E - (z.im • ι) ∘L .fst ℝ E E)

/-- The *spectrum* of `D`: the complex numbers `z` for which `D - z ι` is not bijective on complex
vectors. -/
def complexSpectrum : Set ℂ := {z | ¬ Function.Bijective (complexSub D ι z)}

variable {D ι}

/-- Real numbers outside the spectrum. -/
theorem ofReal_notMem_complexSpectrum {r : ℝ} :
    (r : ℂ) ∉ complexSpectrum D ι ↔ Function.Bijective (D - r • ι) := by
  have h : ⇑(complexSub D ι r) = Prod.map (D - r • ι) (D - r • ι) := funext fun p =>
    Prod.ext (by simp [complexSub]) (by simp [complexSub])
  refine not_not.trans ?_
  rw [h, Prod.map_bijective, and_self_iff]

/-- Zero is not in the spectrum exactly if the operator is invertible. -/
theorem zero_notMem_complexSpectrum : 0 ∉ complexSpectrum D ι ↔ Function.Bijective D := by
  simpa using ofReal_notMem_complexSpectrum (D := D) (ι := ι) (r := 0)

/-- An operator is bijective, if it is bounded below on a dense set which has a dense image. -/
theorem bijective_of_denseRange [CompleteSpace E] {X : Type*} {j : X → E} (hj : DenseRange j)
    (hD : DenseRange fun x => D (j x)) {C : ℝ} (h : ∀ x, ‖j x‖ ≤ C * ‖D (j x)‖) :
    Function.Bijective D := by
  have h1 (v : E) : ‖v‖ ≤ C * ‖D v‖ :=
    hj.induction_on v (isClosed_le continuous_norm (D.continuous.norm.const_mul C)) h
  have h2 : AntilipschitzWith C.toNNReal D := AddMonoidHomClass.antilipschitz_of_bound D fun v =>
    (h1 v).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  refine ⟨h2.injective, Set.range_eq_univ.1 ?_⟩
  rw [← (h2.isClosed_range D.uniformContinuous).closure_eq]
  exact (hD.mono (Set.range_comp_subset_range j D)).closure_eq

/-- An operator is compact, if on a dense set the values of the unit ball are values of a compact
operator on a ball. -/
theorem isCompactOperator_of_denseRange {X G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : G →L[ℝ] F} (hK : IsCompactOperator K) {j : X → E} (hj : DenseRange j) {C : ℝ}
    (h : ∀ x, ‖j x‖ < 1 → ∃ w, ‖w‖ ≤ C ∧ K w = ι (j x)) : IsCompactOperator ι := by
  refine (isCompactOperator_iff_image_ball_subset_compact (ι : E →ₗ[ℝ] F) zero_lt_one).2
    ⟨_, IsCompactOperator.isCompact_closure_image_closedBall (f := (K : G →ₗ[ℝ] F)) hK C, ?_⟩
  refine (Set.image_mono (hj.open_subset_closure_inter Metric.isOpen_ball)).trans
    ((image_closure_subset_closure_image ι.continuous).trans (closure_mono ?_))
  rintro _ ⟨_, ⟨hx, x, rfl⟩, rfl⟩
  obtain ⟨w, hw, h1⟩ := h x (mem_ball_zero_iff.1 hx)
  exact ⟨w, mem_closedBall_zero_iff.2 hw, h1⟩

/-- **Fredholm operators**: an operator with a compact inclusion of its domain is Fredholm of index
zero, if some real number is not in the spectrum. -/
theorem isFredholm_of_notMem_complexSpectrum [CompleteSpace E] [CompleteSpace F]
    (hι : IsCompactOperator ι) {r : ℝ} (hr : (r : ℂ) ∉ complexSpectrum D ι) :
    D.IsFredholm ∧ D.toLinearMap.index = 0 := by
  have h := ofReal_notMem_complexSpectrum.1 hr
  let e := ContinuousLinearEquiv.ofBijective (D - r • ι) (LinearMap.ker_eq_bot.2 h.1)
    (LinearMap.range_eq_top.2 h.2)
  have h1 := FloerAnalysis.isFredholm_add_compact (u := D - r • ι) (K := r • ι)
    (.of_isQuasiInverse (v := (e.symm : F →L[ℝ] E)) e.toLinearEquiv.isQuasiInverse) (hι.smul r)
  rw [sub_add_cancel] at h1
  exact ⟨h1.1, h1.2.trans (LinearEquiv.index_eq_zero (e := e.toLinearEquiv))⟩

end RefinedNotions
