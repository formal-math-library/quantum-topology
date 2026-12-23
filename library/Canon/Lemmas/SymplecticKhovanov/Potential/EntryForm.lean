/-
The Kähler form of a potential on the slice.
-/
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Product
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Pullback
import Canon.Lemmas.SymplecticKhovanov.Potential.Laplacian
import Canon.SymplecticKhovanov.Invariant.Potential

/-!
# The form of a potential on the slice

On the complex line the form of a potential is its Laplacian times the area form.  The form of a
potential on the slice is the sum of these forms of the entries.

## Main results

* `KahlerPotential.kahlerForm_complex`
* `SymplecticKhovanov.kahlerForm_slicePotential`
-/

open KahlerPotential
open scoped ComplexConjugate ContDiff Laplacian

/-- **The form of a function on the complex line.** -/
theorem KahlerPotential.kahlerForm_complex {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z v w : ℂ) :
    kahlerForm f z v w = Δ f z * (conj v * w).im := by
  have h := kahlerForm_polarisation hf z v (-Complex.I * w)
  simp only [SymplecticKhovanov.levi_eq_laplacian hf, smul_eq_mul, ← mul_assoc, mul_neg,
    Complex.I_mul_I, neg_neg, one_mul, neg_mul] at h
  simp only [Complex.sq_norm, Complex.normSq_apply] at h
  simp at h ⊢
  linarith

/-- **The form of a potential on the slice** in the entries. -/
theorem SymplecticKhovanov.kahlerForm_slicePotential {n : ℕ} {φ : ℕ → ℂ → ℝ}
    (hφ : ∀ i < n, ContDiff ℝ 2 (φ i)) (y v w : Slice n) : kahlerForm (slicePotential n φ) y v w =
      ∑ p, Δ (φ p.1) (y.1 p) * (conj (v.1 p) * w.1 p).im := by
  have h1 : ∀ p : Fin n × Fin 2 × Fin 2, ContDiff ℝ 2 (φ p.1) := fun p => hφ _ p.1.2
  have h2 : ContDiff ℝ 2 fun q : EuclideanSpace ℂ (Fin n × Fin 2 × Fin 2) => ∑ p, φ p.1 (q p) :=
    ContDiff.sum fun p _ => (h1 p).comp
      ((EuclideanSpace.proj p : EuclideanSpace ℂ _ →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have h3 := kahlerForm_comp h2 (f := (sliceDirection n).subtypeL)
    ((sliceDirection n).subtypeL.restrictScalars ℝ).contDiff
    (sliceDirection n).subtypeL.differentiable y v w
  rw [(sliceDirection n).subtypeL.fderiv,
    kahlerForm_sum (f := fun p : Fin n × Fin 2 × Fin 2 => φ p.1) h1] at h3
  exact h3.trans (Finset.sum_congr rfl fun p _ => kahlerForm_complex (h1 p) _ _ _)
