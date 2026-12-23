/-
Maps between sets of complex vectors given by rational functions.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexRational
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Rational
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Regular

/-!
# Complex rational maps

A map into complex vectors with rational coordinates is regular in real coordinates, and a
rational function composed with such a map is rational.  Hence rational maps of complex vectors
that are inverse to each other on two constructible sets give the two one Euler characteristic.

## Main results

* `SkeinStructure.Constructible.IsRationalOn.comp_realCoord`: rational functions compose with
  rational maps.
* `SkeinStructure.Constructible.chi_eq_of_rational_bijOn`: invariance under rational bijections.
-/

open Set MvPolynomial

noncomputable section

namespace SkeinStructure.Constructible

variable {σ ι κ : Type}

/-- A rational function of complex vectors composed with a rational map is rational. -/
theorem IsRationalOn.comp_realCoord [Finite ι] {φ : (ι × Bool → ℝ) → ℂ} {Y : Set (ι × Bool → ℝ)}
    (hφ : IsRationalOn φ Y) {f : (σ → ℝ) → ι → ℂ} {X : Set (σ → ℝ)}
    (hf : ∀ i, IsRationalOn (fun x => f x i) X) (h : MapsTo (fun x => realCoord (f x)) X Y) :
    IsRationalOn (fun x => φ (realCoord (f x))) X := by
  obtain ⟨A, A', B, hφ⟩ := hφ
  obtain ⟨P, Q, hQ, hP⟩ := exists_denominator hf
  obtain ⟨a, r, hr⟩ := exists_eval_eq_pow_mul P Q A
  obtain ⟨b, r', hr'⟩ := exists_eval_eq_pow_mul P Q A'
  obtain ⟨c, s, hs⟩ := exists_eval_eq_pow_mul P Q B
  refine ⟨r * Q ^ (b + c), r' * Q ^ (a + c), s * Q ^ (a + b), fun x hx => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hφ (realCoord (f x)) (h hx)
  simp only [map_mul, map_pow, hr x _ (hP x hx), hr' x _ (hP x hx), hs x _ (hP x hx), ← h1, ← h2]
  exact ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero c (hQ x hx)) h0) (pow_ne_zero _ (hQ x hx)),
    by ring, by ring⟩

/-- A map with rational complex coordinates is regular in real coordinates. -/
theorem isRegularOn_realCoord [Finite ι] {f : (σ → ℝ) → ι → ℂ} {X : Set (σ → ℝ)}
    (hf : ∀ i, IsRationalOn (fun x => f x i) X) : IsRegularOn (fun x => realCoord (f x)) X :=
  let ⟨P, Q, hQ, hP⟩ := exists_denominator hf
  isRegularOn_of_rational P Q hQ hP

/-- **Invariance.** Rational maps inverse to each other between two constructible sets of complex
vectors preserve the Euler characteristic. -/
theorem chi_eq_of_rational_bijOn [Fintype ι] [Fintype κ] {X : Set (ι × Bool → ℝ)}
    {Y : Set (κ × Bool → ℝ)} (hX : IsConstructible X) (hY : IsConstructible Y)
    {f : (ι → ℂ) → κ → ℂ} {g : (κ → ℂ) → ι → ℂ}
    (hf : ∀ k, IsRationalOn (fun x => f (complexCoord x) k) X)
    (hg : ∀ i, IsRationalOn (fun y => g (complexCoord y) i) Y)
    (hfm : ∀ x ∈ X, realCoord (f (complexCoord x)) ∈ Y)
    (hgm : ∀ y ∈ Y, realCoord (g (complexCoord y)) ∈ X)
    (hgf : ∀ x ∈ X, g (f (complexCoord x)) = complexCoord x)
    (hfg : ∀ y ∈ Y, f (g (complexCoord y)) = complexCoord y) : chi X = chi Y :=
  chi_eq_of_bijOn hX hY (fun x => realCoord (f (complexCoord x)))
    (fun y => realCoord (g (complexCoord y))) (isRegularOn_realCoord hf)
    (isRegularOn_realCoord hg) ⟨fun x hx => by simp [hgf x hx], fun y hy => by simp [hfg y hy]⟩
    hfm hgm

end SkeinStructure.Constructible

end
