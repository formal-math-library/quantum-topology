/-
The zeros of a section at its ends with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.NormalTubeExists

/-!
# The zeros at ends with many sheets

At an end a section is, up to a phase, a polynomial in the fibres of a tube whose roots are the
sheets. Late roots are near the core of the tube. So the sheets are all late zeros of the section in
the tube.

## Main result

* `SeibergWitten.VortexEnd.IsSheetedEnd.eventually_eq_zero_iff`: **the late zeros in the tubes are
  the sheets**.
-/

open Complex Filter SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped Manifold Quaternion

namespace SeibergWitten.VortexEnd

/-- **The zeros of a section** in the tubes are the sheets, at late times. -/
theorem IsSheetedEnd.eventually_eq_zero_iff {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {ι : Type*} [Finite ι] {T : ι → LinearTube e} {ν : ι → ℝ} {ς : ℝ} {m : ι → ℕ}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]} (h : IsSheetedEnd T ν ς a σ)
    (hς : ς = 1 ∨ ς = -1) : ∀ᶠ S : ℝ in atTop, ∀ i, 1 < m i → ∀ s p, S < ς * s →
      2 * ‖p.2‖ < (T i).radius →
        (σ s (T i p) = 0 ↔ ∃ j, exp (-(ν i * p.1 * I)) * p.2 = a i j (ς * ⟨s, p.1⟩)) := by
  obtain ⟨c, d, S₀, h⟩ := h
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1
    (eventually_all.2 fun i => eventually_endPolynomial_eq_zero_iff (T i) (h i).1)
  filter_upwards [eventually_ge_atTop S₀, eventually_ge_atTop S₁] with S h0 h1 i hi s p hs hp
  have h2 := (h i).2.2 (ς * s) p (h0.trans_lt hs) (by linarith)
  have h3 : ς * (ς * s) = s := by rcases hς with rfl | rfl <;> ring
  have h4 : (⟨ς * s, ς * p.1⟩ : ℂ) = ς * ⟨s, p.1⟩ := by apply Complex.ext <;> simp
  rw [h3] at h2
  rw [h2, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero, mul_eq_zero, or_iff_right (exp_ne_zero _),
    hS₁ (ς * s) (h1.trans hs.le) i p (by linarith [norm_nonneg p.2]), ← h4]
  obtain ⟨-, h5⟩ := (h i).2.1 hi
  have h6 : ∀ x y z : ℂ, x = exp y * z → (z = 0 ↔ x = 0) := by
    rintro _ y z rfl
    simp
  rw [h6 _ _ _ (h5 (ς * s) p.1 p.2 (h0.trans_lt hs))]
  simp [sheetPolynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

end SeibergWitten.VortexEnd
