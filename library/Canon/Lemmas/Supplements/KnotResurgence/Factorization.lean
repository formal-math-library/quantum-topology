/-
The factorisation of the state integral of a triangulation, without the factor of its poles.
-/
import Canon.Lemmas.KnotResurgence.StateIntegral.Inversion

/-!
# The factorisation of the state integral of a triangulation

The state integral of a Neumann–Zagier datum factorises through q-series if its values without the
factor that its poles contribute do, in the upper half-plane alone.

## Main results

* `NeumannZagierDatum.factorizesThrough_iff`
-/

open Complex Function.Periodic

open scoped Real UpperHalfPlane

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι}

omit [DecidableEq ι] in
/-- The factor that the poles contribute, in terms of `τ = b²`. -/
theorem exp_poleFactor {b τ : ℂ} (hτ : b * b = τ) (hb : b ≠ 0) (e : ι → ℤ) (l m : ℤ) (x : ℚ) :
    exp (π * I * (b + b⁻¹) * ∑ j, ((l • e) j * b - (m • e) j / b)) *
        exp (π * I * x * (τ + 1 / τ)) =
      (-1) ^ ((l - m) * ∑ i, e i) *
        exp (π * I * ((l * ∑ i, e i + x) * τ - (m * ∑ i, e i - x) / τ)) := by
  have h : ∑ j, (((l • e) j : ℤ) * b - ((m • e) j : ℤ) / b) =
      ((∑ i, e i : ℤ) : ℂ) * (l * b - m / b) := by
    push_cast [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h, ← exp_pi_mul_I, ← exp_int_mul, ← exp_add, ← exp_add, ← hτ]
  congr 1
  push_cast
  field_simp
  ring

/-- **The factorisation of the state integral** in terms of its values without the factor that the
poles contribute. -/
theorem factorizesThrough_iff {e : ι → ℤ} {r : ℕ} {W W' : Fin r → ℤ → LaurentSeries ℚ} :
    D.FactorizesThrough e W W' ↔ ∃ (a : Matrix (Fin r) (Fin r) ℂ) (n n' : Fin r → ℤ) (x : ℚ),
      ∀ (τ : ℍ) (b : ℂ) (l m : ℤ) (v : ℂ), b * b = τ → D.HasReducedValue b (l • e) (m • e) v →
        ∃ w w' : Fin r → ℂ, (∀ i, HasSum (fun k : ℤ => (W i l).coeff k * qParam 1 τ ^ k) (w i)) ∧
          (∀ j, HasSum (fun k : ℤ => (W' j (-m)).coeff k * qParam 1 (-1 / τ) ^ k) (w' j)) ∧
          v = exp (π * I * x * (τ + 1 / τ)) * ∑ i, ∑ j, a i j * b ^ (n i + n' j) * w i * w' j := by
  refine exists_congr fun a => exists_congr fun n => exists_congr fun n' => exists_congr fun x =>
    ⟨fun h τ b l m v hb hv => ?_, fun h τ b l m s hb hs => ?_⟩
  all_goals
    have hb₀ : b ≠ 0 := fun h0 => τ.ne_zero (by rw [← hb, h0, zero_mul])
    have key := exp_poleFactor hb hb₀ e l m x
  · obtain ⟨w, w', hw, hw', hs⟩ := h τ b l m _ hb (.inl hv)
    exact ⟨w, w', hw, hw', mul_left_cancel₀ (exp_ne_zero _) (hs.trans (by rw [← key, mul_assoc]))⟩
  · have hs : D.HasStateIntegral b (l • e) (m • e) s := by
      refine hs.elim id fun hs => ?_
      simpa only [inv_inv, neg_smul, neg_neg] using hs.inv
    obtain ⟨w, w', hw, hw', hv⟩ := h τ b l m
      ((exp (π * I * (b + b⁻¹) * ∑ j, ((l • e) j * b - (m • e) j / b)))⁻¹ * s) hb
        (by rwa [HasReducedValue, mul_inv_cancel_left₀ (exp_ne_zero _)])
    rw [inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _), ← mul_assoc, key] at hv
    exact ⟨w, w', hw, hw', hv⟩

end NeumannZagierDatum
