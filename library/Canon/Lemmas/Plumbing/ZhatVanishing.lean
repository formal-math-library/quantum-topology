import Canon.GPPV.QFunction
import Canon.Lemmas.Plumbing.VertexExpansion

/-!
# The q-series vanishes off the labels of spinᶜ structures

The coefficient of `z ^ l` at a vertex of degree `d` vanishes unless `l` has the parity of `d`,
and adding twice a vector to a label keeps the parities of its entries, so the q-series of a
vector that is no label is zero.

## Main statements

* `Plumbing.vertexCoeff_eq_zero_of_not_modEq`: vanishing at the wrong parity.
* `Plumbing.Graph.zhatCoeff_eq_zero_of_not_isSpinCLabel`,
  `Plumbing.Graph.zhatFunction_eq_zero_of_not_isSpinCLabel`: vanishing off the labels.
* `Plumbing.Graph.isSpinCLabel_of_zhatFunction_ne_zero`: the converse form.
-/

namespace Plumbing

/-- The vertex coefficient vanishes at exponents whose parity is not that of the degree. -/
theorem vertexCoeff_eq_zero_of_not_modEq {d : ℕ} {l : ℤ} (h : ¬ l ≡ d [ZMOD 2]) :
    vertexCoeff d l = 0 := by
  have hd : ¬ (2 : ℤ) ∣ l - (2 - d) := by
    rw [Int.modEq_iff_dvd] at h
    intro h'
    exact h (by omega)
  rw [vertexCoeff_eq_half_expansionCoeff, expansionCoeff_eq_zero_of_not_dvd _ hd,
    expansionCoeff_eq_zero_of_not_dvd _ hd]
  simp

namespace Graph

variable {s : ℕ} {Γ : Graph s} {a : Fin s → ℤ}

/-- Every coefficient of the series of a vector that is no label is zero. -/
theorem zhatCoeff_eq_zero_of_not_isSpinCLabel (ha : ¬ Γ.IsSpinCLabel a) (e : ℚ) :
    Γ.zhatCoeff a e = 0 := by
  obtain ⟨v, hv⟩ := not_forall.1 ha
  have hzero : ∀ n : Fin s → ℤ,
      (if Γ.zhatExponent (a + 2 • Γ.linkingMatrix.mulVec n) = e then
        ∏ w, vertexCoeff (Γ.degree w) ((a + 2 • Γ.linkingMatrix.mulVec n) w)
      else 0) = 0 := fun n => by
    have hpar : ¬ (a + 2 • Γ.linkingMatrix.mulVec n) v ≡ Γ.degree v [ZMOD 2] := fun h => by
      simp only [Pi.add_apply, nsmul_eq_mul, Nat.cast_ofNat] at h
      exact hv ((Int.modEq_add_fac_self (t := Γ.linkingMatrix.mulVec n v)).symm.trans h)
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (vertexCoeff_eq_zero_of_not_modEq hpar), ite_self]
  simp only [Graph.zhatCoeff, hzero, finsum_zero, mul_zero]

/-- The series of a vector that is no label is zero at every point. -/
theorem zhatFunction_eq_zero_of_not_isSpinCLabel (ha : ¬ Γ.IsSpinCLabel a) (τ : ℂ) :
    Γ.zhatFunction a τ = 0 := by
  simp [Graph.zhatFunction, zhatCoeff_eq_zero_of_not_isSpinCLabel ha]

/-- A vector with a non-zero series is a label. -/
theorem isSpinCLabel_of_zhatFunction_ne_zero {τ : ℂ} (h : Γ.zhatFunction a τ ≠ 0) :
    Γ.IsSpinCLabel a :=
  by_contra fun ha => h (zhatFunction_eq_zero_of_not_isSpinCLabel ha τ)

end Graph

end Plumbing
