/-
Pairings of the normalized invariant form with the simple roots.
-/
import Canon.RootSystem.NormalizedForm
import Canon.Lemmas.RootSystem.RealForm
import Canon.Lemmas.RootSystem.LeastSymmetrizer
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Pairings of the normalized invariant form with the simple roots

The normalized invariant form `CartanDatum.normalizedForm` of a Cartan datum `C`, on the vectors
of real coefficients on the simple roots, is the form `CartanDatum.realForm` divided by the least
symmetrizer `m`.  An element `x` is determined by its products `(α_i, x)` with the simple roots
when the Cartan matrix is invertible, and every family of products is then attained.

## Main results

* `CartanDatum.normalizedForm_single_left`: `(α_i, x) = d i / m * ⟨x, α_i^∨⟩`.
* `CartanDatum.existsUnique_normalizedForm_single`: for an invertible Cartan matrix, exactly one
  element has prescribed products with the simple roots.
* `CartanDatum.exists_ne_normalizedForm_single_eq`: for a singular Cartan matrix, the products
  with the simple roots do not determine the element.
-/

namespace QuantumGroup

namespace CartanDatum

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The normalized form is the form `CartanDatum.realForm`, with `(α_i, α_j) = d i * a i j`,
divided by the least symmetrizer. -/
theorem normalizedForm_apply (β γ : I → ℝ) :
    C.normalizedForm β γ = C.realForm β γ / ((⨅ k, C.d k : ℕ) : ℝ) := by
  rw [normalizedForm, Matrix.toBilin'_apply, realForm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.of_apply]
    ring

/-- The normalized form is symmetric. -/
theorem normalizedForm_symm (β γ : I → ℝ) : C.normalizedForm β γ = C.normalizedForm γ β := by
  rw [normalizedForm_apply, normalizedForm_apply, realForm_comm]

/-- The product of an element with a simple root in the normalized form:
`(α_i, x) = d i / m * ⟨x, α_i^∨⟩`. -/
theorem normalizedForm_single_left (i : I) (x : I → ℝ) :
    C.normalizedForm (Pi.single i 1) x =
      (C.d i : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ) * ∑ k, (C.cartan i k : ℝ) * x k := by
  rw [normalizedForm_symm, normalizedForm_apply, realForm_single_right]
  ring

/-- Half the square length of a simple root in the normalized form is `d i / m`. -/
theorem normalizedForm_single_self_div_two (i : I) :
    C.normalizedForm (Pi.single i 1) (Pi.single i 1) / 2 =
      (C.d i : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ) := by
  rw [normalizedForm_apply, realForm_single_self]
  ring

omit [Fintype I] [DecidableEq I] in
/-- The numbers `d i / m` are positive. -/
theorem div_iInf_d_pos (i : I) : 0 < (C.d i : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ) := by
  have : Nonempty I := ⟨i⟩
  have hm : (0 : ℝ) < ((⨅ k, C.d k : ℕ) : ℝ) := by exact_mod_cast C.iInf_d_pos
  have hd : (0 : ℝ) < (C.d i : ℝ) := by exact_mod_cast C.d_pos i
  exact div_pos hd hm

/-- The products of an element with the simple roots are given numbers exactly when its
pairings with the simple coroots are these numbers divided by `d i / m`. -/
theorem normalizedForm_single_eq_iff (x c : I → ℝ) :
    (∀ i, C.normalizedForm (Pi.single i 1) x = c i) ↔
      ∀ i, ∑ k, (C.cartan i k : ℝ) * x k = c i / ((C.d i : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ)) := by
  refine forall_congr' fun i => ?_
  have h := (C.div_iInf_d_pos i).ne'
  rw [normalizedForm_single_left, eq_div_iff h, mul_comm]

/-- The normalized form in terms of the products with the simple roots:
`(x, y) = ∑ i, x i * (α_i, y)`. -/
theorem normalizedForm_eq_sum_mul (x y : I → ℝ) :
    C.normalizedForm x y = ∑ i, x i * C.normalizedForm (Pi.single i 1) y := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : I → ℝ) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hi => by
      rw [Pi.smul_apply, Pi.single_eq_of_ne hi.symm, smul_zero])
      (fun h => absurd (Finset.mem_univ j) h), Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
  conv_lhs => rw [hx]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- When the Cartan matrix is invertible, exactly one element has prescribed products with
the simple roots in the normalized form. -/
theorem existsUnique_normalizedForm_single (hdet : C.cartan.det ≠ 0) (c : I → ℝ) :
    ∃! x : I → ℝ, ∀ i, C.normalizedForm (Pi.single i 1) x = c i := by
  have hdetA : (C.cartan.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hdet
  have hunit : IsUnit (C.cartan.map (Int.cast : ℤ → ℝ)).det := isUnit_iff_ne_zero.mpr hdetA
  set b : I → ℝ := fun i => c i / ((C.d i : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ)) with hb
  have hex : ∀ i, ∑ k, (C.cartan i k : ℝ) * ((C.cartan.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ b) k =
      b i := by
    intro i
    have h := congrFun (Matrix.mulVec_mulVec b
      (C.cartan.map (Int.cast : ℤ → ℝ)) (C.cartan.map (Int.cast : ℤ → ℝ))⁻¹) i
    rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec] at h
    exact h
  refine ⟨_, (C.normalizedForm_single_eq_iff _ c).mpr hex, fun y hy => ?_⟩
  refine C.eq_of_coroot_eq hdet fun i => ?_
  rw [hex i, (C.normalizedForm_single_eq_iff y c).mp hy i]

/-- When the Cartan matrix is singular, the products with the simple roots in the normalized
form do not determine an element. -/
theorem exists_ne_normalizedForm_single_eq (hdet : C.cartan.det = 0) (x : I → ℝ) :
    ∃ y : I → ℝ, y ≠ x ∧
      ∀ i, C.normalizedForm (Pi.single i 1) y = C.normalizedForm (Pi.single i 1) x := by
  have hdetA : (C.cartan.map (Int.cast : ℤ → ℝ)).det = 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hdet
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetA
  refine ⟨x + v, fun h => hv (by simpa using h), fun i => ?_⟩
  rw [normalizedForm_single_left, normalizedForm_single_left]
  congr 1
  have h := congrFun hAv i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h, add_zero]

end CartanDatum

end QuantumGroup
