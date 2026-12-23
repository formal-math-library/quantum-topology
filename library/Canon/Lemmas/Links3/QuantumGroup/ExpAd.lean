/-
The exponential of a locally nilpotent inner derivation.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Canon.Lemmas.Links3.QuantumGroup.ChevalleySerre

/-!
# The exponential of an inner derivation

An element `x` of an algebra over a field of characteristic zero whose inner derivation
`ad x : y ↦ x y - y x` is locally nilpotent has an automorphism `exp (ad x)`.  For elements `e_i`,
`f_i`, `h_i` with the relations of Chevalley and Serre this file computes the automorphism
`exp (ad e_i) exp (-ad f_i) exp (ad e_i)` on generators.

## Main definition

* `Published3.expAd`: the automorphism `exp (ad x)`.
-/

noncomputable section

namespace Published3

open QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type*) [Field k] [CharZero k] {A : Type*} [Ring A] [Algebra k A]

section Definition

variable (x : A) (hx : ∀ y, ∃ n, (LieAlgebra.ad k A x ^ n) y = 0)

/-- The exponential of a locally nilpotent inner derivation is an automorphism of the algebra. -/
theorem exists_algEquiv_eq_locExp :
    ∃ φ : A ≃ₐ[k] A, ∀ y, Module.End.locExpEquiv (LieAlgebra.ad k A x) hx y = φ y := by
  obtain ⟨φ, hφ, -⟩ := Classical.exists_algEquiv_exp (LieAlgebra.ad k A x) (fun a b => by
    simp only [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket]
    noncomm_ring) hx
  refine ⟨φ, fun y => ?_⟩
  obtain ⟨N, hN⟩ := hx y
  rw [hφ y N hN]
  exact (Module.End.locExp_apply_eq_truncExp hx hN le_rfl).trans (Module.End.truncExp_apply _ _ _)

/-- The automorphism `exp (ad x)` of an algebra over a field of characteristic zero, for an element
`x` whose inner derivation `ad x`, the map `y ↦ x y - y x`, is locally nilpotent: it sends `y` to
the finite sum `∑ₙ (ad x)ⁿ y / n!`.  Its inverse is `exp (-ad x)`. -/
def expAd : A ≃ₐ[k] A :=
  AlgEquiv.ofLinearEquiv (Module.End.locExpEquiv (LieAlgebra.ad k A x) hx)
    (by
      obtain ⟨φ, hφ⟩ := exists_algEquiv_eq_locExp k x hx
      rw [hφ, map_one])
    (fun a b => by
      obtain ⟨φ, hφ⟩ := exists_algEquiv_eq_locExp k x hx
      rw [hφ, hφ, hφ, map_mul])

end Definition

variable {x : A} (hx : ∀ y, ∃ n, (LieAlgebra.ad k A x ^ n) y = 0)

/-- The exponential series of `ad x`. -/
theorem expAd_apply {y : A} {N : ℕ} (hN : (LieAlgebra.ad k A x ^ N) y = 0) :
    expAd k x hx y =
      ∑ n ∈ Finset.range N, (n.factorial : k)⁻¹ • (LieAlgebra.ad k A x ^ n) y :=
  (Module.End.locExp_apply_eq_truncExp hx hN le_rfl).trans (Module.End.truncExp_apply _ _ _)

/-- The inverse of `exp (ad x)` is the exponential series of `-ad x`. -/
theorem expAd_symm_apply {y : A} {N : ℕ} (hN : (LieAlgebra.ad k A x ^ N) y = 0) :
    (expAd k x hx).symm y =
      ∑ n ∈ Finset.range N, ((-1) ^ n * (n.factorial : k)⁻¹) • (LieAlgebra.ad k A x ^ n) y := by
  have h : ((-LieAlgebra.ad k A x) ^ N) y = 0 := by
    rw [neg_pow, Module.End.mul_apply, hN, map_zero]
  refine ((Module.End.locExp_apply_eq_truncExp (Module.End.exists_neg_pow_apply_eq_zero hx) h
    le_rfl).trans (Module.End.truncExp_apply _ _ _)).trans (Finset.sum_congr rfl fun n _ => ?_)
  rw [← neg_one_smul k (LieAlgebra.ad k A x), smul_pow, LinearMap.smul_apply, smul_smul, mul_comm]

/-- The exponential of `ad x` on an element killed by its cube. -/
theorem expAd_apply_of_cube {y : A} (h : ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0) :
    expAd k x hx y = y + ⁅x, y⁆ + (2 : k)⁻¹ • ⁅x, ⁅x, y⁆⁆ := by
  rw [expAd_apply k hx (N := 3) (by simpa [pow_succ] using h)]
  simp [Finset.sum_range_succ, pow_succ]

/-- The exponential of `-ad x` on an element killed by the cube of `ad x`. -/
theorem expAd_symm_apply_of_cube {y : A} (h : ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0) :
    (expAd k x hx).symm y = y - ⁅x, y⁆ + (2 : k)⁻¹ • ⁅x, ⁅x, y⁆⁆ := by
  rw [expAd_symm_apply k hx (N := 3) (by simpa [pow_succ] using h)]
  simp [Finset.sum_range_succ, pow_succ, sub_eq_add_neg]

/-- The values of `exp (ad e_i) exp (-ad f_i) exp (ad e_i)` for elements of an algebra with the
relations of Chevalley and Serre. -/
theorem exp_exp_exp_generators {I : Type*} {C : CartanDatum I} {e f h : I → A}
    (hc : Classical.IsChevalleyFamily k C e f h) (i : I)
    (he : ∀ y, ∃ n, (LieAlgebra.ad k A (e i) ^ n) y = 0)
    (hf : ∀ y, ∃ n, (LieAlgebra.ad k A (f i) ^ n) y = 0) :
    expAd k (e i) he ((expAd k (f i) hf).symm (expAd k (e i) he (e i))) = -f i ∧
      expAd k (e i) he ((expAd k (f i) hf).symm (expAd k (e i) he (f i))) = -e i ∧
      ∀ j, expAd k (e i) he ((expAd k (f i) hf).symm (expAd k (e i) he (h j))) =
        h j - C.cartan j i • h i := by
  have hef : ⁅e i, f i⁆ = h i := (LieRing.of_associative_ring_bracket _ _).trans (hc.e_mul_f i)
  have hfe : ⁅f i, e i⁆ = -h i := by rw [← lie_skew, hef]
  have heh : ∀ j, ⁅e i, h j⁆ = -(C.cartan j i • e i) := fun j => by
    rw [← lie_skew, LieRing.of_associative_ring_bracket, hc.h_mul_e]
  have hfh : ∀ j, ⁅f i, h j⁆ = C.cartan j i • f i := fun j => by
    rw [← lie_skew, LieRing.of_associative_ring_bracket, hc.h_mul_f, neg_neg]
  have heh2 : ∀ j, ⁅e i, ⁅e i, h j⁆⁆ = 0 := fun j => by
    rw [heh, lie_neg, ← Int.cast_smul_eq_zsmul k, lie_smul, lie_self, smul_zero, neg_zero]
  have hfh2 : ∀ j, ⁅f i, ⁅f i, h j⁆⁆ = 0 := fun j => by
    rw [hfh, ← Int.cast_smul_eq_zsmul k, lie_smul, lie_self, smul_zero]
  have Ee : expAd k (e i) he (e i) = e i := by
    rw [expAd_apply_of_cube k he (by simp)]
    simp
  have Eh : ∀ j, expAd k (e i) he (h j) = h j - C.cartan j i • e i := fun j => by
    rw [expAd_apply_of_cube k he (by rw [heh2, lie_zero]), heh2, heh, smul_zero, add_zero,
      sub_eq_add_neg]
  have Ef : expAd k (e i) he (f i) = f i + h i - e i := by
    rw [expAd_apply_of_cube k he (by rw [hef, heh2]), hef, heh, C.cartan_diag]
    module
  have Ff : (expAd k (f i) hf).symm (f i) = f i := by
    rw [expAd_symm_apply_of_cube k hf (by simp)]
    simp
  have Fh : ∀ j, (expAd k (f i) hf).symm (h j) = h j - C.cartan j i • f i := fun j => by
    rw [expAd_symm_apply_of_cube k hf (by rw [hfh2, lie_zero]), hfh2, hfh, smul_zero, add_zero]
  have Fe : (expAd k (f i) hf).symm (e i) = e i + h i - f i := by
    rw [expAd_symm_apply_of_cube k hf (by rw [hfe, lie_neg, lie_neg, hfh2, neg_zero]), hfe, lie_neg,
      hfh, C.cartan_diag]
    module
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [Ee, Fe, map_sub, map_add, Ee, Eh, Ef, C.cartan_diag]
    module
  · rw [Ef, map_sub, map_add, Ff, Fh, Fe, C.cartan_diag,
      show f i + (h i - (2 : ℤ) • f i) - (e i + h i - f i) = -e i by module, map_neg, Ee]
  · rw [Eh, map_sub, map_zsmul, Fh, Fe, map_sub, map_sub, map_zsmul, map_zsmul, map_sub, map_add,
      Eh, Ef, Ee, Eh, C.cartan_diag]
    module

/-- The value of `exp (ad e_i) exp (-ad f_i) exp (ad e_i)` on `e_j` when the entry `a_ij` of the
Cartan matrix is `-1`. -/
theorem exp_exp_exp_apply_e {I : Type*} {C : CartanDatum I} {e f h : I → A}
    (hc : Classical.IsChevalleyFamily k C e f h) {i j : I} (hij : C.cartan i j = -1)
    (he : ∀ y, ∃ n, (LieAlgebra.ad k A (e i) ^ n) y = 0)
    (hf : ∀ y, ∃ n, (LieAlgebra.ad k A (f i) ^ n) y = 0) :
    expAd k (e i) he ((expAd k (f i) hf).symm (expAd k (e i) he (e j))) =
      e i * e j - e j * e i := by
  have hne : i ≠ j := fun h => by
    rw [h, C.cartan_diag] at hij
    omega
  have h2 : ⁅e i, ⁅e i, e j⁆⁆ = 0 := by
    have h := ChevalleySerre.ad_pow_eq_zero k hne (hc.serre_e i j hne)
    rw [hij] at h
    simpa [pow_succ] using h
  have hfe : ⁅f i, e j⁆ = 0 := by
    rw [LieRing.of_associative_ring_bracket, hc.e_mul_f_of_ne j i hne.symm, sub_self]
  have hfee : ⁅f i, ⁅e i, e j⁆⁆ = e j := by
    rw [leibniz_lie, hfe, lie_zero, add_zero, ← lie_skew (f i) (e i),
      LieRing.of_associative_ring_bracket (e i) (f i), hc.e_mul_f, neg_lie,
      LieRing.of_associative_ring_bracket, hc.h_mul_e, hij, neg_one_smul, neg_neg]
  have E1 : expAd k (e i) he (e j) = e j + ⁅e i, e j⁆ := by
    rw [expAd_apply_of_cube k he (by rw [h2, lie_zero]), h2, smul_zero, add_zero]
  have F1 : (expAd k (f i) hf).symm (e j) = e j := by
    rw [expAd_symm_apply_of_cube k hf (by rw [hfe, lie_zero, lie_zero]), hfe, lie_zero, smul_zero,
      sub_zero, add_zero]
  have F2 : (expAd k (f i) hf).symm ⁅e i, e j⁆ = ⁅e i, e j⁆ - e j := by
    rw [expAd_symm_apply_of_cube k hf (by rw [hfee, hfe, lie_zero]), hfee, hfe, smul_zero, add_zero]
  have E2 : expAd k (e i) he ⁅e i, e j⁆ = ⁅e i, e j⁆ := by
    rw [expAd_apply_of_cube k he (by rw [h2, lie_zero, lie_zero]), h2, lie_zero, smul_zero,
      add_zero, add_zero]
  rw [E1, map_add, F1, F2, add_sub_cancel, E2, LieRing.of_associative_ring_bracket]

end Published3

end
