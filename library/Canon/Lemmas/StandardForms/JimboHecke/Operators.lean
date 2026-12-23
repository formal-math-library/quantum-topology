/-
Scalar multiples of Jimbo's R-matrix on tensor powers as representations of Hecke algebras.
-/
import Canon.Hecke.BraidHom
import Canon.Lemmas.QuantumSchurWeyl.Transport

/-!
# Rescaled exchange operators on tensor powers

For a unit `c`, the multiple `c • jimboRMatrix q N` has the eigenvalues `c q` and `-c q⁻¹`, and on
the neighbouring factors of a tensor power it satisfies the relations of the Hecke algebra with
parameters `(c q - c q⁻¹, c ^ 2)`. No hypothesis on `q` is needed.

## Main results

* `StandardForms.JimboHecke.exists_scaledRep`: the representation of the Hecke algebra.
* `StandardForms.JimboHecke.scaled_mul_self`: the quadratic relation on `V ⊗ V`.
* `StandardForms.JimboHecke.braidHom_σ`: the Artin generators go to the generators.
* `StandardForms.JimboHecke.eigen_mul_eigen`: the quadratic relation in factorised form.
* `StandardForms.JimboHecke.isUnit_and_skein`: the quadratic relation gives invertibility and the
  skein relation between an element and its inverse.
-/

open scoped TensorProduct
open HeckeAlgebraB QuantumGroup QuantumSchurWeyl

namespace StandardForms.JimboHecke

variable {K : Type*} [Field K] (q c : Kˣ) (N n : ℕ)

/-- An operator on two neighbouring factors is linear in the operator on the pair. -/
theorem adjacentOperator_smul (i : Fin (n - 1)) (r : K)
    (X : Module.End K ((Fin N → K) ⊗[K] (Fin N → K))) :
    TensorPower.adjacentOperator K (Fin N → K) n i (r • X) =
      r • TensorPower.adjacentOperator K (Fin N → K) n i X := by
  simp only [TensorPower.adjacentOperator, TensorProduct.map_smul_left, map_smul]

/-- A scalar multiple of Jimbo's R-matrix on the neighbouring factors gives a representation of
the Hecke algebra with the rescaled parameters. -/
theorem exists_scaledRep (a b : K) (ha : a = c * ((q : K) - ((q⁻¹ : Kˣ) : K)))
    (hb : b = (c : K) * c) :
    ∃ ρ : HeckeAlgebraB K a b n →ₐ[K] Module.End K (⨂[K]^n (Fin N → K)),
      ∀ i, ρ (T a b i) =
        TensorPower.adjacentOperator K (Fin N → K) n i ((c : K) • jimboRMatrix q N) := by
  set σ := (toWords K N n).symm.toAlgHom.comp (wordHecke q N n)
  have hσ : ∀ i, σ (T _ _ i) =
      TensorPower.adjacentOperator K (Fin N → K) n i (jimboRMatrix q N) := fun i => by
    apply (toWords K N n).injective
    rw [conj_adjacentOperator]
    exact ((toWords K N n).apply_symm_apply _).trans (wordHecke_T q i)
  refine ⟨lift a b (fun i => (c : K) • σ (T _ _ i)) (fun i => ?_) (fun i j hij => ?_)
    (fun i j hij => ?_), fun i => ?_⟩
  · have h := congrArg σ (T_mul_self ((q : K) - ((q⁻¹ : Kˣ) : K)) 1 i)
    rw [map_mul, map_add, map_smul, map_one, map_one] at h
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h, smul_add, ha, hb,
      Algebra.algebraMap_eq_smul_one]
    match_scalars <;> ring
  · simp only [smul_mul_assoc, mul_smul_comm, ← map_mul]
    rw [T_braid _ _ i j hij]
  · simp only [smul_mul_assoc, mul_smul_comm, ← map_mul]
    rw [T_comm _ _ i j hij]
  · rw [lift_T, hσ, adjacentOperator_smul]

/-- The quadratic relation of a scalar multiple of Jimbo's R-matrix on `V ⊗ V`. -/
theorem scaled_mul_self :
    ((c : K) • jimboRMatrix q N) * ((c : K) • jimboRMatrix q N) =
      ((c : K) * ((q : K) - ((q⁻¹ : Kˣ) : K))) • ((c : K) • jimboRMatrix q N) +
        ((c : K) * c) • (1 : Module.End K ((Fin N → K) ⊗[K] (Fin N → K))) := by
  refine ((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N))).ext ?_
  rintro ⟨x, y⟩
  simp only [Module.Basis.tensorProduct_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply, jimboRMatrix_basis, map_smul]
  rcases lt_trichotomy x y with h | h | h
  · simp only [h.ne, h.ne', if_false, if_neg h.not_gt, if_pos h, add_zero, jimboRMatrix_basis]
    match_scalars <;> ring
  · subst h
    simp only [if_true, map_smul, jimboRMatrix_basis]
    match_scalars
    field_simp
    ring
  · simp only [h.ne, h.ne', if_false, if_pos h, map_add, map_smul, jimboRMatrix_basis,
      if_neg h.not_gt, add_zero]
    match_scalars <;> ring

/-- The image of an Artin generator in the Hecke algebra is the generator with the same index. -/
theorem braidHom_σ {R : Type*} [CommRing R] (a b : R) [Invertible b] (i : Fin (n - 1)) :
    braidHom a b n (Braid.BraidGroup.σ i) = T a b i := by
  simp [braidHom, braidUnitHom, Braid.BraidGroup.lift_σ, unitT]

/-- An element with `h * h = (r - s) • h + (r * s) • 1` satisfies `(h - r) * (h + s) = 0`. -/
theorem eigen_mul_eigen {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (r s : R) {h : A}
    (hh : h * h = (r - s) • h + (r * s) • (1 : A)) : (h - r • 1) * (h + s • 1) = 0 := by
  simp only [sub_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hh]
  match_scalars <;> ring

/-- An element with `h * h = a • h + (s * s) • 1` for a unit `s` is invertible, and
`s⁻¹ • h - s • h⁻¹ = (s⁻¹ * a) • 1`. -/
theorem isUnit_and_skein {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (a : R) (s : Rˣ)
    {h : A} (hh : h * h = a • h + ((s : R) * s) • (1 : A)) :
    IsUnit h ∧ ((s⁻¹ : Rˣ) : R) • h - (s : R) • Ring.inverse h =
      (((s⁻¹ : Rˣ) : R) * a) • (1 : A) := by
  let u : Aˣ :=
    ⟨h, (((s⁻¹ : Rˣ) : R) * ((s⁻¹ : Rˣ) : R)) • (h - a • 1), by
      rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one, hh, add_sub_cancel_left, smul_smul,
        mul_mul_mul_comm, Units.inv_mul, one_mul, one_smul], by
      rw [smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul, hh, add_sub_cancel_left, smul_smul,
        mul_mul_mul_comm, Units.inv_mul, one_mul, one_smul]⟩
  have hi : Ring.inverse h = (((s⁻¹ : Rˣ) : R) * ((s⁻¹ : Rˣ) : R)) • (h - a • 1) :=
    Ring.inverse_unit u
  refine ⟨u.isUnit, ?_⟩
  rw [hi, smul_smul, ← mul_assoc, Units.mul_inv, one_mul, smul_sub, smul_smul, sub_sub_cancel]

end StandardForms.JimboHecke
