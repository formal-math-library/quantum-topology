import Canon.Soergel.MellitHomology

/-!
# The complex of free modules in Mellit's Hochschild cohomology

Let `A = R ⊗ R` be the tensor product over `k[x_1 + … + x_n]`. The differential of the complex with
terms `Λ^p V ⊗ A` sends `v_0 ∧ … ∧ v_p` to the alternating sum of the products `v_i · v_0 ∧ … ∧ v_p`
with `v_i` left out, where the class of `e_i` acts as `x_i - x'_i`, and its square is zero. The map
from `A` to `R ⊗_{R^S} R` is surjective, so every element of `Λ^p V ⊗ R ⊗_{R^S} R` comes from
`Λ^p V ⊗ A`.

## Main definitions

* `Supplements.Mellit.vectorClass k i`: the class of `e_i` in `V`.

## Main results

* `Supplements.Mellit.difference_vectorClass`: the class of `e_i` goes to `x_i - x'_i`.
* `Supplements.Mellit.koszulD_tmul_ιMulti`: the formula of the differential.
* `Supplements.Mellit.koszulD_comp_koszulD`: its square is zero.
* `Supplements.Mellit.bimoduleKoszul_ext`: linear maps from `Λ^p V ⊗ R ⊗_{R^S} R` that agree on
  the multiples of the exterior products are equal.
-/

open TensorProduct Soergel

noncomputable section

namespace Supplements.Mellit

variable {k : Type} [CommRing k] {n : ℕ}

/-- Tensors in `A` are additive in the first factor. -/
theorem add_tmul (f g h : MvPolynomial (Fin n) k) :
    (.tmul (f + g) h : MellitRing k n) = .tmul f h + .tmul g h :=
  TensorProduct.add_tmul f g h

/-- Tensors in `A` are additive in the second factor. -/
theorem tmul_add (f g h : MvPolynomial (Fin n) k) :
    (.tmul f (g + h) : MellitRing k n) = .tmul f g + .tmul f h :=
  TensorProduct.tmul_add f g h

/-- The product of two tensors in `A`. -/
theorem tmul_mul_tmul (f g f' g' : MvPolynomial (Fin n) k) :
    (.tmul f g * .tmul f' g' : MellitRing k n) = .tmul (f * f') (g * g') :=
  Algebra.TensorProduct.tmul_mul_tmul f f' g g'

/-- The class of the tuple `c` goes to `∑ c_i (x_i - x'_i)`. -/
theorem difference_mk (c : Fin n → k) :
    difference k n (Submodule.Quotient.mk c) =
      ∑ i, c i • (.tmul (.X i) 1 - .tmul 1 (.X i) : MellitRing k n) :=
  rfl

variable (k) in
/-- The class of `e_i` in `V`. -/
def vectorClass (i : Fin n) : mellitSpace k n :=
  Submodule.Quotient.mk (Pi.single i 1)

/-- The class of `e_i` goes to `x_i - x'_i`. -/
theorem difference_vectorClass (i : Fin n) :
    difference k n (vectorClass k i) = .tmul (.X i) 1 - .tmul 1 (.X i) := by
  rw [vectorClass, difference_mk, Finset.sum_eq_single i, Pi.single_eq_same, one_smul]
  · exact fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Module maps out of a free module `Λ^p V ⊗ A` are determined by their values on the exterior
products. -/
theorem koszul_ext {p : ℕ} {N : Type*} [AddCommGroup N] [Module k N] [Module (MellitRing k n) N]
    [IsScalarTower k (MellitRing k n) N] {f g : Koszul k n p →ₗ[MellitRing k n] N}
    (h : ∀ v, f (1 ⊗ₜ exteriorPower.ιMulti k p v) = g (1 ⊗ₜ exteriorPower.ιMulti k p v)) : f = g :=
  TensorProduct.AlgebraTensorModule.curry_injective <| LinearMap.ext_ring <|
    exteriorPower.linearMap_ext <| AlternatingMap.ext h

/-- The differential of the complex with terms `Λ^p V ⊗ A`. -/
theorem koszulD_tmul_ιMulti {p : ℕ} (a : MellitRing k n) (v : Fin (p + 1) → mellitSpace k n) :
    koszulD k n p (a ⊗ₜ exteriorPower.ιMulti k (p + 1) v) = ∑ i : Fin (p + 1), (-1) ^ (i : ℕ) •
      (a * difference k n (v i)) ⊗ₜ exteriorPower.ιMulti k p (i.removeNth v) := by
  rw [koszulD, LinearMap.liftBaseChange_tmul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]
  rfl

variable (k n) in
/-- The differential squares to zero. -/
theorem koszulD_comp_koszulD (p : ℕ) : koszulD k n p ∘ₗ koszulD k n (p + 1) = 0 := by
  let f : mellitSpace k n →ₗ[k] mellitSpace k n →ₗ[k]
      mellitSpace k n [⋀^Fin p]→ₗ[k] Koszul k n p :=
    LinearMap.mk₂ k (fun v w => difference k n v • wedge k n p w)
      (fun _ _ _ => by rw [map_add, add_smul])
      (fun _ _ _ => by ext u; simp)
      (fun _ _ _ => by rw [map_add, smul_add])
      (fun _ _ _ => by rw [map_smul, smul_comm])
  have hs : ∀ v w, f v w = f w v := fun v w => by
    ext u
    change difference k n v • (difference k n w ⊗ₜ[k] exteriorPower.ιMulti k p u) =
      difference k n w • (difference k n v ⊗ₜ[k] exteriorPower.ιMulti k p u)
    rw [smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_comm]
  have hf := AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric
    (N := Koszul k n p) hs
  refine koszul_ext (k := k) (N := Koszul k n p) fun v => ?_
  rw [LinearMap.comp_apply, koszulD_tmul_ιMulti, map_sum]
  refine Eq.trans ?_ congr($hf v)
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, koszulD_tmul_ιMulti, LinearMap.comp_apply,
    AlternatingMap.alternatizeUncurryFinLM_apply, AlternatingMap.alternatizeUncurryFin_apply]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
  rw [one_mul]
  rfl

variable (k n) in
/-- The map from `A` to `R ⊗_{R^S} R` is surjective. -/
theorem toBimoduleRing_surjective : Function.Surjective (toBimoduleRing k n) :=
  have := compatibleSMul k n
  Algebra.TensorProduct.mapOfCompatibleSMul_surjective _ _ _ _ _

/-- The two copies of a symmetric polynomial in `R ⊗_{R^S} R` are the same. -/
theorem toBimoduleRing_tmul_one {f : MvPolynomial (Fin n) k} (hf : f.IsSymmetric) :
    toBimoduleRing k n (.tmul f 1) = toBimoduleRing k n (.tmul 1 f) := by
  have h := TensorProduct.smul_tmul (R := MvPolynomial.symmetricSubalgebra (Fin n) k)
    (⟨f, hf⟩ : MvPolynomial.symmetricSubalgebra (Fin n) k) (1 : MvPolynomial (Fin n) k)
    (1 : MvPolynomial (Fin n) k)
  rw [Algebra.smul_def, mul_one] at h
  exact h

/-- Linear maps from `Λ^p V ⊗ R ⊗_{R^S} R` that agree on the multiples of the exterior products are
equal. -/
theorem bimoduleKoszul_ext {p : ℕ} {N : Type*} [AddCommGroup N] [Module k N]
    {φ ψ : BimoduleKoszul k n p →ₗ[k] N}
    (h : ∀ a v, φ (1 ⊗ₜ (a ⊗ₜ exteriorPower.ιMulti k p v)) =
      ψ (1 ⊗ₜ (a ⊗ₜ exteriorPower.ιMulti k p v))) : φ = ψ := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨u, rfl⟩ := TensorProduct.mk_surjective _ _ _ (toBimoduleRing_surjective k n) t
  let f : Koszul k n p →ₗ[k] BimoduleKoszul k n p :=
    (TensorProduct.mk (MellitRing k n) (BimoduleRing k n) (Koszul k n p) 1).restrictScalars k
  suffices hf : φ ∘ₗ f = ψ ∘ₗ f from LinearMap.congr_fun hf u
  ext a v
  exact h a v

end Supplements.Mellit

end
