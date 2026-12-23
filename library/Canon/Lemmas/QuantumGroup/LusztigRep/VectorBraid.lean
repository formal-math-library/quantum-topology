/-
The vector representation of quantum `SL₂` as an object of `Rep_q(SL₂)`, the action of the
generators on tensors and the braiding on its tensor square.
-/
import Canon.QuantumGroup.LusztigRepTensor
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples

/-!
# The vector representation of quantum `SL₂` and the braiding of its tensor square

* `QuantumGroup.LusztigRep.tensor_E_one_apply_tmul`,
  `QuantumGroup.LusztigRep.tensor_F_one_apply_tmul`: in a tensor product of two objects of
  `Rep_q(G)`, `E_i (v ⊗ w) = v ⊗ E_i w + E_i v ⊗ K_i w` and
  `F_i (v ⊗ w) = K_i⁻¹ v ⊗ F_i w + F_i v ⊗ w`.
* The vector representation `V(1)` of `SL₂` is the Weyl module of highest weight `1`, with basis
  `e_0` of degree `1` and `e_1` of degree `-1`; its vectors killed by `E` are the multiples of
  `e_0` (`QuantumGroup.LusztigRep.sl2Vector_eq_smul_single_zero`).
* `QuantumGroup.LusztigRep.vectorBraid k σ`: the linear map on `V(1) ⊗ V(1)` with
  `e_0 ⊗ e_0 ↦ σ e_0 ⊗ e_0`, `e_0 ⊗ e_1 ↦ σ⁻¹ e_1 ⊗ e_0`,
  `e_1 ⊗ e_0 ↦ σ⁻¹ (e_0 ⊗ e_1 + (σ² - σ⁻²) e_1 ⊗ e_0)`, `e_1 ⊗ e_1 ↦ σ e_1 ⊗ e_1`: for `q = σ²`
  it is the R-matrix `σ⁻¹ (q, 0, 0, 0; 0, 1, 0, 0; 0, q - q⁻¹, 1, 0; 0, 0, 0, q)` in the basis
  `e_1 ⊗ e_1`, `e_1 ⊗ e_0`, `e_0 ⊗ e_1`, `e_0 ⊗ e_0`, followed by the exchange of the factors.
* `QuantumGroup.LusztigRep.vectorBraid_tmul`: on `v ⊗ w` with `v` of degree `x` killed by `E` and
  `w` of degree `y` it is `σ ^ (x y) • w ⊗ v`.
* `QuantumGroup.LusztigRep.eq_vectorBraid`: a morphism of `V(1) ⊗ V(1)` to itself with the first
  two values above is this map.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

namespace LusztigRep

section Tensor

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (X Y : LusztigRep G k q)

/-- In a tensor product, `E_i (v ⊗ w) = v ⊗ E_i w + E_i v ⊗ K_i w`. -/
theorem tensor_E_one_apply_tmul (i : I) (v : X.V) (w : Y.V) :
    (X ⊗ Y).ρ (RestrictedUq.E G.latticeDatum k q i 1) (v ⊗ₜ[k] w) =
      v ⊗ₜ[k] Y.ρ (RestrictedUq.E G.latticeDatum k q i 1) w +
        X.ρ (RestrictedUq.E G.latticeDatum k q i 1) v ⊗ₜ[k]
          Y.ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i)) w := by
  change RestrictedUq.tensorRep G.isFiniteType X.ρ Y.ρ (RestrictedUq.E G.latticeDatum k q i 1)
    (v ⊗ₜ[k] w) = _
  rw [RestrictedUq.tensorRep_E, Finset.sum_range_succ, Finset.sum_range_one]
  simp [RestrictedUq.E_zero]

/-- In a tensor product, `F_i (v ⊗ w) = K_i⁻¹ v ⊗ F_i w + F_i v ⊗ w`. -/
theorem tensor_F_one_apply_tmul (i : I) (v : X.V) (w : Y.V) :
    (X ⊗ Y).ρ (RestrictedUq.F G.latticeDatum k q i 1) (v ⊗ₜ[k] w) =
      X.ρ (RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i)) v ⊗ₜ[k]
          Y.ρ (RestrictedUq.F G.latticeDatum k q i 1) w +
        X.ρ (RestrictedUq.F G.latticeDatum k q i 1) v ⊗ₜ[k] w := by
  change RestrictedUq.tensorRep G.isFiniteType X.ρ Y.ρ (RestrictedUq.F G.latticeDatum k q i 1)
    (v ⊗ₜ[k] w) = _
  rw [RestrictedUq.tensorRep_F, Finset.sum_range_succ, Finset.sum_range_one]
  simp [RestrictedUq.F_zero]

end Tensor

section Vector

open ReductiveDatum RestrictedUq

/-- In the weight lattice `ℤ` of `SL₂` the weight `1` pairs to `1` with the simple coroot. -/
theorem sl2_coroot_default_one : sl2.coroot default 1 = ((1 : ℕ) : ℤ) :=
  rfl

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The vector representation `V(1)` of `SL₂`, an object of `Rep_q(SL₂)`: the Weyl module of
highest weight `1`, with basis `e_0` of degree `1` and `e_1` of degree `-1`, on which `E e_1 = e_0`
and `F e_0 = e_1`. -/
abbrev sl2Vector : LusztigRep sl2 k q :=
  weyl sl2 k q 1 1 sl2_coroot_default_one

/-- The basis vector `e_0` of the vector representation of `SL₂` has degree `1`. -/
theorem sl2Vector_single_zero_mem (c : k) :
    (Pi.single 0 c : Fin 2 → k) ∈ (sl2Vector k q).weight 1 := by
  have h := sl2.single_mem_weylDegree k 1 1 0 c
  rwa [Fin.val_zero, zero_smul, sub_zero] at h

/-- The basis vector `e_1` of the vector representation of `SL₂` has degree `-1`. -/
theorem sl2Vector_single_one_mem (c : k) :
    (Pi.single 1 c : Fin 2 → k) ∈ (sl2Vector k q).weight (-1) :=
  sl2.single_mem_weylDegree k 1 1 1 c

variable {k q} in
/-- A vector of the vector representation of `SL₂` has degree `x` when its coordinate at `e_0`
vanishes unless `x = 1` and its coordinate at `e_1` vanishes unless `x = -1`. -/
theorem sl2Vector_mem_weight_iff {x : ℤ} {v : Fin 2 → k} :
    v ∈ (sl2Vector k q).weight x ↔ (x ≠ 1 → v 0 = 0) ∧ (x ≠ -1 → v 1 = 0) := by
  refine (mem_coordDegree k _).trans ⟨fun h => ⟨fun hx => h 0 ?_, fun hx => h 1 ?_⟩, fun h j hj => ?_⟩
  · rw [Fin.val_zero, zero_smul, sub_zero]
    exact fun h1 => hx h1.symm
  · exact fun h1 => hx h1.symm
  · fin_cases j
    · refine h.1 fun hx => hj ?_
      rw [hx]
      rfl
    · refine h.2 fun hx => hj ?_
      rw [hx]
      rfl

/-- In the vector representation of `SL₂`, the divided powers `E^(n)` with `n ≠ 0` kill
`e_0`. -/
theorem sl2Vector_E_single_zero (i : Fin 1) {n : ℕ} (hn : n ≠ 0) :
    (sl2Vector k q).ρ (E sl2.latticeDatum k q i n) (Pi.single 0 1) = 0 := by
  funext a
  refine (sl2.weylRep_E_single k q 1 1 sl2_coroot_default_one i n a 0).trans (if_neg ?_)
  rw [Fin.val_zero]
  omega

/-- In the vector representation of `SL₂`, `E e_1 = e_0`. -/
theorem sl2Vector_E_single_one (i : Fin 1) :
    (sl2Vector k q).ρ (E sl2.latticeDatum k q i 1) (Pi.single 1 1) = Pi.single 0 1 := by
  funext a
  refine (sl2.weylRep_E_single k q 1 1 sl2_coroot_default_one i 1 a 1).trans ?_
  fin_cases a
  · simp [qBinomial_self]
  · simp

/-- In the vector representation of `SL₂`, `F e_0 = e_1`. -/
theorem sl2Vector_F_single_zero (i : Fin 1) :
    (sl2Vector k q).ρ (F sl2.latticeDatum k q i 1) (Pi.single 0 1) = Pi.single 1 1 := by
  funext a
  refine (sl2.weylRep_F_single k q 1 1 sl2_coroot_default_one i 1 a 0).trans ?_
  fin_cases a
  · simp
  · simp [qBinomial_self]

/-- In the vector representation of `SL₂`, `F e_1 = 0`. -/
theorem sl2Vector_F_single_one (i : Fin 1) :
    (sl2Vector k q).ρ (F sl2.latticeDatum k q i 1) (Pi.single 1 1) = 0 := by
  funext a
  refine (sl2.weylRep_F_single k q 1 1 sl2_coroot_default_one i 1 a 1).trans (if_neg ?_)
  fin_cases a <;> simp

/-- A vector `v` of the vector representation of `SL₂` is the combination
`v 0 • e_0 + v 1 • e_1` of the basis vectors. -/
theorem sl2Vector_eq_add (v : Fin 2 → k) :
    v = v 0 • (Pi.single 0 1 : Fin 2 → k) + v 1 • (Pi.single 1 1 : Fin 2 → k) := by
  funext a
  fin_cases a <;> simp

variable {k q} in
/-- A vector of the vector representation of `SL₂` that is killed by `E` is a multiple of
`e_0`. -/
theorem sl2Vector_eq_smul_single_zero (i : Fin 1) {v : Fin 2 → k}
    (h : (sl2Vector k q).ρ (E sl2.latticeDatum k q i 1) v = 0) :
    v = v 0 • (Pi.single 0 1 : Fin 2 → k) := by
  have h1 : v 1 = 0 := by
    have h2 : (sl2Vector k q).ρ (E sl2.latticeDatum k q i 1) v 0 = (0 : k) := congrFun h 0
    rw [sl2Vector_eq_add k v, map_add, map_smul, map_smul,
      sl2Vector_E_single_zero k q i one_ne_zero, sl2Vector_E_single_one] at h2
    simpa using h2
  conv_lhs => rw [sl2Vector_eq_add k v, h1, zero_smul, add_zero]

end Vector

section Braid

open ReductiveDatum RestrictedUq

variable (k : Type u) [CommRing k]

/-- The braiding of the tensor square of the vector representation of `SL₂`, for a square root
`σ` of `q`: the linear map with `e_0 ⊗ e_0 ↦ σ e_0 ⊗ e_0`, `e_0 ⊗ e_1 ↦ σ⁻¹ e_1 ⊗ e_0`,
`e_1 ⊗ e_0 ↦ σ⁻¹ (e_0 ⊗ e_1 + (σ² - σ⁻²) e_1 ⊗ e_0)` and `e_1 ⊗ e_1 ↦ σ e_1 ⊗ e_1`. -/
def vectorBraid (σ : kˣ) :
    (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k) :=
  ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).constr k fun p =>
    if p.1 = p.2 then (σ : k) • (Pi.single p.1 1 ⊗ₜ[k] Pi.single p.2 1)
    else if p.1 = 0 then ((σ⁻¹ : kˣ) : k) • (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1)
    else ((σ⁻¹ : kˣ) : k) • (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 +
      (((σ ^ 2 : kˣ) : k) - (((σ ^ 2)⁻¹ : kˣ) : k)) • Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1)

/-- The value of the braiding on a tensor of two basis vectors. -/
theorem vectorBraid_tmul_single (σ : kˣ) (a b : Fin 2) :
    vectorBraid k σ ((Pi.single a 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 2 → k)) =
      if a = b then (σ : k) • (Pi.single a 1 ⊗ₜ[k] Pi.single b 1)
      else if a = 0 then ((σ⁻¹ : kˣ) : k) • (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1)
      else ((σ⁻¹ : kˣ) : k) • (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 +
        (((σ ^ 2 : kˣ) : k) - (((σ ^ 2)⁻¹ : kˣ) : k)) • Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1) := by
  have h := ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).constr_basis k
    (fun p : Fin 2 × Fin 2 =>
      if p.1 = p.2 then (σ : k) • ((Pi.single p.1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single p.2 1 : Fin 2 → k))
      else if p.1 = 0 then ((σ⁻¹ : kˣ) : k) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k))
      else ((σ⁻¹ : kˣ) : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) +
        (((σ ^ 2 : kˣ) : k) - (((σ ^ 2)⁻¹ : kˣ) : k)) •
          (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k))) (a, b)
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply] at h
  exact h

/-- `e_0 ⊗ e_0 ↦ σ e_0 ⊗ e_0`. -/
theorem vectorBraid_zero_zero (σ : kˣ) :
    vectorBraid k σ ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) :=
  (vectorBraid_tmul_single k σ 0 0).trans (if_pos rfl)

/-- `e_0 ⊗ e_1 ↦ σ⁻¹ e_1 ⊗ e_0`. -/
theorem vectorBraid_zero_one (σ : kˣ) :
    vectorBraid k σ ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) :=
  (vectorBraid_tmul_single k σ 0 1).trans ((if_neg (by decide)).trans (if_pos rfl))

/-- `e_1 ⊗ e_0 ↦ σ⁻¹ (e_0 ⊗ e_1 + (σ² - σ⁻²) e_1 ⊗ e_0)`. -/
theorem vectorBraid_one_zero (σ : kˣ) :
    vectorBraid k σ ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) +
        (((σ ^ 2 : kˣ) : k) - (((σ ^ 2)⁻¹ : kˣ) : k)) •
          (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) :=
  (vectorBraid_tmul_single k σ 1 0).trans ((if_neg (by decide)).trans (if_neg (by decide)))

/-- `e_1 ⊗ e_1 ↦ σ e_1 ⊗ e_1`. -/
theorem vectorBraid_one_one (σ : kˣ) :
    vectorBraid k σ ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) :=
  (vectorBraid_tmul_single k σ 1 1).trans (if_pos rfl)

/-- The coordinates of a tensor of two basis vectors of `k²` in the basis of the tensor square:
`e_a ⊗ e_b` has the coordinate `1` at `(a, b)` and `0` elsewhere. -/
theorem repr_tmul_single (a b c d : Fin 2) :
    ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).repr
        ((Pi.single a 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 2 → k)) (c, d) =
      if (a, b) = (c, d) then 1 else 0 := by
  have h1 := ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).repr_self (a, b)
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply] at h1
  rw [h1, Finsupp.single_apply]

/-- The multiples of the basis tensor `e_0 ⊗ e_0` of the tensor square of `k²` determine their
coefficient. -/
theorem smul_tmul_single_zero_injective :
    Function.Injective fun a : k =>
      a • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) := by
  intro a b h
  have hb := congrArg
    (fun t => ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).repr t (0, 0)) h
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hb
  rwa [repr_tmul_single, if_pos rfl, mul_one, mul_one] at hb

/-- The braiding `vectorBraid k σ` determines `σ`. -/
theorem vectorBraid_injective : Function.Injective (vectorBraid k) := fun σ τ h =>
  Units.ext (smul_tmul_single_zero_injective k
    ((vectorBraid_zero_zero k σ).symm.trans
      ((LinearMap.congr_fun h _).trans (vectorBraid_zero_zero k τ))))

variable {k} in
/-- On the tensor `v ⊗ w` of a vector `v` of degree `x` killed by `E` with a vector `w` of degree
`y`, the braiding of the tensor square of the vector representation is
`σ ^ (x y) • w ⊗ v`. -/
theorem vectorBraid_tmul (q σ : kˣ) (i : Fin 1) {x y : ℤ} {v w : Fin 2 → k}
    (hv : v ∈ (sl2Vector k q).weight x) (hw : w ∈ (sl2Vector k q).weight y)
    (hE : (sl2Vector k q).ρ (E sl2.latticeDatum k q i 1) v = 0) :
    vectorBraid k σ (v ⊗ₜ[k] w) = ((σ ^ (x * y) : kˣ) : k) • w ⊗ₜ[k] v := by
  have hv0 := sl2Vector_eq_smul_single_zero i hE
  have hw' := sl2Vector_mem_weight_iff.mp hw
  by_cases hx : x = 1
  · subst hx
    rw [hv0, sl2Vector_eq_add k w, TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
      smul_add, one_mul]
    congr 1
    · rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, map_smul,
        vectorBraid_zero_zero, smul_smul, smul_smul]
      by_cases hy : y = 1
      · rw [hy, zpow_one, mul_comm (v 0) (w 0), mul_comm]
      · rw [hw'.1 hy, mul_zero, zero_mul, zero_smul, zero_mul, mul_zero, zero_smul]
    · rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, map_smul,
        vectorBraid_zero_one, smul_smul, smul_smul]
      by_cases hy : y = -1
      · rw [hy, zpow_neg, zpow_one, mul_comm (v 0) (w 1), mul_comm]
      · rw [hw'.2 hy, mul_zero, zero_mul, zero_smul, zero_mul, mul_zero, zero_smul]
  · rw [hv0, (sl2Vector_mem_weight_iff.mp hv).1 hx, zero_smul, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, map_zero, smul_zero]

variable {k} in
/-- A linear map `c` on the tensor square of `k²` that commutes with a linear map `φ` with
`φ (e_0 ⊗ e_0) = σ⁻² e_0 ⊗ e_1 + e_1 ⊗ e_0`, `φ (e_0 ⊗ e_1) = e_1 ⊗ e_1` and
`φ (e_1 ⊗ e_0) = σ² e_1 ⊗ e_1`, and that maps `e_0 ⊗ e_0` to `σ e_0 ⊗ e_0` and `e_0 ⊗ e_1` to
`σ⁻¹ e_1 ⊗ e_0`, is the braiding `vectorBraid k σ`. -/
theorem eq_vectorBraid_of_commute (σ : kˣ)
    (c φ : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k))
    (hφ : ∀ t, c (φ t) = φ (c t))
    (hφ00 : φ ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (((σ ^ 2)⁻¹ : kˣ) : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) +
        (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k))
    (hφ01 : φ ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k))
    (hφ10 : φ ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((σ ^ 2 : kˣ) : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (h00 : c ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))
    (h01 : c ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k))) :
    c = vectorBraid k σ := by
  have hst : (σ : k) * ((σ⁻¹ : kˣ) : k) = 1 := σ.mul_inv
  have hq : ((σ ^ 2 : kˣ) : k) = (σ : k) ^ 2 := Units.val_pow_eq_pow_val σ 2
  have hq' : (((σ ^ 2)⁻¹ : kˣ) : k) = ((σ⁻¹ : kˣ) : k) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have h10 : c ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) +
        (((σ ^ 2 : kˣ) : k) - (((σ ^ 2)⁻¹ : kˣ) : k)) •
          (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) := by
    have h1 := hφ ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k))
    rw [h00, map_smul, hφ00, map_add, map_smul, h01] at h1
    have h2 : c ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
        (σ : k) • ((((σ ^ 2)⁻¹ : kˣ) : k) • (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k]
            (Pi.single 1 1 : Fin 2 → k) +
          (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) -
        (((σ ^ 2)⁻¹ : kˣ) : k) • ((σ⁻¹ : kˣ) : k) •
          ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) :=
      eq_sub_of_add_eq' h1
    rw [h2, smul_add, smul_add, smul_smul, smul_smul, smul_smul, add_sub_assoc, ← sub_smul]
    congr 2
    · rw [hq']
      linear_combination ((σ⁻¹ : kˣ) : k) * hst
    · rw [hq, hq']
      linear_combination (-(σ : k)) * hst
  have h11 : c ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) := by
    have h1 := hφ ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k))
    rw [h01, map_smul, hφ01, hφ10, smul_smul] at h1
    rw [h1]
    congr 1
    rw [hq]
    linear_combination (σ : k) * hst
  refine ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  fin_cases a <;> fin_cases b
  · exact h00.trans (vectorBraid_zero_zero k σ).symm
  · exact h01.trans (vectorBraid_zero_one k σ).symm
  · exact h10.trans (vectorBraid_one_zero k σ).symm
  · exact h11.trans (vectorBraid_one_one k σ).symm

variable {k} in
/-- In the tensor square of the vector representation of `SL₂`,
`F (e_0 ⊗ e_0) = q⁻¹ e_0 ⊗ e_1 + e_1 ⊗ e_0`. -/
theorem sl2Vector_tensor_F_zero_zero (q : kˣ) :
    (sl2Vector k q ⊗ sl2Vector k q).ρ (F sl2.latticeDatum k q 0 1)
      ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((q⁻¹ : kˣ) : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) +
        (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k) := by
  have e : (-sl2.latticeDatum.root 0) (1 : ℤ) = -1 := rfl
  refine (tensor_F_one_apply_tmul (sl2Vector k q) (sl2Vector k q) 0 _ _).trans ?_
  rw [(sl2Vector k q).K_apply _ 1 _ (sl2Vector_single_zero_mem k q 1), e, zpow_neg_one,
    sl2Vector_F_single_zero, TensorProduct.smul_tmul']

variable {k} in
/-- In the tensor square of the vector representation of `SL₂`, `F (e_0 ⊗ e_1) = e_1 ⊗ e_1`. -/
theorem sl2Vector_tensor_F_zero_one (q : kˣ) :
    (sl2Vector k q ⊗ sl2Vector k q).ρ (F sl2.latticeDatum k q 0 1)
      ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) := by
  refine (tensor_F_one_apply_tmul (sl2Vector k q) (sl2Vector k q) 0 _ _).trans ?_
  rw [sl2Vector_F_single_zero, sl2Vector_F_single_one, TensorProduct.tmul_zero, zero_add]

variable {k} in
/-- In the tensor square of the vector representation of `SL₂`,
`F (e_1 ⊗ e_0) = q e_1 ⊗ e_1`. -/
theorem sl2Vector_tensor_F_one_zero (q : kˣ) :
    (sl2Vector k q ⊗ sl2Vector k q).ρ (F sl2.latticeDatum k q 0 1)
      ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (q : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) := by
  have e : (-sl2.latticeDatum.root 0) (-1 : ℤ) = 1 := rfl
  refine (tensor_F_one_apply_tmul (sl2Vector k q) (sl2Vector k q) 0 _ _).trans ?_
  rw [(sl2Vector k q).K_apply _ (-1) _ (sl2Vector_single_one_mem k q 1), e, zpow_one,
    sl2Vector_F_single_zero, sl2Vector_F_single_one, TensorProduct.zero_tmul, add_zero,
    TensorProduct.smul_tmul']

variable {k} in
/-- A morphism of the tensor square of the vector representation of `SL₂` to itself that maps
`e_0 ⊗ e_0` to `σ e_0 ⊗ e_0` and `e_0 ⊗ e_1` to `σ⁻¹ e_1 ⊗ e_0`, for a square root `σ` of `q`, is
the braiding `vectorBraid k σ`: the other two values follow, as it commutes with `F`. -/
theorem eq_vectorBraid {q σ : kˣ} (hσ : σ ^ 2 = q)
    (c : sl2Vector k q ⊗ sl2Vector k q ⟶ sl2Vector k q ⊗ sl2Vector k q)
    (h00 : c.1 ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))
    (h01 : c.1 ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k))) :
    c.1 = vectorBraid k σ := by
  subst hσ
  exact eq_vectorBraid_of_commute σ c.1
    ((sl2Vector k (σ ^ 2) ⊗ sl2Vector k (σ ^ 2)).ρ (F sl2.latticeDatum k (σ ^ 2) 0 1))
    (fun t => LinearMap.congr_fun (c.2.1 (F sl2.latticeDatum k (σ ^ 2) 0 1)) t)
    (sl2Vector_tensor_F_zero_zero (σ ^ 2)) (sl2Vector_tensor_F_zero_one (σ ^ 2))
    (sl2Vector_tensor_F_one_zero (σ ^ 2)) h00 h01

variable {k} in
/-- An endomorphism `t` of the vector representation of `SL₂` with `t e_0 = a e_0` is the
multiplication by `a`: it commutes with `F`, and `F e_0 = e_1`. -/
theorem sl2Vector_hom_eq_smul_id {q : kˣ} (t : sl2Vector k q ⟶ sl2Vector k q) (a : k)
    (h : t.1 (Pi.single 0 1 : Fin 2 → k) = a • (Pi.single 0 1 : Fin 2 → k)) :
    t.1 = a • LinearMap.id := by
  have hF := LinearMap.congr_fun (t.2.1 (F sl2.latticeDatum k q 0 1))
    (Pi.single 0 1 : Fin 2 → k)
  have h1 : t.1 (Pi.single 1 1 : Fin 2 → k) = a • (Pi.single 1 1 : Fin 2 → k) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, sl2Vector_F_single_zero] at hF
    rw [hF, h, map_smul, sl2Vector_F_single_zero]
  refine (Pi.basisFun k (Fin 2)).ext fun j => ?_
  rw [Pi.basisFun_apply]
  fin_cases j
  · exact h
  · exact h1

end Braid

end LusztigRep

end QuantumGroup

end
