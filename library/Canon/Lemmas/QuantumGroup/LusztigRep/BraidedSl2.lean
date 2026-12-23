/-
The braiding and the twist of the vector representation of quantum `SL₂`.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.LusztigRep.Ribbon
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorSl2

/-!
# The braiding of `V(1) ⊗ V(1)` and the twist of `V(1)` for quantum `SL₂`

The vector representation `V(1)` of `SL₂` over a commutative ring `k` with a unit `q` is `k²`
with the basis `v = e₀` of degree `1` and `w = e₁ = F v` of degree `-1`.  In the literature the
braiding of `V(1) ⊗ V(1)` is given, for a square root `s` of `q`, by the R-matrix
`s⁻¹ • !![q, 0, 0, 0; 0, 1, 0, 0; 0, q - q⁻¹, 1, 0; 0, 0, 0, q]` followed by the exchange of the
two factors.  This file proves that this is forced: every braiding of `Rep_q^fd(SL₂)` that
exchanges `x ⊗ y` into `χ (a, b) • y ⊗ x`, for highest weight vectors `x` of degree `a` and
vectors `y` of degree `b`, is that map on `V(1) ⊗ V(1)`, over every commutative ring.

## Main results

* `QuantumGroup.FreeLusztigRep.sl2Vect k q`: the object `V(1)` of `Rep_q^fd(SL₂)`.
* `QuantumGroup.sl2VectTensorBasis k`: the basis `(w ⊗ w, w ⊗ v, v ⊗ w, v ⊗ v)` of
  `V(1) ⊗ V(1)`.
* `QuantumGroup.FreeLusztigRep.braiding_sl2Vect_up_up`, `braiding_sl2Vect_up_down`,
  `braiding_sl2Vect_down_up`, `braiding_sl2Vect_down_down`: the values of such a braiding on
  the four basis tensors; the last two follow from the first two because the braiding commutes
  with `F`.
* `QuantumGroup.FreeLusztigRep.braiding_sl2Vect_eq_comm_comp_toLin`: such a braiding is the
  R-matrix above followed by the exchange of the factors, for `χ (1, 1) = s`,
  `χ (1, -1) = s⁻¹` and `s ^ 2 = q`.
* `QuantumGroup.FreeLusztigRep.natIso_hom_app_sl2Vect`, `twist_hom_app_sl2Vect`: a natural
  automorphism of the identity functor with given scalars on highest weight vectors is a
  scalar on `V(1)`; the twist of `φ` is `(-1) ^ φ 1 * q * (χ (1, -1))⁻¹`.
* `QuantumGroup.FreeLusztigRep.braidedCategory_braiding_sl2Vect`,
  `twist_braidedCategory_hom_app_sl2Vect`: the R-matrix braiding of a braiding form `χ`, over an
  integral domain in which `q` is not a root of unity, is that R-matrix with `s = χ (1, 1)`,
  and its twist on `V(1)` is `(-1) ^ φ 1 * s ^ 3`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

open ReductiveDatum in
/-- The basis `(e₁ ⊗ e₁, e₁ ⊗ e₀, e₀ ⊗ e₁, e₀ ⊗ e₀)` of the tensor square of `V(1) = k²`: with
`v = e₀` the highest weight vector and `w = F v = e₁`, it is `(w ⊗ w, w ⊗ v, v ⊗ w, v ⊗ v)`. -/
def sl2VectTensorBasis (k : Type u) [CommRing k] :
    Module.Basis (Fin 4) k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).reindex
    ((Equiv.prodCongr Fin.revPerm Fin.revPerm).trans finProdFinEquiv)

section basis

variable (k : Type u) [CommRing k]

/-- The first vector of the basis of `V(1) ⊗ V(1)` is `e₁ ⊗ e₁`. -/
theorem sl2VectTensorBasis_zero :
    sl2VectTensorBasis k 0 = (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) := by
  rw [sl2VectTensorBasis, Module.Basis.reindex_apply, Module.Basis.tensorProduct_apply,
    Pi.basisFun_apply, Pi.basisFun_apply]
  rfl

/-- The second vector of the basis of `V(1) ⊗ V(1)` is `e₁ ⊗ e₀`. -/
theorem sl2VectTensorBasis_one :
    sl2VectTensorBasis k 1 = (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k) := by
  rw [sl2VectTensorBasis, Module.Basis.reindex_apply, Module.Basis.tensorProduct_apply,
    Pi.basisFun_apply, Pi.basisFun_apply]
  rfl

/-- The third vector of the basis of `V(1) ⊗ V(1)` is `e₀ ⊗ e₁`. -/
theorem sl2VectTensorBasis_two :
    sl2VectTensorBasis k 2 = (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) := by
  rw [sl2VectTensorBasis, Module.Basis.reindex_apply, Module.Basis.tensorProduct_apply,
    Pi.basisFun_apply, Pi.basisFun_apply]
  rfl

/-- The fourth vector of the basis of `V(1) ⊗ V(1)` is `e₀ ⊗ e₀`. -/
theorem sl2VectTensorBasis_three :
    sl2VectTensorBasis k 3 = (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k) := by
  rw [sl2VectTensorBasis, Module.Basis.reindex_apply, Module.Basis.tensorProduct_apply,
    Pi.basisFun_apply, Pi.basisFun_apply]
  rfl

end basis

namespace RestrictedUq

open ReductiveDatum

variable {k : Type u} [CommRing k] {q : kˣ}

/-- A linear endomorphism `c` of `V(1) ⊗ V(1)` that commutes with `F` and sends `e₀ ⊗ e₀` to
`a • e₀ ⊗ e₀` and `e₀ ⊗ e₁` to `b • e₁ ⊗ e₀` sends `e₁ ⊗ e₀` to
`(a - q⁻¹ b) • e₁ ⊗ e₀ + q⁻¹ a • e₀ ⊗ e₁`, as `F (e₀ ⊗ e₀) = e₁ ⊗ e₀ + q⁻¹ • e₀ ⊗ e₁`. -/
theorem apply_sl2Vect_down_up_of_comm_F
    (c : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k)) {a b : k}
    (hF : ∀ t, c (tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
      (F sl2.latticeDatum k q 0 1) t) =
        tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
          (F sl2.latticeDatum k q 0 1) (c t))
    (h00 : c (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1) = a • (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1))
    (h01 : c (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1) = b • (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1)) :
    c (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1) =
      (a - ((q⁻¹ : kˣ) : k) * b) • (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1) +
        (((q⁻¹ : kˣ) : k) * a) • (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1) := by
  have h1 := hF (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1)
  rw [tensorRep_sl2Vect_F_up_up, map_add, map_smul, h00, h01, map_smul,
    tensorRep_sl2Vect_F_up_up] at h1
  rw [eq_sub_of_add_eq h1]
  module

/-- A linear endomorphism `c` of `V(1) ⊗ V(1)` that commutes with `F` and sends `e₀ ⊗ e₁` to
`b • e₁ ⊗ e₀` sends `e₁ ⊗ e₁` to `q b • e₁ ⊗ e₁`, as `F (e₀ ⊗ e₁) = e₁ ⊗ e₁` and
`F (e₁ ⊗ e₀) = q • e₁ ⊗ e₁`. -/
theorem apply_sl2Vect_down_down_of_comm_F
    (c : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k)) {b : k}
    (hF : ∀ t, c (tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
      (F sl2.latticeDatum k q 0 1) t) =
        tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
          (F sl2.latticeDatum k q 0 1) (c t))
    (h01 : c (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1) = b • (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1)) :
    c (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1) =
      ((q : k) * b) • (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1) := by
  have h1 := hF (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1)
  rw [tensorRep_sl2Vect_F_up_down, h01, map_smul, tensorRep_sl2Vect_F_down_up, smul_smul,
    mul_comm] at h1
  exact h1

/-- **The R-matrix of `V(1) ⊗ V(1)`.**  Let `s` be a square root of `q`.  A linear endomorphism
`c` of `V(1) ⊗ V(1)` that commutes with `F` and sends `e₀ ⊗ e₀` to `s • e₀ ⊗ e₀` and `e₀ ⊗ e₁`
to `s⁻¹ • e₁ ⊗ e₀` is the matrix `s⁻¹ • !![q, 0, 0, 0; 0, 1, 0, 0; 0, q - q⁻¹, 1, 0; 0, 0, 0, q]`
in the basis `(e₁ ⊗ e₁, e₁ ⊗ e₀, e₀ ⊗ e₁, e₀ ⊗ e₀)`, followed by the exchange of the two
factors. -/
theorem eq_comm_comp_toLin_sl2VectTensorBasis
    (c : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k)) {s : kˣ}
    (hs : s ^ 2 = q)
    (hF : ∀ t, c (tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
      (F sl2.latticeDatum k q 0 1) t) =
        tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
          (F sl2.latticeDatum k q 0 1) (c t))
    (h00 : c (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1) =
      (s : k) • (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1))
    (h01 : c (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1) =
      ((s⁻¹ : kˣ) : k) • (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1)) :
    c = (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
      Matrix.toLin (sl2VectTensorBasis k) (sl2VectTensorBasis k)
        (((s⁻¹ : kˣ) : k) • !![(q : k), 0, 0, 0; 0, 1, 0, 0;
          0, (q : k) - ((q⁻¹ : kˣ) : k), 1, 0; 0, 0, 0, (q : k)]) := by
  have h10 := apply_sl2Vect_down_up_of_comm_F c hF h00 h01
  have h11 := apply_sl2Vect_down_down_of_comm_F c hF h01
  have hss : (s : k) * ((s⁻¹ : kˣ) : k) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  subst hs
  refine (sl2VectTensorBasis k).ext fun i => ?_
  rw [LinearMap.comp_apply, Matrix.toLin_self, Fin.sum_univ_four]
  rw [Units.inv_pow_eq_pow_inv] at h10
  rw [Units.val_pow_eq_pow_val] at h11
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, sl2VectTensorBasis_zero,
      sl2VectTensorBasis_one, sl2VectTensorBasis_two, sl2VectTensorBasis_three,
      Units.val_pow_eq_pow_val, Units.inv_pow_eq_pow_inv, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val, smul_eq_mul, mul_zero, mul_one, zero_smul, add_zero, zero_add, map_add,
      map_smul, LinearEquiv.coe_coe, comm_tmul]
  · rw [h11, mul_comm]
  · rw [h10, add_comm]
    congr 2
    · linear_combination ((s⁻¹ : kˣ) : k) * hss
    · linear_combination (-(s : k)) * hss
  · exact h01
  · rw [h00]
    congr 1
    linear_combination (-(s : k)) * hss

/-- A linear endomorphism of `V(1)` that commutes with `F` and multiplies `e₀` by `a` is the
multiplication by `a`, as `e₁ = F e₀`. -/
theorem eq_smul_id_sl2Vect_of_comm_F (f : (Fin 2 → k) →ₗ[k] (Fin 2 → k)) {a : k}
    (hF : ∀ v, f (sl2.weylRep k q 1 1 rfl (F sl2.latticeDatum k q 0 1) v) =
      sl2.weylRep k q 1 1 rfl (F sl2.latticeDatum k q 0 1) (f v))
    (h0 : f (Pi.single 0 1) = a • Pi.single 0 1) : f = a • LinearMap.id := by
  refine (Pi.basisFun k (Fin 2)).ext fun i => ?_
  rw [Pi.basisFun_apply, LinearMap.smul_apply, LinearMap.id_apply]
  fin_cases i
  · exact h0
  · have h1 := hF (Pi.single 0 1)
    rw [sl2Vect_F_single_zero, h0, map_smul, sl2Vect_F_single_zero] at h1
    exact h1

end RestrictedUq


namespace Uq.IsBraidingForm

open ReductiveDatum

variable {k : Type u} [CommRing k] {q : kˣ} {χ : ℤ → ℤ → kˣ}

/-- For a braiding form `χ` of `SL₂`, the value `χ (1, 1)` is a square root of `q`. -/
theorem sl2_one_one_sq (hχ : Uq.IsBraidingForm sl2 q χ) : χ 1 1 ^ 2 = q := by
  have h := hχ.root_left 0 1
  have h2 : sl2.root 0 = 1 + 1 := rfl
  have h3 : sl2.latticeDatum.root 0 (1 : ℤ) = 1 := rfl
  rw [h2, hχ.add_left, h3, zpow_one] at h
  rw [pow_two, h]

end Uq.IsBraidingForm

namespace FreeLusztigRep

open ReductiveDatum

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The vector representation `V(1)` of `SL₂` as an object of `Rep_q^fd(SL₂)`: the free module
`k²` with the basis `e₀` of degree `1` and `e₁` of degree `-1`, where `E e₁ = e₀` and
`F e₀ = e₁`. -/
def sl2Vect : FreeLusztigRep sl2 k q :=
  ⟨LusztigRep.weyl sl2 k q 1 1 rfl, inferInstanceAs (Module.Finite k (Fin 2 → k)),
    inferInstanceAs (Module.Free k (Fin 2 → k))⟩

variable {k q}

section pin

variable (B : BraidedCategory (FreeLusztigRep sl2 k q)) {χ : ℤ → ℤ → kˣ}
  (hB : ∀ (X Y : FreeLusztigRep sl2 k q) (x y : ℤ) (v : X.obj.V) (w : Y.obj.V),
    v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
    (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E sl2.latticeDatum k q i n) v = 0) →
    (B.braiding X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v))

include hB

/-- A braiding of `Rep_q^fd(SL₂)` with the R-matrix law on highest weight vectors sends
`e₀ ⊗ e₀` to `χ (1, 1) • e₀ ⊗ e₀` in the tensor square of `V(1)`. -/
theorem braiding_sl2Vect_up_up :
    (B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((χ 1 1 : kˣ) : k) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) :=
  hB (sl2Vect k q) (sl2Vect k q) 1 1 _ _ (sl2.single_mem_weylDegree k 1 1 (0 : Fin 2) (1 : k))
    (sl2.single_mem_weylDegree k 1 1 (0 : Fin 2) (1 : k)) fun i n hn => by
      rw [Subsingleton.elim i 0]
      exact sl2Vect_E_eq_zero k q n 0 (Nat.pos_of_ne_zero hn)

/-- A braiding of `Rep_q^fd(SL₂)` with the R-matrix law on highest weight vectors sends
`e₀ ⊗ e₁` to `χ (1, -1) • e₁ ⊗ e₀` in the tensor square of `V(1)`. -/
theorem braiding_sl2Vect_up_down :
    (B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((χ 1 (-1) : kˣ) : k) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) :=
  hB (sl2Vect k q) (sl2Vect k q) 1 (-1) _ _
    (sl2.single_mem_weylDegree k 1 1 (0 : Fin 2) (1 : k))
    (sl2.single_mem_weylDegree k 1 1 (1 : Fin 2) (1 : k)) fun i n hn => by
      rw [Subsingleton.elim i 0]
      exact sl2Vect_E_eq_zero k q n 0 (Nat.pos_of_ne_zero hn)

/-- A braiding of `Rep_q^fd(SL₂)` with the R-matrix law on highest weight vectors sends
`e₁ ⊗ e₀` to `(χ (1, 1) - q⁻¹ χ (1, -1)) • e₁ ⊗ e₀ + q⁻¹ χ (1, 1) • e₀ ⊗ e₁` in the tensor
square of `V(1)`: the braiding commutes with `F`, and `F (e₀ ⊗ e₀) = e₁ ⊗ e₀ + q⁻¹ • e₀ ⊗ e₁`. -/
theorem braiding_sl2Vect_down_up :
    (B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.1
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (((χ 1 1 : kˣ) : k) - ((q⁻¹ : kˣ) : k) * ((χ 1 (-1) : kˣ) : k)) •
          ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) +
        (((q⁻¹ : kˣ) : k) * ((χ 1 1 : kˣ) : k)) •
          ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) :=
  RestrictedUq.apply_sl2Vect_down_up_of_comm_F
    (B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.1
    (fun t => LinearMap.congr_fun ((B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.2.1 _) t)
    (braiding_sl2Vect_up_up B hB) (braiding_sl2Vect_up_down B hB)

/-- A braiding of `Rep_q^fd(SL₂)` with the R-matrix law on highest weight vectors sends
`e₁ ⊗ e₁` to `q χ (1, -1) • e₁ ⊗ e₁` in the tensor square of `V(1)`: the braiding commutes
with `F`, and `F (e₀ ⊗ e₁) = e₁ ⊗ e₁`, `F (e₁ ⊗ e₀) = q • e₁ ⊗ e₁`. -/
theorem braiding_sl2Vect_down_down :
    (B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.1
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((q : k) * ((χ 1 (-1) : kˣ) : k)) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) :=
  RestrictedUq.apply_sl2Vect_down_down_of_comm_F
    (B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.1
    (fun t => LinearMap.congr_fun ((B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.2.1 _) t)
    (braiding_sl2Vect_up_down B hB)

/-- **The braiding of `V(1) ⊗ V(1)` of quantum `SL₂`.**  Let `s` be a square root of `q`, and
take a braiding of `Rep_q^fd(SL₂)` with the R-matrix law on highest weight vectors for a form
`χ` with `χ (1, 1) = s` and `χ (1, -1) = s⁻¹`.  On the tensor square of `V(1)` it is the matrix
`s⁻¹ • !![q, 0, 0, 0; 0, 1, 0, 0; 0, q - q⁻¹, 1, 0; 0, 0, 0, q]`, in the basis
`(w ⊗ w, w ⊗ v, v ⊗ w, v ⊗ v)` for the highest weight vector `v` and `w = F v`, followed by
the exchange of the two factors. -/
theorem braiding_sl2Vect_eq_comm_comp_toLin {s : kˣ} (h11 : χ 1 1 = s) (h1m : χ 1 (-1) = s⁻¹)
    (hs : s ^ 2 = q) :
    (B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.1 =
      (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
        Matrix.toLin (sl2VectTensorBasis k) (sl2VectTensorBasis k)
          (((s⁻¹ : kˣ) : k) • !![(q : k), 0, 0, 0; 0, 1, 0, 0;
            0, (q : k) - ((q⁻¹ : kˣ) : k), 1, 0; 0, 0, 0, (q : k)]) :=
  RestrictedUq.eq_comm_comp_toLin_sl2VectTensorBasis
    (B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.1 hs
    (fun t => LinearMap.congr_fun ((B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.2.1 _) t)
    (h11 ▸ braiding_sl2Vect_up_up B hB) (h1m ▸ braiding_sl2Vect_up_down B hB)

end pin

section twist

/-- A natural automorphism of the identity functor of `Rep_q^fd(SL₂)` that multiplies the
highest weight vectors of degree `x` by `c x` multiplies the vector representation `V(1)` by
`c 1`. -/
theorem natIso_hom_app_sl2Vect (θ : 𝟭 (FreeLusztigRep sl2 k q) ≅ 𝟭 (FreeLusztigRep sl2 k q))
    {c : ℤ → k}
    (hθ : ∀ (X : FreeLusztigRep sl2 k q) (x : ℤ) (v : X.obj.V), v ∈ X.obj.weight x →
      (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E sl2.latticeDatum k q i n) v = 0) →
      (θ.hom.app X).hom.1 v = c x • v) :
    (θ.hom.app (sl2Vect k q)).hom.1 = c 1 • (LinearMap.id : (Fin 2 → k) →ₗ[k] (Fin 2 → k)) :=
  RestrictedUq.eq_smul_id_sl2Vect_of_comm_F (θ.hom.app (sl2Vect k q)).hom.1
    (fun v => LinearMap.congr_fun ((θ.hom.app (sl2Vect k q)).hom.2.1 _) v)
    (hθ (sl2Vect k q) 1 _ (sl2.single_mem_weylDegree k 1 1 (0 : Fin 2) (1 : k)) fun i n hn => by
      rw [Subsingleton.elim i 0]
      exact sl2Vect_E_eq_zero k q n 0 (Nat.pos_of_ne_zero hn))

/-- For `SL₂` the scalar of the pivotal element in degree `1` is `(-1) ^ φ 1 * q`. -/
theorem _root_.QuantumGroup.ReductiveDatum.sl2_pivotUnit_one (φ : ℤ →+ ZMod 2) :
    sl2.pivotUnit q φ 1 = weightSign φ 1 * q := by
  have h := sl2.twoRhoCoweight_root 0
  have h2 : sl2.root 0 = 1 + 1 := rfl
  have hd : ((sl2.cartan.d 0 : ℕ) : ℤ) = 1 := rfl
  rw [h2, map_add, hd] at h
  rw [pivotUnit, show sl2.twoRhoCoweight 1 = 1 by omega, zpow_one]

variable [BraidedCategory (FreeLusztigRep sl2 k q)] (φ : ℤ →+ ZMod 2)
  (hφ : ∀ i, φ (sl2.root i) = 0)

/-- For a braiding of `Rep_q^fd(SL₂)` with the R-matrix law on highest weight vectors, the
twist of `φ` multiplies the vector representation `V(1)` by `(-1) ^ φ 1 * q * (χ (1, -1))⁻¹`. -/
theorem twist_hom_app_sl2Vect (χ : ℤ → ℤ → kˣ)
    (hβ : ∀ (X Y : FreeLusztigRep sl2 k q) (x y : ℤ) (v : X.obj.V) (w : Y.obj.V),
      v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
      (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E sl2.latticeDatum k q i n) v = 0) →
      (β_ X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v)) :
    ((twist φ hφ).hom.app (sl2Vect k q)).hom.1 =
      ((weightSign φ 1 * q * (χ 1 (-1))⁻¹ : kˣ) : k) •
        (LinearMap.id : (Fin 2 → k) →ₗ[k] (Fin 2 → k)) := by
  rw [← sl2_pivotUnit_one]
  exact natIso_hom_app_sl2Vect (twist φ hφ)
    (c := fun x => ((sl2.pivotUnit q φ x * (χ x (-x))⁻¹ : kˣ) : k))
    fun X x v hv hE => twist_hom_app_apply_of_forall_E_eq_zero φ hφ χ hβ X hv hE

end twist

section rMatrix

variable [IsDomain k] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {χ : ℤ → ℤ → kˣ}
  (hχ : Uq.IsBraidingForm sl2 q χ)

/-- **The braiding of `V(1) ⊗ V(1)` of quantum `SL₂`**, over an integral domain in which `q` is
not a root of unity: the R-matrix braiding of a braiding form `χ` is, with the square root
`s = χ (1, 1)` of `q`, the matrix
`s⁻¹ • !![q, 0, 0, 0; 0, 1, 0, 0; 0, q - q⁻¹, 1, 0; 0, 0, 0, q]` in the basis
`(w ⊗ w, w ⊗ v, v ⊗ w, v ⊗ v)` followed by the exchange of the two factors. -/
theorem braidedCategory_braiding_sl2Vect :
    letI := braidedCategory hq hχ
    (β_ (sl2Vect k q) (sl2Vect k q)).hom.hom.1 =
      (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
        Matrix.toLin (sl2VectTensorBasis k) (sl2VectTensorBasis k)
          ((((χ 1 1)⁻¹ : kˣ) : k) • !![(q : k), 0, 0, 0; 0, 1, 0, 0;
            0, (q : k) - ((q⁻¹ : kˣ) : k), 1, 0; 0, 0, 0, (q : k)]) :=
  braiding_sl2Vect_eq_comm_comp_toLin (braidedCategory hq hχ)
    (fun X Y _ _ _ _ hv hw hE =>
      braiding_hom_tmul_of_forall_E_eq_zero hq hχ X Y hv (fun i => hE i 1 one_ne_zero) hw)
    rfl (hχ.neg_right 1 1) hχ.sl2_one_one_sq

/-- **The twist of `V(1)` of quantum `SL₂`**, over an integral domain in which `q` is not a
root of unity: for the R-matrix braiding of a braiding form `χ`, with the square root
`s = χ (1, 1)` of `q`, the twist of `φ` multiplies `V(1)` by `(-1) ^ φ 1 * s ^ 3`. -/
theorem twist_braidedCategory_hom_app_sl2Vect (φ : ℤ →+ ZMod 2)
    (hφ : ∀ i, φ (sl2.root i) = 0) :
    letI := braidedCategory hq hχ
    ((twist φ hφ).hom.app (sl2Vect k q)).hom.1 =
      ((weightSign φ 1 * χ 1 1 ^ 3 : kˣ) : k) •
        (LinearMap.id : (Fin 2 → k) →ₗ[k] (Fin 2 → k)) := by
  let _ := braidedCategory hq hχ
  have h := twist_hom_app_sl2Vect φ hφ χ fun X Y _ _ _ _ hv hw hE =>
    braiding_hom_tmul_of_forall_E_eq_zero hq hχ X Y hv (fun i => hE i 1 one_ne_zero) hw
  rw [hχ.neg_right, inv_inv] at h
  rw [h]
  congr 2
  rw [mul_assoc, ← hχ.sl2_one_one_sq, ← pow_succ]

end rMatrix

end FreeLusztigRep

end QuantumGroup

end
