/-
Consequences of the law `(Δ ⊗ id) R = R₁₃ R₂₃` for an element `R` of `U ⊗ U`, `U` a Hopf algebra.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Elements `R` of `U ⊗ U` with `(Δ ⊗ id) R = R₁₃ R₂₃`

For a Hopf algebra `U` over a field and `R ∈ U ⊗ U` with `(Δ ⊗ id) R = R₁₃ R₂₃`:

* `HopfAlgebra.RMatrix.map_lift_comul`: for characters `χ`, `ψ` of `U`,
  `((χ * ψ) ⊗ id) R = (χ ⊗ id) R · (ψ ⊗ id) R`, the product of characters being the convolution;
* `HopfAlgebra.RMatrix.counitLeft`: the element `e = (ε ⊗ id) R` of `U`, which is idempotent;
* `HopfAlgebra.RMatrix.mapAntipode_mul`, `HopfAlgebra.RMatrix.mul_mapAntipode`:
  `(S ⊗ id) R · R = 1 ⊗ e = R · (S ⊗ id) R`;
* `HopfAlgebra.RMatrix.isUnit_of_ribbon`: if moreover a unit `v` of `U` satisfies
  `Δ v · R₂₁ R = v ⊗ v`, then `e = 1` and `R` is invertible, with inverse `(S ⊗ id) R`.
-/

open scoped TensorProduct
open Coalgebra

namespace HopfAlgebra.RMatrix

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- The second factor of a lift of two characters. -/
theorem lift_comp_includeRight {A : Type*} [CommRing A] [Algebra k A] (χ ψ : U →ₐ[k] A) :
    (Algebra.TensorProduct.lift χ ψ fun _ _ => Commute.all _ _).comp
      Algebra.TensorProduct.includeRight = ψ :=
  Algebra.TensorProduct.lift_comp_includeRight χ ψ fun _ _ => Commute.all _ _

/-- Under `(Δ ⊗ id) R = R₁₃ R₂₃` the map `χ ↦ (χ ⊗ id) R` takes the convolution of two
characters of `U` to the product. -/
theorem map_lift_comul {R : U ⊗[k] U}
    (hL : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k U) (AlgHom.id k U) R =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U)
        (AlgHom.id k U) R *
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U)
        (AlgHom.id k U) R) (χ ψ : U →ₐ[k] k) :
    Algebra.TensorProduct.map ((Algebra.TensorProduct.lift χ ψ fun _ _ => Commute.all _ _).comp
      (Bialgebra.comulAlgHom k U)) (AlgHom.id k U) R =
    Algebra.TensorProduct.map χ (AlgHom.id k U) R *
      Algebra.TensorProduct.map ψ (AlgHom.id k U) R := by
  have h := congrArg (Algebra.TensorProduct.map
    (Algebra.TensorProduct.lift χ ψ fun _ _ => Commute.all _ _) (AlgHom.id k U)) hL
  rw [map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
    ← Algebra.TensorProduct.map_comp, Algebra.TensorProduct.lift_comp_includeLeft,
    lift_comp_includeRight, AlgHom.comp_id] at h
  exact h

/-- Under `(id ⊗ Δ) R = R₁₃ R₁₂` the map `χ ↦ (id ⊗ χ) R` takes the convolution of two
characters of `U` to the product in the opposite order. -/
theorem map_lift_comul_right {R : U ⊗[k] U}
    (hR : Algebra.TensorProduct.map (AlgHom.id k U) (Bialgebra.comulAlgHom k U) R =
      Algebra.TensorProduct.map (AlgHom.id k U)
        (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) R *
      Algebra.TensorProduct.map (AlgHom.id k U)
        (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) R) (χ ψ : U →ₐ[k] k) :
    Algebra.TensorProduct.map (AlgHom.id k U)
      ((Algebra.TensorProduct.lift χ ψ fun _ _ => Commute.all _ _).comp
        (Bialgebra.comulAlgHom k U)) R =
    Algebra.TensorProduct.map (AlgHom.id k U) ψ R *
      Algebra.TensorProduct.map (AlgHom.id k U) χ R := by
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id k U)
    (Algebra.TensorProduct.lift χ ψ fun _ _ => Commute.all _ _)) hR
  rw [map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
    ← Algebra.TensorProduct.map_comp, Algebra.TensorProduct.lift_comp_includeLeft,
    lift_comp_includeRight, AlgHom.comp_id] at h
  exact h

variable (k U) in
/-- The counit followed by the unit of `U`: `x ↦ ε(x) · 1`. -/
noncomputable def counitUnit : U →ₐ[k] U :=
  (Algebra.ofId k U).comp (Bialgebra.counitAlgHom k U)

/-- The map `counitUnit k U` sends `x` to the image in `U` of the scalar `ε(x)`. -/
theorem counitUnit_apply (x : U) : counitUnit k U x = algebraMap k U (counit x) := rfl

variable (k U) in
/-- The algebra map `ε ⊗ id : U ⊗ U → U`, `x ⊗ y ↦ ε(x) y`. -/
noncomputable def counitLeftHom : U ⊗[k] U →ₐ[k] U :=
  Algebra.TensorProduct.lift (counitUnit k U) (AlgHom.id k U)
    fun x y => Algebra.commute_algebraMap_left (counit (R := k) x) y

variable (k U) in
/-- The algebra map `id ⊗ ε : U ⊗ U → U`, `x ⊗ y ↦ ε(y) x`. -/
noncomputable def counitRightHom : U ⊗[k] U →ₐ[k] U :=
  Algebra.TensorProduct.lift (AlgHom.id k U) (counitUnit k U)
    fun x y => Algebra.commute_algebraMap_right (counit (R := k) y) x

/-- The map `counitLeftHom k U` sends `x ⊗ y` to `ε(x) y`. -/
theorem counitLeftHom_tmul (x y : U) :
    counitLeftHom k U (x ⊗ₜ[k] y) = algebraMap k U (counit x) * y :=
  Algebra.TensorProduct.lift_tmul (counitUnit k U) (AlgHom.id k U)
    (fun x y => Algebra.commute_algebraMap_left (counit (R := k) x) y) x y

/-- The map `counitRightHom k U` sends `x ⊗ y` to `x ε(y)`. -/
theorem counitRightHom_tmul (x y : U) :
    counitRightHom k U (x ⊗ₜ[k] y) = x * algebraMap k U (counit y) :=
  Algebra.TensorProduct.lift_tmul (AlgHom.id k U) (counitUnit k U)
    (fun x y => Algebra.commute_algebraMap_right (counit (R := k) y) x) x y

/-- Exchanging the two factors of `U ⊗ U` turns `counitLeftHom k U` into `counitRightHom k U`. -/
theorem counitLeftHom_comm (t : U ⊗[k] U) :
    counitLeftHom k U (Algebra.TensorProduct.comm k U U t) = counitRightHom k U t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul x y =>
    rw [Algebra.TensorProduct.comm_tmul, counitLeftHom_tmul, counitRightHom_tmul]
    exact Algebra.commutes _ _
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- The map `counitLeftHom k U` sends the comultiplication of `x` to `x`: the left counit law. -/
theorem counitLeftHom_comul (x : U) : counitLeftHom k U (comul x) = x := by
  have h : ∀ t : U ⊗[k] U, counitLeftHom k U t =
      TensorProduct.lid k U ((counit (R := k) (A := U)).rTensor U t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul a b =>
      rw [counitLeftHom_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Algebra.smul_def]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  rw [h, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- The comultiplication of `U` followed by `counitLeftHom k U` is the identity of `U`. -/
theorem counitLeftHom_comp_comul :
    (counitLeftHom k U).comp (Bialgebra.comulAlgHom k U) = AlgHom.id k U :=
  AlgHom.ext fun x => counitLeftHom_comul x

/-- On the left factor of `U ⊗ U` the map `counitLeftHom k U` is `counitUnit k U`. -/
theorem counitLeftHom_comp_includeLeft :
    (counitLeftHom k U).comp Algebra.TensorProduct.includeLeft = counitUnit k U :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _
    fun x y => Algebra.commute_algebraMap_left (counit (R := k) x) y

/-- On the right factor of `U ⊗ U` the map `counitLeftHom k U` is the identity. -/
theorem counitLeftHom_comp_includeRight :
    (counitLeftHom k U).comp Algebra.TensorProduct.includeRight = AlgHom.id k U :=
  Algebra.TensorProduct.lift_comp_includeRight _ _
    fun x y => Algebra.commute_algebraMap_left (counit (R := k) x) y

/-- The image of a tensor under `counitLeftHom k U` does not change when `counitUnit k U` is applied
to its left factor. -/
theorem counitLeftHom_map_counitUnit (t : U ⊗[k] U) :
    counitLeftHom k U (Algebra.TensorProduct.map (counitUnit k U) (AlgHom.id k U) t) =
      counitLeftHom k U t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, counitLeftHom_tmul, counitLeftHom_tmul, counitUnit_apply,
      AlgHom.id_apply, ← Bialgebra.counitAlgHom_apply (R := k), AlgHom.commutes,
      Algebra.algebraMap_self_apply]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- Under `(Δ ⊗ id) R = R₁₃ R₂₃` the element `e = (ε ⊗ id) R` of `U` is idempotent. -/
theorem counitLeftHom_mul_self {R : U ⊗[k] U}
    (hL : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k U) (AlgHom.id k U) R =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U)
        (AlgHom.id k U) R *
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U)
        (AlgHom.id k U) R) :
    counitLeftHom k U R * counitLeftHom k U R = counitLeftHom k U R := by
  have h := congrArg (fun t => counitLeftHom k U
    (Algebra.TensorProduct.map (counitLeftHom k U) (AlgHom.id k U) t)) hL
  simp only [map_mul] at h
  rw [← AlgHom.comp_apply (Algebra.TensorProduct.map (counitLeftHom k U) (AlgHom.id k U)),
    ← AlgHom.comp_apply (Algebra.TensorProduct.map (counitLeftHom k U) (AlgHom.id k U)),
    ← AlgHom.comp_apply (Algebra.TensorProduct.map (counitLeftHom k U) (AlgHom.id k U)),
    ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
    ← Algebra.TensorProduct.map_comp, counitLeftHom_comp_comul, counitLeftHom_comp_includeLeft,
    counitLeftHom_comp_includeRight, AlgHom.comp_id, Algebra.TensorProduct.map_id,
    AlgHom.id_apply, counitLeftHom_map_counitUnit] at h
  exact h.symm

variable (k U) in
/-- The linear map `S ⊗ id` of `U ⊗ U`. -/
noncomputable def mapAntipode : U ⊗[k] U →ₗ[k] U ⊗[k] U :=
  TensorProduct.map (antipode k) LinearMap.id

/-- The map `mapAntipode k U` sends `x ⊗ y` to `S(x) ⊗ y`. -/
theorem mapAntipode_tmul (x y : U) : mapAntipode k U (x ⊗ₜ[k] y) = antipode k x ⊗ₜ[k] y := rfl

variable (k U) in
/-- The linear map `(x ⊗ y) ⊗ z ↦ S(x) y ⊗ z`. -/
noncomputable def antipodeMulLeft : (U ⊗[k] U) ⊗[k] U →ₗ[k] U ⊗[k] U :=
  TensorProduct.map (LinearMap.mul' k U ∘ₗ (antipode k).rTensor U) LinearMap.id

variable (k U) in
/-- The linear map `(x ⊗ y) ⊗ z ↦ x S(y) ⊗ z`. -/
noncomputable def antipodeMulRight : (U ⊗[k] U) ⊗[k] U →ₗ[k] U ⊗[k] U :=
  TensorProduct.map (LinearMap.mul' k U ∘ₗ (antipode k).lTensor U) LinearMap.id

/-- A scalar in the left factor of a pure tensor of `U ⊗ U` can be moved to the right factor. -/
theorem algebraMap_tmul (r : k) (z : U) :
    (algebraMap k U r) ⊗ₜ[k] z = (1 : U) ⊗ₜ[k] (algebraMap k U r * z) := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def,
    Algebra.smul_def, mul_one]

/-- The map `antipodeMulLeft k U` sends `(Δ ⊗ id) t` to `1 ⊗ (ε ⊗ id) t`, by the antipode law. -/
theorem antipodeMulLeft_map_comul (t : U ⊗[k] U) :
    antipodeMulLeft k U (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k U) (AlgHom.id k U) t) =
      (1 : U) ⊗ₜ[k] counitLeftHom k U t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, TensorProduct.tmul_zero]
  | tmul x z =>
    rw [Algebra.TensorProduct.map_tmul, counitLeftHom_tmul, ← algebraMap_tmul]
    show (LinearMap.mul' k U) (((antipode k).rTensor U) (comul x)) ⊗ₜ[k] z = _
    rw [HopfAlgebra.mul_antipode_rTensor_comul_apply]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, TensorProduct.tmul_add]

/-- The map `antipodeMulRight k U` sends `(Δ ⊗ id) t` to `1 ⊗ (ε ⊗ id) t`, by the antipode law. -/
theorem antipodeMulRight_map_comul (t : U ⊗[k] U) :
    antipodeMulRight k U (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k U) (AlgHom.id k U) t) =
      (1 : U) ⊗ₜ[k] counitLeftHom k U t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, TensorProduct.tmul_zero]
  | tmul x z =>
    rw [Algebra.TensorProduct.map_tmul, counitLeftHom_tmul, ← algebraMap_tmul]
    show (LinearMap.mul' k U) (((antipode k).lTensor U) (comul x)) ⊗ₜ[k] z = _
    rw [HopfAlgebra.mul_antipode_lTensor_comul_apply]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, TensorProduct.tmul_add]

/-- The map `antipodeMulLeft k U` sends the product `s₁₃ t₂₃` of two tensors of `(U ⊗ U) ⊗ U` to the
product `(S ⊗ id) s * t` of `U ⊗ U`. -/
theorem antipodeMulLeft_mul (s t : U ⊗[k] U) :
    antipodeMulLeft k U
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U)
            (AlgHom.id k U) s *
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U)
            (AlgHom.id k U) t) =
      mapAntipode k U s * t := by
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, map_zero, map_zero, zero_mul]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero, map_zero, mul_zero]
    | tmul z w =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        AlgHom.id_apply, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mapAntipode_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      rfl
    | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, mul_add]
  | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, map_add, add_mul]

/-- The map `antipodeMulRight k U` sends the product `s₁₃ t₂₃` of two tensors of `(U ⊗ U) ⊗ U` to
the product `s * (S ⊗ id) t` of `U ⊗ U`. -/
theorem antipodeMulRight_mul (s t : U ⊗[k] U) :
    antipodeMulRight k U
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U)
            (AlgHom.id k U) s *
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U)
            (AlgHom.id k U) t) =
      s * mapAntipode k U t := by
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, map_zero, zero_mul]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero, map_zero, map_zero, mul_zero]
    | tmul z w =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        AlgHom.id_apply, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mapAntipode_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      rfl
    | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, map_add, mul_add]
  | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, add_mul]

/-- Under `(Δ ⊗ id) R = R₁₃ R₂₃`: `(S ⊗ id) R · R = 1 ⊗ e` with `e = (ε ⊗ id) R`. -/
theorem mapAntipode_mul {R : U ⊗[k] U}
    (hL : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k U) (AlgHom.id k U) R =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U)
        (AlgHom.id k U) R *
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U)
        (AlgHom.id k U) R) :
    mapAntipode k U R * R = (1 : U) ⊗ₜ[k] counitLeftHom k U R := by
  rw [← antipodeMulLeft_mul, ← hL, antipodeMulLeft_map_comul]

/-- Under `(Δ ⊗ id) R = R₁₃ R₂₃`: `R · (S ⊗ id) R = 1 ⊗ e` with `e = (ε ⊗ id) R`. -/
theorem mul_mapAntipode {R : U ⊗[k] U}
    (hL : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k U) (AlgHom.id k U) R =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U)
        (AlgHom.id k U) R *
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U)
        (AlgHom.id k U) R) :
    R * mapAntipode k U R = (1 : U) ⊗ₜ[k] counitLeftHom k U R := by
  rw [← antipodeMulRight_mul, ← hL, antipodeMulRight_map_comul]

/-- Under `(Δ ⊗ id) R = R₁₃ R₂₃` and `Δ v · R₂₁ R = v ⊗ v` for a unit `v`: `(ε ⊗ id) R = 1`. -/
theorem counitLeftHom_eq_one {R : U ⊗[k] U}
    (hL : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k U) (AlgHom.id k U) R =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U)
        (AlgHom.id k U) R *
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U)
        (AlgHom.id k U) R)
    (v : Uˣ) (hv : comul (R := k) (v : U) * (Algebra.TensorProduct.comm k U U R * R) =
      (v : U) ⊗ₜ[k] (v : U)) :
    counitLeftHom k U R = 1 := by
  have h := congrArg (counitLeftHom k U) hv
  rw [map_mul, map_mul, counitLeftHom_comul, counitLeftHom_comm, counitLeftHom_tmul] at h
  have hc : counit (R := k) (v : U) ≠ 0 :=
    (v.isUnit.map (Bialgebra.counitAlgHom k U)).ne_zero
  have h1 : counitRightHom k U R * counitLeftHom k U R = algebraMap k U (counit (v : U)) := by
    have h2 := congrArg (fun z => ((v⁻¹ : Uˣ) : U) * z) h
    simp only [← mul_assoc, Units.inv_mul, one_mul] at h2
    rw [h2, mul_assoc, Algebra.commutes, ← mul_assoc, Units.inv_mul, one_mul]
  have h3 : algebraMap k U (counit (v : U))⁻¹ * (counitRightHom k U R * counitLeftHom k U R) =
      1 := by
    rw [h1, ← map_mul, inv_mul_cancel₀ hc, map_one]
  calc counitLeftHom k U R = 1 * counitLeftHom k U R := (one_mul _).symm
    _ = algebraMap k U (counit (v : U))⁻¹ * (counitRightHom k U R * counitLeftHom k U R) *
        counitLeftHom k U R := by rw [h3]
    _ = algebraMap k U (counit (v : U))⁻¹ * (counitRightHom k U R * counitLeftHom k U R) := by
      rw [mul_assoc, mul_assoc, counitLeftHom_mul_self hL]
    _ = 1 := h3

/-- Under `(Δ ⊗ id) R = R₁₃ R₂₃` and `Δ v · R₂₁ R = v ⊗ v` for a unit `v`, the element `R` is
invertible, with inverse `(S ⊗ id) R`. -/
theorem isUnit_of_ribbon {R : U ⊗[k] U}
    (hL : Algebra.TensorProduct.map (Bialgebra.comulAlgHom k U) (AlgHom.id k U) R =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U)
        (AlgHom.id k U) R *
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U)
        (AlgHom.id k U) R)
    (v : Uˣ) (hv : comul (R := k) (v : U) * (Algebra.TensorProduct.comm k U U R * R) =
      (v : U) ⊗ₜ[k] (v : U)) :
    IsUnit R :=
  ⟨⟨R, mapAntipode k U R,
    by rw [mul_mapAntipode hL, counitLeftHom_eq_one hL v hv, Algebra.TensorProduct.one_def],
    by rw [mapAntipode_mul hL, counitLeftHom_eq_one hL v hv, Algebra.TensorProduct.one_def]⟩,
    rfl⟩

end HopfAlgebra.RMatrix
