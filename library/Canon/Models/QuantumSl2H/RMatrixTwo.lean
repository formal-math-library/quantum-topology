import Canon.Models.QuantumSl2H.RMatHex
import Canon.Models.QuantumSl2H.Topological

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

/-- A coproduct, counit and antipode on `𝕌` with the Hopf laws and the Drinfeld–Jimbo
values on `E`, `F`, `H`; `Fields` instantiates it with `comul`, `counit`, `antipode`. -/
structure DJHopf where
  /-- The coproduct. -/
  comul : UU →ₗ[ℚ⟦X⟧] UU ⊗̂[ℚ] UU
  /-- The counit. -/
  counit : UU →ₐ[ℚ⟦X⟧] ℚ⟦X⟧
  /-- The antipode. -/
  antipode : UU →ₗ[ℚ⟦X⟧] UU
  comul_H : comul H = ιc _ (prim H)
  comul_E : comul E = ιc _ (E ⊗ₜ 1 + K ⊗ₜ E)
  comul_Fq : comul Fq = ιc _ (Fq ⊗ₜ Kinv + 1 ⊗ₜ Fq)
  counit_gen : counit E = 0 ∧ counit Fq = 0 ∧ counit H = 0
  antipode_gen : antipode H = -H ∧ antipode E = -(Kinv * E) ∧ antipode Fq = -(Fq * K)
  coassoc (x : UU) : map (TensorProduct.assoc _ UU UU UU).toLinearMap
    (tensorMap comul (ιc UU) (comul x)) = tensorMap (ιc UU) comul (comul x)
  comul_one : comul 1 = ιc _ (1 ⊗ₜ 1)
  comul_mul (x y : UU) : comul (x * y) =
    map (LinearMap.mul' ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) (tensor _ _ (comul x ⊗ₜ comul y))
  counit_left (x : UU) : map (TensorProduct.lid _ UU).toLinearMap
    (tensorMap (ιc _ ∘ₗ counit.toLinearMap) (ιc UU) (comul x)) = ιc UU x
  counit_right (x : UU) : map (TensorProduct.rid _ UU).toLinearMap
    (tensorMap (ιc UU) (ιc _ ∘ₗ counit.toLinearMap) (comul x)) = ιc UU x
  antipode_left (x : UU) :
    map (LinearMap.mul' _ UU) (tensorMap (ιc UU ∘ₗ antipode) (ιc UU) (comul x)) =
      ιc UU (algebraMap _ UU (counit x))
  antipode_right (x : UU) :
    map (LinearMap.mul' _ UU) (tensorMap (ιc UU) (ιc UU ∘ₗ antipode) (comul x)) =
      ιc UU (algebraMap _ UU (counit x))
  antipode_bijective : Function.Bijective antipode

/-- The topological Hopf algebra of `D`. -/
def DJHopf.hopf (D : DJHopf) : TopologicalHopfAlgebra ℚ UU where
  topologicallyFree := topologicallyFree
  topologicalRank_le := topologicalRank_le
  isAdicComplete := isAdicComplete
  comul := D.comul
  counit := D.counit
  antipode := D.antipode
  coassoc := D.coassoc
  comul_one := D.comul_one
  comul_mul := D.comul_mul
  counit_left := D.counit_left
  counit_right := D.counit_right
  antipode_left := D.antipode_left
  antipode_right := D.antipode_right
  antipode_bijective := D.antipode_bijective

section General

variable {H' : Type*} [Ring H'] [Algebra ℚ⟦X⟧ H']

/-- `(Δ ⊗ id) R = R₁₃ R₂₃` in `H^{⊗̂ 3}` (the `comul_left` field of `IsQuasitriangularElement`). -/
def HexLeft (Δ : H' →ₗ[ℚ⟦X⟧] H' ⊗̂[ℚ] H') (R : H' ⊗̂[ℚ] H') : Prop :=
  tensorMap Δ (ιc H') R = completedMul _
    (map (TensorProduct.map ((TensorProduct.mk _ H' H').flip 1) LinearMap.id) R)
    (map (TensorProduct.map (TensorProduct.mk _ H' H' 1) LinearMap.id) R)

/-- `(id ⊗ Δ) R = R₁₃ R₁₂` in `H^{⊗̂ 3}` (the `comul_right` field of `IsQuasitriangularElement`). -/
def HexRight (Δ : H' →ₗ[ℚ⟦X⟧] H' ⊗̂[ℚ] H') (R : H' ⊗̂[ℚ] H') : Prop :=
  map (TensorProduct.assoc _ H' H' H').symm.toLinearMap (tensorMap (ιc H') Δ R) =
    completedMul _ (map (TensorProduct.map ((TensorProduct.mk _ H' H').flip 1) LinearMap.id) R)
      (map ((TensorProduct.mk _ (H' ⊗[ℚ⟦X⟧] H') H').flip 1) R)

variable {B : Type*} [Ring B] [Algebra ℚ B]

theorem hexLeft_of (D : Completed.Approx B H')
    (hD : ∀ a b, D.toFun (a * b) = D.toFun a * D.toFun b) (Δ : H' →ₗ[ℚ⟦X⟧] H' ⊗̂[ℚ] H')
    (R : H' ⊗̂[ℚ] H')
    (h : ((D.tensor D).tensor D).equiv (tensorMap Δ (ιc H') R) =
      ((D.tensor D).tensor D).equiv
        (map (TensorProduct.map ((TensorProduct.mk _ H' H').flip 1) LinearMap.id) R) *
      ((D.tensor D).tensor D).equiv
        (map (TensorProduct.map (TensorProduct.mk _ H' H' 1) LinearMap.id) R)) :
    HexLeft Δ R := by
  apply ((D.tensor D).tensor D).equiv.injective
  rw [Completed.Approx.equiv3_completedMul D hD, h]

theorem hexRight_of (D : Completed.Approx B H')
    (hD : ∀ a b, D.toFun (a * b) = D.toFun a * D.toFun b) (Δ : H' →ₗ[ℚ⟦X⟧] H' ⊗̂[ℚ] H')
    (R : H' ⊗̂[ℚ] H')
    (h : ((D.tensor D).tensor D).equiv
        (map (TensorProduct.assoc _ H' H' H').symm.toLinearMap (tensorMap (ιc H') Δ R)) =
      ((D.tensor D).tensor D).equiv
        (map (TensorProduct.map ((TensorProduct.mk _ H' H').flip 1) LinearMap.id) R) *
      ((D.tensor D).tensor D).equiv (map ((TensorProduct.mk _ (H' ⊗[ℚ⟦X⟧] H') H').flip 1) R)) :
    HexRight Δ R := by
  apply ((D.tensor D).tensor D).equiv.injective
  rw [Completed.Approx.equiv3_completedMul D hD, h]

end General

namespace RMatTwo

attribute [local instance] Completed.psAlgebra

theorem tensorMap_of {M N P Q : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N]
    [Module ℚ⟦X⟧ N] [AddCommGroup P] [Module ℚ⟦X⟧ P] [AddCommGroup Q] [Module ℚ⟦X⟧ Q]
    (f : M →ₗ[ℚ⟦X⟧] AdicCompletion 𝔥 P) (g : N →ₗ[ℚ⟦X⟧] AdicCompletion 𝔥 Q)
    (m : M ⊗[ℚ⟦X⟧] N) : tensorMap f g (ιc _ m) = tensor P Q (TensorProduct.map f g m) := by
  have := AdicCompletion.isAdicComplete (M := P ⊗[ℚ⟦X⟧] Q)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries ℚ))
  exact AdicCompletion.ofLinearEquiv_symm_of 𝔥 _

theorem equiv3_tensor (z : UU ⊗̂[ℚ] UU) (b : UU) :
    tensorEquiv3 (tensor _ _ (z ⊗ₜ ιc UU b)) =
      Completed.mapL (U ⊗[ℚ] U) U (tensorEquiv z) * ι3 b := by
  have := Completed.linearMap_ext_of
    (F := tensorEquiv3.toLinearMap ∘ₗ tensor (UU ⊗[ℚ⟦X⟧] UU) UU ∘ₗ
      (TensorProduct.mk _ _ _).flip (ιc UU b))
    (G := (Completed.conv (U ⊗[ℚ] U) U).flip b ∘ₗ tensorEquiv.toLinearMap) fun m => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, LinearEquiv.coe_coe, Completed.tensor_of_tmul_of]
      rw [tensorEquiv3, Completed.Approx.equiv_of, tensorEquiv, Completed.Approx.equiv_of]
      rfl
  exact (LinearMap.congr_fun this z).trans (Completed.conv_apply _ _)

/-- `u ⊗ w ↦ (1 ⊗ u) ⊗ w`. -/
def m23 : U ⊗[ℚ] U →ₐ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] U := Algebra.TensorProduct.lift s2 s3 commute_s23

theorem m23_mapL (x : UU) :
    PowerSeries.map m23.toRingHom (Completed.mapL U U x) = ι2 x := by
  ext n
  simp [m23]

theorem m23_mapR (x : UU) :
    PowerSeries.map m23.toRingHom (Completed.mapR U U x) = ι3 x := by
  ext n
  simp [m23]

theorem commute_s1_m23 (a : U) (w : U ⊗[ℚ] U) : Commute (s1 a) (m23 w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rw [m23, Algebra.TensorProduct.lift_tmul]
    exact (commute_s12 a u).mul_right (commute_s13 a v)
  | add w w' hw hw' => rw [map_add]; exact hw.add_right hw'

theorem equiv3_assoc_tensor (a : UU) (z : UU ⊗̂[ℚ] UU) :
    tensorEquiv3 (map (TensorProduct.assoc _ UU UU UU).symm.toLinearMap
      (tensor _ _ (ιc UU a ⊗ₜ z))) = ι1 a * PowerSeries.map m23.toRingHom (tensorEquiv z) := by
  have := Completed.linearMap_ext_of
    (F := tensorEquiv3.toLinearMap ∘ₗ map (TensorProduct.assoc _ UU UU UU).symm.toLinearMap ∘ₗ
      tensor UU (UU ⊗[ℚ⟦X⟧] UU) ∘ₗ TensorProduct.mk _ _ _ (ιc UU a))
    (G := LinearMap.mulLeft ℚ⟦X⟧ (ι1 a) ∘ₗ Completed.mapLin m23 ∘ₗ tensorEquiv.toLinearMap)
    fun m => by
      simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
        LinearEquiv.coe_coe, Completed.tensor_of_tmul_of, LinearMap.mulLeft_apply,
        Completed.mapLin_apply]
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [CompletedTensorProduct.map, LinearMap.restrictScalars_apply, AdicCompletion.map_of,
          LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, tensorEquiv3_of, tensorEquiv_of,
          Completed.conv_apply, Completed.conv_apply, Completed.conv_apply, map_mul, map_mul,
          mapL_mapL, mapL_mapR, mapR_eq, m23_mapL, m23_mapR, mul_assoc]
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add, hx, hy, mul_add]
  exact LinearMap.congr_fun this z

variable (D : DJHopf)

/-- `x ↦ Δ x` read in `(U ⊗ U)⟦h⟧`; multiplicative by `comul_mul`. -/
def dr : UU →+* UU2 where
  toFun x := tensorEquiv (D.comul x)
  map_one' := by
    rw [D.comul_one, tensorEquiv_of, Completed.conv_apply, map_one, map_one, mul_one]
  map_mul' x y := by
    rw [D.comul_mul]
    exact tensorEquiv_completedMul _ _
  map_zero' := by simp
  map_add' x y := by simp

theorem dr_apply (x : UU) : dr D x = tensorEquiv (D.comul x) := rfl

theorem dr_H : dr D H = Completed.mapL U U H + Completed.mapR U U H := by
  rw [dr_apply, D.comul_H, prim, map_add, map_add, tensorEquiv_of, tensorEquiv_of,
    Completed.conv_apply, Completed.conv_apply, map_one, map_one, mul_one, one_mul]

theorem dr_E : dr D E = Completed.mapL U U E + Completed.mapL U U K * Completed.mapR U U E := by
  rw [dr_apply, D.comul_E, map_add, map_add, tensorEquiv_of, tensorEquiv_of,
    Completed.conv_apply, Completed.conv_apply, map_one, mul_one]

theorem dr_Fq :
    dr D Fq = Completed.mapL U U Fq * Completed.mapR U U Kinv + Completed.mapR U U Fq := by
  rw [dr_apply, D.comul_Fq, map_add, map_add, tensorEquiv_of, tensorEquiv_of,
    Completed.conv_apply, Completed.conv_apply, map_one, one_mul]

/-- `(Δ ⊗ id) R` in `((U ⊗ U) ⊗ U)⟦h⟧`. -/
theorem equiv3_comulLeft : tensorEquiv3 (tensorMap D.comul (ιc UU) rMat) =
    gsum (expCoeff (1 / 16)) ((ι1 H + ι2 H) * ι3 H) *
      qexp ((ι1 Fq * ι2 Kinv + ι2 Fq) * ι3 E) := by
  have := eval_rMat (tensorEquiv3.toLinearMap ∘ₗ tensorMap D.comul (ιc UU))
    ((Completed.mapL (U ⊗[ℚ] U) U).comp (dr D)) ι3 (fun x y => Completed.mapL_commute _ y)
    fun a b => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, tensorMap_of,
        TensorProduct.map_tmul, equiv3_tensor, RingHom.comp_apply]
      rfl
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
  rw [this, RingHom.comp_apply, RingHom.comp_apply, dr_H, dr_Fq, map_add, map_add, map_mul,
    mapL_mapL, mapL_mapR, mapL_mapR, mapL_mapL, mapL_mapR]

/-- `R₁₃` in `((U ⊗ U) ⊗ U)⟦h⟧`. -/
theorem equiv3_r13 :
    tensorEquiv3 (map (TensorProduct.map ((TensorProduct.mk _ UU UU).flip 1) LinearMap.id) rMat) =
      gsum (expCoeff (1 / 16)) (ι1 H * ι3 H) * qexp (ι1 Fq * ι3 E) := by
  refine eval_rMat (tensorEquiv3.toLinearMap ∘ₗ
    map (TensorProduct.map ((TensorProduct.mk _ UU UU).flip 1) LinearMap.id)) ι1 ι3 commute_13
    fun a b => ?_
  rw [LinearMap.comp_apply, CompletedTensorProduct.map, LinearMap.restrictScalars_apply,
    AdicCompletion.map_of,
    TensorProduct.map_tmul, LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, tensorEquiv3_of, Completed.conv_apply, Completed.conv_apply, map_one,
    mul_one, mapL_mapL, mapR_eq]

/-- `R₂₃` in `((U ⊗ U) ⊗ U)⟦h⟧`. -/
theorem equiv3_r23 :
    tensorEquiv3 (map (TensorProduct.map (TensorProduct.mk _ UU UU 1) LinearMap.id) rMat) =
      gsum (expCoeff (1 / 16)) (ι2 H * ι3 H) * qexp (ι2 Fq * ι3 E) := by
  refine eval_rMat (tensorEquiv3.toLinearMap ∘ₗ
    map (TensorProduct.map (TensorProduct.mk _ UU UU 1) LinearMap.id)) ι2 ι3 commute_23
    fun a b => ?_
  rw [LinearMap.comp_apply, CompletedTensorProduct.map, LinearMap.restrictScalars_apply,
    AdicCompletion.map_of,
    TensorProduct.map_tmul, TensorProduct.mk_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, tensorEquiv3_of, Completed.conv_apply, Completed.conv_apply, map_one,
    one_mul, mapL_mapR, mapR_eq]

/-- `R₁₂` in `((U ⊗ U) ⊗ U)⟦h⟧`. -/
theorem equiv3_r12 :
    tensorEquiv3 (map ((TensorProduct.mk _ (UU ⊗[ℚ⟦X⟧] UU) UU).flip 1) rMat) =
      gsum (expCoeff (1 / 16)) (ι1 H * ι2 H) * qexp (ι1 Fq * ι2 E) := by
  refine eval_rMat (tensorEquiv3.toLinearMap ∘ₗ
    map ((TensorProduct.mk _ (UU ⊗[ℚ⟦X⟧] UU) UU).flip 1)) ι1 ι2 commute_12
    fun a b => ?_
  rw [LinearMap.comp_apply, CompletedTensorProduct.map, LinearMap.restrictScalars_apply,
    AdicCompletion.map_of,
    LinearMap.flip_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe, tensorEquiv3_of,
    Completed.conv_apply, Completed.conv_apply, map_one, mul_one, map_mul, mapL_mapL,
    mapL_mapR]

/-- `(id ⊗ Δ) R` in `((U ⊗ U) ⊗ U)⟦h⟧`. -/
theorem equiv3_comulRight : tensorEquiv3 (map (TensorProduct.assoc _ UU UU UU).symm.toLinearMap
      (tensorMap (ιc UU) D.comul rMat)) =
    gsum (expCoeff (1 / 16)) (ι1 H * (ι2 H + ι3 H)) *
      qexp (ι1 Fq * (ι2 E + ι2 K * ι3 E)) := by
  have := eval_rMat (tensorEquiv3.toLinearMap ∘ₗ
      map (TensorProduct.assoc _ UU UU UU).symm.toLinearMap ∘ₗ tensorMap (ιc UU) D.comul)
    ι1 ((PowerSeries.map m23.toRingHom).comp (dr D))
    (fun x y => map_commute _ _ commute_s1_m23 x _)
    fun a b => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, tensorMap_of,
        TensorProduct.map_tmul, equiv3_assoc_tensor, RingHom.comp_apply]
      rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at this
  rw [this, RingHom.comp_apply, RingHom.comp_apply, dr_H, dr_E, map_add, map_add, map_mul,
    m23_mapL, m23_mapR, m23_mapL, m23_mapL, m23_mapR]

end RMatTwo

open RMatTwo in
/-- `(Δ ⊗ id) R = R₁₃ R₂₃`. -/
theorem rMat_comul_left (D : DJHopf) : HexLeft D.comul rMat := by
  refine hexLeft_of (Completed.Approx.self U) (fun _ _ => rfl) D.comul rMat ?_
  rw [← tensorEquiv3_eq, equiv3_comulLeft, equiv3_r13, equiv3_r23]
  exact hex_left_alg

open RMatTwo in
/-- `(id ⊗ Δ) R = R₁₃ R₁₂`. -/
theorem rMat_comul_right (D : DJHopf) : HexRight D.comul rMat := by
  refine hexRight_of (Completed.Approx.self U) (fun _ _ => rfl) D.comul rMat ?_
  rw [← tensorEquiv3_eq, equiv3_comulRight, equiv3_r13, equiv3_r12]
  exact hex_right_alg

end UhSl2
