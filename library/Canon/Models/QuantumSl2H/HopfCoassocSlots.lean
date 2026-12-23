import Canon.Models.QuantumSl2H.HopfCoassocBase

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace HopfCoassoc

/-- Coefficientwise images of ring maps with commuting images commute. -/
theorem map_commute {B C₁ C₂ : Type*} [Ring B] [Ring C₁] [Ring C₂] (f : C₁ →+* B)
    (g : C₂ →+* B) (h : ∀ a b, Commute (f a) (g b)) (x : C₁⟦X⟧) (y : C₂⟦X⟧) :
    Commute (PowerSeries.map f x) (PowerSeries.map g y) := by
  change _ = _
  ext n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [coeff_map, Prod.fst_swap, Prod.snd_swap]
  exact (h _ _).eq

/-- `u ↦ (u ⊗ 1) ⊗ 1`. -/
def s1 : U →ₐ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] U :=
  (Algebra.TensorProduct.includeLeft : U ⊗[ℚ] U →ₐ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] U).comp
    Algebra.TensorProduct.includeLeft

/-- `u ↦ (1 ⊗ u) ⊗ 1`. -/
def s2 : U →ₐ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] U :=
  (Algebra.TensorProduct.includeLeft : U ⊗[ℚ] U →ₐ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] U).comp
    Algebra.TensorProduct.includeRight

/-- `u ↦ (1 ⊗ 1) ⊗ u`. -/
def s3 : U →ₐ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] U := Algebra.TensorProduct.includeRight

/-- The first slot `𝕌 → ((U ⊗ U) ⊗ U)⟦h⟧`, coefficientwise. -/
abbrev ι1 : UU →+* UU3 := PowerSeries.map s1.toRingHom

/-- The second slot. -/
abbrev ι2 : UU →+* UU3 := PowerSeries.map s2.toRingHom

/-- The third slot. -/
abbrev ι3 : UU →+* UU3 := PowerSeries.map s3.toRingHom

theorem commute_s12 (a b : U) : Commute (s1 a) (s2 b) := by
  change _ = _
  simp [s1, s2, Algebra.TensorProduct.tmul_mul_tmul]

theorem commute_s13 (a b : U) : Commute (s1 a) (s3 b) := by
  change _ = _
  simp [s1, s3, Algebra.TensorProduct.tmul_mul_tmul]

theorem commute_s23 (a b : U) : Commute (s2 a) (s3 b) := by
  change _ = _
  simp [s2, s3, Algebra.TensorProduct.tmul_mul_tmul]

theorem mapL_mapL (x : UU) : Completed.mapL (U ⊗[ℚ] U) U (Completed.mapL U U x) = ι1 x := by
  ext n
  simp [s1]

theorem mapL_mapR (x : UU) : Completed.mapL (U ⊗[ℚ] U) U (Completed.mapR U U x) = ι2 x := by
  ext n
  simp [s2]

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

theorem tensorMap_of {M N P Q : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N]
    [Module ℚ⟦X⟧ N] [AddCommGroup P] [Module ℚ⟦X⟧ P] [AddCommGroup Q] [Module ℚ⟦X⟧ Q]
    (f : M →ₗ[ℚ⟦X⟧] AdicCompletion 𝔥 P) (g : N →ₗ[ℚ⟦X⟧] AdicCompletion 𝔥 Q)
    (m : M ⊗[ℚ⟦X⟧] N) : tensorMap f g (ιc _ m) = tensor P Q (TensorProduct.map f g m) := by
  have := AdicCompletion.isAdicComplete (M := P ⊗[ℚ⟦X⟧] Q)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries ℚ))
  exact AdicCompletion.ofLinearEquiv_symm_of 𝔥 _

/-- `tensorEquiv3 (z ⊗̂ b) = (z ⊗ 1) · ι₃ b`. -/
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

/-- `tensorEquiv3 (assoc⁻¹ (a ⊗̂ z)) = ι₁ a · m₂₃(z)`. -/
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
          mapL_mapL, mapL_mapR, m23_mapL, m23_mapR, mul_assoc]
        rfl
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add, hx, hy, mul_add]
  exact LinearMap.congr_fun this z

end HopfCoassoc

end UhSl2
