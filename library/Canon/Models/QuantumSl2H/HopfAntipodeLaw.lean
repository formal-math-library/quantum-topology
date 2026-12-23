import Canon.Models.QuantumSl2H.HopfAntipodeGen

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace HopfAux

/-- `𝕌 ⊗ 𝕌`. -/
abbrev T2 : Type := UU ⊗[ℚ⟦X⟧] UU

theorem comul_mul' (x y : UU) : comul (x * y) = completedMul T2 (comul x) (comul y) :=
  comul_mul x y

/-- `a ⊗ b ↦ S(a) z b`. -/
def rhoL (z : UU) : T2 →ₗ[ℚ⟦X⟧] UU :=
  LinearMap.mul' ℚ⟦X⟧ UU ∘ₗ
    TensorProduct.map (LinearMap.mulRight ℚ⟦X⟧ z ∘ₗ antipode) LinearMap.id

theorem rhoL_tmul (z a b : UU) : rhoL z (a ⊗ₜ b) = antipode a * z * b := by
  simp [rhoL]

theorem rhoL_add (z z' : UU) (t : T2) : rhoL (z + z') t = rhoL z t + rhoL z' t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [rhoL_tmul, mul_add, add_mul]
  | add s t hs ht => simp only [map_add, hs, ht]; abel

theorem rhoL_smul (c : ℚ⟦X⟧) (z : UU) (t : T2) : rhoL (c • z) t = c • rhoL z t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [rhoL_tmul, mul_smul_comm, smul_mul_assoc]
  | add s t hs ht => simp only [map_add, hs, ht, smul_add]

/-- `z ↦ rhoL z t`. -/
def rhoLz (t : T2) : UU →ₗ[ℚ⟦X⟧] UU where
  toFun z := rhoL z t
  map_add' z z' := rhoL_add z z' t
  map_smul' c z := rhoL_smul c z t

theorem rhoL_mul (z : UU) (s t : T2) : rhoL z (s * t) = rhoL (rhoL z s) t := by
  induction s using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero]; exact (map_zero (rhoLz t)).symm
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, rhoL_tmul, rhoL_tmul, rhoL_tmul, antipode_mul]
      noncomm_ring
    | add t t' ht ht' => rw [mul_add, map_add, map_add, ht, ht']
  | add s s' hs hs' => rw [add_mul, map_add, hs, hs', map_add, rhoL_add]

/-- `ad_z : 𝕌 ⊗̂ 𝕌 → 𝕌`, the continuous extension of `a ⊗ b ↦ S(a) z b`. -/
def adL (z : UU) : AdicCompletion 𝔥 T2 →ₗ[ℚ⟦X⟧] UU :=
  (AdicCompletion.ofLinearEquiv 𝔥 UU).symm.toLinearMap ∘ₗ map (rhoL z)

theorem adL_of (z : UU) (t : T2) : adL z (ιc _ t) = rhoL z t := by
  simp only [adL, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, cmap_of,
    AdicCompletion.ofLinearEquiv_symm_of]

theorem adL_add (z z' : UU) (P : AdicCompletion 𝔥 T2) :
    adL (z + z') P = adL z P + adL z' P := by
  have h : adL (z + z') = adL z + adL z' :=
    Completed.linearMap_ext_of (B := U) fun t => by
      rw [LinearMap.add_apply, adL_of, adL_of, adL_of, rhoL_add]
  rw [h, LinearMap.add_apply]

theorem adL_smul (c : ℚ⟦X⟧) (z : UU) (P : AdicCompletion 𝔥 T2) :
    adL (c • z) P = c • adL z P := by
  have h : adL (c • z) = c • adL z :=
    Completed.linearMap_ext_of (B := U) fun t => by
      rw [LinearMap.smul_apply, adL_of, adL_of, rhoL_smul]
  rw [h, LinearMap.smul_apply]

theorem adL_mul_of (z : UU) (P : AdicCompletion 𝔥 T2) (t : T2) :
    adL z (completedMul T2 P (ιc _ t)) = rhoL (adL z P) t := by
  have h : adL z ∘ₗ (completedMul T2).flip (ιc _ t) = rhoLz t ∘ₗ adL z :=
    Completed.linearMap_ext_of (B := U) fun s => by
      change adL z (completedMul T2 (ιc _ s) (ιc _ t)) = rhoL (adL z (ιc _ s)) t
      rw [Completed.completedMul_of, adL_of, adL_of, rhoL_mul]
  exact LinearMap.congr_fun h P

/-- `ad_z(PQ) = ad_{ad_z(P)}(Q)`. -/
theorem adL_mul (z : UU) (P Q : AdicCompletion 𝔥 T2) :
    adL z (completedMul T2 P Q) = adL (adL z P) Q := by
  have h : adL z ∘ₗ completedMul T2 P = adL (adL z P) :=
    Completed.linearMap_ext_of (B := U) fun t => by
      change adL z (completedMul T2 P (ιc _ t)) = _
      rw [adL_mul_of, adL_of]
  exact LinearMap.congr_fun h Q

theorem mul_tensorMap_of (a b : UU) :
    map (LinearMap.mul' _ UU) (tensorMap (ιc UU ∘ₗ antipode) (ιc UU) (ιc _ (a ⊗ₜ b))) =
      ιc UU (antipode a * b) := by
  rw [tensorMap, extend]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [cmap_of, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
    Completed.tensor_of_tmul_of, AdicCompletion.ofLinearEquiv_symm_of, cmap_of,
    LinearMap.mul'_apply]

theorem antipodeL_eq (x : UU) :
    map (LinearMap.mul' _ UU) (tensorMap (ιc UU ∘ₗ antipode) (ιc UU) (comul x)) =
      ιc UU (adL 1 (comul x)) := by
  let F : AdicCompletion 𝔥 T2 →ₗ[ℚ⟦X⟧] UU :=
    (AdicCompletion.ofLinearEquiv 𝔥 UU).symm.toLinearMap ∘ₗ
      map (LinearMap.mul' _ UU) ∘ₗ tensorMap (ιc UU ∘ₗ antipode) (ιc UU)
  have hF : F = adL 1 := by
    refine Completed.linearMap_ext_of (B := U) fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      change (AdicCompletion.ofLinearEquiv 𝔥 UU).symm (map (LinearMap.mul' _ UU)
        (tensorMap (ιc UU ∘ₗ antipode) (ιc UU) (ιc _ (a ⊗ₜ b)))) = adL 1 (ιc _ (a ⊗ₜ b))
      rw [mul_tensorMap_of, AdicCompletion.ofLinearEquiv_symm_of, adL_of, rhoL_tmul, mul_one]
    | add s t hs ht => simp only [map_add, hs, ht]
  apply (AdicCompletion.ofLinearEquiv 𝔥 UU).symm.injective
  rw [AdicCompletion.ofLinearEquiv_symm_of]
  change F (comul x) = _
  rw [hF]

/-- `Λ(x) = ad_1(Δx) - ε(x)`. -/
def lawL : UU →ₗ[ℚ⟦X⟧] UU :=
  adL 1 ∘ₗ comul - Algebra.linearMap ℚ⟦X⟧ UU ∘ₗ counit.toLinearMap

theorem lawL_apply (x : UU) :
    lawL x = adL 1 (comul x) - algebraMap ℚ⟦X⟧ UU (counit x) := rfl

theorem lawL_mul (a b : UU) : lawL (a * b) = adL (lawL a) (comul b) + counit a • lawL b := by
  have ha : adL 1 (comul a) = lawL a + counit a • (1 : UU) := by
    rw [lawL_apply, Algebra.algebraMap_eq_smul_one]; abel
  rw [lawL_apply, comul_mul', adL_mul, ha, adL_add, adL_smul,
    show lawL b = adL 1 (comul b) - algebraMap ℚ⟦X⟧ UU (counit b) from rfl, smul_sub,
    Algebra.smul_def (counit a) (algebraMap _ _ (counit b)), map_mul counit,
    map_mul (algebraMap ℚ⟦X⟧ UU)]
  abel

theorem lawL_mem (N : ℕ) (a b : UU) (ha : lawL a ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU))
    (hb : lawL b ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU)) :
    lawL (a * b) ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU) := by
  rw [lawL_mul]
  refine add_mem ?_ (Submodule.smul_mem _ _ hb)
  obtain ⟨y, hy⟩ := Deform.mem_pow_smul_top.mp ha
  rw [← hy, adL_smul]
  exact Deform.mem_pow_smul_top.mpr ⟨_, rfl⟩

theorem lawL_eq_zero : lawL = 0 := by
  obtain ⟨hH, hE, hF⟩ := antipode_gen
  obtain ⟨cE, cF, cH⟩ := counit_gen
  refine lin_eq_zero lawL lawL_mem ?_ ?_ ?_ ?_
  · rw [lawL_apply, comul_one, adL_of, rhoL_tmul, antipode_one, map_one, map_one]; simp
  · rw [lawL_apply, comul_E, adL_of, map_add, rhoL_tmul, rhoL_tmul, hE, antipode_K, cE,
      map_zero]; noncomm_ring
  · rw [lawL_apply, comul_Fq, adL_of, map_add, rhoL_tmul, rhoL_tmul, hF, antipode_one, cF,
      map_zero]
    simp only [mul_one, one_mul, neg_mul, mul_assoc, K_mul_Kinv, sub_zero]
    abel
  · rw [lawL_apply, comul_H, adL_of, prim, map_add, rhoL_tmul, rhoL_tmul, hH, antipode_one, cH,
      map_zero]; noncomm_ring

/-- `a ⊗ b ↦ a z S(b)`. -/
def rhoR (z : UU) : T2 →ₗ[ℚ⟦X⟧] UU :=
  LinearMap.mul' ℚ⟦X⟧ UU ∘ₗ
    TensorProduct.map LinearMap.id (LinearMap.mulLeft ℚ⟦X⟧ z ∘ₗ antipode)

theorem rhoR_tmul (z a b : UU) : rhoR z (a ⊗ₜ b) = a * (z * antipode b) := by
  simp [rhoR]

theorem rhoR_add (z z' : UU) (t : T2) : rhoR (z + z') t = rhoR z t + rhoR z' t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [rhoR_tmul, mul_add, add_mul]
  | add s t hs ht => simp only [map_add, hs, ht]; abel

theorem rhoR_smul (c : ℚ⟦X⟧) (z : UU) (t : T2) : rhoR (c • z) t = c • rhoR z t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [rhoR_tmul, mul_smul_comm, smul_mul_assoc]
  | add s t hs ht => simp only [map_add, hs, ht, smul_add]

/-- `z ↦ rhoR z t`. -/
def rhoRz (t : T2) : UU →ₗ[ℚ⟦X⟧] UU where
  toFun z := rhoR z t
  map_add' z z' := rhoR_add z z' t
  map_smul' c z := rhoR_smul c z t

theorem rhoR_mul (z : UU) (s t : T2) : rhoR z (s * t) = rhoR (rhoR z t) s := by
  induction t using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero]; exact (map_zero (rhoRz s)).symm
  | tmul c d =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, rhoR_tmul, rhoR_tmul, rhoR_tmul, antipode_mul]
      noncomm_ring
    | add s s' hs hs' => rw [add_mul, map_add, map_add, hs, hs']
  | add t t' ht ht' => rw [mul_add, map_add, ht, ht', map_add, rhoR_add]

/-- `ad'_z : 𝕌 ⊗̂ 𝕌 → 𝕌`, the continuous extension of `a ⊗ b ↦ a z S(b)`. -/
def adR (z : UU) : AdicCompletion 𝔥 T2 →ₗ[ℚ⟦X⟧] UU :=
  (AdicCompletion.ofLinearEquiv 𝔥 UU).symm.toLinearMap ∘ₗ map (rhoR z)

theorem adR_of (z : UU) (t : T2) : adR z (ιc _ t) = rhoR z t := by
  simp only [adR, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, cmap_of,
    AdicCompletion.ofLinearEquiv_symm_of]

theorem adR_add (z z' : UU) (P : AdicCompletion 𝔥 T2) :
    adR (z + z') P = adR z P + adR z' P := by
  have h : adR (z + z') = adR z + adR z' :=
    Completed.linearMap_ext_of (B := U) fun t => by
      rw [LinearMap.add_apply, adR_of, adR_of, adR_of, rhoR_add]
  rw [h, LinearMap.add_apply]

theorem adR_smul (c : ℚ⟦X⟧) (z : UU) (P : AdicCompletion 𝔥 T2) :
    adR (c • z) P = c • adR z P := by
  have h : adR (c • z) = c • adR z :=
    Completed.linearMap_ext_of (B := U) fun t => by
      rw [LinearMap.smul_apply, adR_of, adR_of, rhoR_smul]
  rw [h, LinearMap.smul_apply]

theorem adR_of_mul (z : UU) (s : T2) (Q : AdicCompletion 𝔥 T2) :
    adR z (completedMul T2 (ιc _ s) Q) = rhoR (adR z Q) s := by
  have h : adR z ∘ₗ completedMul T2 (ιc _ s) = rhoRz s ∘ₗ adR z :=
    Completed.linearMap_ext_of (B := U) fun t => by
      change adR z (completedMul T2 (ιc _ s) (ιc _ t)) = rhoR (adR z (ιc _ t)) s
      rw [Completed.completedMul_of, adR_of, adR_of, rhoR_mul]
  exact LinearMap.congr_fun h Q

/-- `ad'_z(PQ) = ad'_{ad'_z(Q)}(P)`. -/
theorem adR_mul (z : UU) (P Q : AdicCompletion 𝔥 T2) :
    adR z (completedMul T2 P Q) = adR (adR z Q) P := by
  have h : adR z ∘ₗ (completedMul T2).flip Q = adR (adR z Q) :=
    Completed.linearMap_ext_of (B := U) fun s => by
      change adR z (completedMul T2 (ιc _ s) Q) = _
      rw [adR_of_mul, adR_of]
  exact LinearMap.congr_fun h P

theorem mul_tensorMap_of' (a b : UU) :
    map (LinearMap.mul' _ UU) (tensorMap (ιc UU) (ιc UU ∘ₗ antipode) (ιc _ (a ⊗ₜ b))) =
      ιc UU (a * antipode b) := by
  rw [tensorMap, extend]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [cmap_of, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
    Completed.tensor_of_tmul_of, AdicCompletion.ofLinearEquiv_symm_of, cmap_of,
    LinearMap.mul'_apply]

theorem antipodeR_eq (x : UU) :
    map (LinearMap.mul' _ UU) (tensorMap (ιc UU) (ιc UU ∘ₗ antipode) (comul x)) =
      ιc UU (adR 1 (comul x)) := by
  let F : AdicCompletion 𝔥 T2 →ₗ[ℚ⟦X⟧] UU :=
    (AdicCompletion.ofLinearEquiv 𝔥 UU).symm.toLinearMap ∘ₗ
      map (LinearMap.mul' _ UU) ∘ₗ tensorMap (ιc UU) (ιc UU ∘ₗ antipode)
  have hF : F = adR 1 := by
    refine Completed.linearMap_ext_of (B := U) fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      change (AdicCompletion.ofLinearEquiv 𝔥 UU).symm (map (LinearMap.mul' _ UU)
        (tensorMap (ιc UU) (ιc UU ∘ₗ antipode) (ιc _ (a ⊗ₜ b)))) = adR 1 (ιc _ (a ⊗ₜ b))
      rw [mul_tensorMap_of', AdicCompletion.ofLinearEquiv_symm_of, adR_of, rhoR_tmul, one_mul]
    | add s t hs ht => simp only [map_add, hs, ht]
  apply (AdicCompletion.ofLinearEquiv 𝔥 UU).symm.injective
  rw [AdicCompletion.ofLinearEquiv_symm_of]
  change F (comul x) = _
  rw [hF]

/-- `Λ'(x) = ad'_1(Δx) - ε(x)`. -/
def lawR : UU →ₗ[ℚ⟦X⟧] UU :=
  adR 1 ∘ₗ comul - Algebra.linearMap ℚ⟦X⟧ UU ∘ₗ counit.toLinearMap

theorem lawR_apply (x : UU) :
    lawR x = adR 1 (comul x) - algebraMap ℚ⟦X⟧ UU (counit x) := rfl

theorem lawR_mul (a b : UU) : lawR (a * b) = adR (lawR b) (comul a) + counit b • lawR a := by
  have hb : adR 1 (comul b) = lawR b + counit b • (1 : UU) := by
    rw [lawR_apply, Algebra.algebraMap_eq_smul_one]; abel
  rw [lawR_apply, comul_mul', adR_mul, hb, adR_add, adR_smul,
    show lawR a = adR 1 (comul a) - algebraMap ℚ⟦X⟧ UU (counit a) from rfl, smul_sub,
    Algebra.smul_def (counit b) (algebraMap _ _ (counit a)), map_mul counit,
    mul_comm (counit a), map_mul (algebraMap ℚ⟦X⟧ UU)]
  abel

theorem lawR_mem (N : ℕ) (a b : UU) (ha : lawR a ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU))
    (hb : lawR b ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU)) :
    lawR (a * b) ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU) := by
  rw [lawR_mul]
  refine add_mem ?_ (Submodule.smul_mem _ _ ha)
  obtain ⟨y, hy⟩ := Deform.mem_pow_smul_top.mp hb
  rw [← hy, adR_smul]
  exact Deform.mem_pow_smul_top.mpr ⟨_, rfl⟩

theorem lawR_eq_zero : lawR = 0 := by
  obtain ⟨hH, hE, hF⟩ := antipode_gen
  obtain ⟨cE, cF, cH⟩ := counit_gen
  refine lin_eq_zero lawR lawR_mem ?_ ?_ ?_ ?_
  · rw [lawR_apply, comul_one, adR_of, rhoR_tmul, antipode_one, map_one, map_one]; simp
  · rw [lawR_apply, comul_E, adR_of, map_add, rhoR_tmul, rhoR_tmul, hE, antipode_one, cE,
      map_zero]
    simp only [one_mul, mul_one, mul_neg, sub_zero, ← mul_assoc, K_mul_Kinv]
    abel
  · rw [lawR_apply, comul_Fq, adR_of, map_add, rhoR_tmul, rhoR_tmul, hF, antipode_Kinv, cF,
      map_zero]; noncomm_ring
  · rw [lawR_apply, comul_H, adR_of, prim, map_add, rhoR_tmul, rhoR_tmul, hH, antipode_one, cH,
      map_zero]; noncomm_ring

end HopfAux

open HopfAux

/-- `μ(S ⊗̂ id)Δ = ηε`. -/
theorem antipode_left (x : UU) :
    map (LinearMap.mul' _ UU) (tensorMap (ιc UU ∘ₗ antipode) (ιc UU) (comul x)) =
      ιc UU (algebraMap _ UU (counit x)) := by
  rw [antipodeL_eq]
  congr 1
  have h := LinearMap.congr_fun lawL_eq_zero x
  rw [lawL_apply, LinearMap.zero_apply, sub_eq_zero] at h
  exact h

/-- `μ(id ⊗̂ S)Δ = ηε`. -/
theorem antipode_right (x : UU) :
    map (LinearMap.mul' _ UU) (tensorMap (ιc UU) (ιc UU ∘ₗ antipode) (comul x)) =
      ιc UU (algebraMap _ UU (counit x)) := by
  rw [antipodeR_eq]
  congr 1
  have h := LinearMap.congr_fun lawR_eq_zero x
  rw [lawR_apply, LinearMap.zero_apply, sub_eq_zero] at h
  exact h

end UhSl2
