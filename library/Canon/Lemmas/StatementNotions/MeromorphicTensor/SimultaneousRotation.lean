/-
The Drinfeld tensor products and a simultaneous rotation of both factors.
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.Analysis.RationalSeriesScale
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopTensor
import Canon.StatementNotions.ShiftAutomorphism

/-!
# Rotated modules and simultaneous rotations of a Drinfeld tensor product

On the rotated module `W(α)` the generators of degree `n` act as on `W`, times `α ^ n`, and its
poles are those of `W` times `α`.  Rotating both factors of a deformed Drinfeld tensor product
rotates the product: `V(α) ⊗_ζ W(α) = (V ⊗_ζ W)(α)`.

## Main results

* `StatementNotions.MeromorphicTensor.poleSet_rotatedModule`
* `StatementNotions.MeromorphicTensor.isDrinfeldTensor_rotatedModule`
-/

noncomputable section

open Filter Topology Finset TensorProduct
open scoped ModuleCat Pointwise

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.GTL

section Series

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {a : ℂ}

/-- The value of a series with a geometric factor. -/
theorem value_pow_smul (ha : a ≠ 0) (c : ℕ → M) (w : ℂ) :
    RationalSeries.value (fun r => a ^ r • c r) (a * w) = a⁻¹ • RationalSeries.value c w := by
  rw [← RationalSeries.value_scale ha c w,
    show (fun r => a ^ r • c r) =
      fun r => (a⁻¹ • LinearMap.id : M →ₗ[ℂ] M) (a ^ (r + 1) • c r) by
      funext r
      simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_smul]
      rw [pow_succ', inv_mul_cancel_left₀ ha]]
  exact value_map (L := a⁻¹ • LinearMap.id) (smul_right_injective M (inv_ne_zero ha)) _ _

/-- The poles of a series with a geometric factor. -/
theorem poles_pow_smul (ha : a ≠ 0) (c : ℕ → M) :
    RationalSeries.poles (fun r => a ^ r • c r) = a • RationalSeries.poles c := by
  have hcomp : ∀ (d : ℕ → M) (b : ℂ) (g : Polynomial ℂ),
      evalSeq (fun r => b ^ r • d r) g = evalSeq d (g.comp (Polynomial.C b * Polynomial.X)) := by
    intro d b g
    induction g using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.add_comp, map_add, hp, hq]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, Polynomial.smul_comp,
        Polynomial.X_pow_comp, mul_pow, ← map_pow, ← Polynomial.smul_eq_C_mul]
      simp only [map_smul, evalSeq_X_pow]
  have hgen : ∀ (d : ℕ → M) {b : ℂ}, b ≠ 0 → ∀ {g : Polynomial ℂ},
      LinearRecurrence.IsGeneratingPoly g (fun r => b ^ r • d r) →
        LinearRecurrence.IsGeneratingPoly (g.comp (Polynomial.C b * Polynomial.X)) d := by
    intro d b hb g hg
    refine isGeneratingPoly_iff.2 fun k => ?_
    have := isGeneratingPoly_iff.1 hg (k.comp (Polynomial.C b⁻¹ * Polynomial.X))
    rwa [hcomp, Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one,
      one_mul, Polynomial.comp_X] at this
  have hc : c = fun r => a⁻¹ ^ r • a ^ r • c r := by
    funext r; rw [smul_smul, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_smul]
  refine Set.ext fun z => ⟨fun hz => ⟨a⁻¹ * z, fun g hg => ?_, mul_inv_cancel_left₀ ha z⟩, ?_⟩
  · rw [hc] at hg
    simpa [Polynomial.eval_comp] using hz _ (hgen _ (inv_ne_zero ha) hg)
  · rintro ⟨w, hw, rfl⟩ g hg
    simpa [Polynomial.eval_comp] using hw _ (hgen c ha hg)

/-- The inverse of a series whose coefficients are multiplied by the powers of a number. -/
theorem inverse_mk_pow_smul {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (Φ : A ≃ₐ[ℂ] B) (a : ℂ) {S : PowerSeries A} (hS : IsUnit S) :
    Ring.inverse (PowerSeries.mk fun n => a ^ n • Φ (PowerSeries.coeff n S)) =
      PowerSeries.mk fun n => a ^ n • Φ (PowerSeries.coeff n (Ring.inverse S)) := by
  have h : ∀ {T T' : PowerSeries A}, T * T' = 1 →
      (PowerSeries.mk fun n => a ^ n • Φ (PowerSeries.coeff n T)) *
        (PowerSeries.mk fun n => a ^ n • Φ (PowerSeries.coeff n T')) = 1 := fun {T T'} hT => by
    ext n : 1
    have h1 : ∀ p ∈ antidiagonal n, PowerSeries.coeff p.1
          (PowerSeries.mk fun n => a ^ n • Φ (PowerSeries.coeff n T)) * PowerSeries.coeff p.2
          (PowerSeries.mk fun n => a ^ n • Φ (PowerSeries.coeff n T')) =
        a ^ n • Φ (PowerSeries.coeff p.1 T * PowerSeries.coeff p.2 T') := fun p hp => by
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, smul_mul_smul_comm, ← pow_add,
        mem_antidiagonal.1 hp, map_mul]
    rw [PowerSeries.coeff_mul, sum_congr rfl h1, ← smul_sum, ← map_sum, ← PowerSeries.coeff_mul, hT,
      PowerSeries.coeff_one, PowerSeries.coeff_one]
    split_ifs with hn <;> simp [hn]
  exact Ring.inverse_unit
    ⟨_, _, h (Ring.mul_inverse_cancel _ hS), h (Ring.inverse_mul_cancel _ hS)⟩

/-- A circle integral in a rotated variable. -/
theorem circleIntegral_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E)
    (a p : ℂ) (ε : ℝ) :
    (∮ z in C(a * p, ‖a‖ * ε), f z) = a • ∮ z in C(p, ε), f (a * z) := by
  have h : ∀ t : ℝ, circleMap (a * p) (‖a‖ * ε) (t + Complex.arg a) = a * circleMap p ε t :=
    fun t => by
      simp only [circleMap, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
      linear_combination (ε : ℂ) * Complex.exp (t * Complex.I) * Complex.norm_mul_exp_arg_mul_I a
  have hd : ∀ t : ℝ, deriv (circleMap (a * p) (‖a‖ * ε)) (t + Complex.arg a) =
      a * deriv (circleMap p ε) t := fun t => by
    simp only [deriv_circleMap, circleMap, zero_add, Complex.ofReal_mul,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    linear_combination (ε : ℂ) * Complex.exp (t * Complex.I) * Complex.I *
      Complex.norm_mul_exp_arg_mul_I a
  set F := fun t : ℝ => deriv (circleMap (a * p) (‖a‖ * ε)) t •
    f (circleMap (a * p) (‖a‖ * ε) t)
  have hF : Function.Periodic F (2 * Real.pi) := fun t => by
    simp only [F, deriv_circleMap, (periodic_circleMap _ _) t]
  calc (∮ z in C(a * p, ‖a‖ * ε), f z) = ∫ t in (0 : ℝ)..2 * Real.pi, F t := rfl
    _ = ∫ t in (Complex.arg a)..(Complex.arg a + 2 * Real.pi), F t := by
      simpa using hF.intervalIntegral_add_eq 0 (Complex.arg a)
    _ = ∫ t in (0 : ℝ)..2 * Real.pi, F (t + Complex.arg a) := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm]
    _ = a • ∫ t in (0 : ℝ)..2 * Real.pi, deriv (circleMap p ε) t • f (a * circleMap p ε t) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [F, h, hd, mul_smul]

/-- What holds on small circles holds on small circles with a scaled radius. -/
theorem eventually_norm_mul (ha : a ≠ 0) {p : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ δ, ε = ‖a‖ * δ ∧ p δ := by
  have hn : 0 < ‖a‖⁻¹ := inv_pos.2 (norm_pos_iff.2 ha)
  have ht : Tendsto (fun ε : ℝ => ‖a‖⁻¹ * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((tendsto_id (α := ℝ) (x := 𝓝 (0 : ℝ))).const_mul ‖a‖⁻¹).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact Set.mem_Ioi.2 (mul_pos hn hε)
  exact (ht.eventually h).mono fun ε hε =>
    ⟨_, (mul_inv_cancel_left₀ (norm_ne_zero_iff.2 ha) ε).symm, hε⟩

end Series

open QuantumGroup.QuantumAffine

universe v

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- A rotation multiplies a homogeneous element by the power of its degree. -/
theorem affineRotation_mk {α : ℂˣ} {d : ℤ} {w : FreeAlgebra ℂ (Gen I)}
    (hw : w ∈ homogeneous C q α d) :
    (affineRotation C q α).1 (mk C q w) = ((α ^ d : ℂˣ) : ℂ) • mk C q w :=
  (lift_mk _ _ _).trans hw

variable (α : ℂˣ)

/-- The rotation of `x^±_{i,k}`. -/
theorem affineRotation_x (s : ℤˣ) (i : I) (k : ℤ) :
    (affineRotation C q α).1 (x C q s i k) = ((α ^ k : ℂˣ) : ℂ) • x C q s i k :=
  affineRotation_mk (freeX_mem s i k)

/-- The rotation of `φ^±_{i,n}`. -/
theorem affineRotation_phi (s : ℤˣ) (i : I) (n : ℤ) :
    (affineRotation C q α).1 (phi C q s i n) = ((α ^ n : ℂˣ) : ℂ) • phi C q s i n :=
  affineRotation_mk (freePhi_mem s i n)

/-- The rotations fix the central element. -/
theorem affineRotation_cHalf (s : ℤˣ) : (affineRotation C q α).1 (cHalf C q s) = cHalf C q s :=
  (affineRotation_mk (freeC_mem s)).trans (by simp [cHalf])

section Module

variable (V : ModuleCat.{v} (QuantumAffine C q))

/-- The identity of the space of a loop module, as a map to the rotated module. -/
def rotateEquiv : V ≃ₗ[ℂ] (rotatedModule C q α).obj V where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c v := by
    change algebraMap ℂ (QuantumAffine C q) c • v =
      (affineRotation C q α).1 (algebraMap ℂ (QuantumAffine C q) c) • v
    rw [AlgEquiv.commutes]

/-- The action of `φ^±_{i,n}` on the rotated module. -/
theorem phi_smul_rotateEquiv (s : ℤˣ) (i : I) (n : ℤ) (v : V) :
    phi C q s i n • rotateEquiv α V v = (α : ℂ) ^ n • rotateEquiv α V (phi C q s i n • v) := by
  change rotateEquiv α V ((affineRotation C q α).1 (phi C q s i n) • v) = _
  rw [affineRotation_phi, smul_assoc, map_smul, Units.val_zpow_eq_zpow_val]

/-- The action of `x^±_{i,k}` on the rotated module. -/
theorem x_smul_rotateEquiv (s : ℤˣ) (i : I) (k : ℤ) (v : V) :
    x C q s i k • rotateEquiv α V v = (α : ℂ) ^ k • rotateEquiv α V (x C q s i k • v) := by
  change rotateEquiv α V ((affineRotation C q α).1 (x C q s i k) • v) = _
  rw [affineRotation_x, smul_assoc, map_smul, Units.val_zpow_eq_zpow_val]

variable {V} in
/-- The central element acts as `1` on the rotated module if it does on the module. -/
theorem cHalf_smul_rotatedModule (h : ∀ v : V, cHalf C q 1 • v = v)
    (v : (rotatedModule C q α).obj V) : cHalf C q 1 • v = v := by
  change (affineRotation C q α).1 (cHalf C q 1) • (show V from v) = v
  rw [affineRotation_cHalf]
  exact h v

/-- The operators `φ^±_{i,±n}` on the rotated module. -/
theorem phiOp_rotatedModule (s : ℤˣ) (i : I) (n : ℕ) :
    phiOp C q ((rotatedModule C q α).obj V) s i n =
      (α : ℂ) ^ ((s : ℤ) * n) • (rotateEquiv α V).conjAlgEquiv ℂ (phiOp C q V s i n) :=
  LinearMap.ext fun v => phi_smul_rotateEquiv α V s i _ v

/-- The operators `x^±_{i,r}` on the rotated module. -/
theorem xModeOp_rotatedModule (s : ℤˣ) (i : I) :
    xModeOp C q ((rotatedModule C q α).obj V) s i =
      fun r => (α : ℂ) ^ r • (rotateEquiv α V).conjAlgEquiv ℂ (xModeOp C q V s i r) :=
  funext fun r => LinearMap.ext fun v =>
    (x_smul_rotateEquiv α V s i r v).trans (by rw [zpow_natCast]; rfl)

/-- The function `Ψ_i` of the rotated module. -/
theorem psiField_rotatedModule (i : I) (z : ℂ) :
    psiField C q ((rotatedModule C q α).obj V) i ((α : ℂ) * z) =
      (rotateEquiv α V).conjAlgEquiv ℂ (psiField C q V i z) := by
  have h1 : ∀ n : ℕ, (α : ℂ) ^ (((1 : ℤˣ) : ℤ) * n) = (α : ℂ) ^ n := fun n => by simp
  simp only [psiField, phiOp_rotatedModule, h1, pow_zero, one_smul]
  rw [RationalSeries.value_scale α.ne_zero, map_add]
  exact congrArg _ (value_map (L := ((rotateEquiv α V).conjAlgEquiv ℂ).toLinearMap)
    ((rotateEquiv α V).conjAlgEquiv ℂ).injective _ z)

/-- The values of the currents of the rotated module. -/
theorem value_xModeOp_rotatedModule (s : ℤˣ) (i : I) (z : ℂ) :
    RationalSeries.value (xModeOp C q ((rotatedModule C q α).obj V) s i) ((α : ℂ) * z) =
      (α : ℂ)⁻¹ •
        (rotateEquiv α V).conjAlgEquiv ℂ (RationalSeries.value (xModeOp C q V s i) z) := by
  rw [xModeOp_rotatedModule, value_pow_smul α.ne_zero]
  exact congrArg _ (value_map (L := ((rotateEquiv α V).conjAlgEquiv ℂ).toLinearMap)
    ((rotateEquiv α V).conjAlgEquiv ℂ).injective _ z)

/-- The poles of the currents of the rotated module. -/
theorem poles_xModeOp_rotatedModule (s : ℤˣ) (i : I) :
    RationalSeries.poles (xModeOp C q ((rotatedModule C q α).obj V) s i) =
      (α : ℂ) • RationalSeries.poles (xModeOp C q V s i) := by
  rw [xModeOp_rotatedModule, poles_pow_smul α.ne_zero]
  exact congrArg _ (poles_map (L := ((rotateEquiv α V).conjAlgEquiv ℂ).toLinearMap)
    ((rotateEquiv α V).conjAlgEquiv ℂ).injective _)

/-- **The poles of the rotated module.** -/
theorem poleSet_rotatedModule :
    poleSet C q ((rotatedModule C q α).obj V) = (α : ℂ) • poleSet C q V := by
  set Φ := (rotateEquiv α V).conjAlgEquiv ℂ
  have h1 : ∀ n : ℕ, (α : ℂ) ^ (((1 : ℤˣ) : ℤ) * n) = (α : ℂ) ^ n := fun n => by simp
  have hp : ∀ c : ℕ → Module.End ℂ V, RationalSeries.poles
      (fun r => (α : ℂ) ^ (r + 1) • Φ (c r)) = (α : ℂ) • RationalSeries.poles c := fun c => by
    simp only [pow_succ', mul_smul]
    rw [RationalSeries.poles_const_smul α.ne_zero, poles_pow_smul α.ne_zero]
    exact congrArg _ (poles_map (L := Φ.toLinearMap) Φ.injective c)
  have hinv : ∀ i, Ring.inverse (PowerSeries.mk (phiOp C q ((rotatedModule C q α).obj V) 1 i)) =
      PowerSeries.mk fun n => (α : ℂ) ^ n • Φ (PowerSeries.coeff n
        (Ring.inverse (PowerSeries.mk (phiOp C q V 1 i)))) := fun i => by
    rw [← inverse_mk_pow_smul]
    · congr 1
      ext n : 1
      simp [phiOp_rotatedModule, Φ]
    · set u := Units.map ((Algebra.lsmul ℂ ℂ V : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V) :
        QuantumAffine C q →* Module.End ℂ V) (kUnit C q i)
      have hu : PowerSeries.constantCoeff (PowerSeries.mk (phiOp C q V 1 i)) = u := by
        simp [u, phiOp, phi_zero, kUnit]
      exact ⟨⟨_, _, PowerSeries.mul_invOfUnit _ u hu, PowerSeries.invOfUnit_mul _ u hu⟩, rfl⟩
  simp only [poleSet, Set.smul_set_iUnion, Set.smul_set_union, poles_xModeOp_rotatedModule]
  refine Set.iUnion_congr fun i => congrArg (· ∪ _) (congrArg₂ (· ∪ ·) ?_ ?_)
  · simp only [phiOp_rotatedModule, h1]
    exact hp _
  · simp only [hinv, PowerSeries.coeff_mk]
    exact hp _

end Module

section Tensor

variable (V W : ModuleCat.{v} (QuantumAffine C q))

/-- The identity of the tensor product of two spaces, as a map to that of the rotated modules. -/
def rotateTensorEquiv :
    V ⊗[ℂ] W ≃ₗ[ℂ] (rotatedModule C q α).obj V ⊗[ℂ] (rotatedModule C q α).obj W :=
  TensorProduct.congr (rotateEquiv α V) (rotateEquiv α W)

variable {V W} {U : ModuleCat.{v} (QuantumAffine C q)}

/-- A matrix coefficient of `x^±_{i,k}` on a rotated tensor product. -/
theorem dualDistrib_x_smul_rotate (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) (s : ℤˣ) (i : I) (k : ℤ)
    (φ : Module.Dual ℂ ((rotatedModule C q α).obj V))
    (ψ : Module.Dual ℂ ((rotatedModule C q α).obj W)) (t : V ⊗[ℂ] W) :
    dualDistrib ℂ _ _ (φ ⊗ₜ ψ) (((rotateTensorEquiv α V W).symm.trans
        (e.trans (rotateEquiv α U))).symm (x C q s i k • ((rotateTensorEquiv α V W).symm.trans
          (e.trans (rotateEquiv α U))) (rotateTensorEquiv α V W t))) =
      (α : ℂ) ^ k * dualDistrib ℂ V W ((φ ∘ₗ (rotateEquiv α V).toLinearMap) ⊗ₜ
        (ψ ∘ₗ (rotateEquiv α W).toLinearMap)) (e.symm (x C q s i k • e t)) := by
  have h : ∀ T : V ⊗[ℂ] W, dualDistrib ℂ _ _ (φ ⊗ₜ ψ) (rotateTensorEquiv α V W T) =
      dualDistrib ℂ V W ((φ ∘ₗ (rotateEquiv α V).toLinearMap) ⊗ₜ
        (ψ ∘ₗ (rotateEquiv α W).toLinearMap)) T := fun T => by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [rotateTensorEquiv]
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_symm,
    LinearEquiv.symm_symm, x_smul_rotateEquiv, map_smul, h, smul_eq_mul]

/-- **The Drinfeld tensor product commutes with a simultaneous rotation of both factors**:
`V(α) ⊗_ζ W(α) = (V ⊗_ζ W)(α)`. -/
theorem isDrinfeldTensor_rotatedModule {ζ : ℂˣ} {e : V ⊗[ℂ] W ≃ₗ[ℂ] U}
    (he : IsDrinfeldTensor C q ζ e) :
    IsDrinfeldTensor C q ζ ((rotateTensorEquiv α V W).symm.trans (e.trans (rotateEquiv α U))) := by
  have := he.finiteDimensional.1
  have := he.finiteDimensional.2
  have hα := α.ne_zero
  refine ⟨⟨Module.Finite.equiv (rotateEquiv α V), Module.Finite.equiv (rotateEquiv α W)⟩,
    ⟨cHalf_smul_rotatedModule α he.cHalf_smul_factors.1,
      cHalf_smul_rotatedModule α he.cHalf_smul_factors.2⟩, ?_,
    cHalf_smul_rotatedModule α he.cHalf_smul, fun s i m v w => ?_, fun i k φ ψ v w => ?_,
    fun i k φ ψ v w => ?_⟩
  · rw [poleSet_rotatedModule, poleSet_rotatedModule, smul_comm]
    exact (Set.disjoint_smul_set (a := α)).2 he.disjoint_poleSet
  all_goals
    obtain ⟨v, rfl⟩ := (rotateEquiv α V).surjective v
    obtain ⟨w, rfl⟩ := (rotateEquiv α W).surjective w
  · have h : ∀ t, (((rotateTensorEquiv α V W).symm.trans (e.trans (rotateEquiv α U)))
      (rotateTensorEquiv α V W t)) = rotateEquiv α U (e t) := fun t => by simp
    rw [show rotateEquiv α V v ⊗ₜ[ℂ] rotateEquiv α W w = rotateTensorEquiv α V W (v ⊗ₜ w) from rfl,
      h, phi_smul_rotateEquiv, he.phi_apply, ← h, ← map_smul]
    congr 1
    simp only [map_sum, map_smul, smul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [phiOp_rotatedModule, phiOp_rotatedModule, smul_comm, rotateTensorEquiv,
      TensorProduct.congr_tmul]
    simp only [LinearMap.smul_apply, LinearEquiv.conjAlgEquiv_apply_apply,
      LinearEquiv.symm_apply_apply, TensorProduct.smul_tmul_smul]
    rw [show (s : ℤ) * (m : ℤ) = (s : ℤ) * p + (s : ℤ) * (m - p : ℕ) by
      rw [← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.1 hp))],
      zpow_add₀ hα]
  · filter_upwards [eventually_norm_mul hα (he.xPlus_apply i k
      (φ ∘ₗ (rotateEquiv α V).toLinearMap) (ψ ∘ₗ (rotateEquiv α W).toLinearMap) v w)]
    rintro _ ⟨δ, rfl, hδ⟩
    refine (dualDistrib_x_smul_rotate α e 1 i k φ ψ (v ⊗ₜ w)).trans ?_
    rw [hδ, poles_xModeOp_rotatedModule, ← Set.image_smul,
      finsum_mem_image (smul_right_injective ℂ hα).injOn, mul_add, mul_finsum_mem]
    refine congrArg₂ (· + ·) (by simp [x_smul_rotateEquiv]; ring)
      (finsum_mem_congr rfl fun p _ => ?_)
    rw [smul_eq_mul, circleIntegral_mul_left, smul_eq_mul, ← circleIntegral.integral_const_mul,
      ← circleIntegral.integral_const_mul, ← circleIntegral.integral_const_mul,
      ← circleIntegral.integral_const_mul]
    refine congrArg (fun F => circleIntegral F p δ) (funext fun z => ?_)
    simp only [mul_div_assoc, psiField_rotatedModule, value_xModeOp_rotatedModule]
    simp [LinearEquiv.conjAlgEquiv_apply, mul_zpow]
    field_simp
  · filter_upwards [eventually_norm_mul hα (he.xMinus_apply i k
      (φ ∘ₗ (rotateEquiv α V).toLinearMap) (ψ ∘ₗ (rotateEquiv α W).toLinearMap) v w)]
    rintro _ ⟨δ, rfl, hδ⟩
    refine (dualDistrib_x_smul_rotate α e (-1) i k φ ψ (v ⊗ₜ w)).trans ?_
    rw [hδ, poles_xModeOp_rotatedModule, ← Set.image_smul,
      finsum_mem_image (smul_right_injective ℂ hα).injOn, mul_add, mul_finsum_mem]
    refine congrArg₂ (· + ·) (by simp [x_smul_rotateEquiv]; ring)
      (finsum_mem_congr rfl fun p _ => ?_)
    rw [smul_eq_mul, mul_left_comm (ζ : ℂ), circleIntegral_mul_left, smul_eq_mul,
      ← circleIntegral.integral_const_mul, ← circleIntegral.integral_const_mul,
      ← circleIntegral.integral_const_mul, ← circleIntegral.integral_const_mul]
    refine congrArg (fun F => circleIntegral F ((ζ : ℂ) * p) δ) (funext fun z => ?_)
    simp only [mul_div_assoc, psiField_rotatedModule, value_xModeOp_rotatedModule]
    simp [LinearEquiv.conjAlgEquiv_apply, mul_zpow]
    field_simp

end Tensor

end StatementNotions.MeromorphicTensor

end
