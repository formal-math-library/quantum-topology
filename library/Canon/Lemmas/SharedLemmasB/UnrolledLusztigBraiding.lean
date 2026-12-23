/-
The braiding of weight modules of the unrolled quantum group and that of modules of Lusztig's form.
-/
import Canon.Lemmas.SharedLemmasB.UnrolledWeightModules
import Canon.Lemmas.QuantumGroup.RestrictedDualFinite
import Canon.Lemmas.Tilting.RankOneHexagon
import Canon.Lemmas.QuantumGroup.UnrolledHexagon

/-!
# The braiding of the unrolled quantum group and of Lusztig's form

Let `q = exp (π i / r)` with `r ≥ 2`. The restricted quantum group of type `A₁` at `q` contains the
divided powers `E^(n)` and `F^(n)`. A finite-dimensional module of type 1 of it is a weight module
of the unrolled quantum group: `E`, `F`, `K` act as `E^(1)`, `F^(1)`, `K`, and `H` multiplies the
vectors of weight `x` by `x`. The braidings of the two categories agree on such modules: the terms
of the universal R-matrix with `E^(n) ⊗ F^(n)`, `n ≥ r`, have the coefficient zero.

## Main results

* `unrolled`: the weight module of a module of type 1.
* `braiding_unrolled`: the two braidings of two such modules are the same map.
-/

noncomputable section

open scoped TensorProduct

namespace SharedLemmasB.UnrolledLusztigBraiding

open QuantumGroup QuantumSl2 RestrictedUq

/-- The square root `exp (π i / (2 r))` of the parameter `q = exp (π i / r)`. -/
def halfRoot (r : ℕ) : ℂˣ := Units.mk0 (CGP.qPow r (1 / 2)) (Complex.exp_ne_zero _)

/-- The parameter of the restricted quantum group of type `A₁` at `halfRoot r`. -/
theorem parameter_halfRoot (r : ℕ) :
    (halfRoot r ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0 =
      UnrolledSl2.rootQ r := by
  rw [parameter_typeA_one]
  refine Units.ext ?_
  change (((halfRoot r ^ (2 : ℤ)) : ℂˣ) : ℂ) = CGP.qPow r 1
  rw [zpow_ofNat, sq, Units.val_mul]
  change CGP.qPow r (1 / 2) * CGP.qPow r (1 / 2) = _
  rw [← CGP.QPow.add, add_halves]

variable {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  {ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
    (halfRoot r ^ (CartanDatum.typeA 1).index) →ₐ[ℂ] Module.End ℂ V}
  {σ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
    (halfRoot r ^ (CartanDatum.typeA 1).index) →ₐ[ℂ] Module.End ℂ W}

/-- The operator that multiplies the vectors of weight `x` by `x`. -/
theorem exists_weightOperator (hρ : IsTypeOne ρ) :
    ∃ h : Module.End ℂ V, ∀ (x : ℤ) (v : V), v ∈ weightSpace ρ (fun _ => x) →
      h v = (x : ℂ) • v := by
  classical
  obtain ⟨S, hS⟩ := hρ.exists_finset_sum_weightProj_eq_one
  refine ⟨∑ y ∈ S, ((y 0 : ℤ) : ℂ) • weightProj ρ y, fun x v hv => ?_⟩
  have h : v = ∑ y ∈ S, weightProj ρ y v := by
    rw [← LinearMap.sum_apply, hS, Module.End.one_apply]
  rw [LinearMap.sum_apply]
  conv_rhs => rw [h]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [LinearMap.smul_apply, hρ.weightProj_apply_eq_ite hv y]
  split_ifs with hxy
  · rw [← hxy]
  · rw [smul_zero, smul_zero]

omit [Module.Finite ℂ V] in
/-- Linear maps are determined by their values on weight vectors. -/
theorem ext_weightSpace (hρ : IsTypeOne ρ) {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : V →ₗ[ℂ] M} (h : ∀ (x : ℤ) (v : V), v ∈ weightSpace ρ (fun _ => x) → f v = g v) :
    f = g := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ x : Fin 1 → ℤ, weightSpace ρ x := by rw [hρ]; exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun v => f v = g v) hv (fun y w hw => ?_)
    (by rw [map_zero, map_zero]) fun a b ha hb => by rw [map_add, map_add, ha, hb]
  have hy : y = fun _ => y 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hy] at hw
  exact h _ w hw

omit [Module.Finite ℂ V] in
/-- `K` multiplies the vectors of weight `x` by `q ^ x`. -/
theorem K_apply {x : ℤ} {v : V} (hv : v ∈ weightSpace ρ (fun _ => x)) :
    ρ (K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
      (halfRoot r ^ (CartanDatum.typeA 1).index)
        ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) v = CGP.qPow r x • v := by
  rw [(hv 0).1, parameter_halfRoot, UnrolledSl2.val_rootQ_zpow]

omit [Module.Finite ℂ V] in
/-- `K⁻¹` multiplies the vectors of weight `x` by `q ^ (-x)`. -/
theorem K_neg_apply {x : ℤ} {v : V} (hv : v ∈ weightSpace ρ (fun _ => x)) :
    ρ (K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
      (halfRoot r ^ (CartanDatum.typeA 1).index)
        (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) v = CGP.qPow r (-x) • v := by
  have h : ρ (K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
      (halfRoot r ^ (CartanDatum.typeA 1).index)
        (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) (CGP.qPow r x • v) = v := by
    rw [← K_apply hv, ← Module.End.mul_apply, ← map_mul, K_mul_K, neg_add_cancel, K_zero, map_one,
      Module.End.one_apply]
  rw [map_smul] at h
  rw [← one_smul ℂ (ρ _ v), ← CGP.qPow_neg_mul_qPow r x, mul_smul, h]

/-- The action of the restricted unrolled quantum group on a module of type 1. -/
theorem exists_action (hr : 2 ≤ r) (hρ : IsTypeOne ρ) :
    ∃ τ : Restricted ℂ (qRootUnit r) r →ₐ[ℂ] Module.End ℂ V,
      τ (Restricted.gen .E) = ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (halfRoot r ^ (CartanDatum.typeA 1).index) 0 1) ∧
      τ (Restricted.gen .F) = ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (halfRoot r ^ (CartanDatum.typeA 1).index) 0 1) ∧
      τ (Restricted.gen .K) = ρ (K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (halfRoot r ^ (CartanDatum.typeA 1).index)
          ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) ∧
      ∀ (x : ℤ) (v : V), v ∈ weightSpace ρ (fun _ => x) →
        τ (Restricted.gen .H) v = (x : ℂ) • v := by
  obtain ⟨h, hh⟩ := exists_weightOperator hρ
  have hE {x : ℤ} {v : V} (hv : v ∈ weightSpace ρ fun _ => x) :=
    E_apply_mem_weightSpace_typeA_one (halfRoot r) hv 1
  have hF {x : ℤ} {v : V} (hv : v ∈ weightSpace ρ fun _ => x) :=
    F_apply_mem_weightSpace_typeA_one (halfRoot r) hv 1
  let φ : UnrolledSl2 ℂ (UnrolledSl2.rootQ r) →ₐ[ℂ] Module.End ℂ V :=
    UnrolledSl2.lift (ρ (E _ ℂ _ 0 1)) (ρ (F _ ℂ _ 0 1))
      (ρ (K _ ℂ _ ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)))
      (ρ (K _ ℂ _ (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0))) h
      (ext_weightSpace hρ fun x v hv => by
        rw [Module.End.mul_apply, Module.End.mul_apply, K_apply hv, hh x v hv, map_smul, map_smul,
          hh x v hv, K_apply hv, smul_comm])
      (ext_weightSpace hρ fun x v hv => by
        rw [Module.End.mul_apply, Module.End.mul_apply, K_neg_apply hv, hh x v hv, map_smul,
          map_smul, hh x v hv, K_neg_apply hv, smul_comm])
      (ext_weightSpace hρ fun x v hv => by
        rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hh _ _ (hE hv),
          hh x v hv, map_smul, ← sub_smul]
        push_cast
        rw [add_sub_cancel_left]
        rfl)
      (ext_weightSpace hρ fun x v hv => by
        rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hh _ _ (hF hv),
          hh x v hv, map_smul, ← sub_smul]
        push_cast
        rw [sub_sub_cancel_left]
        rfl)
      (by rw [← map_mul, K_mul_K, add_neg_cancel, K_zero, map_one])
      (by rw [← map_mul, K_mul_K, neg_add_cancel, K_zero, map_one])
      (ext_weightSpace hρ fun x v hv => by
        rw [Module.End.mul_apply, Module.End.mul_apply, K_neg_apply hv, map_smul, map_smul,
          K_apply (hE hv), smul_smul, ← CGP.QPow.add, LinearMap.smul_apply,
          UnrolledSl2.rootQ_sq_eq_qPow]
        push_cast
        rw [neg_add_cancel_left])
      (ext_weightSpace hρ fun x v hv => by
        rw [Module.End.mul_apply, Module.End.mul_apply, K_neg_apply hv, map_smul, map_smul,
          K_apply (hF hv), smul_smul, ← CGP.QPow.add, LinearMap.smul_apply,
          UnrolledSl2.rootQ_inv_sq_eq_qPow]
        push_cast
        rw [show -(x : ℂ) + (x - 2) = -2 by ring])
      (by
        have h := sub_inv_smul_kBinomial_one (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
          (halfRoot r ^ (CartanDatum.typeA 1).index) 0 0
        rw [parameter_halfRoot, neg_zero, zpow_zero, Units.val_one, one_smul, one_smul] at h
        rw [← map_mul, ← map_mul, ← map_sub, ← map_sub, E_mul_F_sub, ← h, map_smul, smul_smul,
          Units.val_inv_eq_inv_val, inv_mul_cancel₀ ?_, one_smul]
        rw [UnrolledSl2.rootQ_sub_inv_eq_qBrace]
        exact CGP.QBrace.one_ne_zero hr)
  obtain ⟨τ, hτ⟩ := UnrolledWeightModules.exists_comp_quotientMap_eq φ
    (by
      rw [UnrolledSl2.lift_E, ← map_pow, E_one_pow_eq_zero, map_zero]
      rw [parameter_halfRoot, UnrolledSl2.qFactorial_rootQ_self hr])
    (by
      rw [UnrolledSl2.lift_F, ← map_pow, F_one_pow_eq_zero, map_zero]
      rw [parameter_halfRoot, UnrolledSl2.qFactorial_rootQ_self hr])
  refine ⟨τ, ?_, ?_, ?_, fun x v hv => ?_⟩
  · rw [← UnrolledWeightModules.quotientMap_E, ← AlgHom.comp_apply, hτ, UnrolledSl2.lift_E]
  · rw [← UnrolledWeightModules.quotientMap_F, ← AlgHom.comp_apply, hτ, UnrolledSl2.lift_F]
  · rw [← UnrolledWeightModules.quotientMap_K, ← AlgHom.comp_apply, hτ, UnrolledSl2.lift_K]
  · rw [← UnrolledWeightModules.quotientMap_H, ← AlgHom.comp_apply, hτ, UnrolledSl2.lift_H,
      hh x v hv]

/-- The weight module of the restricted unrolled quantum group on a finite-dimensional module of
type 1 of the restricted quantum group of type `A₁`: `E`, `F`, `K` act as `E^(1)`, `F^(1)`, `K`, and
`H` multiplies the vectors of weight `x` by `x`. -/
def unrolled (hr : 2 ≤ r) (hρ : IsTypeOne ρ) : WeightModule.{0} r where
  carrier := V
  ρ := (exists_action hr hρ).choose
  iSup_eigenspace := by
    refine top_unique (hρ.symm.le.trans (iSup_le fun x => ?_))
    have hx : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
    refine le_iSup_of_le ((x 0 : ℤ) : ℂ) fun v hv => Module.End.mem_eigenspace_iff.mpr ?_
    rw [hx] at hv
    exact (exists_action hr hρ).choose_spec.2.2.2 _ v hv
  k_eq_qPow μ v hv := by
    obtain ⟨-, -, hK, hH⟩ := (exists_action hr hρ).choose_spec
    have h : (exists_action hr hρ).choose (Restricted.gen .K) =
        Module.End.spectralFun ((exists_action hr hρ).choose (Restricted.gen .H))
          (CGP.qPow r) := by
      refine ext_weightSpace hρ fun x v hv => ?_
      rw [hK, K_apply hv, Module.End.spectralFun_apply_of_apply_eq_smul _ _ (hH x v hv)]
    rw [h]
    exact Module.End.spectralFun_apply_of_apply_eq_smul _ _ (Module.End.mem_eigenspace_iff.mp hv)

/-- The coefficients of the two R-matrices: `κₜ = aₜ [t]!`. -/
theorem quasiCoeff_eq {t : ℕ} (ht : t < r) :
    Sl2RMatrix.quasiCoeff (UnrolledSl2.rootQ r) t =
      UnrolledSl2.WeightModuleB.rCoeff r t * qFactorial (UnrolledSl2.rootQ r) t := by
  induction t with
  | zero => simp [Sl2RMatrix.quasiCoeff, UnrolledSl2.WeightModuleB.rCoeff, qFactorial,
      CGP.QBraceFactorial.zero, CGP.QPow.zero]
  | succ t ih =>
    have h1 := CGP.QBrace.one_ne_zero (r := r) (by omega)
    have h := UnrolledSl2.WeightModuleB.rCoeff_succ_mul ht
    have h2 := UnrolledSl2.qBrace_intCast_eq r ((t : ℤ) + 1)
    push_cast at h2
    rw [h2, ← mul_assoc, mul_right_comm] at h
    have h3 : UnrolledSl2.WeightModuleB.rCoeff r (t + 1) *
        qInt (UnrolledSl2.rootQ r) ((t : ℤ) + 1) =
          UnrolledSl2.WeightModuleB.rCoeff r t * CGP.qBrace r 1 * CGP.qPow r t := by
      refine mul_right_cancel₀ h1 (h.trans ?_)
      ring
    have h4 : ((UnrolledSl2.rootQ r : ℂˣ) : ℂ) ^ (t + 1) *
        (1 - (((UnrolledSl2.rootQ r)⁻¹ : ℂˣ) : ℂ) ^ 2) = CGP.qBrace r 1 * CGP.qPow r t := by
      rw [UnrolledSl2.val_rootQ_inv, UnrolledSl2.val_rootQ_pow, CGP.qBrace, Nat.cast_succ,
        CGP.QPow.add]
      linear_combination -(CGP.qPow r t * CGP.qPow r (-1)) * CGP.QPow.mul_neg r 1
    rw [Sl2RMatrix.quasiCoeff, ih (by omega), h4, qFactorial_succ]
    linear_combination -(qFactorial (UnrolledSl2.rootQ r) t) * h3

/-- The quantum factorials `[n]!` with `n ≥ r` vanish. -/
theorem qFactorial_add_eq_zero (hr : 2 ≤ r) (t : ℕ) :
    qFactorial (UnrolledSl2.rootQ r) (r + t) = 0 := by
  induction t with
  | zero => exact UnrolledSl2.qFactorial_rootQ_self hr
  | succ t ih => rw [← add_assoc, qFactorial_succ, ih, zero_mul]

/-- Integer powers of the square root of the parameter. -/
theorem halfRoot_zpow (m : ℤ) : ((halfRoot r ^ m : ℂˣ) : ℂ) = CGP.qPow r (m / 2) := by
  rw [Units.val_zpow_eq_zpow_val]
  change Complex.exp _ ^ m = Complex.exp _
  rw [← Complex.exp_int_mul]
  congr 1
  ring

/-- The vectors of weight `x` are the weight vectors of weight `x` of the weight module. -/
theorem mem_eigenspace_unrolled (hr : 2 ≤ r) (hρ : IsTypeOne ρ) {x : ℤ} {v : V}
    (hv : v ∈ weightSpace ρ (fun _ => x)) :
    v ∈ ((unrolled hr hρ).ρ (Restricted.gen .H)).eigenspace x := by
  change v ∈ Module.End.eigenspace ((exists_action hr hρ).choose (Restricted.gen .H)) (x : ℂ)
  exact Module.End.mem_eigenspace_iff.mpr ((exists_action hr hρ).choose_spec.2.2.2 x v hv)

/-- The powers of `E` on the weight module are multiples of the divided powers. -/
theorem unrolled_E_pow (hr : 2 ≤ r) (hρ : IsTypeOne ρ) (t : ℕ) :
    (unrolled hr hρ).ρ (Restricted.gen .E) ^ t = qFactorial (UnrolledSl2.rootQ r) t •
      ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (halfRoot r ^ (CartanDatum.typeA 1).index) 0 t) := by
  have h : (unrolled hr hρ).ρ (Restricted.gen .E) = _ := (exists_action hr hρ).choose_spec.1
  rw [h]
  exact (map_pow ρ _ t).symm.trans (by rw [E_one_pow, map_smul, parameter_halfRoot])

/-- The powers of `F` on the weight module are multiples of the divided powers. -/
theorem unrolled_F_pow (hr : 2 ≤ r) (hρ : IsTypeOne ρ) (t : ℕ) :
    (unrolled hr hρ).ρ (Restricted.gen .F) ^ t = qFactorial (UnrolledSl2.rootQ r) t •
      ρ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
        (halfRoot r ^ (CartanDatum.typeA 1).index) 0 t) := by
  have h : (unrolled hr hρ).ρ (Restricted.gen .F) = _ := (exists_action hr hρ).choose_spec.2.1
  rw [h]
  exact (map_pow ρ _ t).symm.trans (by rw [F_one_pow, map_smul, parameter_halfRoot])

/-- The R-matrix of two weight modules `unrolled` with the divided powers of `E` and `F`. -/
theorem R_unrolled_tmul (hr : 2 ≤ r) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {x y : ℤ} {v : V} {w : W}
    (hv : v ∈ weightSpace ρ (fun _ => x)) (hw : w ∈ weightSpace σ (fun _ => y)) :
    (WeightModule.R (unrolled hr hρ) (unrolled hr hσ) (v ⊗ₜ[ℂ] w) : V ⊗[ℂ] W) =
      ∑ t ∈ Finset.range r, (UnrolledSl2.WeightModuleB.rCoeff r t *
        CGP.qPow r ((x + 2 * t) * (y - 2 * t) / 2)) •
          ((qFactorial (UnrolledSl2.rootQ r) t •
            ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
              (halfRoot r ^ (CartanDatum.typeA 1).index) 0 t)) v ⊗ₜ[ℂ]
          (qFactorial (UnrolledSl2.rootQ r) t •
            σ (F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℂ
              (halfRoot r ^ (CartanDatum.typeA 1).index) 0 t)) w) := by
  refine (UnrolledWeightModules.R_apply_tmul (unrolled hr hρ) (unrolled hr hσ)
    (mem_eigenspace_unrolled hr hρ hv) (mem_eigenspace_unrolled hr hσ hw)).trans
      (Finset.sum_congr rfl fun t _ => ?_)
  rw [unrolled_E_pow, unrolled_F_pow]
  rfl

/-- The braiding of two modules of type 1 given by the universal R-matrix of the restricted quantum
group of type `A₁` is the braiding of the two weight modules of the unrolled quantum group. -/
theorem braiding_unrolled (hr : 2 ≤ r) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) :
    WeightModule.braiding (unrolled hr hρ) (unrolled hr hσ) =
      RestrictedUq.braiding (CartanDatum.typeA 1) (halfRoot r) ρ σ [0] := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_eq_zero
  refine TensorProduct.ext (ext_weightSpace hρ fun x v hv => ext_weightSpace hσ fun y w hw => ?_)
  have h := braiding_typeA_one_tmul (halfRoot r) hρ hσ (N := r + N)
    (fun t ht => hN t (by omega)) hv hw
  rw [Finset.sum_range_add, add_eq_left.2 ?_] at h
  · refine Eq.trans ?_ h.symm
    change (TensorProduct.comm ℂ V W)
      (WeightModule.R (unrolled hr hρ) (unrolled hr hσ) (v ⊗ₜ[ℂ] w)) = _
    rw [R_unrolled_tmul hr hρ hσ hv hw, map_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [map_smul, TensorProduct.comm_tmul, LinearMap.smul_apply, LinearMap.smul_apply,
      TensorProduct.smul_tmul_smul, smul_smul, parameter_halfRoot,
      quasiCoeff_eq (Finset.mem_range.mp ht), halfRoot_zpow]
    congr 1
    push_cast
    ring
  · refine Finset.sum_eq_zero fun t _ => ?_
    rw [parameter_halfRoot, qFactorial_add_eq_zero hr, mul_zero, zero_mul, zero_smul]

end SharedLemmasB.UnrolledLusztigBraiding
