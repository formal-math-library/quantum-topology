/-
The loop operators of Gautam and Toledano Laredo for different constants.
-/
import Canon.Lemmas.QuantumGroup.GTL.Functor
import Canon.Lemmas.QuantumGroup.GTL.LoopModule
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopRMatrix
import Canon.Lemmas.QuantumGroup.GTL.Tensor.NonCongruent
import Canon.Lemmas.QuantumGroup.QuantumAffine.CartanAction
import Canon.Lemmas.RootSystem.CartanDet
import Mathlib.LinearAlgebra.Lagrange

/-!
# The constants of Gautam and Toledano Laredo

The formulas for the action of the quantum loop algebra on a non-congruent module over the Yangian
contain constants `c_i^±` with `c_i^+ c_i^- = d_i Γ(ħ d_i)²`.  For a datum of finite type a change
of the constants is undone by an element of the torus, which acts on every module and commutes
with all maps of modules.

## Main results

* `StatementNotions.MeromorphicTensor.exists_torus`: the torus acts on finite-dimensional modules.
* `StatementNotions.MeromorphicTensor.exists_natural_isGTLAction`: the actions for two families of
  constants are naturally isomorphic.
-/

noncomputable section

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian

universe u v w

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ}

section Torus

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]

/-- Two linear maps out of a finite-dimensional module agree if they agree on weight vectors. -/
theorem eq_of_forall_weightSpace [FiniteDimensional ℂ V] {U : Type*} [AddCommGroup U] [Module ℂ U]
    {f g : V →ₗ[ℂ] U}
    (h : ∀ (μ : I → ℤ), ∀ v ∈ weightSpace C ħ V (fun i => (μ i : ℂ)), f v = g v) : f = g := by
  refine LinearMap.ext_on_range (v := fun x : ⋃ μ : I → ℤ,
    (weightSpace C ħ V (fun i => (μ i : ℂ)) : Set V) => (x : V)) ?_ ?_
  · rw [Subtype.range_coe, Submodule.span_iUnion]
    simpa using iSup_weightSpace_eq_top C ħ V
  · rintro ⟨v, hv⟩
    obtain ⟨μ, hμ⟩ := Set.mem_iUnion.1 hv
    exact h μ v hμ

/-- **The torus acts** on finite-dimensional modules: the exponential of `∑ i, m i ξ_{i,0}`. -/
theorem exists_torus [Fintype I] [FiniteDimensional ℂ V] (m : I → ℂ) :
    ∃ T : V ≃ₗ[ℂ] V, ∀ (μ : I → ℤ), ∀ v ∈ weightSpace C ħ V (fun i => (μ i : ℂ)),
      T v = Complex.exp (∑ i, m i * (C.d i * μ i)) • v := by
  classical
  set H : Module.End ℂ V := ∑ i, m i • xiOp C ħ V i 0
  have hH : ∀ (μ : I → ℤ), ∀ v ∈ weightSpace C ħ V (fun i => (μ i : ℂ)),
      H v = (∑ i, m i * (C.d i * μ i)) • v := fun μ v hv => by
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply, (mem_weightSpace_iff C ħ).1 hv,
      smul_smul, Finset.sum_smul]
  have key : ∀ g : ℂ → ℂ, ∃ T : Module.End ℂ V, ∀ (μ : I → ℤ),
      ∀ v ∈ weightSpace C ħ V (fun i => (μ i : ℂ)), T v = g (∑ i, m i * (C.d i * μ i)) • v := by
    intro g
    refine ⟨Polynomial.aeval H (Lagrange.interpolate H.finite_hasEigenvalue.toFinset id g),
      fun μ v hv => ?_⟩
    rcases eq_or_ne v 0 with rfl | h0
    · rw [map_zero, smul_zero]
    · have he : H.HasEigenvector (∑ i, m i * (C.d i * μ i)) v :=
        Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (hH μ v hv), h0⟩
      rw [Module.End.aeval_apply_of_hasEigenvector he]
      congr 1
      exact Lagrange.eval_interpolate_at_node g Function.injective_id.injOn
        (H.finite_hasEigenvalue.mem_toFinset.2 (Module.End.hasEigenvalue_of_hasEigenvector he))
  obtain ⟨T, hT⟩ := key Complex.exp
  obtain ⟨T', hT'⟩ := key fun z => Complex.exp (-z)
  refine ⟨LinearEquiv.ofLinearMap T T' ?_ ?_, hT⟩
  · refine eq_of_forall_weightSpace (C := C) (ħ := ħ) fun μ v hv => ?_
    rw [LinearMap.comp_apply, hT' μ v hv, map_smul, hT μ v hv, smul_smul, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_smul, LinearMap.id_apply]
  · refine eq_of_forall_weightSpace (C := C) (ħ := ħ) fun μ v hv => ?_
    rw [LinearMap.comp_apply, hT μ v hv, map_smul, hT' μ v hv, smul_smul, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_smul, LinearMap.id_apply]

end Torus

section Action

variable [Fintype I] {q : ℂˣ} {c : Bool → I → ℂ} {V : Type v} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] {W : Type w} [AddCommGroup W]
  [Module ℂ W] [Module (QuantumAffine C q) W] {e : V ≃ₗ[ℂ] W}

/-- The weight spaces of the loop module are those of the module over the Yangian. -/
theorem mem_weightSpace_iff_of_isGTLAction [IsScalarTower ℂ (QuantumAffine C q) W]
    (h : IsGTLAction (q := q) C ħ c e) {μ : I → ℤ} {v : V} :
    e v ∈ QuantumAffine.weightSpace C q W μ ↔ v ∈ weightSpace C ħ V (fun i => (μ i : ℂ)) := by
  have := h.nonCongruent.1
  have h0 := ne_zero_of_irrational h.irrational
  obtain ⟨P, K, hP, hPS⟩ := hasBoundIn_xiPoles (C := C) h0 V
  rw [weightSpace_loop_eq h.irrational hP
    (fun i => isNonCongruent_mono (isNonCongruent_xiPoles h0 h.nonCongruent i) (hPS i)) h μ]
  simp

/-- An operator of the loop algebra that moves all weights by `ν` is multiplied by a number when
it is conjugated by an element of the torus. -/
theorem symm_smul_torus [IsScalarTower ℂ (QuantumAffine C q) W]
    (h : IsGTLAction (q := q) C ħ c e) {m : I → ℂ} {T : V ≃ₗ[ℂ] V}
    (hT : ∀ (μ : I → ℤ), ∀ v ∈ weightSpace C ħ V (fun i => (μ i : ℂ)),
      T v = Complex.exp (∑ i, m i * (C.d i * μ i)) • v)
    {a : QuantumAffine C q} {ν : I → ℤ}
    (ha : ∀ (μ : I → ℤ), ∀ w ∈ QuantumAffine.weightSpace C q W μ,
      a • w ∈ QuantumAffine.weightSpace C q W (μ + ν)) (v : V) :
    (T.trans e).symm (a • (T.trans e) v) =
      Complex.exp (-∑ i, m i * (C.d i * ν i)) • e.symm (a • e v) := by
  have := h.nonCongruent.1
  refine LinearMap.congr_fun (f := (T.trans e).symm.toLinearMap ∘ₗ
    (Algebra.lsmul ℂ ℂ W a : W →ₗ[ℂ] W) ∘ₗ (T.trans e).toLinearMap)
    (g := Complex.exp (-∑ i, m i * (C.d i * ν i)) • (e.symm.toLinearMap ∘ₗ
      (Algebra.lsmul ℂ ℂ W a : W →ₗ[ℂ] W) ∘ₗ e.toLinearMap))
    (eq_of_forall_weightSpace (C := C) (ħ := ħ) fun μ v hv => ?_) v
  have h1 : e.symm (a • e v) ∈ weightSpace C ħ V (fun i => ((μ + ν) i : ℂ)) := by
    rw [← mem_weightSpace_iff_of_isGTLAction h, e.apply_symm_apply]
    exact ha μ _ ((mem_weightSpace_iff_of_isGTLAction h).2 hv)
  change T.symm (e.symm (a • e (T v))) = Complex.exp _ • e.symm (a • e v)
  rw [T.symm_apply_eq, hT μ v hv, e.map_smul, smul_comm a, e.symm.map_smul, T.map_smul, hT _ _ h1,
    smul_smul, ← Complex.exp_add]
  congr 2
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  ring

end Action

/-- For a datum of finite type the torus multiplies the simple root vectors by any numbers. -/
theorem exists_sum_mul_pairing_eq [Fintype I] (hC : C.IsFiniteType) (l : I → ℂ) :
    ∃ m : I → ℂ, ∀ j, ∑ i, m i * C.pairing i j = l j := by
  classical
  set M : Matrix I I ℂ := (Matrix.of C.pairing).map (Int.cast : ℤ → ℂ)
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, show M.det = ((Matrix.of C.pairing).det : ℂ) from (Int.cast_det _).symm]
    exact_mod_cast hC.det_pairing_ne_zero
  refine ⟨Matrix.vecMul l M⁻¹, fun j => ?_⟩
  have := congrFun (Matrix.vecMul_vecMul l M⁻¹ M) j
  rwa [Matrix.nonsing_inv_mul _ hM, Matrix.vecMul_one] at this

/-- **The action for other constants.**  For a datum of finite type and two families `c`, `c'` of
constants with `c_i^+ c_i^- = d_i Γ(ħ d_i)²` every non-congruent module `V` has an automorphism
`T_V` of its space, which commutes with all maps of modules, such that `T_V` carries every action
with the constants `c` to one with the constants `c'`. -/
theorem exists_natural_isGTLAction [Fintype I] (hC : C.IsFiniteType) {q : ℂˣ}
    (hħ : ∀ r : ℚ, ħ ≠ r) {c c' : Bool → I → ℂ}
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (hc' : ∀ i, c' true i * c' false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) :
    ∃ T : ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
        [IsScalarTower ℂ (Yangian C ħ) V], IsNonCongruentModule C ħ V → V ≃ₗ[ℂ] V,
      (∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
        [IsScalarTower ℂ (Yangian C ħ) V] (hV : IsNonCongruentModule C ħ V)
        (U : Type v) [AddCommGroup U] [Module ℂ U] [Module (Yangian C ħ) U]
        [IsScalarTower ℂ (Yangian C ħ) U] (hU : IsNonCongruentModule C ħ U)
        (f : V →ₗ[Yangian C ħ] U) (v : V), f (T V hV v) = T U hU (f v)) ∧
      ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
        [IsScalarTower ℂ (Yangian C ħ) V] (hV : IsNonCongruentModule C ħ V)
        (W : Type w) [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W] (e : V ≃ₗ[ℂ] W),
        IsGTLAction (q := q) C ħ c e → IsGTLAction (q := q) C ħ c' ((T V hV).trans e) := by
  have hΓ : ∀ i, (C.d i : ℂ) * Complex.Gamma (ħ * C.d i) ^ 2 ≠ 0 := fun i =>
    mul_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i).ne') (pow_ne_zero _ (Complex.Gamma_ne_zero
      fun n hn => hħ (-n / C.d i) (by
        have := (Nat.cast_ne_zero (R := ℂ)).2 (C.d_pos i).ne'
        push_cast
        rw [eq_div_iff this, hn])))
  have h0 : ∀ s i, c s i ≠ 0 := fun s i h => hΓ i (by rw [← hc i]; cases s <;> simp [h])
  have h0' : ∀ s i, c' s i ≠ 0 := fun s i h => hΓ i (by rw [← hc' i]; cases s <;> simp [h])
  obtain ⟨m, hm⟩ := exists_sum_mul_pairing_eq hC fun j => -Complex.log (c' true j / c true j)
  have key : ∀ (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
      [IsScalarTower ℂ (Yangian C ħ) V], IsNonCongruentModule C ħ V → ∃ T : V ≃ₗ[ℂ] V,
        ∀ (μ : I → ℤ), ∀ v ∈ weightSpace C ħ V (fun i => (μ i : ℂ)),
          T v = Complex.exp (∑ i, m i * (C.d i * μ i)) • v := fun V _ _ _ _ hV =>
    have := hV.1
    exists_torus m
  choose T hT using key
  refine ⟨T, ?_, ?_⟩
  · intro V _ _ _ _ hV U _ _ _ _ hU f v
    have := hV.1
    refine LinearMap.congr_fun (f := f.restrictScalars ℂ ∘ₗ (T V hV).toLinearMap)
      (g := (T U hU).toLinearMap ∘ₗ f.restrictScalars ℂ)
      (eq_of_forall_weightSpace (C := C) (ħ := ħ) fun μ v hv => ?_) v
    have hfv : f v ∈ weightSpace C ħ U (fun i => (μ i : ℂ)) := by
      rw [mem_weightSpace_iff] at hv ⊢
      exact fun i => (f.map_smul (xi C ħ i 0) v).symm.trans
        ((congrArg f (hv i)).trans ((f.restrictScalars ℂ).map_smul _ v))
    change (f.restrictScalars ℂ) (T V hV v) = T U hU (f v)
    rw [hT V hV μ v hv, hT U hU μ _ hfv, map_smul]
    rfl
  · intro V _ _ _ _ hV W _ _ _ e h
    have : IsScalarTower ℂ (QuantumAffine C q) W := .of_algebraMap_smul h.algebraMap_smul
    refine ⟨h.irrational, hV, h.q_eq, h.cHalf_smul, hc', fun s j k μ v hv φ => ?_,
      fun j v φ => ?_, h.algebraMap_smul⟩
    · have hx : ∀ (μ : I → ℤ), ∀ w ∈ QuantumAffine.weightSpace C q W μ,
          QuantumAffine.x C q (if s then 1 else -1) j k • w ∈ QuantumAffine.weightSpace C q W
            (μ + fun i => (if s then 1 else -1) * C.cartan i j) := fun μ w hw i => by
        rw [← mul_smul, QuantumAffine.k_mul_x, smul_assoc, mul_smul, hw i, smul_comm _ _ w,
          smul_smul, ← Units.val_mul, ← zpow_add]
        congr 3
        cases s <;> simp [add_comm]
      filter_upwards [h.apply_x s j k μ v hv φ] with ε hε
      rw [symm_smul_torus h (hT V hV) hx, map_smul, hε, smul_eq_mul, ← mul_assoc]
      congr 1
      have hs : -∑ i, m i * (C.d i * (((if s then 1 else -1) * C.cartan i j : ℤ) : ℂ)) =
          (if s then 1 else -1) * Complex.log (c' true j / c true j) := by
        rw [← neg_eq_iff_eq_neg.2 (hm j), mul_neg, Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        rw [CartanDatum.pairing]
        push_cast
        ring
      have hlog := Complex.exp_log (div_ne_zero (h0' true j) (h0 true j))
      rw [hs]
      cases s
      · rw [if_neg Bool.false_ne_true, neg_one_mul, Complex.exp_neg, hlog, inv_div,
          div_mul_eq_mul_div, hc, ← hc', mul_div_cancel_left₀ _ (h0' true j)]
      · rw [if_pos rfl, one_mul, hlog, div_mul_cancel₀ _ (h0 true j)]
    · have hφ : ∀ (t : ℤˣ) (k : ℤ) (μ : I → ℤ), ∀ w ∈ QuantumAffine.weightSpace C q W μ,
          QuantumAffine.phi C q t j k • w ∈ QuantumAffine.weightSpace C q W (μ + 0) :=
        fun t k μ w hw i => by
          have := LinearMap.congr_fun
            (QuantumAffine.commute_lsmul_phi_phi h.cHalf_smul 1 t i j 0 k).eq w
          rw [QuantumAffine.phi_zero] at this
          rw [add_zero]
          exact this.trans ((congrArg _ (hw i)).trans (smul_comm _ _ w))
      have hT' : ∀ (t : ℤˣ) (k : ℤ), ((T V hV).trans e).symm
          (QuantumAffine.phi C q t j k • ((T V hV).trans e) v) =
            e.symm (QuantumAffine.phi C q t j k • e v) := fun t k => by
        rw [symm_smul_torus h (hT V hV) (hφ t k)]
        simp
      simpa only [hT'] using h.apply_phi j v φ

end StatementNotions.MeromorphicTensor

end
