import Canon.NumberTheory.ArithmeticDuality.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Instances.RatLemmas

noncomputable section

open AddCommGroup

namespace DualSanity

/-- `exp(2πi ·) : ℂ → ℂ^×`, an additive-to-multiplicative homomorphism. -/
def cexpTwoPiI : ℂ →+ Additive ℂˣ :=
  AddMonoidHom.mk' (fun z => Additive.ofMul (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * z))
    (Complex.exp_ne_zero _))) fun a b => by
    change Additive.ofMul _ = Additive.ofMul (_ * _)
    congr 1
    ext
    simp [mul_add, Complex.exp_add]

/-- `exp(2πi ·)` kills `ℤ`. -/
theorem zmultiples_le_ker_cexpTwoPiI :
    AddSubgroup.zmultiples (1 : ℂ) ≤ cexpTwoPiI.ker := by
  rintro _ ⟨n, rfl⟩
  change Additive.ofMul _ = Additive.ofMul 1
  congr 1
  ext
  simp only [zsmul_eq_mul, mul_one, Units.val_mk0, Units.val_one]
  exact Complex.exp_eq_one_iff.2 ⟨n, by ring⟩

/-- The isomorphism `ℂ/ℤ → ℂ^×`, `z ↦ exp(2πiz)`. -/
def expQuot : AddCircle (1 : ℂ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift _ cexpTwoPiI zmultiples_le_ker_cexpTwoPiI

/-- `z ↦ exp(2πiz)` is a bijection `ℂ/ℤ → ℂ^×`. -/
theorem bijective_expQuot : Function.Bijective expQuot := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun u => ?_⟩
  · induction x using QuotientAddGroup.induction_on with | H z => ?_
    have h : Complex.exp (2 * Real.pi * Complex.I * z) = 1 :=
      congrArg (fun v : Additive ℂˣ => ((Additive.toMul v : ℂˣ) : ℂ)) hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    have hz : z = n := mul_left_cancel₀ h2 (by rw [hn]; ring)
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp [hz]⟩
  · refine ⟨((Complex.log (Additive.toMul u : ℂˣ) / (2 * Real.pi * Complex.I) : ℂ) :
      AddCircle (1 : ℂ)), ?_⟩
    rw [expQuot, QuotientAddGroup.lift_mk]
    apply Additive.toMul.injective
    apply Units.ext
    change Complex.exp (2 * Real.pi * Complex.I *
      (Complex.log (Additive.toMul u : ℂˣ) / (2 * Real.pi * Complex.I))) = _
    rw [mul_div_cancel₀ _ h2, Complex.exp_log (Units.ne_zero _)]

/-- For `V = k` a discrete finite field, the topological dual `V^∨ = Hom_{k,cts}(k, k)` has
exactly `#k` elements (`f ↦ f 1` identifies it with `k`).
Catalogue: nt-def-topological-dual. -/
theorem natCard_strongDual_self (k : Type*) [Field k] [Finite k] [TopologicalSpace k]
    [DiscreteTopology k] : Nat.card (StrongDual k k) = Nat.card k := by
  refine Nat.card_congr
    { toFun := fun f => f 1
      invFun := fun a => ⟨LinearMap.toSpanSingleton k k a, continuous_of_discreteTopology⟩
      left_inv := fun f => ?_
      right_inv := fun a => ?_ }
  · refine ContinuousLinearMap.ext fun c => ?_
    change c • f 1 = f c
    rw [← map_smul, smul_eq_mul, mul_one]
  · change (1 : k) • a = a
    exact one_smul k a

/-- Degenerate case: the connected group `ℝ` has no nonzero character of finite order: `ℝ* = 0`.
Catalogue: nt-not-character-groups-m-m-u-m-0-m-of-a-topological-abelian-group. -/
theorem finiteOrderDual_real_eq_bot : finiteOrderDual ℝ = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun χ hχ => ?_
  let _ : TopologicalSpace (AddCircle (1 : ℚ)) := ⊥
  have _ : DiscreteTopology (AddCircle (1 : ℚ)) := ⟨rfl⟩
  ext x
  simpa using PreconnectedSpace.constant inferInstance (show Continuous χ from hχ)
    (x := x) (y := 0)

/-- Non-instance (the discrete topology on `ℚ/ℤ` in `M*`): the reduction map `ℚ → ℚ/ℤ` is not a
character of finite order of `ℚ` with its usual topology, its kernel `ℤ` not being open.
Catalogue: nt-not-character-groups-m-m-u-m-0-m-of-a-topological-abelian-group. -/
theorem mk_notMem_finiteOrderDual_rat :
    QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) ∉ finiteOrderDual ℚ := by
  intro hχ
  let _ : TopologicalSpace (AddCircle (1 : ℚ)) := ⊥
  have _ : DiscreteTopology (AddCircle (1 : ℚ)) := ⟨rfl⟩
  have hU : IsOpen ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) ⁻¹'
      {(0 : AddCircle (1 : ℚ))}) :=
    (show Continuous (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) from hχ)
      |>.isOpen_preimage _ (isOpen_discrete _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 (by simp)
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (lt_min hε one_pos)
  have hqU := hball (show q ∈ Metric.ball (0 : ℚ) ε by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos (by exact_mod_cast hq0)]
    exact hq.trans_le (min_le_left _ _))
  simp only [Set.mem_preimage, QuotientAddGroup.mk'_apply, Set.mem_singleton_iff] at hqU
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).1 hqU
  have hq1 : (q : ℝ) < 1 := hq.trans_le (min_le_right _ _)
  rw [zsmul_eq_mul, mul_one] at hn
  have h0 : (0 : ℚ) < n := by rw [hn]; exact_mod_cast hq0
  have h1 : (n : ℚ) < 1 := by rw [hn]; exact_mod_cast hq1
  have : (0 : ℤ) < n := by exact_mod_cast h0
  have : n < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- Characterisation, easiest instance: `ℝ^u ≠ 0`; the character `x ↦ x mod ℤ` is a nonzero
continuous character of `ℝ` (so `M^u` is not `M*`).
Catalogue: nt-not-character-groups-m-m-u-m-0-m-of-a-topological-abelian-group. -/
theorem exists_unitaryDual_real_ne_zero : ∃ χ : UnitaryDual ℝ, χ ≠ 0 := by
  refine ⟨{ QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) with
    continuous_toFun := continuous_quotient_mk' }, fun h => ?_⟩
  have h' : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := DFunLike.congr_fun h (1 / 2)
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h'
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; rw [hn]; norm_num
  have : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- `χ ↦ e ∘ χ ∘ toAdd`, for `e : ℝ/ℤ ≃ₜ Circle`, as an additive isomorphism from `M^u` to
the additive form of Mathlib's `PontryaginDual (Multiplicative M)`. -/
def unitaryDualEquivPontryaginDual (M : Type*) [AddCommGroup M] [TopologicalSpace M] :
    UnitaryDual M ≃+ Additive (PontryaginDual (Multiplicative M)) where
  toFun χ := Additive.ofMul
    { toFun := fun m => AddCircle.homeomorphCircle one_ne_zero (χ m.toAdd)
      map_one' := by simp [AddCircle.homeomorphCircle_apply]
      map_mul' := fun a b => by
        simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
      continuous_toFun := (AddCircle.homeomorphCircle one_ne_zero).continuous.comp
        (χ.continuous.comp continuous_toAdd) }
  invFun ψ :=
    { toFun := fun m => (AddCircle.homeomorphCircle one_ne_zero).symm
        (Additive.toMul ψ (Multiplicative.ofAdd m))
      map_zero' := by
        apply (AddCircle.homeomorphCircle one_ne_zero).injective
        rw [ofAdd_zero, map_one, Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
          AddCircle.toCircle_zero]
      map_add' := fun a b => by
        apply (AddCircle.homeomorphCircle one_ne_zero).injective
        rw [ofAdd_add, map_mul, Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
          AddCircle.toCircle_add,
          ← AddCircle.homeomorphCircle_apply one_ne_zero,
          ← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply,
          Homeomorph.apply_symm_apply]
      continuous_toFun := (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
        ((Additive.toMul ψ).continuous.comp continuous_ofAdd) }
  left_inv χ := by
    ext m
    exact (AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply (χ m)
  right_inv ψ := by
    apply Additive.toMul.injective
    refine ContinuousMonoidHom.ext fun m => ?_
    exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply _
  map_add' χ ψ := by
    apply Additive.toMul.injective
    refine ContinuousMonoidHom.ext fun m => ?_
    change AddCircle.homeomorphCircle one_ne_zero (χ m.toAdd + ψ m.toAdd) =
      AddCircle.homeomorphCircle one_ne_zero (χ m.toAdd) *
        AddCircle.homeomorphCircle one_ne_zero (ψ m.toAdd)
    simp only [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]

/-- Characterisation (agreement with Mathlib): `M^u` is Mathlib's Pontryagin dual written
additively; `χ ↦ e ∘ χ`, for `e : ℝ/ℤ ≃ₜ Circle`, is an additive isomorphism
`M^u ≃+ Additive (PontryaginDual (Multiplicative M))`.
Catalogue: nt-not-character-groups-m-m-u-m-0-m-of-a-topological-abelian-group. -/
theorem exists_addEquiv_pontryaginDual (M : Type*) [AddCommGroup M] [TopologicalSpace M] :
    ∃ e : UnitaryDual M ≃+ Additive (PontryaginDual (Multiplicative M)),
      ∀ (χ : UnitaryDual M) (m : M), Additive.toMul (e χ) (Multiplicative.ofAdd m) =
        AddCircle.homeomorphCircle one_ne_zero (χ m) :=
  ⟨unitaryDualEquivPontryaginDual M, fun _ _ => rfl⟩

/-- Instance: `ℤ` has the generalized character `n ↦ n·i mod ℤ` (that is,
`n ↦ e^{-2πn}`), which is not unitary: its value at `1` is not the class of a real number.
Catalogue: nt-not-character-groups-m-m-u-m-0-m-of-a-topological-abelian-group. -/
theorem exists_generalizedDual_int_not_unitary :
    ∃ χ : GeneralizedDual ℤ, ∀ r : ℝ, χ 1 ≠ ((r : ℂ) : AddCircle (1 : ℂ)) := by
  refine ⟨{ zmultiplesHom _ ((Complex.I : ℂ) : AddCircle (1 : ℂ)) with
    continuous_toFun := continuous_of_discreteTopology }, fun r h => ?_⟩
  change (1 : ℤ) • ((Complex.I : ℂ) : AddCircle (1 : ℂ)) = _ at h
  rw [one_zsmul, QuotientAddGroup.eq] at h
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  have := congrArg Complex.im hn
  simp at this

/-- Characterisation (the source's remark): for discrete `M`, `χ ↦ exp(2πiχ)` is a bijection
`M^0 → M^♦`, i.e. `M^0 = M^♦`.
Catalogue: nt-not-character-groups-m-m-u-m-0-m-of-a-topological-abelian-group. -/
theorem bijective_generalizedDual_toAbstract (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] :
    Function.Bijective fun χ : GeneralizedDual M =>
      (expQuot.comp χ.toAddMonoidHom : AbstractGeneralizedDual M) := by
  let e := AddEquiv.ofBijective expQuot bijective_expQuot
  refine ⟨fun χ ψ h => ContinuousAddMonoidHom.ext fun m => bijective_expQuot.1 ?_, fun ψ => ?_⟩
  · exact DFunLike.congr_fun h m
  · refine ⟨{ (e.symm : Additive ℂˣ →+ AddCircle (1 : ℂ)).comp ψ with
      continuous_toFun := continuous_of_discreteTopology }, ?_⟩
    refine AddMonoidHom.ext fun m => ?_
    exact e.apply_symm_apply (ψ m)

/-- Non-instance: `ℝ` has a generalized character `x ↦ e^{g(x)}`, for `g : ℝ → ℚ` a `ℚ`-linear
map with `g 1 = 1`, that is not continuous; so `M^♦` is not `M^0`.
Catalogue: nt-not-character-groups-m-m-u-m-0-m-of-a-topological-abelian-group. -/
theorem exists_abstractGeneralizedDual_real_not_continuous :
    ∃ ψ : AbstractGeneralizedDual ℝ, ¬ Continuous ψ := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  let ψ : AbstractGeneralizedDual ℝ := AddMonoidHom.mk' (fun x => Additive.ofMul
    (Units.mk0 (Complex.exp (((g x : ℚ) : ℝ) : ℂ)) (Complex.exp_ne_zero _))) fun a b => by
      change Additive.ofMul _ = Additive.ofMul (_ * _)
      congr 1
      ext
      simp [Complex.exp_add]
  refine ⟨ψ, fun hψ => ?_⟩
  have hre : Continuous fun x : ℝ => Real.log
      (((Additive.toMul (ψ x) : ℂˣ) : ℂ)).re :=
    ((Complex.continuous_re.comp (Units.continuous_val.comp hψ)).log fun x => by
      change (Complex.exp (((g x : ℚ) : ℝ) : ℂ)).re ≠ 0
      rw [Complex.exp_ofReal_re]
      exact (Real.exp_pos _).ne')
  have hg' : Continuous fun x : ℝ => ((g x : ℚ) : ℝ) := by
    refine hre.congr fun x => ?_
    change Real.log (Complex.exp (((g x : ℚ) : ℝ) : ℂ)).re = _
    rw [Complex.exp_ofReal_re, Real.log_exp]
  have hgq : Continuous fun x : ℝ => g x := Rat.isEmbedding_coe_real.continuous_iff.2 hg'
  have h01 : g 0 = g 1 := (isPreconnected_range hgq).subsingleton ⟨0, rfl⟩ ⟨1, rfl⟩
  rw [map_zero, hg] at h01
  exact zero_ne_one h01

end DualSanity

end
