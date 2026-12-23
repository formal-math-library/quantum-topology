import Canon.NumberTheory.PAdicHodge.FilteredPhiNModule.Category
import Canon.NumberTheory.PAdicHodge.SemistableComparison
import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing.Sanity

open Polynomial TensorProduct PAdicHodge SemistablePeriodRingSanity

noncomputable section

namespace SemistableComparisonSanity

open ComplementaryLemmas.PeriodExample (Cris DR)

variable (p : ℕ) [Fact p.Prime]

theorem derivative_pow_support (c : ℚ) (f : ℚ[X]) :
    (Function.support fun n : ℕ ↦ (c ^ n / n.factorial) • ((derivative : Module.End ℚ ℚ[X]) ^ n) f)
      ⊆ ↑(Finset.range (f.natDegree + 1)) := by
  intro n hn
  simp only [Function.mem_support, ne_eq, Module.End.pow_apply] at hn
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hn (by rw [iterate_derivative_eq_zero (by omega), smul_zero])

theorem derivLocNil (f : ℚ[X]) : ∃ n, ((derivative : Module.End ℚ ℚ[X]) ^ n) f = 0 :=
  ⟨f.natDegree + 1, by rw [Module.End.pow_apply, iterate_derivative_eq_zero (Nat.lt_succ_self _)]⟩

theorem baseChange_monodromy_pow_tmul {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar]
    {Bcris : Type*} [CommRing Bcris] [Algebra ℚ_[p] Bcris] {K₀ K : Type*} [Field K₀] [Field K]
    [Algebra K₀ Bcris] [Algebra K₀ K] (v : KbarValuation p Kbar) (k : K) (f : Bst Bcris) (n : ℕ) :
    ((((Bst.monodromy p v).restrictScalars K₀).baseChange K) ^ n) (k ⊗ₜ[K₀] f) =
      k ⊗ₜ ((-(algebraMap ℚ_[p] Bcris ((v.toAddValuation (p : Kbar)).untopD 0 : ℚ))) ^ n •
        derivative^[n] f) := by
  rw [← LinearMap.baseChange_pow, LinearMap.baseChange_tmul, Module.End.pow_apply,
    LinearMap.coe_restrictScalars, ← Module.End.pow_apply, Bst.monodromy, _root_.smul_pow,
    LinearMap.smul_apply, Module.End.pow_apply]

/-- The zero representation `V = 0` of `G`. -/
def zeroRep (G : Type) [Group G] : FDRep ℚ_[p] G :=
  FDRep.of (Representation.trivial ℚ_[p] G (Fin 0 → ℚ_[p]))

attribute [local instance] affTopology affTrivAction

instance : RingHomSurjective (toyData p).sigma := ⟨fun x ↦ ⟨x, rfl⟩⟩

/-- `B_st = ℚ_p((t))[u]` as a representation of the group `Aff` (the toy `bstAction`). -/
def bstRep : Representation ℚ_[p] (Aff p) (Bst (Cris p)) :=
  AlgHom.toEnd.comp (bstActionHom p (toyData p))

theorem gal_smul_eq (g : Gal p) (x : ℚ_[p]) : MulSemiringAction.toRingHom (Gal p) ℚ_[p] g x = x :=
  g.commutes x

/-- The trivial semilinear action of `Gal(ℚ_p/ℚ_p)` on `ℚ_p`. -/
def trivAct (g : Gal p) : ℚ_[p] →ₛₗ[MulSemiringAction.toRingHom (Gal p) ℚ_[p] g] ℚ_[p] where
  toFun := id
  map_add' _ _ := rfl
  map_smul' a x := by
    rw [gal_smul_eq]
    rfl

/-- The line `ℚ_p` with `φ = id`, `N = 0`, `Fil^i = ℚ_p` for `i ≤ k` and `0` for `i > k`
(`k = 0`: the unit object). -/
def lineModule (k : ℤ) :
    FilteredPhiNModule p (toyData p).sigma (Gal p) ℚ_[p] (fun _ _ ↦ rfl) ℚ_[p] where
  phi := { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  phi_injective := Function.injective_id
  monodromy := 0
  monodromy_phi _ := by simp
  act := trivAct p
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl
  fil i := if i ≤ k then ⊤ else ⊥
  fil_antitone i j hij := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | omega
  iSup_fil := eq_top_iff.2 (le_iSup_of_le k (by simp))
  iInf_fil := eq_bot_iff.2 (iInf_le_of_le (k + 1) (by simp [show ¬ (k + 1 ≤ k) by omega]))
  map_mem_fil g i x hx := by
    split_ifs at hx ⊢
    · exact Submodule.mem_top
    · rw [Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]

theorem lineModule_phi (k : ℤ) (d : ℚ_[p]) : (lineModule p k).phi d = d := rfl

/-- `φ = diag(1, p)` on `ℚ_p²`. -/
def nilPhi : (Fin 2 → ℚ_[p]) →ₛₗ[(toyData p).sigma] (Fin 2 → ℚ_[p]) where
  toFun d := ![d 0, p * d 1]
  map_add' d d' := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' a d := by
    ext i
    fin_cases i <;> simp [toyData, mul_left_comm]

/-- `N e₁ = 0`, `N e₂ = e₁` on `ℚ_p²`. -/
def nilN : (Fin 2 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]) where
  toFun d := ![d 1, 0]
  map_add' d d' := by
    ext i
    fin_cases i <;> simp
  map_smul' a d := by
    ext i
    fin_cases i <;> simp

/-- The trivial action of `Gal(ℚ_p/ℚ_p)` on `ℚ_p²`. -/
def trivAct₂ (g : Gal p) :
    (Fin 2 → ℚ_[p]) →ₛₗ[MulSemiringAction.toRingHom (Gal p) ℚ_[p] g] (Fin 2 → ℚ_[p]) where
  toFun := id
  map_add' _ _ := rfl
  map_smul' a x := by
    rw [gal_smul_eq]
    rfl

/-- `Fil^i = ℚ_p²` (`i ≤ 0`), `ℚ_p e₂` (`i = 1`), `0` (`i ≥ 2`), on `ℚ_p ⊗ ℚ_p² ≅ ℚ_p²`. -/
def nilFil (i : ℤ) : Submodule ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) :=
  if i ≤ 0 then ⊤ else if i = 1 then
    (ℚ_[p] ∙ (Pi.single 1 1 : Fin 2 → ℚ_[p])).comap (TensorProduct.lid ℚ_[p] _).toLinearMap
  else ⊥

/-- The filtered `(φ, N)`-module `ℚ_p²` with `N ≠ 0`. -/
def nilModule :
    FilteredPhiNModule p (toyData p).sigma (Gal p) ℚ_[p] (fun _ _ ↦ rfl) (Fin 2 → ℚ_[p]) where
  phi := nilPhi p
  phi_injective d d' h := by
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [nilPhi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact mul_left_cancel₀ hp h1
  monodromy := nilN p
  monodromy_phi d := by
    ext i
    fin_cases i <;> simp [nilN, nilPhi, nsmul_eq_mul]
  act := trivAct₂ p
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl
  fil := nilFil p
  fil_antitone i j hij := by
    simp only [nilFil]
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  iSup_fil := eq_top_iff.2 (le_iSup_of_le 0 (by simp [nilFil]))
  iInf_fil := eq_bot_iff.2 (iInf_le_of_le 2 (by simp [nilFil]))
  map_mem_fil g i x hx := by
    have hid : ∀ y, TensorProduct.map (PhiNGModule.galoisSemilinear ℚ_[p] (fun _ _ ↦ rfl) g)
        (trivAct₂ p g) y = y := fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => exact map_zero _
      | tmul a d =>
        rw [TensorProduct.map_tmul]
        exact congrArg (· ⊗ₜ[ℚ_[p]] d) (g.commutes a)
      | add y z hy hz => rw [map_add, hy, hz]
    rw [hid]
    exact hx

theorem nilModule_monodromy_sq : (nilModule p).monodromy ^ 2 = 0 :=
  LinearMap.ext fun d ↦ funext fun i ↦ by
    fin_cases i <;> simp [nilModule, nilN, pow_two]

theorem nilModule_locNil (x : ℚ_[p] ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) :
    ∃ n, ((nilModule p).monodromy.baseChange ℚ_[p] ^ n) x = 0 :=
  ⟨2, by rw [← LinearMap.baseChange_pow, nilModule_monodromy_sq, LinearMap.baseChange_zero,
    LinearMap.zero_apply]⟩

theorem nilModule_sq_apply (x : ℚ_[p] ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) :
    ((nilModule p).monodromy.baseChange ℚ_[p] ^ 2) x = 0 := by
  rw [← LinearMap.baseChange_pow, nilModule_monodromy_sq, LinearMap.baseChange_zero,
    LinearMap.zero_apply]

theorem nilModule_monodromy_ne_zero : (nilModule p).monodromy ≠ 0 := fun h ↦ by
  have := congrFun (LinearMap.congr_fun h (Pi.single 1 1)) 0
  simp [nilModule, nilN] at this

/-- `ν(X) = X + c` for `N = d/dX`: the sign of `c` (`ν = exp(c N)`, not `exp(−c N)`).
Catalogue: nt-con-the-automorphism-and-the-change-of-logarithm-formula-for-the. -/
theorem changeOfLog_derivative_X (c : ℚ) : changeOfLog derivative derivLocNil c X = X + C c := by
  simp only [changeOfLog, LinearMap.coe_mk, AddHom.coe_mk]
  rw [finsum_eq_sum_of_support_subset _ (derivative_pow_support c X)]
  simp [Finset.sum_range_succ, Module.End.pow_apply, smul_eq_C_mul]

/-- `ν(X²)(0) = c²` for `N = d/dX`, `c = 3`: the `1/n!` (without it one gets `2c²`).
Catalogue: nt-con-the-automorphism-and-the-change-of-logarithm-formula-for-the. -/
theorem changeOfLog_derivative_X_sq_eval :
    (changeOfLog derivative derivLocNil (3 : ℚ) (X ^ 2)).eval 0 = 9 := by
  simp only [changeOfLog, LinearMap.coe_mk, AddHom.coe_mk]
  rw [finsum_eq_sum_of_support_subset _ (derivative_pow_support 3 (X ^ 2))]
  norm_num [Finset.sum_range_succ, Module.End.pow_apply, eval_finsetSum, derivative_X_pow,
    Function.iterate_succ_apply']

/-- `ν = 1 + c N` on a vector killed by `N²` (the sign and the first two terms).
Catalogue: nt-con-the-automorphism-and-the-change-of-logarithm-formula-for-the. -/
theorem changeOfLog_of_sq {R M : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
    (N : Module.End R M) (hN : ∀ x, ∃ n, (N ^ n) x = 0) (c : R) (x : M) (h : (N ^ 2) x = 0) :
    changeOfLog N hN c x = x + c • N x := by
  simp only [changeOfLog, LinearMap.coe_mk, AddHom.coe_mk]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    simp only [Function.mem_support] at hn
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h')
    exact hn (by
      rw [show (N ^ (2 + k)) x = 0 by rw [add_comm, pow_add, Module.End.mul_apply, h, map_zero],
        smul_zero])

section Generic

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {Bcris : Type*}
  [CommRing Bcris] [Algebra ℚ_[p] Bcris] {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris]
  [Algebra K₀ K]

/-- `ν(1 ⊗ u) = 1 ⊗ u + c ⊗ N_{v₀}(u)`, `N_{v₀}(u) = −v₀(p)`: catches `ν` built at `−c`.
Catalogue: nt-con-the-automorphism-and-the-change-of-logarithm-formula-for-the. -/
theorem bstChangeOfLog_tmul_X [CharZero K] (v₀ : KbarValuation p Kbar) (c : K) :
    bstChangeOfLog p v₀ c ((1 : K) ⊗ₜ[K₀] (X : Bst Bcris)) = (1 : K) ⊗ₜ X +
      c ⊗ₜ ((-(algebraMap ℚ_[p] Bcris ((v₀.toAddValuation (p : Kbar)).untopD 0 : ℚ))) • 1) := by
  simp only [bstChangeOfLog, changeOfLog, LinearMap.coe_mk, AddHom.coe_mk]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2) ?_]
  · simp [Finset.sum_range_succ, baseChange_monodromy_pow_tmul, smul_tmul']
  · intro n hn
    simp only [Function.mem_support, ne_eq, baseChange_monodromy_pow_tmul] at hn
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    rw [iterate_derivative_eq_zero (natDegree_X_le.trans_lt (by omega)), smul_zero, tmul_zero,
      smul_zero] at hn
    exact hn rfl

/-- `ν` fixes `K ⊗ B_cris` (here `1 ⊗ 1`).
Catalogue: nt-con-the-automorphism-and-the-change-of-logarithm-formula-for-the. -/
theorem bstChangeOfLog_tmul_one [CharZero K] (v₀ : KbarValuation p Kbar) (c : K) :
    bstChangeOfLog p v₀ c ((1 : K) ⊗ₜ[K₀] (1 : Bst Bcris)) = 1 ⊗ₜ 1 := by
  simp only [bstChangeOfLog, changeOfLog, LinearMap.coe_mk, AddHom.coe_mk]
  rw [finsum_eq_single _ 0 fun n hn ↦ by
    rw [baseChange_monodromy_pow_tmul, iterate_derivative_eq_zero
      (natDegree_one.trans_lt (Nat.pos_of_ne_zero hn)), smul_zero, tmul_zero, smul_zero]]
  simp

/-- The change-of-logarithm formula on `u`: `ι_{log,K} ∘ ν = ι_{log₀,K}` when `v₀(p) = 1`,
`log₀ p = 0`, `c = log p` (with `N₀ = −d/du`, `ι(u) = ℓ + log p`): catches the sign of `ν`.
Catalogue: nt-con-the-automorphism-and-the-change-of-logarithm-formula-for-the. -/
theorem liftBaseChange_logEmbedding_bstChangeOfLog [CharZero K] {G : Type} [Group G]
    [MulSemiringAction G Kbar] {BdR : Type*} [Field BdR] [Algebra Bcris BdR] [Algebra Kbar BdR]
    [Algebra K BdR] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
    (v₀ : KbarValuation p Kbar) (hv₀ : (v₀.toAddValuation (p : Kbar)).untopD 0 = 1)
    (log log₀ : GaloisLogarithm p Kbar G) (hlog₀ : log₀.toFun p = 0) (ℓ : BdR) (c : K)
    (hc : algebraMap K BdR c = algebraMap Kbar BdR (log.toFun p)) :
    ((Bst.logEmbedding p log ℓ).restrictScalars K₀).toLinearMap.liftBaseChange K
        (bstChangeOfLog p v₀ c ((1 : K) ⊗ₜ[K₀] (X : Bst Bcris))) =
      ((Bst.logEmbedding p log₀ ℓ).restrictScalars K₀).toLinearMap.liftBaseChange K
        ((1 : K) ⊗ₜ[K₀] (X : Bst Bcris)) := by
  rw [bstChangeOfLog_tmul_X, hv₀, map_add, LinearMap.liftBaseChange_tmul,
    LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
  simp [Bst.logEmbedding, hlog₀, Algebra.smul_def, hc]

variable {G : Type} [Group G] [MulSemiringAction G Kbar] {BdR : Type*} [Field BdR]
  [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K BdR] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] {V : Type*}
  [AddCommGroup V] [Module ℚ_[p] V]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] in
/-- `φ(u ⊗ w) = p u ⊗ w`: catches `φ` forgotten on `B_st`.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
theorem bstTensorFrobenius_X_tmul (P : PeriodData p K₀ K Kbar G Bcris BdR) (w : V) :
    bstTensorFrobenius p P ((X : Bst Bcris) ⊗ₜ[ℚ_[p]] w) = (C (p : Bcris) * X) ⊗ₜ w := by
  simp [bstTensorFrobenius, PeriodData.bstFrobenius]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] in
/-- `φ(1 ⊗ w) = 1 ⊗ w`: catches `φ` acting on `V`.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
theorem bstTensorFrobenius_one_tmul (P : PeriodData p K₀ K Kbar G Bcris BdR) (w : V) :
    bstTensorFrobenius p P ((1 : Bst Bcris) ⊗ₜ[ℚ_[p]] w) = 1 ⊗ₜ w := by
  simp [bstTensorFrobenius]

/-- `N(u ⊗ w) = −v(p) ⊗ w`: catches `d/du` without the factor `−v(p)`.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
theorem bstTensorMonodromy_X_tmul (v : KbarValuation p Kbar) (w : V) :
    bstTensorMonodromy (K₀ := K₀) p v ((X : Bst Bcris) ⊗ₜ[ℚ_[p]] w) =
      ((-(algebraMap ℚ_[p] Bcris ((v.toAddValuation (p : Kbar)).untopD 0 : ℚ))) • 1) ⊗ₜ w := by
  simp [bstTensorMonodromy, Bst.monodromy]

/-- `N ⊗ 1` agrees with Mathlib's `AlgebraTensorModule.map N id` on `u ⊗ w`.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
theorem bstTensorMonodromy_eq_map (v : KbarValuation p Kbar) (w : V) :
    bstTensorMonodromy (K₀ := K₀) p v ((X : Bst Bcris) ⊗ₜ[ℚ_[p]] w) =
      AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀) LinearMap.id
        ((X : Bst Bcris) ⊗ₜ[ℚ_[p]] w) := by
  simp only [bstTensorMonodromy]

/-- `B_cris ⊗ V ⊆ (B_st ⊗ V)^{N = 0}`.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
theorem bstTensorMonodromy_C_tmul (v : KbarValuation p Kbar) (b : Bcris) (w : V) :
    bstTensorMonodromy (K₀ := K₀) p v ((C b : Bst Bcris) ⊗ₜ[ℚ_[p]] w) = 0 := by
  simp [bstTensorMonodromy, Bst.monodromy]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] in
/-- `g(u ⊗ w) = (u + κ(g)) ⊗ g w`: catches an action on `B_st` only (`g ⊗ 1`).
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
theorem bstTensorAction_X_tmul (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (ρ : Representation ℚ_[p] G V) (g : G) (w : V) :
    bstTensorAction p P ρ g ((X : Bst Bcris) ⊗ₜ[ℚ_[p]] w) = (X + C (P.cocycle g)) ⊗ₜ ρ g w := by
  simp [bstTensorAction, PeriodData.bstAction]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] in
/-- `g ⊗ g` agrees with Mathlib's `AlgebraTensorModule.map (g on B_st) (ρ g)` on `u ⊗ w`.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
theorem bstTensorAction_eq_map (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (ρ : Representation ℚ_[p] G V) (g : G) (w : V) :
    bstTensorAction p P ρ g ((X : Bst Bcris) ⊗ₜ[ℚ_[p]] w) =
      AlgebraTensorModule.map (P.bstAction p g).toLinearMap (ρ g)
        ((X : Bst Bcris) ⊗ₜ[ℚ_[p]] w) := by
  simp only [bstTensorAction]

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] in
/-- `D_st(V)` is the fixed part of `B_st ⊗ V` under `bstTensorAction`.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
theorem mem_invariants_iff (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (ρ : Representation ℚ_[p] G V) (x : Bst Bcris ⊗[ℚ_[p]] V) :
    x ∈ PeriodData.invariants p (P.bstAction p) ρ ↔ ∀ g, bstTensorAction p P ρ g x = x := by
  simp [PeriodData.invariants, bstTensorAction]

variable [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G] {G' : Type*} [Group G']
  [MulSemiringAction G' K₀] [MulSemiringAction G' K]
  {hG' : ∀ (g : G') (a : K₀), algebraMap K₀ K (g • a) = g • algebraMap K₀ K a}
  {D : Type*} [AddCommGroup D] [Module K₀ D]

/-- Every filtered `(φ, N)`-module on `D = 0` is admissible, with witness `V = 0`: catches an
admissibility that cannot be met at all.
Catalogue: nt-def-admissible-filtered-phi-n-module. -/
theorem isAdmissible_of_subsingleton [Subsingleton D] (P : PeriodData p K₀ K Kbar G Bcris BdR)
    [RingHomSurjective P.sigma] (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (M : FilteredPhiNModule p P.sigma G' K hG' D) : M.IsAdmissible p P v log := by
  have : Subsingleton (zeroRep p G).V := inferInstanceAs (Subsingleton (Fin 0 → ℚ_[p]))
  refine ⟨fun _ _ ↦ Subsingleton.elim _ _, zeroRep p G, ⟨fun w ↦ ?_, ?_⟩,
    LinearEquiv.ofSubsingleton _ _, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _,
    fun i ↦ ?_⟩
  · let _ : TopologicalSpace (zeroRep p G).V := moduleTopology ℚ_[p] _
    exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · ext x
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _⟩

/-- The filtered module `(K₀, φ = p^{-i} σ, N = 0)` with Hodge jump `-i` is admissible, with witness
`V = ℚ_p(i)`: catches a wrong sign of `i` in `φ` or in the filtration.
Catalogue: nt-def-admissible-filtered-phi-n-module. -/
theorem rankOne_isAdmissible [Subsingleton G'] (P : PeriodData p K₀ K Kbar G Bcris BdR)
    [RingHomSurjective P.sigma] (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (hχ : Continuous fun g ↦ (characterQ p P g : ℚ_[p])) (i : ℤ) (hp : (p : K₀) ^ (-i) ≠ 0) :
    (FilteredPhiNModule.rankOne p P.sigma G' K hG' ((p : K₀) ^ (-i)) hp (-i)).IsAdmissible
      p P v log := by
  have hd : tateVec p P i ≠ 0 := fun h ↦ by
    have h1 := (tateVec_mem_dstFil_iff p P log i (1 - i)).1 (by
      rw [h, tmul_zero]
      exact zero_mem _)
    omega
  have hspan : ∀ x : PeriodData.invariants p (P.bstAction p) (tateRep p P i),
      ∃ a : K₀, a • tateVec p P i = x := fun x ↦ by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((invariants_tateRep p P i).le x.2)
    exact ⟨a, Subtype.ext ha⟩
  let e : K₀ ≃ₗ[K₀] PeriodData.invariants p (P.bstAction p) (tateRep p P i) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton K₀ _ (tateVec p P i))
      ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ (smul_eq_zero.1 ha).resolve_right hd, hspan⟩
  have he : ∀ a, e a = a • tateVec p P i := fun _ ↦ rfl
  have hK : ∀ x : K ⊗[K₀] PeriodData.invariants p (P.bstAction p) (tateRep p P i),
      ∃ k : K, k • ((1 : K) ⊗ₜ[K₀] tateVec p P i) = x := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_smul _ _⟩
    | tmul k d =>
      obtain ⟨a, rfl⟩ := hspan d
      exact ⟨a • k, by rw [smul_tmul', smul_eq_mul, mul_one, smul_tmul]⟩
    | add x y hx hy =>
      obtain ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩ := And.intro hx hy
      exact ⟨k + l, add_smul _ _ _⟩
  have hφ : ∀ x, (e ((p : K₀) ^ (-i) * P.sigma (e.symm x))).1 = bstTensorFrobenius p P x.1 :=
    fun x ↦ by
      obtain ⟨a, rfl⟩ := e.surjective x
      refine congrArg Subtype.val (a₂ := dstFrobenius p P _ (e a)) ?_
      rw [e.symm_apply_apply, he, he, map_smulₛₗ, dstFrobenius_tateVec, smul_smul, mul_comm]
  have hN : ∀ x, (e ((0 : K₀ →ₗ[K₀] K₀) (e.symm x))).1 = bstTensorMonodromy (K₀ := K₀) p v x.1 :=
    fun x ↦ by
      obtain ⟨a, rfl⟩ := e.surjective x
      refine congrArg Subtype.val (a₂ := dstMonodromy p P v _ (e a)) ?_
      rw [LinearMap.zero_apply, map_zero, he, map_smul, dstMonodromy_tateVec, smul_zero]
  have hfil : ∀ j, (dstFil p P log (tateRep p P i) j).map (e.symm.toLinearMap.baseChange K) =
      if j ≤ -i then ⊤ else ⊥ := fun j ↦ by
    have h := tateVec_mem_dstFil_iff p P log i j
    split_ifs with hj
    · have htop : dstFil p P log (tateRep p P i) j = ⊤ := eq_top_iff.2 fun x _ ↦ by
        obtain ⟨k, rfl⟩ := hK x
        exact Submodule.smul_mem _ _ (h.2 hj)
      rw [htop, Submodule.map_top, LinearMap.range_eq_top, LinearMap.baseChange_eq_ltensor]
      exact LinearMap.lTensor_surjective _ e.symm.surjective
    · have hbot : dstFil p P log (tateRep p P i) j = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx ↦ by
        obtain ⟨k, rfl⟩ := hK x
        rcases eq_or_ne k 0 with rfl | hk
        · exact zero_smul _ _
        · exact absurd (h.1 ((Submodule.smul_mem_iff _ hk).1 hx)) hj
      rw [hbot, Submodule.map_bot]
  exact ⟨fun _ _ ↦ rfl, FDRep.of (tateRep p P i), ⟨(tateRep_mem_repCris p P hχ i).1,
    isAdmissible_tateRep p P i⟩, e.symm, hφ, hN, hfil⟩

/-- The same module is an admissible filtered `φ`-module.
Catalogue: nt-def-admissible-filtered-module. -/
theorem rankOne_isAdmissiblePhiModule [Subsingleton G'] (P : PeriodData p K₀ K Kbar G Bcris BdR)
    [RingHomSurjective P.sigma] (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (hχ : Continuous fun g ↦ (characterQ p P g : ℚ_[p])) (i : ℤ) (hp : (p : K₀) ^ (-i) ≠ 0) :
    (FilteredPhiNModule.rankOne p P.sigma G' K hG' ((p : K₀) ^ (-i)) hp (-i)).IsAdmissiblePhiModule
      p P v log :=
  ⟨rfl, rankOne_isAdmissible p P v log hχ i hp⟩

/-- Every filtered `φ`-module on `D = 0` is an admissible filtered `φ`-module.
Catalogue: nt-def-admissible-filtered-module. -/
theorem isAdmissiblePhiModule_of_subsingleton [Subsingleton D]
    (P : PeriodData p K₀ K Kbar G Bcris BdR) [RingHomSurjective P.sigma]
    (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (M : FilteredPhiNModule p P.sigma G' K hG' D) : M.IsAdmissiblePhiModule p P v log :=
  ⟨LinearMap.ext fun _ ↦ Subsingleton.elim _ _, isAdmissible_of_subsingleton p P v log M⟩

/-- A module with `N ≠ 0` is not an admissible filtered `φ`-module: catches a dropped `N = 0`.
Catalogue: nt-def-admissible-filtered-module. -/
theorem not_isAdmissiblePhiModule_of_monodromy_ne_zero (P : PeriodData p K₀ K Kbar G Bcris BdR)
    [RingHomSurjective P.sigma] (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (M : FilteredPhiNModule p P.sigma G' K hG' D) (hM : M.monodromy ≠ 0) :
    ¬ M.IsAdmissiblePhiModule p P v log :=
  fun h ↦ hM h.1

end Generic

/-- The `B_cris`-embedding `ι : B_st → B_dR`, `u ↦ ℓ = s t`, of the toy data. -/
def toyEmbedding : Bst (Cris p) →ₐ[Cris p] DR p :=
  aeval (toyData p).logQuot

theorem toyEmbedding_X : toyEmbedding p X = (toyData p).logQuot :=
  aeval_X _

theorem toyEmbedding_C (b : Cris p) : toyEmbedding p (C b) = algebraMap (Cris p) (DR p) b :=
  aeval_C _ _

/-- `1 ⊗ f ∈ Fil^i (B_st)_K` if and only if `v_dR(ι(f)) ≥ i`. -/
theorem mem_bstFil_iff (i : ℤ) (f : Bst (Cris p)) :
    (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] f ∈ bstFil p (toyData p) (toyEmbedding p) i ↔
      (i : WithTop ℤ) ≤ (toyData p).ord (toyEmbedding p f) := by
  rw [bstFil, Submodule.mem_comap, LinearMap.liftBaseChange_tmul, one_smul]
  rfl

/-- `u ∈ Fil^1` and `u ∉ Fil^2` for `ι = (u ↦ s t)`: catches an index shift or a filtration not
pulled back along `ι`.
Catalogue: nt-con-the-automorphism-and-the-change-of-logarithm-formula-for-the. -/
theorem X_mem_bstFil_iff (i : ℤ) :
    (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (X : Bst (Cris p)) ∈ bstFil p (toyData p) (toyEmbedding p) i ↔ i ≤ 1 := by
  have h : (toyData p).ord (toyData p).logQuot = ((1 : ℤ) : WithTop ℤ) :=
    ComplementaryLemmas.PeriodExample.ord_log p
  rw [mem_bstFil_iff, toyEmbedding_X, h, WithTop.coe_le_coe]

/-- `1 ∈ Fil^0` and `1 ∉ Fil^1`: catches `Fil^1 = everything`.
Catalogue: nt-con-the-automorphism-and-the-change-of-logarithm-formula-for-the. -/
theorem one_mem_bstFil_iff (i : ℤ) :
    (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (1 : Bst (Cris p)) ∈ bstFil p (toyData p) (toyEmbedding p) i ↔ i ≤ 0 := by
  rw [mem_bstFil_iff, map_one, AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_le_coe]

/-- `u ⊗ w ∈ Fil^1 (B_st ⊗ V)_K`: catches an intersection over `w` instead of the span.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
theorem tmul_mem_bstTensorFil_one (w : ℚ_[p]) :
    (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] ((X : Bst (Cris p)) ⊗ₜ[ℚ_[p]] w) ∈
      bstTensorFil p (toyData p) (toyEmbedding p) 1 :=
  Submodule.mem_iSup_of_mem w (Submodule.mem_map.2 ⟨_, (X_mem_bstFil_iff p 1).2 le_rfl, by simp⟩)

/-- `1 ⊗ (1 ⊗ w) ∈ Fil^0 (B_st ⊗ V)_K`: catches the intersection over `w` (which is `0`) and an
index shift.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
theorem one_tmul_mem_bstTensorFil_zero (w : ℚ_[p]) :
    (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] ((1 : Bst (Cris p)) ⊗ₜ[ℚ_[p]] w) ∈
      bstTensorFil p (toyData p) (toyEmbedding p) 0 :=
  Submodule.mem_iSup_of_mem w (Submodule.mem_map.2 ⟨_, (one_mem_bstFil_iff p 0).2 le_rfl, by simp⟩)

/-- `1 ⊗ (1 ⊗ 1) ∉ Fil^1 (B_st ⊗ V)_K`: the map `k ⊗ (b ⊗ w) ↦ k w ι(b)` sends `Fil^1 (B_st ⊗ V)_K`
to `Fil^1 B_dR`, which does not contain `1`; catches `Fil^1 = everything`.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
theorem one_tmul_one_tmul_not_mem_bstTensorFil_one :
    (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] ((1 : Bst (Cris p)) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])) ∉
      bstTensorFil p (toyData p) (toyEmbedding p) 1 := by
  let ι : Bst (Cris p) →ₗ[ℚ_[p]] DR p := ((toyEmbedding p).restrictScalars ℚ_[p]).toLinearMap
  let Φ : ℚ_[p] ⊗[ℚ_[p]] (Bst (Cris p) ⊗[ℚ_[p]] ℚ_[p]) →ₗ[ℚ_[p]] DR p :=
    ι.liftBaseChange ℚ_[p] ∘ₗ (TensorProduct.rid ℚ_[p] (Bst (Cris p))).toLinearMap.lTensor ℚ_[p]
  have hle : bstTensorFil p (toyData p) (toyEmbedding p) 1 ≤ ((toyData p).fil 1).comap Φ := by
    refine iSup_le fun w ↦ Submodule.map_le_iff_le_comap.2 fun x hx ↦ ?_
    rw [Submodule.mem_comap, Submodule.mem_comap]
    rw [bstFil, Submodule.mem_comap] at hx
    have key : ∀ y : ℚ_[p] ⊗[ℚ_[p]] Bst (Cris p), Φ (LinearMap.baseChange ℚ_[p]
        ((TensorProduct.mk ℚ_[p] (Bst (Cris p)) ℚ_[p]).flip w) y) = w • ι.liftBaseChange ℚ_[p] y :=
      fun y ↦ by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul k b =>
          simp only [Φ, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.flip_apply,
            TensorProduct.mk_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
            TensorProduct.rid_tmul, LinearMap.liftBaseChange_tmul, LinearMap.map_smul, smul_comm w]
        | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, smul_add]
    exact (key x).symm ▸ Submodule.smul_mem _ w hx
  intro h
  have h1 : (toyEmbedding p) 1 ∈ (toyData p).fil 1 := by simpa [Φ, ι] using hle h
  exact absurd ((one_mem_bstFil_iff p 1).1 ((mem_bstFil_iff p 1 1).2 h1)) (by decide)

/-- `w ↦ w` is `G`-equivariant for the trivial representation.
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
theorem toSpanSingleton_one_mem_dstDual :
    LinearMap.toSpanSingleton ℚ_[p] (Bst (Cris p)) 1 ∈
      dstDual p (toyData p) (trivRep p (Aff p)) := by
  simp [dstDual, trivRep]

/-- `w ↦ w` is not `G`-equivariant for the sign character: catches a `D*_st` that ignores `ρ`.
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
theorem toSpanSingleton_one_not_mem_dstDual_sign :
    LinearMap.toSpanSingleton ℚ_[p] (Bst (Cris p)) 1 ∉ dstDual p (toyData p) (affSign p) := by
  intro h
  have h1 := h (ComplementaryLemmas.PeriodExample.SignedAffine.minus p) 1
  rw [affSign_minus, map_neg, toyData_bstAction_minus, LinearMap.toSpanSingleton_apply_one] at h1
  have h2 : (2 : ℚ_[p]) • (1 : Bst (Cris p)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact one_ne_zero ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The identity of `B_st` is `G`-equivariant for `ρ = ` the action on `B_st` itself (`u` is moved
by translations): catches a `D*_st` that ignores `ρ`.
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
theorem id_mem_dstDual_bstRep : LinearMap.id ∈ dstDual p (toyData p) (bstRep p) :=
  fun _ _ ↦ rfl

/-- `φ ∘ id` sends `u` to `p u`: catches a sign or a missing `φ` in the Frobenius of `D*_st`.
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
theorem dstDualFrobenius_id_X :
    (dstDualFrobenius p (toyData p) (bstRep p) ⟨LinearMap.id, id_mem_dstDual_bstRep p⟩).1 X =
      C (p : Cris p) * X := by
  simp [dstDualFrobenius, bstFrobenius_X]

/-- `N ∘ id` sends `u` to `−v(p)`: catches the sign of the monodromy of `D*_st`.
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
theorem dstDualMonodromy_id_X (v : KbarValuation p ℚ_[p]) :
    (dstDualMonodromy p (toyData p) v (bstRep p) ⟨LinearMap.id, id_mem_dstDual_bstRep p⟩).1 X =
      (-(algebraMap ℚ_[p] (Cris p) ((v.toAddValuation (p : ℚ_[p])).untopD 0 : ℚ))) • 1 := by
  simp [dstDualMonodromy, Bst.monodromy]

/-- `φ` fixes `w ↦ w` (`φ(1) = 1`).
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
theorem dstDualFrobenius_toSpanSingleton_one :
    dstDualFrobenius p (toyData p) (trivRep p (Aff p)) ⟨_, toSpanSingleton_one_mem_dstDual p⟩ =
      ⟨_, toSpanSingleton_one_mem_dstDual p⟩ :=
  Subtype.ext <| LinearMap.ext fun w ↦ by simp [dstDualFrobenius]

/-- `N` kills the `B_cris`-valued `w ↦ w`.
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
theorem dstDualMonodromy_toSpanSingleton_one (v : KbarValuation p ℚ_[p]) :
    dstDualMonodromy p (toyData p) v (trivRep p (Aff p))
      ⟨_, toSpanSingleton_one_mem_dstDual p⟩ = 0 :=
  Subtype.ext <| LinearMap.ext fun w ↦ by simp [dstDualMonodromy, Bst.monodromy]

/-- `N φ = p φ N` on `D*_st`.
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
theorem dstDualMonodromy_dstDualFrobenius (v : KbarValuation p ℚ_[p])
    (h : dstDual p (toyData p) (bstRep p)) :
    dstDualMonodromy p (toyData p) v (bstRep p) (dstDualFrobenius p (toyData p) _ h) =
      (p : ℚ_[p]) • dstDualFrobenius p (toyData p) _ (dstDualMonodromy p (toyData p) v _ h) :=
  Subtype.ext <| LinearMap.ext fun w ↦ by
    simp [dstDualMonodromy, dstDualFrobenius, monodromy_bstFrobenius]
    rw [Algebra.smul_def, map_natCast]

/-- `D*_st` is contravariant, `D*_st(f' ∘ f) = D*_st(f) ∘ D*_st(f')`: catches a sign.
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
theorem dstDualMap_comp {U V W : Type*} [AddCommGroup U] [Module ℚ_[p] U] [AddCommGroup V]
    [Module ℚ_[p] V] [AddCommGroup W] [Module ℚ_[p] W] {ρ : Representation ℚ_[p] (Aff p) U}
    {ρ' : Representation ℚ_[p] (Aff p) V} {ρ'' : Representation ℚ_[p] (Aff p) W}
    (f : U →ₗ[ℚ_[p]] V) (hf : ∀ g, f ∘ₗ ρ g = ρ' g ∘ₗ f) (f' : V →ₗ[ℚ_[p]] W)
    (hf' : ∀ g, f' ∘ₗ ρ' g = ρ'' g ∘ₗ f') :
    dstDualMap p (toyData p) f hf ∘ₗ dstDualMap p (toyData p) f' hf' =
      dstDualMap p (toyData p) (f' ∘ₗ f) fun g ↦ by
        rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hf', LinearMap.comp_assoc] :=
  LinearMap.ext fun _ ↦ Subtype.ext (LinearMap.comp_assoc _ _ _).symm

/-- `D*_st(2 · id)` doubles: `(w ↦ w) ↦ (w ↦ 2 w)`; catches a sign or a dropped `f`.
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
theorem dstDualMap_two_smul_apply :
    (dstDualMap p (toyData p) (ρ := trivRep p (Aff p)) (ρ' := trivRep p (Aff p))
      ((2 : ℚ_[p]) • LinearMap.id) (fun _ ↦ by simp [trivRep, Module.End.one_eq_id])
      ⟨_, toSpanSingleton_one_mem_dstDual p⟩).1 1 = (2 : ℚ_[p]) • (1 : Bst (Cris p)) := by
  simp [dstDualMap]

theorem eq_smul_one_tmul_one (x : ℚ_[p] ⊗[ℚ_[p]] ℚ_[p]) :
    x = TensorProduct.lid ℚ_[p] ℚ_[p] x • ((1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])) :=
  (TensorProduct.lid ℚ_[p] ℚ_[p]).injective (by simp)

/-- `1 ↦ 1` is a morphism of filtered `(φ, N)`-modules from the unit object to `B_st`: catches
`Fil^i D_K` compared with `Fil^{i+1}`.
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
theorem algebraMap_mem_vstDual (v : KbarValuation p ℚ_[p]) :
    Algebra.linearMap ℚ_[p] (Bst (Cris p)) ∈
      vstDual p (toyData p) v (toyEmbedding p) (lineModule p 0) := by
  simp only [vstDual, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq]
  refine ⟨fun d ↦ ?_, fun d ↦ ?_, fun i ↦ ?_⟩
  · simp only [Algebra.linearMap_apply, lineModule_phi, AlgHom.commutes]
  · simp [lineModule, Bst.monodromy]
  · by_cases hi : i ≤ 0
    · refine Submodule.map_le_iff_le_comap.2 fun x _ ↦ ?_
      rw [Submodule.mem_comap, eq_smul_one_tmul_one p x, map_smul, LinearMap.baseChange_tmul,
        Algebra.linearMap_apply, map_one]
      exact Submodule.smul_mem _ _ ((one_mem_bstFil_iff p i).2 hi)
    · simp [lineModule, hi]

/-- `1 ↦ u` is not a morphism: `φ(u) = p u ≠ u`; catches a `V*_st` without `f φ = φ f`.
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
theorem toSpanSingleton_X_not_mem_vstDual (v : KbarValuation p ℚ_[p]) :
    LinearMap.toSpanSingleton ℚ_[p] (Bst (Cris p)) X ∉
      vstDual p (toyData p) v (toyEmbedding p) (lineModule p 0) := by
  intro h
  have h1 := congrArg (Polynomial.coeff · 1) (h.1 1)
  simp [lineModule_phi, bstFrobenius_X] at h1
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] (Cris p)).injective
  exact absurd h1 (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne)

/-- `B_cris^{φ = 1} = ℚ_p` for the toy data. -/
theorem exact_frobenius_sub_one : Function.Exact (Algebra.linearMap ℚ_[p] (Cris p))
    ((toyData p).frobenius.toLinearMap - (LinearMap.id : Cris p →ₗ[ℚ_[p]] Cris p)) := fun b ↦ by
  rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  refine ⟨fun h ↦ ComplementaryLemmas.PeriodExample.exists_algebraMap_eq_of_frobenius p h, ?_⟩
  rintro ⟨a, rfl⟩
  exact (toyData p).frobenius.commutes a

/-- An element of `D_st(V)` with `φ x = x` and `N x = 0` is `1 ⊗ w`, `w ∈ V`, for the toy data. -/
theorem exists_eq_one_tmul {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (v : KbarValuation p ℚ_[p]) (ρ : Representation ℚ_[p] (Aff p) V)
    (x : PeriodData.invariants p ((toyData p).bstAction p) ρ)
    (hφ : dstFrobenius p (toyData p) ρ x = x) (hN : dstMonodromy p (toyData p) v ρ x = 0) :
    ∃ w : V, (x : Bst (Cris p) ⊗[ℚ_[p]] V) = 1 ⊗ₜ w := by
  obtain ⟨y, rfl⟩ := (ker_dstMonodromy p (toyData p) v ρ).le hN
  have hy : (toyData p).frobenius.toLinearMap.rTensor V y.1 = y.1 := by
    refine incl_injective p (K₀ := ℚ_[p]) (Eq.trans ?_ (congrArg Subtype.val hφ))
    have : ∀ z, incl p ℚ_[p] ((toyData p).frobenius.toLinearMap.rTensor V z) =
        ((toyData p).bstFrobenius p).toLinearMap.rTensor V (incl p ℚ_[p] z) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b w =>
        rw [LinearMap.rTensor_tmul]
        change C ((toyData p).frobenius b) ⊗ₜ[ℚ_[p]] w = ((toyData p).bstFrobenius p) (C b) ⊗ₜ w
        rw [bstFrobenius_C]
      | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
    exact this y.1
  obtain ⟨z, hz⟩ := ((Module.Flat.rTensor_exact V (exact_frobenius_sub_one p)) y.1).1 (by
    rw [LinearMap.rTensor_sub, LinearMap.sub_apply, hy, LinearMap.rTensor_id_apply, sub_self])
  refine ⟨TensorProduct.lid ℚ_[p] V z, ?_⟩
  change incl p ℚ_[p] y.1 = _
  rw [← hz]
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, tmul_zero]
  | tmul a w =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Algebra.linearMap_apply]
    change C (algebraMap ℚ_[p] (Cris p) a) ⊗ₜ[ℚ_[p]] w = _
    rw [← Polynomial.algebraMap_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, tmul_add]

/-- The line with `Fil^0 = 0`, `Fil^{-1} = ℚ_p` (`φ = id`, `N = 0`, trivial action) is not
admissible for the toy data: catches an admissibility without the isomorphism `D_st(V) ≃ D` or
without its filtration clause.
Catalogue: nt-def-admissible-filtered-phi-n-module. -/
theorem lineModule_neg_one_not_isAdmissible (v : KbarValuation p ℚ_[p])
    (log : GaloisLogarithm p ℚ_[p] (Aff p)) :
    ¬ (lineModule p (-1)).IsAdmissible p (toyData p) v log := by
  rintro ⟨-, V, -, e, hφ, hN, hfil⟩
  obtain ⟨w, hw⟩ := exists_eq_one_tmul p v V.ρ (e.symm 1)
    (Subtype.ext ((hφ (e.symm 1)).symm.trans (by rw [lineModule_phi, e.symm_apply_apply])))
    (Subtype.ext ((hN (e.symm 1)).symm.trans (by simp [lineModule])))
  have h0 : (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] e.symm 1 ∈ dstFil p (toyData p) log V.ρ 0 := by
    rw [dstFil, Submodule.mem_comap, LinearMap.liftBaseChange_tmul, one_smul, dstToDeRham,
      LinearMap.comp_apply, Submodule.subtype_apply, hw, AlgebraTensorModule.map_tmul,
      AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply]
    refine Submodule.subset_span ⟨1, ?_, w, rfl⟩
    rw [PeriodData.mem_fil, AddValuation.map_one]
    exact le_rfl
  have h1 := hfil 0 ▸ Submodule.mem_map_of_mem (f := e.toLinearMap.baseChange ℚ_[p]) h0
  simp only [lineModule, show ¬ ((0 : ℤ) ≤ -1) by decide, if_false, Submodule.mem_bot,
    LinearMap.baseChange_tmul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
  have h2 := congrArg (TensorProduct.lid ℚ_[p] ℚ_[p]) h1
  simp at h2

/-- The same line (`N = 0`) is not an admissible filtered `φ`-module: catches
`IsAdmissiblePhiModule` reduced to `N = 0`.
Catalogue: nt-def-admissible-filtered-module. -/
theorem lineModule_neg_one_not_isAdmissiblePhiModule (v : KbarValuation p ℚ_[p])
    (log : GaloisLogarithm p ℚ_[p] (Aff p)) :
    ¬ (lineModule p (-1)).IsAdmissiblePhiModule p (toyData p) v log :=
  fun h ↦ lineModule_neg_one_not_isAdmissible p v log h.2

/-- The concrete `N ≠ 0` module is not an admissible filtered `φ`-module.
Catalogue: nt-def-admissible-filtered-module. -/
theorem nilModule_not_isAdmissiblePhiModule (v : KbarValuation p ℚ_[p])
    (log : GaloisLogarithm p ℚ_[p] (Aff p)) :
    ¬ (nilModule p).IsAdmissiblePhiModule p (toyData p) v log :=
  not_isAdmissiblePhiModule_of_monodromy_ne_zero p (toyData p) v log _
    (nilModule_monodromy_ne_zero p)

section ChangeOfChoice

variable {q : ℕ} {L₀ : Type*} [Field L₀] {σ : L₀ →+* L₀} {G : Type*}
  [Group G] [MulSemiringAction G L₀] {D : Type*} [AddCommGroup D] [Module L₀ D]

/-- Rescaling by `a`, then by `b`, rescales `N₀` by `b a`: catches `N` left unscaled.
Catalogue: nt-con-how-d-st-v-as-a-filtered-n-module-changes-with-the-choice-of. -/
theorem rescaleMonodromy_rescaleMonodromy (M : PhiNGModule q σ G D) (a b : L₀) (ha : σ a = a)
    (hGa : ∀ g : G, g • a = a) (hb : σ b = b) (hGb : ∀ g : G, g • b = b) :
    ((M.rescaleMonodromy a ha hGa).rescaleMonodromy b hb hGb).monodromy =
      (b * a) • M.monodromy := by
  simp only [PhiNGModule.rescaleMonodromy, smul_smul]

variable {L : Type*} [Field L] [CharZero L] [Algebra L₀ L] [MulSemiringAction G L]
  {hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a}

/-- `c = 0` (`log = log₀`) changes nothing.
Catalogue: nt-con-how-d-st-v-as-a-filtered-n-module-changes-with-the-choice-of. -/
theorem changeOfLogFil_zero (M : FilteredPhiNModule q σ G L hG D)
    (hN : ∀ x, ∃ n, (M.monodromy.baseChange L ^ n) x = 0) (r : ℤ) :
    M.changeOfLogFil hN 0 r = M.fil r := by
  ext x
  simp only [FilteredPhiNModule.changeOfLogFil, Submodule.mem_comap, changeOfLog,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [finsum_eq_single _ 0 fun n hn ↦ by simp [zero_pow hn]]
  simp

end ChangeOfChoice

/-- `N = 2 N₀` for `a = 2`: `N e₂ = 2 e₁`; catches `N` left unscaled.
Catalogue: nt-con-how-d-st-v-as-a-filtered-n-module-changes-with-the-choice-of. -/
theorem rescaleMonodromy_nilModule :
    ((nilModule p).toPhiNGModule.rescaleMonodromy 2 rfl fun g ↦ g.commutes 2).monodromy
      (Pi.single 1 1) = Pi.single 0 2 := by
  funext i
  fin_cases i <;> simp [PhiNGModule.rescaleMonodromy, nilModule, nilN]

/-- `e₂ ∉ ν⁻¹(Fil^1)` for `c ≠ 0`: `ν(e₂) = e₂ + c e₁`.
Catalogue: nt-con-how-d-st-v-as-a-filtered-n-module-changes-with-the-choice-of. -/
theorem one_tmul_e₂_not_mem_changeOfLogFil (c : ℚ_[p]) (hc : c ≠ 0) :
    (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (Pi.single 1 1 : Fin 2 → ℚ_[p]) ∉
      (nilModule p).changeOfLogFil (nilModule_locNil p) c 1 := by
  intro h
  simp only [FilteredPhiNModule.changeOfLogFil, Submodule.mem_comap,
    changeOfLog_of_sq _ _ c _ (nilModule_sq_apply p _)] at h
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 h
  have := congrFun hk 0
  simp [nilModule, nilN, LinearMap.baseChange_tmul] at this
  exact hc this.symm

/-- `e₂ − c e₁ ∈ ν⁻¹(Fil^1)`: `ν(e₂ − c e₁) = e₂`; catches `ν(Fil^1_0)` for `ν⁻¹(Fil^1_0)`.
Catalogue: nt-con-how-d-st-v-as-a-filtered-n-module-changes-with-the-choice-of. -/
theorem one_tmul_sub_mem_changeOfLogFil (c : ℚ_[p]) :
    (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (Pi.single 1 1 - c • Pi.single 0 1 : Fin 2 → ℚ_[p]) ∈
      (nilModule p).changeOfLogFil (nilModule_locNil p) c 1 := by
  simp only [FilteredPhiNModule.changeOfLogFil, Submodule.mem_comap,
    changeOfLog_of_sq _ _ c _ (nilModule_sq_apply p _)]
  refine Submodule.mem_span_singleton.2 ⟨1, funext fun i ↦ ?_⟩
  fin_cases i <;> simp [nilModule, nilN, LinearMap.baseChange_tmul]

end SemistableComparisonSanity

