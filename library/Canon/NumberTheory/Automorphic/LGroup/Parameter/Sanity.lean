import Canon.NumberTheory.Automorphic.LGroup.Parameter

noncomputable section

open scoped MatrixGroups

namespace Endoscopy.ParameterSanity

open Endoscopy

/-- `W = L = ℤ`, written multiplicatively. -/
abbrev Z : Type := Multiplicative ℤ

/-- `Ĝ = GL_1(ℂ)`. -/
abbrev GL1hat : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ) := ⊤

/-- `Ĝ = GL_2(ℂ)`. -/
abbrev GL2hat : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) := ⊤

/-- `Ĝ = GL_0(ℂ) = 1`. -/
abbrev GL0hat : Subgroup (Matrix.GeneralLinearGroup (Fin 0) ℂ) := ⊤

theorem gl1_comm (a b : Matrix.GeneralLinearGroup (Fin 1) ℂ) : a * b = b * a := by
  ext i j
  fin_cases i; fin_cases j
  simp only [Fin.zero_eta, Fin.isValue, Units.val_mul, Matrix.mul_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, mul_comm]

/-- `u ↦ [u] ∈ GL_1(ℂ)`. -/
def gl1 : ℂˣ →* GL1hat :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).codRestrict ⊤ fun _ => Subgroup.mem_top _

@[simp] theorem gl1_apply (u : ℂˣ) :
    (((gl1 u : GL1hat) : Matrix.GeneralLinearGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
      u := by
  simp only [gl1, MonoidHom.codRestrict_apply, Fin.isValue,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq]

theorem mem_invariantCenter_one (g : GL1hat) : g ∈ invariantCenter (1 : Z →* MulAut GL1hat) :=
  ⟨Subgroup.mem_center_iff.2 fun _ => Subtype.ext (gl1_comm _ _), Subgroup.mem_iInf.2 fun _ => rfl⟩

/-- `u ↦ [u] ∈ Z(GL_1(ℂ))^W`. -/
def cen : ℂˣ →* invariantCenter (1 : Z →* MulAut GL1hat) :=
  gl1.codRestrict _ fun _ => mem_invariantCenter_one _

/-- `2 ∈ ℂˣ`. -/
def twoUnit : ℂˣ := Units.mk0 2 two_ne_zero

/-- `[2] ∈ GL_1(ℂ)`. -/
def twoGL1 : GL1hat := gl1 twoUnit

/-- `φ_A : k ↦ (A^k, k)` into `G ⋊ ℤ` with the trivial action. -/
def unr {G : Type*} [Group G] (A : G) : Z →* G ⋊[(1 : Z →* MulAut G)] Z where
  toFun k := ⟨A ^ Multiplicative.toAdd k, k⟩
  map_one' := SemidirectProduct.ext
    (by simp only [toAdd_one, zpow_ofNat, pow_zero, SemidirectProduct.one_left]) rfl
  map_mul' k l := SemidirectProduct.ext
    (show A ^ Multiplicative.toAdd (k * l) = A ^ Multiplicative.toAdd k * A ^ Multiplicative.toAdd l
      by rw [toAdd_mul, zpow_add]) rfl

@[simp] theorem unr_left {G : Type*} [Group G] (A : G) (k : Z) :
    (unr A k).left = A ^ Multiplicative.toAdd k := rfl

@[simp] theorem unr_right {G : Type*} [Group G] (A : G) (k : Z) : (unr A k).right = k := rfl

theorem zpow_eq_one_or_self {G : Type*} [Group G] {A : G} (h : A * A = 1) (k : ℤ) :
    A ^ k = 1 ∨ A ^ k = A := by
  have h2 : A ^ (2 : ℤ) = 1 := by rw [zpow_two, h]
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · left; rw [zpow_mul, h2, one_zpow]
  · right; rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]

theorem isSemisimple_fin_one (A : Matrix (Fin 1) (Fin 1) ℂ) :
    Module.End.IsSemisimple (Matrix.toLin' A) := by
  have h : Matrix.toLin' A - algebraMap ℂ (Module.End ℂ (Fin 1 → ℂ)) (A 0 0) = 0 := by
    ext v i
    fin_cases v; fin_cases i
    simp only [Fin.isValue, Fin.zero_eta, LinearMap.coe_comp, LinearMap.coe_single,
      Function.comp_apply, LinearMap.sub_apply, Matrix.toLin'_apply, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Module.algebraMap_end_apply, Pi.sub_apply, Matrix.col_apply,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self, LinearMap.zero_comp,
      LinearMap.zero_apply, Pi.zero_apply]
  rw [← Module.End.isSemisimple_sub_algebraMap_iff (μ := A 0 0), h]
  exact Module.End.isSemisimple_zero

theorem isLanglandsParameter_unr_fin_one (A : GL1hat) :
    IsLanglandsParameter 1 (MonoidHom.id Z) ∅ (unr A) :=
  ⟨continuous_of_discreteTopology, fun _ => rfl, fun _ _ => isSemisimple_fin_one _,
    fun _ h => by simp only [Set.mem_empty_iff_false] at h⟩

theorem mk_unr_one_mem_temperedParameters :
    (Quot.mk _ ⟨unr (1 : GL1hat), isLanglandsParameter_unr_fin_one 1⟩ :
      LanglandsParameters 1 (MonoidHom.id Z) ∅) ∈ temperedParameters 1 (MonoidHom.id Z) ∅ := by
  refine ⟨_, rfl, ?_⟩
  show IsCompact (closure (Set.range fun x => (unr (1 : GL1hat) x).left))
  simp only [unr_left, one_zpow, Set.range_const, closure_singleton]
  exact isCompact_singleton

/-- The identity L-map of `ᴸGL_1 = GL_1(ℂ) × ℤ`. -/
def idL : LHomomorphism (1 : Z →* MulAut GL1hat) (1 : Z →* MulAut GL1hat) where
  toHom := MonoidHom.id _
  right_toHom _ := rfl
  continuous_toHom := continuous_fst.prodMk continuous_snd
  isRegular := ⟨fun i j => MvPolynomial.X (some (i, j)), fun h i j => by
    simp only [MonoidHom.id_apply, SemidirectProduct.left_inl, Units.val_inv_eq_inv_val,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_unique, Fin.default_eq_zero,
      Fin.isValue, MvPolynomial.eval_X, Option.elim_some]⟩

/-- `log|k| = -k log 2`: `|Frob| = 2⁻¹` (`q = 2`). -/
def logAbsTwo : Z →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative (zmultiplesHom ℝ (-Real.log 2))

/-- The form `λ = e_1^*` on `𝔞₀ = ℝ^1`. -/
def ν1 : Module.Dual ℝ (Fin 1 → ℝ) := LinearMap.proj 0

/-- `E(λ) = [exp λ(1)] ∈ Z(GL_1(ℂ))`, `𝔞₀^* = (ℝ^1)^*`. -/
def expE : Multiplicative (Module.Dual ℝ (Fin 1 → ℝ)) →* invariantCenter (1 : Z →* MulAut GL1hat) :=
  cen.comp
    { toFun := fun ν => Units.mk0 ((Real.exp (Multiplicative.toAdd ν fun _ => 1) : ℝ) : ℂ)
        (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
      map_one' := Units.ext (by
        simp only [toAdd_one, LinearMap.zero_apply, Real.exp_zero, Complex.ofReal_one,
          Units.mk0_one, Units.val_one])
      map_mul' := fun a b => Units.ext (by
        simp only [toAdd_mul, LinearMap.add_apply, Real.exp_add, Complex.ofReal_mul,
          Complex.ofReal_exp, Units.mk0_mul, Units.val_mul, Units.val_mk0]) }

/-- `α^∨ = e_1 - e_2 ∈ 𝔞₀ = ℝ^2`, the simple coroot of `GL_2`. -/
def corootα : Fin 2 → ℝ := Pi.single 0 1 - Pi.single 1 1

/-- `E(λ) = [exp λ(α^∨)] ∈ Z(GL_1(ℂ))`, `λ ∈ 𝔞₀^* = (ℝ^2)^*` of `GL_2`. -/
def expE2 :
    Multiplicative (Module.Dual ℝ (Fin 2 → ℝ)) →* invariantCenter (1 : Z →* MulAut GL1hat) :=
  cen.comp
    { toFun := fun ν => Units.mk0 ((Real.exp (Multiplicative.toAdd ν corootα) : ℝ) : ℂ)
        (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
      map_one' := Units.ext (by
        simp only [toAdd_one, LinearMap.zero_apply, Real.exp_zero, Complex.ofReal_one,
          Units.mk0_one, Units.val_one])
      map_mul' := fun a b => Units.ext (by
        simp only [toAdd_mul, LinearMap.add_apply, Real.exp_add, Complex.ofReal_mul,
          Complex.ofReal_exp, Units.mk0_mul, Units.val_mul, Units.val_mk0]) }

/-- The simple root `α = e_1 - e_2` of the standard base of `GL_2`. -/
def αs : (Matrix.GeneralLinearGroup.standardBase 2).support :=
  ⟨⟨(0, 1), by decide⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

theorem parabolicProjection_empty :
    (Matrix.GeneralLinearGroup.standardBase 2).parabolicProjection ∅ = 1 := by
  simp only [RootPairing.Base.parabolicProjection, Finset.univ_eq_empty, Finset.sum_empty,
    sub_zero]

/-- On the chamber of `(GL_2, P₀)` (`Θ = ∅`), `λ(α^∨) > 0`. -/
theorem pos_of_mem_positiveChamber {ν : Module.Dual ℝ (Fin 2 → ℝ)}
    (h : ν ∈ (Matrix.GeneralLinearGroup.standardBase 2).positiveChamber ∅) : 0 < ν corootα := by
  have h' := h.2 ⟨αs, Set.notMem_empty _⟩
  rw [RootPairing.Base.parabolicSimpleCoroot, parabolicProjection_empty] at h'
  exact h'

/-- `det : GL_1(ℂ) → ℂˣ`. -/
def detGL1 : GL1hat →* ℂˣ := Matrix.GeneralLinearGroup.det.comp GL1hat.subtype

theorem continuous_detGL1 : Continuous fun g : GL1hat => ((detGL1 g : ℂˣ) : ℂ) := by
  have h : (fun g : GL1hat => ((detGL1 g : ℂˣ) : ℂ)) =
      fun g => ((g.1 : Matrix.GeneralLinearGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).det :=
    funext fun g => Matrix.GeneralLinearGroup.val_det_apply _
  rw [h]
  exact (Units.continuous_val.comp continuous_subtype_val).matrix_det

theorem detGL1_gl1 (u : ℂˣ) : detGL1 (gl1 u) = u := by
  simp only [detGL1, gl1, MonoidHom.codRestrict_apply, MonoidHom.coe_comp, Subgroup.coe_subtype,
    Function.comp_apply, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_unique, pow_one]

theorem left_pow_of_one {G : Type*} [Group G] (y : G ⋊[(1 : Z →* MulAut G)] Z) (n : ℕ) :
    (y ^ n).left = y.left ^ n := by
  induction n with
  | zero => simp only [pow_zero, SemidirectProduct.one_left]
  | succ n ih =>
    rw [pow_succ, SemidirectProduct.mul_left, ih, MonoidHom.one_apply, MulAut.one_apply, pow_succ]

/-- A parameter of `GL_1` with relatively compact image has `|det φ(Frob)| ≤ 1`. -/
theorem norm_detGL1_le_one_of_isCompact (φ : Z →* GL1hat ⋊[(1 : Z →* MulAut GL1hat)] Z)
    (h : IsCompact (closure (Set.range fun x => (φ x).left))) :
    ‖((detGL1 (φ (.ofAdd 1)).left : ℂˣ) : ℂ)‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := (h.image continuous_detGL1).isBounded.exists_norm_le
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hlt
  have hpow : (φ (.ofAdd (n : ℤ))).left = (φ (.ofAdd 1)).left ^ n := by
    rw [← left_pow_of_one, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  have hle : ‖((detGL1 (φ (.ofAdd (n : ℤ))).left : ℂˣ) : ℂ)‖ ≤ C :=
    hC _ ⟨_, subset_closure ⟨.ofAdd (n : ℤ), rfl⟩, rfl⟩
  rw [hpow, map_pow, Units.val_pow_eq_pow_val, norm_pow] at hle
  linarith

/-- `[φ] ↦ det φ(Frob)` on `Φ(GL_1)` (conjugation-invariant). -/
def detFrob : LanglandsParameters (1 : Z →* MulAut GL1hat) (MonoidHom.id Z) ∅ → ℂˣ :=
  Quot.lift (fun φ => detGL1 (φ.1 (.ofAdd 1)).left) fun φ ψ ⟨g, hg⟩ => by
    simp only [hg, map_inv, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, MonoidHom.one_apply, MulAut.one_apply,
      SemidirectProduct.mul_right, one_mul, SemidirectProduct.inv_left, inv_one, map_mul,
      mul_inv_cancel_comm]

theorem norm_detFrob_le_one {Φ : LanglandsParameters (1 : Z →* MulAut GL1hat) (MonoidHom.id Z) ∅}
    (h : Φ ∈ temperedParameters 1 (MonoidHom.id Z) ∅) : ‖((detFrob Φ : ℂˣ) : ℂ)‖ ≤ 1 := by
  obtain ⟨φ, rfl, hc⟩ := h
  exact norm_detGL1_le_one_of_isCompact φ.1 hc

theorem isSemisimple_fin_zero (A : Matrix (Fin 0) (Fin 0) ℂ) :
    Module.End.IsSemisimple (Matrix.toLin' A) := by
  rw [Subsingleton.elim (Matrix.toLin' A) 0]
  exact Module.End.isSemisimple_zero

/-- `ν_s = diag(1, -1) ∈ GL_2(ℂ)`. -/
def sDiag : GL2hat :=
  ⟨⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩, Subgroup.mem_top _⟩

theorem sDiag_mul_self : sDiag * sDiag = 1 := by
  apply Subtype.ext; apply Units.ext
  change !![(1 : ℂ), 0; 0, -1] * !![1, 0; 0, -1] = 1
  rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

theorem isSemisimple_sDiag : Module.End.IsSemisimple (Matrix.toLin'
    ((sDiag : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := Polynomial.X ^ 2 - Polynomial.C 1)
    (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree ?_
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  rw [pow_two, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
  have h := congrArg (fun g : GL2hat =>
    ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) sDiag_mul_self
  simp only [Subgroup.coe_mul, Units.val_mul, OneMemClass.coe_one, Units.val_one] at h
  rw [h, Matrix.toLin'_one, Module.End.one_eq_id, sub_self]

theorem isLanglandsParameter_unr_sDiag : IsLanglandsParameter 1 (MonoidHom.id Z) ∅ (unr sDiag) := by
  refine ⟨continuous_of_discreteTopology, fun _ => rfl, fun x _ => ?_,
    fun M hM => by simp only [Set.mem_empty_iff_false] at hM⟩
  rw [unr_left]
  rcases zpow_eq_one_or_self sDiag_mul_self (Multiplicative.toAdd x) with h' | h' <;> rw [h']
  · simp only [OneMemClass.coe_one, Units.val_one, Matrix.toLin'_one, Module.End.isSemisimple_id]
  · exact isSemisimple_sDiag

/-- `diag(2, 2⁻¹) ∈ SL(2, ℂ)`. -/
def sTwo : SL(2, ℂ) := ⟨!![2, 0; 0, 2⁻¹], by rw [Matrix.det_fin_two_of]; norm_num⟩

/-- `c(k) = [2]^k`, `ℤ → Z(GL_1(ℂ))`. -/
def cTwo : Z →* invariantCenter (1 : Z →* MulAut GL1hat) := zpowersHom _ (cen twoUnit)

/-- Twisting the trivial parameter of `GL_1` by `c(k) = [2]^k` gives `φ_c(Frob) = [2]`;
fails if the twist drops `c` (value `1`). -/
theorem twist_unr_one_frob :
    ((((twist cTwo (unr (1 : GL1hat)) (Multiplicative.ofAdd 1)).left : GL1hat) :
      Matrix.GeneralLinearGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 2 := by
  simp only [twist, cTwo, cen, twoUnit, MonoidHom.codRestrict_apply, zpowersHom_apply,
    SubgroupClass.coe_zpow, map_zpow, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_ofNat,
    pow_one, SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    MonoidHom.one_apply, unr_left, MulAut.one_apply, mul_one, Fin.isValue, gl1_apply,
    Units.val_mk0]

/-- Degenerate: the twist by the trivial character is the identity; fails if `φ` is dropped. -/
theorem twist_one {W L : Type*} [Group W] [TopologicalSpace W] [Group L] {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
    (φ : L →* Ghat ⋊[ρG] W) : twist 1 φ = φ :=
  MonoidHom.ext fun x => by
    simp only [twist, MonoidHom.one_apply, OneMemClass.coe_one, map_one, one_mul,
      MonoidHom.coe_mk, OneHom.coe_mk]

/-- `|Frob|^λ = q^{-λ(1)} = 2⁻¹` for `λ = e_1^*`, `q = 2`; fails under `|u|^{-λ}`
(value `2`). -/
theorem absPow_frob :
    ((((absPow logAbsTwo expE ν1 (Multiplicative.ofAdd 1) : invariantCenter _) : GL1hat) :
      Matrix.GeneralLinearGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 2⁻¹ := by
  simp only [absPow, expE, cen, Complex.ofReal_exp, ν1, Fin.isValue, logAbsTwo, MonoidHom.coe_comp,
    MonoidHom.coe_mk, OneHom.coe_mk, AddMonoidHom.coe_toMultiplicative,
    LinearMap.toAddMonoidHom_coe, Function.comp_apply, toAdd_ofAdd, zmultiplesHom_apply, smul_neg,
    one_smul, ofAdd_neg, toAdd_inv, LinearMap.toSpanSingleton_apply, neg_smul, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.coe_proj, Function.eval, smul_eq_mul, mul_one,
    Complex.ofReal_neg, Complex.ofNat_log, MonoidHom.codRestrict_apply, gl1_apply, Units.val_mk0]
  rw [Complex.exp_neg, Complex.exp_log two_ne_zero]

/-- Degenerate: `|u|^0 = 1`, so `φ_{M,0} = φ_M`. -/
theorem absPow_zero {W L V : Type*} [Group W] [TopologicalSpace W] [Group L] [AddCommGroup V]
    [Module ℝ V] {n : ℕ} {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {ρG : W →* MulAut Ghat} (logAbs : L →* Multiplicative ℝ)
    (E : Multiplicative V →* invariantCenter ρG) : absPow logAbs E 0 = 1 :=
  MonoidHom.ext fun x => by
    simp only [absPow, LinearMap.toSpanSingleton_zero, MonoidHom.coe_comp,
      AddMonoidHom.coe_toMultiplicative, LinearMap.toAddMonoidHom_coe, Function.comp_apply,
      LinearMap.zero_apply, ofAdd_zero, map_one, MonoidHom.one_apply]

/-- For `M = G = GL_1`, `φ_M = 1`, `λ = e_1^*`: `φ_{M,λ}(Frob) = [2⁻¹]`, the unramified
character `|·|` of `GL_1(k)`; fails if `φ_{M,λ}` is `j ∘ φ_M` (no twist, value `1`). -/
theorem leviTwist_frob :
    ((((leviTwist idL logAbsTwo expE (unr (1 : GL1hat)) ν1 (Multiplicative.ofAdd 1)).left :
      GL1hat) : Matrix.GeneralLinearGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 2⁻¹ := by
  have h : (leviTwist idL logAbsTwo expE (unr (1 : GL1hat)) ν1 (Multiplicative.ofAdd 1)).left =
      (absPow logAbsTwo expE ν1 (Multiplicative.ofAdd 1) : GL1hat) := by
    simp only [leviTwist, idL, twist, MonoidHom.CompTriple.comp_eq, MonoidHom.coe_mk,
      OneHom.coe_mk, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, MonoidHom.one_apply, unr_left, toAdd_ofAdd, zpow_ofNat,
      one_pow, MulAut.one_apply, mul_one]
  rw [h]
  exact absPow_frob

/-- Degenerate: `λ = 0` gives `φ_{M,0} = j ∘ φ_M`, the tempered parameter itself pushed into `ᴸG`;
fails if `leviTwist` drops `φ_M` or `j`. -/
theorem leviTwist_zero {W L V : Type*} [Group W] [TopologicalSpace W] [Group L]
    [TopologicalSpace L] [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
    {Mhat : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)} {ρM : W →* MulAut Mhat}
    (j : LHomomorphism ρG ρM) (logAbs : L →* Multiplicative ℝ)
    (E : Multiplicative V →* invariantCenter ρM) (φM : L →* Mhat ⋊[ρM] W) :
    leviTwist j logAbs E φM 0 = j.toHom.comp φM := by
  rw [leviTwist, absPow_zero, twist_one]

/-- `φ_{GL_1, e_1^*}` as a Langlands parameter of `GL_1`. -/
def phiTw : {φ // IsLanglandsParameter (1 : Z →* MulAut GL1hat) (MonoidHom.id Z) ∅ φ} :=
  ⟨leviTwist idL logAbsTwo expE (unr (1 : GL1hat)) ν1, continuous_of_discreteTopology,
    fun x => by
      simp only [leviTwist, idL, twist, MonoidHom.CompTriple.comp_eq, MonoidHom.coe_mk,
        OneHom.coe_mk, SemidirectProduct.mul_right, SemidirectProduct.right_inl, unr_right,
        one_mul, MonoidHom.id_apply],
    fun _ _ => isSemisimple_fin_one _, fun _ h => by simp only [Set.mem_empty_iff_false] at h⟩

/-- The non-tempered unramified parameter `Frob ↦ [2⁻¹]` of `GL_1` is the twist of the
tempered `φ_M = 1` by `λ = e_1^*` (`P = G`, chamber `𝔞_G^*`); fails if only `λ = 0` is allowed. -/
theorem mk_phiTw_mem_leviTwistParameters :
    (Quot.mk _ phiTw : LanglandsParameters 1 (MonoidHom.id Z) ∅) ∈
      leviTwistParameters 1 (MonoidHom.id Z) ∅ ∅ idL logAbsTwo
        (Matrix.GeneralLinearGroup.standardBase 1) ∅ expE :=
  ⟨phiTw, rfl, ⟨unr 1, isLanglandsParameter_unr_fin_one 1⟩, mk_unr_one_mem_temperedParameters,
    ν1, ⟨fun _ hδ => by simp only [ne_eq, Set.mem_empty_iff_false] at hδ,
      fun i => absurd (Subsingleton.elim _ _) i.1.1.2⟩, rfl⟩

/-- Non-instance: with `E(λ) = [exp λ(α^∨)]` and the chamber `λ(α^∨) > 0` of `(GL_2, P₀)`, every
`φ_{M,λ}` (`φ_M` tempered, `|det φ_M(Frob)| ≤ 1`) has `|det φ_{M,λ}(Frob)| ≤ 2^{-λ(α^∨)} < 1`,
so the class of `Frob ↦ [2]` is not in the set; fails if the temperedness of `φ_M` is dropped
(`φ_M(Frob) = [4]`, `λ(α^∨) = 1`) or the chamber condition is dropped (`φ_M = 1`,
`λ(α^∨) = -1`). -/
theorem mk_unr_two_not_mem_leviTwistParameters :
    (Quot.mk _ ⟨unr twoGL1, isLanglandsParameter_unr_fin_one _⟩ :
      LanglandsParameters 1 (MonoidHom.id Z) ∅) ∉
      leviTwistParameters 1 (MonoidHom.id Z) ∅ ∅ idL logAbsTwo
        (Matrix.GeneralLinearGroup.standardBase 2) ∅ expE2 := by
  rintro ⟨φ, hφ, φM, hM, ν, hν, hφν⟩
  have h2 : detGL1 (φ.1 (.ofAdd 1)).left = detGL1 (unr twoGL1 (.ofAdd 1)).left :=
    congrArg detFrob hφ
  have hsplit : (φ.1 (.ofAdd 1)).left =
      (absPow logAbsTwo expE2 ν (.ofAdd 1) : GL1hat) * (φM.1 (.ofAdd 1)).left := by
    rw [hφν]
    simp only [leviTwist, idL, twist, MonoidHom.CompTriple.comp_eq, MonoidHom.coe_mk,
      OneHom.coe_mk, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, MonoidHom.one_apply, MulAut.one_apply]
  have habs : ((detGL1 (absPow logAbsTwo expE2 ν (.ofAdd 1) : GL1hat) : ℂˣ) : ℂ) =
      ((Real.exp (-(Real.log 2 * ν corootα)) : ℝ) : ℂ) := by
    simp only [absPow, expE2, cen, Complex.ofReal_exp, logAbsTwo, MonoidHom.coe_comp,
      MonoidHom.coe_mk, OneHom.coe_mk, AddMonoidHom.coe_toMultiplicative,
      LinearMap.toAddMonoidHom_coe, Function.comp_apply, toAdd_ofAdd, zmultiplesHom_apply,
      smul_neg, one_smul, ofAdd_neg, toAdd_inv, LinearMap.toSpanSingleton_apply, neg_smul,
      LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofNat_log, MonoidHom.codRestrict_apply, detGL1_gl1,
      Units.val_mk0]
  have htwo : ((detGL1 (unr twoGL1 (.ofAdd 1)).left : ℂˣ) : ℂ) = 2 := by
    simp only [twoGL1, twoUnit, unr_left, toAdd_ofAdd, zpow_ofNat, pow_one, detGL1_gl1,
      Units.val_mk0]
  have hM' : ‖((detGL1 (φM.1 (.ofAdd 1)).left : ℂˣ) : ℂ)‖ ≤ 1 := norm_detFrob_le_one hM
  have hlt : Real.exp (-(Real.log 2 * ν corootα)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos (Real.log_pos one_lt_two)
      (pos_of_mem_positiveChamber hν)))
  rw [hsplit, map_mul] at h2
  have h3 := congrArg Units.val h2
  rw [Units.val_mul, habs, htwo] at h3
  have hn := congrArg norm h3
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hn
  norm_num at hn
  nlinarith [norm_nonneg ((detGL1 (φM.1 (.ofAdd 1)).left : ℂˣ) : ℂ), Real.exp_pos
    (-(Real.log 2 * ν corootα))]

/-- `ψ(k, s) = φ_{diag(1,-1)}(k)`, trivial on `SL(2, ℂ)`. -/
def psiSDiag : Z × SL(2, ℂ) →* GL2hat ⋊[(1 : Z →* MulAut GL2hat)] Z :=
  (unr sDiag).comp (MonoidHom.fst Z SL(2, ℂ))

/-- `ψ(k, s) = (s, k)`: `ν = ν_2` the standard representation of `SL(2, ℂ)`. -/
def sl2Incl : Z × SL(2, ℂ) →* GL2hat ⋊[(1 : Z →* MulAut GL2hat)] Z where
  toFun x := ⟨⟨Matrix.SpecialLinearGroup.toGL x.2, Subgroup.mem_top _⟩, x.1⟩
  map_one' := SemidirectProduct.ext (Subtype.ext (map_one Matrix.SpecialLinearGroup.toGL)) rfl
  map_mul' x y := SemidirectProduct.ext (Subtype.ext (show Matrix.SpecialLinearGroup.toGL
    (x.2 * y.2) = Matrix.SpecialLinearGroup.toGL x.2 * Matrix.SpecialLinearGroup.toGL y.2 from
      map_mul _ _ _)) rfl

/-- `ψ = φ_{diag(1,-1)} ⊠ 1` (nontrivial on `L`, trivial on `SL(2, ℂ)`) lies in
`Φ̃_temp(GL_2)`; fails if the condition is triviality on `L` instead of on `SL(2, ℂ)`. -/
theorem psiSDiag_mem_temperedArthurParameters :
    psiSDiag ∈ temperedArthurParameters (1 : Z →* MulAut GL2hat) (MonoidHom.id Z) ∅ := by
  refine ⟨?_, ?_, fun s => ?_⟩
  · have h : psiSDiag.comp (MonoidHom.inl Z SL(2, ℂ)) = unr sDiag := MonoidHom.ext fun _ => rfl
    rw [h]
    exact isLanglandsParameter_unr_sDiag
  · have hsub : Set.range (fun x => (psiSDiag (x, 1)).left) ⊆ {1, sDiag} := by
      rintro _ ⟨x, rfl⟩
      rcases zpow_eq_one_or_self sDiag_mul_self (Multiplicative.toAdd x) with h' | h' <;>
        simp only [psiSDiag, MonoidHom.coe_comp, MonoidHom.coe_fst, Function.comp_apply,
          unr_left, h', Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
    have hf := (Set.toFinite ({1, sDiag} : Set GL2hat)).subset hsub
    rw [hf.isClosed.closure_eq]
    exact hf.isCompact
  · simp only [psiSDiag, MonoidHom.coe_comp, MonoidHom.coe_fst, Function.comp_apply, map_one]

/-- Non-instance: `ψ(k, s) = (s, k)` has nontrivial `SL(2, ℂ)` component `ν_2`, so is not in
`Φ̃_temp(GL_2)`; fails if the triviality of the `ν_i` is dropped. -/
theorem sl2Incl_not_mem_temperedArthurParameters :
    sl2Incl ∉ temperedArthurParameters (1 : Z →* MulAut GL2hat) (MonoidHom.id Z) ∅ := by
  rintro ⟨-, -, h⟩
  have h1 := congrArg (fun g : GL2hat ⋊[(1 : Z →* MulAut GL2hat)] Z =>
    (((g.left : GL2hat) : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
      (h sTwo)
  norm_num [sl2Incl, sTwo, Matrix.SpecialLinearGroup.toGL] at h1

/-- Non-instance: `ψ(k, s) = φ_{[2]}(k)` is trivial on `SL(2, ℂ)` and `ψ|_L` is a Langlands
parameter, but its image `{[2]^k}` in `GL_1(ℂ)` is unbounded, so `ψ ∉ Φ̃_temp(GL_1)`; fails if the
relative compactness of `ψ|_L` is dropped. -/
theorem unr_two_fst_not_mem_temperedArthurParameters :
    (unr twoGL1).comp (MonoidHom.fst Z SL(2, ℂ)) ∉
      temperedArthurParameters (1 : Z →* MulAut GL1hat) (MonoidHom.id Z) ∅ := by
  rintro ⟨-, hc, -⟩
  have h := norm_detGL1_le_one_of_isCompact (unr twoGL1) hc
  simp only [twoGL1, twoUnit, unr_left, toAdd_ofAdd, zpow_ofNat, pow_one, detGL1_gl1,
    Units.val_mk0, Complex.norm_ofNat, Nat.not_ofNat_le_one] at h

/-- Degenerate: for `Ĝ = GL_0(ℂ) = 1` and `L = W = PUnit`, `Φ̃_temp(G) = {1}`; fails if the set is
empty (a clause that no `ψ` meets). -/
theorem temperedArthurParameters_gl0 :
    temperedArthurParameters (1 : PUnit →* MulAut GL0hat) (1 : PUnit →* PUnit) ∅ = {1} := by
  ext ψ
  have hψ : ψ = 1 :=
    MonoidHom.ext fun _ => SemidirectProduct.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  simp only [Set.mem_singleton_iff, hψ, iff_true]
  exact ⟨⟨continuous_of_discreteTopology, fun _ => Subsingleton.elim _ _,
    fun _ _ => isSemisimple_fin_zero _, fun _ h => absurd h (Set.notMem_empty _)⟩,
    (Set.toFinite _).isCompact, fun _ => rfl⟩

/-- The unramified abelian correspondence for `GL_1`: `φ ↦ (ϖ^k ↦ det φ(Frob)^k)`. -/
def llcZ (φ : Z →* GL1hat ⋊[(1 : Z →* MulAut GL1hat)] Z) : ContinuousMonoidHom Z ℂˣ :=
  { toMonoidHom := zpowersHom ℂˣ (Matrix.GeneralLinearGroup.det
      ((φ (.ofAdd 1)).left : Matrix.GeneralLinearGroup (Fin 1) ℂ))
    continuous_toFun := continuous_of_discreteTopology }

theorem hllcZ : ∀ φ ψ : Z →* GL1hat ⋊[(1 : Z →* MulAut GL1hat)] Z,
    (∃ z : GL1hat, ∀ x, ψ x = .inl z * φ x * .inl z⁻¹) → llcZ φ = llcZ ψ := by
  rintro φ ψ ⟨z, hz⟩
  have h : Matrix.GeneralLinearGroup.det
        ((ψ (.ofAdd 1)).left : Matrix.GeneralLinearGroup (Fin 1) ℂ) =
      Matrix.GeneralLinearGroup.det
        ((φ (.ofAdd 1)).left : Matrix.GeneralLinearGroup (Fin 1) ℂ) := by
    rw [hz]
    simp only [map_inv, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, MonoidHom.one_apply, MulAut.one_apply,
      SemidirectProduct.mul_right, one_mul, SemidirectProduct.inv_left, inv_one,
      Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, mul_inv_cancel_comm]
  simp only [llcZ, h]

/-- `ζ₂ : ϖ^k ↦ 2^k`. -/
def zetaTwo : ContinuousMonoidHom Z ℂˣ :=
  { toMonoidHom := zpowersHom ℂˣ twoUnit
    continuous_toFun := continuous_of_discreteTopology }

/-- Characterisation (`G = Z`, `p` the identity L-map, any `Ĝ`): the central character of `[φ]` is
the abelian correspondence `llc φ` itself; fails if `ζ` forgets `φ` (`ζ = llc 1`). -/
theorem centralCharacter_self {W L Zk : Type*} [Group W] [TopologicalSpace W] [Group L]
    [TopologicalSpace L] [Group Zk] [TopologicalSpace Zk] {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
    {pr : L →* W} {irr : Set (Subgroup (Ghat ⋊[ρG] W))} (p : LHomomorphism ρG ρG)
    (hp : ∀ x, p.toHom x = x) (llc : (L →* Ghat ⋊[ρG] W) → ContinuousMonoidHom Zk ℂˣ)
    (hllc : ∀ φ ψ : L →* Ghat ⋊[ρG] W,
      (∃ z : Ghat, ∀ x, ψ x = .inl z * φ x * .inl z⁻¹) → llc φ = llc ψ)
    (φ : {φ // IsLanglandsParameter ρG pr irr φ}) :
    centralCharacter p llc hllc (Quot.mk _ φ : LanglandsParameters ρG pr irr) = llc φ.1 := by
  show llc (p.toHom.comp φ.1) = llc φ.1
  exact congrArg llc (MonoidHom.ext fun x => hp (φ.1 x))

/-- Agreement with `Quot.lift` (`G = Z`, `p` the identity L-map): `ζ` is `Quot.lift llc` on
`Φ(G)`, with `p` dropping out; fails if `ζ` forgets `φ` (`ζ = llc 1`). -/
theorem centralCharacter_eq_quotLift_llc {W L Zk : Type*} [Group W] [TopologicalSpace W]
    [Group L] [TopologicalSpace L] [Group Zk] [TopologicalSpace Zk] {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
    {pr : L →* W} {irr : Set (Subgroup (Ghat ⋊[ρG] W))} (p : LHomomorphism ρG ρG)
    (hp : ∀ x, p.toHom x = x) (llc : (L →* Ghat ⋊[ρG] W) → ContinuousMonoidHom Zk ℂˣ)
    (hllc : ∀ φ ψ : L →* Ghat ⋊[ρG] W,
      (∃ z : Ghat, ∀ x, ψ x = .inl z * φ x * .inl z⁻¹) → llc φ = llc ψ) :
    (centralCharacter p llc hllc : LanglandsParameters ρG pr irr → _) =
      Quot.lift (fun φ => llc φ.1) fun φ ψ h => hllc φ.1 ψ.1 h := by
  funext Φ
  induction Φ using Quot.ind with
  | mk φ =>
    show llc (p.toHom.comp φ.1) = llc φ.1
    exact congrArg llc (MonoidHom.ext fun x => hp (φ.1 x))

/-- Test (abelian case `G = Z = GL_1`): the central character of the unramified parameter
`Frob ↦ [2]` sends a uniformiser to `2`; fails if `ζ` forgets `φ` (value `1`). -/
theorem centralCharacter_unr_two :
    ((centralCharacter idL llcZ hllcZ
      (Quot.mk _ ⟨unr twoGL1, isLanglandsParameter_unr_fin_one _⟩ :
        LanglandsParameters 1 (MonoidHom.id Z) ∅) (Multiplicative.ofAdd 1) : ℂˣ) : ℂ) = 2 := by
  show ((zpowersHom ℂˣ (Matrix.GeneralLinearGroup.det
    (((idL.toHom.comp (unr twoGL1)) (.ofAdd 1)).left : Matrix.GeneralLinearGroup (Fin 1) ℂ))
      (.ofAdd 1) : ℂˣ) : ℂ) = 2
  simp only [idL, twoGL1, gl1, twoUnit, MonoidHom.codRestrict_apply, MonoidHom.CompTriple.comp_eq,
    unr_left, toAdd_ofAdd, zpow_ofNat, pow_one, Matrix.GeneralLinearGroup.det_scalar,
    Fintype.card_unique, zpowersHom_apply, Units.val_mk0]

/-- `[φ] ∈ Φ(GL_1, ζ₂)` for `φ(Frob) = [2]`; fails if `Φ(G, ζ)` is the fibre over `ζ⁻¹`. -/
theorem mk_unr_two_mem_parametersWithCentralCharacter :
    (Quot.mk _ ⟨unr twoGL1, isLanglandsParameter_unr_fin_one _⟩ :
      LanglandsParameters 1 (MonoidHom.id Z) ∅) ∈
      parametersWithCentralCharacter 1 (MonoidHom.id Z) ∅ idL llcZ hllcZ zetaTwo := by
  show llcZ (idL.toHom.comp (unr twoGL1)) = zetaTwo
  have hdet : Matrix.GeneralLinearGroup.det
      (((idL.toHom.comp (unr twoGL1)) (.ofAdd 1)).left : Matrix.GeneralLinearGroup (Fin 1) ℂ) =
        twoUnit := by
    ext
    simp only [idL, twoGL1, gl1, twoUnit, MonoidHom.codRestrict_apply,
      MonoidHom.CompTriple.comp_eq, unr_left, toAdd_ofAdd, zpow_ofNat, pow_one,
      Matrix.GeneralLinearGroup.det_scalar, Fintype.card_unique, Units.val_mk0]
  simp only [llcZ, zetaTwo, hdet]

/-- Non-instance: the same `[φ]` is not in `Φ(GL_1, 1)`; fails if `Φ(G, ζ)` ignores `ζ`. -/
theorem mk_unr_two_not_mem_parametersWithCentralCharacter_one :
    (Quot.mk _ ⟨unr twoGL1, isLanglandsParameter_unr_fin_one _⟩ :
      LanglandsParameters 1 (MonoidHom.id Z) ∅) ∉
      parametersWithCentralCharacter 1 (MonoidHom.id Z) ∅ idL llcZ hllcZ 1 := by
  intro h
  have h1 := congrArg (fun χ : ContinuousMonoidHom Z ℂˣ => ((χ (.ofAdd 1) : ℂˣ) : ℂ))
    (Set.mem_singleton_iff.1 h)
  rw [centralCharacter_unr_two] at h1
  norm_num at h1

end Endoscopy.ParameterSanity

