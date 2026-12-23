import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Fontaine
import Canon.RingTheory.Perfectoid.PeriodRing
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

universe u

open WittVector TensorProduct Topology Representation Polynomial

namespace DeRhamPeriodRingFontaineSanity

/-- The group `{±1} = ℤˣ` under a new name, so that it acts on rings only trivially. -/
def Sgn : Type := ℤˣ

/-- The group structure of `ℤˣ`. -/
instance : CommGroup Sgn := inferInstanceAs (CommGroup ℤˣ)

/-- `Sgn` acts trivially on every semiring. -/
instance (R : Type*) [Semiring R] : MulSemiringAction Sgn R where
  smul _ r := r
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- The trivial action commutes with every scalar action. -/
instance (S R : Type*) [Semiring R] [SMul S R] : SMulCommClass Sgn S R := ⟨fun _ _ _ => rfl⟩

/-- The element `-1` of `Sgn`. -/
def sgnNeg : Sgn := (-1 : ℤˣ)

/-- The sign character `Sgn → ℚ`. -/
def sgn : Sgn →* ℚ := (Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)

/-- The sign representation of `Sgn` on `ℚ`. -/
noncomputable def signRepr : Representation ℚ Sgn ℚ where
  toFun g := sgn g • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

/-- `D_B` of the sign representation, `B = ℚ` with trivial action, is zero. -/
theorem periodModule_sign_eq_bot : periodModule ℚ signRepr = ⊥ := by
  have hsg : sgn sgnNeg = -1 := by
    show (((-1 : ℤˣ) : ℤ) : ℚ) = -1
    simp
  have hs : ∀ r : ℚ, sgnNeg • r = r := fun _ => rfl
  have h2 : ∀ z : ℚ ⊗[ℚ] ℚ, _root_.TensorProduct.rid ℚ ℚ
      ((ofDistribMulAction ℚ Sgn ℚ).tprod signRepr sgnNeg z) =
        -_root_.TensorProduct.rid ℚ ℚ z := by
    intro z
    induction z using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [signRepr, hs, hsg]
    | add z z' hz hz' => simp only [map_add, hz, hz', neg_add]
  refine (Submodule.eq_bot_iff _).2 fun d hd => ?_
  have h1 := congrArg (_root_.TensorProduct.rid ℚ ℚ) (hd sgnNeg)
  rw [h2] at h1
  have h3 : _root_.TensorProduct.rid ℚ ℚ d + _root_.TensorProduct.rid ℚ ℚ d = 0 := by
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  rw [← two_mul] at h3
  exact (_root_.TensorProduct.rid ℚ ℚ).map_eq_zero_iff.1
    ((mul_eq_zero.1 h3).resolve_left two_ne_zero)

/-- The truncated logarithm `L_n = Σ_{k<n} (-1)^k/(k+1) X^{k+1}`. -/
noncomputable def logTrunc (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range n, C ((-1) ^ k / (k + 1) : ℚ) * X ^ (k + 1)

/-- `L_n' = Σ_{k<n} (-X)^k`. -/
theorem derivative_logTrunc (n : ℕ) :
    derivative (logTrunc n) = ∑ k ∈ Finset.range n, (-X) ^ k := by
  simp only [logTrunc, derivative_sum, derivative_C_mul_X_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hk, neg_pow (X : ℚ[X]),
    C_pow, C_neg, C_1]

/-- `(1 + X) L_n' = 1 - (-X)^n`. -/
theorem one_add_X_mul_derivative_logTrunc (n : ℕ) :
    (1 + X) * derivative (logTrunc n) = 1 - (-X) ^ n := by
  rw [derivative_logTrunc, show (1 + X : ℚ[X]) = 1 - (-X) by ring, mul_neg_geom_sum]

/-- `log((1 + X)^a) ≡ a log(1 + X)` modulo `X^n`, truncated: `X^n ∣ L_n((1 + X)^a - 1) - a L_n`. -/
theorem X_pow_dvd_logTrunc_comp (n a : ℕ) :
    X ^ n ∣ (logTrunc n).comp ((1 + X) ^ a - 1) - C (a : ℚ) * logTrunc n := by
  set P : ℚ[X] := (1 + X) ^ a - 1 with hP
  set D := (logTrunc n).comp P - C (a : ℚ) * logTrunc n with hD
  have hXP : X ∣ P := by
    have h := sub_dvd_pow_sub_pow (1 + X : ℚ[X]) 1 a
    rwa [add_sub_cancel_left, one_pow] at h
  have E1 := one_add_X_mul_derivative_logTrunc n
  have E2 : (1 + X) ^ a * (derivative (logTrunc n)).comp P = 1 - (-P) ^ n := by
    have := congrArg (fun q : ℚ[X] => q.comp P) E1
    simp only [mul_comp, add_comp, one_comp, X_comp, sub_comp, pow_comp, neg_comp] at this
    rw [← this, hP]; ring
  have key : (1 + X) ^ (a + 1) * derivative D =
      C (a : ℚ) * (1 + X) ^ a * ((-X) ^ n - (-P) ^ n) := by
    rw [hD, derivative_sub, derivative_comp, derivative_C_mul, hP, derivative_sub, derivative_one,
      sub_zero, derivative_pow, derivative_add, derivative_one, derivative_X, zero_add, mul_one]
    rw [← hP]
    rcases a with _ | b
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      linear_combination (C ((b : ℚ) + 1) * (1 + X) ^ (b + 1)) * E2 -
        (C ((b : ℚ) + 1) * (1 + X) ^ (b + 1)) * E1
  have hdvd' : X ^ n ∣ derivative D := by
    have h1 : X ^ n ∣ (1 + X) ^ (a + 1) * derivative D := by
      rw [key]
      refine Dvd.dvd.mul_left (dvd_sub ?_ ?_) _
      · exact pow_dvd_pow_of_dvd (dvd_neg.2 dvd_rfl) n
      · exact pow_dvd_pow_of_dvd (dvd_neg.2 hXP) n
    have hc : IsCoprime (X ^ n : ℚ[X]) ((1 + X) ^ (a + 1)) :=
      IsCoprime.pow (⟨-1, 1, by ring⟩ : IsCoprime (X : ℚ[X]) (1 + X))
    exact hc.dvd_of_dvd_mul_left h1
  have h0 : D.coeff 0 = 0 := by
    have hL : (logTrunc n).eval 0 = 0 := by simp [logTrunc, eval_finsetSum]
    rw [coeff_zero_eq_eval_zero, hD, eval_sub, eval_comp, eval_mul, hL, hP]
    simp [hL]
  rw [X_pow_dvd_iff] at hdvd' ⊢
  intro d hd
  rcases d with _ | d
  · exact h0
  · have := hdvd' d (by omega)
    rw [coeff_derivative] at this
    have hne : ((d : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.1 this).resolve_right (by exact_mod_cast hne)

/-- `L_n(y) = Σ_{k<n} (-1)^k/(k+1) y^{k+1}` in a `ℚ`-algebra. -/
theorem aeval_logTrunc {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) (y : A) :
    aeval y (logTrunc n) =
      ∑ k ∈ Finset.range n, algebraMap ℚ A ((-1) ^ k / (k + 1)) * y ^ (k + 1) := by
  simp [logTrunc, map_sum]

/-- For `u ∈ I`: `L_n((1 + u)^a - 1) - a L_n(u) ∈ I^n`. -/
theorem logSum_pow_sub_mem {A : Type*} [CommRing A] [Algebra ℚ A] (I : Ideal A) {u : A}
    (hu : u ∈ I) (n a : ℕ) :
    aeval ((1 + u) ^ a - 1) (logTrunc n) - a * aeval u (logTrunc n) ∈ I ^ n := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_logTrunc_comp n a
  have h := congrArg (aeval u) hQ
  simp only [map_sub, map_mul, aeval_comp, map_pow, map_add, map_one, aeval_X,
    map_natCast] at h
  rw [h]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu n)

section Trivial

variable {E G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B]

/-- `b ⊗ 1 ∈ D_B(E)` iff `b ∈ B^G`, for the trivial line `E`. -/
theorem tmul_one_mem_periodModule_trivial_iff (b : B) :
    b ⊗ₜ[E] (1 : E) ∈ periodModule B (trivial E G E) ↔ b ∈ FixedPoints.subalgebra E B G := by
  constructor
  · intro h g
    have h' := congrArg (_root_.TensorProduct.rid E B) (h g)
    simpa using h'
  · intro h g
    have hg : g • b = b := h g
    simp [hg]

/-- `D_B(E) ≅ B^G` as `B^G`-modules: `dim_{B^G} D_B(E) = 1` for `B ≠ 0`. -/
theorem finrank_periodModule_trivial [Nontrivial B] :
    Module.finrank (FixedPoints.subalgebra E B G) (periodModule B (trivial E G E)) = 1 := by
  let one : periodModule B (trivial E G E) :=
    ⟨1 ⊗ₜ 1, (tmul_one_mem_periodModule_trivial_iff B 1).2 (one_mem _)⟩
  have hsmul : ∀ c : FixedPoints.subalgebra E B G,
      ((c • one : periodModule B (trivial E G E)) : B ⊗[E] E) = (c : B) ⊗ₜ 1 := fun c => by
    change c • ((1 : B) ⊗ₜ[E] (1 : E)) = _
    exact (smul_tmul' c (1 : B) (1 : E)).trans (by rw [Subalgebra.smul_def, smul_eq_mul, mul_one])
  let f := LinearMap.toSpanSingleton (FixedPoints.subalgebra E B G)
    (periodModule B (trivial E G E)) one
  have hf : Function.Bijective f := by
    refine ⟨fun c c' h => ?_, fun d => ?_⟩
    · have h' := congrArg (fun d : periodModule B (trivial E G E) =>
        _root_.TensorProduct.rid E B (d : B ⊗[E] E)) h
      simp only [f, LinearMap.toSpanSingleton_apply, hsmul, _root_.TensorProduct.rid_tmul,
        one_smul] at h'
      exact Subtype.ext h'
    · have hd : (d : B ⊗[E] E) = _root_.TensorProduct.rid E B d ⊗ₜ 1 := by
        rw [← _root_.TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
      have hF : _root_.TensorProduct.rid E B d ∈ FixedPoints.subalgebra E B G :=
        (tmul_one_mem_periodModule_trivial_iff B _).1 (by rw [← hd]; exact d.2)
      exact ⟨⟨_, hF⟩, Subtype.ext ((hsmul _).trans hd.symm)⟩
  rw [← (LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_self]

end Trivial

variable {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]

set_option hygiene false in
local notation "𝕃" => Localization.Away (p : WittVector p (PreTilt O p))
set_option hygiene false in
local notation "𝕀" => RingHom.ker (fontaineThetaInvertP O p)

/-- `[x] - 1 ∈ ker θ_ℚ` in `W(R)[1/p]` for `x ∈ ℤ_p(1)*`. -/
theorem algebraMap_teichmuller_sub_one_mem [IsAdicComplete (Ideal.span {(p : O)}) O]
    (x : PreTilt.tateTwistUnits O p) :
    algebraMap _ 𝕃 (teichmuller p ((x : (PreTilt O p)ˣ) : PreTilt O p) - 1) ∈ 𝕀 := by
  have hx : PreTilt.untilt ((x : (PreTilt O p)ˣ) : PreTilt O p) = 1 := by
    simpa only [Units.coe_map, MonoidHom.coe_coe, Units.val_one] using
      congrArg Units.val ((MonoidHom.mem_ker).1 x.2)
  rw [RingHom.mem_ker, fontaineThetaInvertP, Localization.awayLift, IsLocalization.Away.lift_eq,
    RingHom.comp_apply, map_sub, map_one, fontaineTheta_teichmuller, hx, sub_self, map_zero]

/-- Test, agreement with Mathlib: `θ([r]) = r⁽⁰⁾` and `θ_ℚ([r]) = r⁽⁰⁾ ∈ C = O[1/p]`.
Catalogue: nt-con-the-map-w-r-o-c-k-and-its-localization-q. -/
theorem fontaineTheta_teichmuller_agreement [IsAdicComplete (Ideal.span {(p : O)}) O]
    (r : PreTilt O p) :
    fontaineTheta O p (teichmuller p r) = PreTilt.untilt r ∧
      fontaineThetaInvertP O p (algebraMap _ 𝕃 (teichmuller p r)) =
        algebraMap O (Localization.Away (p : O)) (PreTilt.untilt r) := by
  refine ⟨fontaineTheta_teichmuller r, ?_⟩
  rw [fontaineThetaInvertP, Localization.awayLift, IsLocalization.Away.lift_eq, RingHom.comp_apply,
    fontaineTheta_teichmuller]

/-- `ξ` at the degenerate `p̃ = 0` is `-p` (not `+p`).
Catalogue: nt-con-the-elements-p-r-and-w-r. -/
theorem fontaineXiSub_zero :
    fontaineXiSub p (0 : PreTilt O p) = -(p : WittVector p (PreTilt O p)) := by
  rw [fontaineXiSub, teichmuller_zero, zero_sub]

/-- For `p̃⁽⁰⁾ = p`, `θ(ξ) = p̃⁽⁰⁾ - p = 0`: `ξ ∈ ker θ`.
Catalogue: nt-con-the-elements-p-r-and-w-r. -/
theorem fontaineTheta_fontaineXiSub [IsAdicComplete (Ideal.span {(p : O)}) O] (pt : PreTilt O p)
    (h : PreTilt.untilt pt = (p : O)) : fontaineTheta O p (fontaineXiSub p pt) = 0 := by
  rw [fontaineXiSub, map_sub, fontaineTheta_teichmuller, map_natCast, h, sub_self]

/-- `v_R(p̃) = 1` for `p̃⁽⁰⁾ = p`, `v(p) = 1` (`p̃ = (p, p^{1/p}, …)`;
`v_R(p̃) = p · v(p^{1/p})`, computed at the first nonzero coordinate `p^{1/p} mod p`, not `∞` as
`p ≡ 0 mod p` would suggest).
Catalogue: nt-con-the-elements-p-r-and-w-r. -/
theorem addVal_eq_one_of_untilt_eq [IsAdicComplete (Ideal.span {(p : O)}) O] {K : Type*}
    [Field K] (v : AddValuation K (WithTop ℝ)) [Algebra O K] (hv : v.expNeg.Integers O)
    (pt : PreTilt O p)
    (hpt : PreTilt.untilt pt = (p : O)) (hp : v (p : K) = 1) : PreTilt.addVal v hv p pt = 1 := by
  set w := v.expNeg
  have hwp : w (p : K) = (Real.exp (-1)).toNNReal := by
    simp [w, hp]
  set y := (frobeniusEquiv (PreTilt O p) p).symm pt
  set x1 := PreTilt.untilt y
  have hx1 : x1 ^ p = (p : O) := by
    have := PreTilt.untilt_iterate_frobeniusEquiv_symm_pow pt 1
    simpa [hpt] using this
  have hw1 : w (algebraMap O K x1) ^ p = w (p : K) := by
    rw [← map_pow, ← map_pow, hx1, map_natCast]
  have hwp0 : 0 < w (p : K) := by rw [hwp]; simp [Real.exp_pos]
  have hwp1 : w (p : K) < 1 := by
    rw [hwp, Real.toNNReal_lt_one]; exact Real.exp_lt_one_iff.2 (by norm_num)
  have hlt : w (p : K) < w (algebraMap O K x1) := by
    by_contra h
    push Not at h
    have h2 : w (p : K) ^ p < w (p : K) :=
      pow_lt_self_of_lt_one₀ hwp0 hwp1 (Fact.out : p.Prime).one_lt
    have h3 : w (algebraMap O K x1) ^ p ≤ w (p : K) ^ p := pow_le_pow_left₀ zero_le h p
    rw [hw1] at h3
    exact absurd (h3.trans_lt h2) (lt_irrefl _)
  have hmk : (Ideal.Quotient.mk _ x1 : ModP O p) ≠ 0 := (ModP.v_p_lt_val hv).1 hlt
  have hval : PreTilt.val K w O hv p pt = w (p : K) := by
    have hy : pt = y ^ p := by simp [y]
    have hc := hmk
    rw [PreTilt.mk_untilt_eq_coeff_zero] at hc
    rw [hy, map_pow]
    change PreTilt.valAux K w O p y ^ p = _
    rw [PreTilt.valAux_eq hv hc, ← PreTilt.mk_untilt_eq_coeff_zero, ModP.preVal_mk hv hmk, pow_zero,
      pow_one, hw1]
  rw [PreTilt.addVal, AddValuation.of_apply]
  rw [hval, if_neg hwp0.ne', hwp, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp, neg_neg]
  rfl

section Weak

variable {A : Type*} [CommRing A] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation A Γ₀)

/-- The Teichmüller map `A → W(A)` is continuous for the `v`-adic and the weak topologies (it is
not for the product of discrete topologies, nor for the `p`-adic topology).
Catalogue: nt-def-weak-topology. -/
theorem continuous_teichmuller_weakTopology :
    Continuous[v.subgroups_basis.topology, weakTopology p v]
      (teichmuller p : A → WittVector p A) := by
  let _ : TopologicalSpace A := v.subgroups_basis.topology
  let _ : TopologicalSpace (WittVector p A) := weakTopology p v
  refine continuous_induced_rng.2 (continuous_pi fun n => ?_)
  rcases n with _ | n
  · simp only [Function.comp_apply, teichmuller_coeff_zero]
    exact continuous_id
  · have h (a : A) : (teichmuller p a).coeff (n + 1) = 0 :=
      teichmuller_coeff_pos p a (n + 1) n.succ_pos
    simp only [Function.comp_apply, h]
    exact continuous_const

omit [Fact p.Prime] in
/-- Each Witt coordinate `W(A) → A` is continuous for the weak and the `v`-adic topologies.
Catalogue: nt-def-weak-topology. -/
theorem continuous_coeff_weakTopology (n : ℕ) :
    Continuous[weakTopology p v, v.subgroups_basis.topology]
      fun x : WittVector p A => x.coeff n := by
  let _ : TopologicalSpace A := v.subgroups_basis.topology
  let _ : TopologicalSpace (WittVector p A) := weakTopology p v
  exact (continuous_apply n).comp continuous_induced_dom

end Weak

omit [Fact p.Prime] in
/-- Degenerate case, the trivial valuation of a field `A` (`v x = 1` for `x ≠ 0`): its `v`-adic
topology is discrete, so the weak topology is the product of discrete topologies (which is not
discrete on `W(A)` for `A ≠ 0`).
Catalogue: nt-def-weak-topology. -/
theorem weakTopology_eq_productTopology_bot {A : Type*} [Field A] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation A Γ₀) (hv : ∀ x : A, x ≠ 0 → v x = 1) :
    weakTopology p v = productTopology p (⊥ : TopologicalSpace A) := by
  let _ : Valued A Γ₀ := Valued.mk' v
  have : DiscreteTopology A := Valued.discreteTopology_of_forall_map_eq_one hv
  exact congrArg (productTopology p) this.eq_bot

section InvP

variable {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

/-- `p^N W(R) ⊆ U_{N,a}` for every ideal `a`.
Catalogue: nt-con-the-topological-ring-structure-on-w-r-1-p. -/
theorem algebraMap_pow_mul_mem_invPBasicNhd (N : ℕ) (a : Ideal R) (y : WittVector p R) :
    algebraMap _ (Localization.Away (p : WittVector p R)) ((p : WittVector p R) ^ N * y) ∈
      invPBasicNhd p N a :=
  ⟨1, by omega, 0, fun n => by simp, y, by simp⟩

/-- `p⁻¹ ∈ U_{0,R}`: the union runs over all `j > -N`, so negative powers of `p` occur.
Catalogue: nt-con-the-topological-ring-structure-on-w-r-1-p. -/
theorem inv_p_mem_invPBasicNhd_top :
    (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : WittVector p R))
      (p : WittVector p R)).unit⁻¹ : (Localization.Away (p : WittVector p R))ˣ) :
        Localization.Away (p : WittVector p R)) ∈ invPBasicNhd p 0 ⊤ :=
  ⟨1, by omega, 1, fun n => by simp [Ideal.map_top], 0, by simp⟩

/-- Degenerate case `a = 0`: `U_{N,0} = p^N W(R)`.
Catalogue: nt-con-the-topological-ring-structure-on-w-r-1-p. -/
theorem invPBasicNhd_bot (N : ℕ) :
    invPBasicNhd p N (⊥ : Ideal R) = Set.range fun y : WittVector p R =>
      algebraMap _ (Localization.Away (p : WittVector p R)) ((p : WittVector p R) ^ N * y) := by
  ext x
  constructor
  · rintro ⟨j, -, w, hw, y, rfl⟩
    have hw0 : w = 0 := WittVector.ext fun n => by simpa [Ideal.map_bot] using hw n
    exact ⟨y, by simp [hw0]⟩
  · rintro ⟨y, rfl⟩
    exact algebraMap_pow_mul_mem_invPBasicNhd p N ⊥ y

/-- Every translate `x + U_{N,a}`, `a` open, is open.
Catalogue: nt-con-the-topological-ring-structure-on-w-r-1-p. -/
theorem isOpen_add_invPBasicNhd (τ : TopologicalSpace R)
    (x : Localization.Away (p : WittVector p R)) (N : ℕ) (a : Ideal R)
    (ha : IsOpen[τ] (a : Set R)) :
    IsOpen[invPRingTopology p τ] ((x + ·) '' invPBasicNhd p N a) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨x, N, a, ha, rfl⟩

/-- For `R` discrete the topology is finer than the `p`-adic one, generated by the `x + p^N W(R)`.
Catalogue: nt-con-the-topological-ring-structure-on-w-r-1-p. -/
theorem invPRingTopology_bot_le_padic :
    invPRingTopology p (⊥ : TopologicalSpace R) ≤ TopologicalSpace.generateFrom
      {s | ∃ (x : Localization.Away (p : WittVector p R)) (N : ℕ), s = (x + ·) '' Set.range
        fun y : WittVector p R =>
          algebraMap _ (Localization.Away (p : WittVector p R))
            ((p : WittVector p R) ^ N * y)} := by
  refine le_generateFrom ?_
  rintro s ⟨x, N, rfl⟩
  rw [← invPBasicNhd_bot]
  exact isOpen_add_invPBasicNhd p ⊥ x N ⊥ (by
    let _ : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    exact isOpen_discrete _)

end InvP

section Period

variable [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℚ 𝕃]
  (ε : PreTilt.tateTwistUnits O p)
  (hε : PreTilt.untilt ((frobeniusEquiv (PreTilt O p) p).symm
    ((ε : (PreTilt O p)ˣ) : PreTilt O p)) ≠ 1)

/-- `t` lies in the maximal ideal `ker θ` of `B_dR⁺` (its image in `W(R)[1/p]/ker θ = C`
is `0`).
Catalogue: nt-con-the-period-t-p-adic-analogue-of-2-i. -/
theorem eval_one_periodT :
    AdicCompletion.eval 𝕀 𝕃 1 (BDeRhamPlus.periodT O p ε hε : AdicCompletion 𝕀 𝕃) = 0 := by
  have hu := algebraMap_teichmuller_sub_one_mem p ε
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  change (∑ k ∈ Finset.range 1, algebraMap ℚ 𝕃 ((-1) ^ k / (k + 1)) * algebraMap _ 𝕃
    (teichmuller p ((ε : (PreTilt O p)ˣ) : PreTilt O p) - 1) ^ (k + 1)) ∈ _
  simp only [Finset.sum_range_one, zero_add, pow_one, smul_eq_mul, Ideal.mul_top]
  exact Ideal.mul_mem_left _ _ hu

/-- `t ≡ [ε] - 1` modulo `(ker θ)²` (so `t` generates `Fil¹/Fil²`, with the sign of `[ε]`).
Catalogue: nt-con-the-period-t-p-adic-analogue-of-2-i. -/
theorem eval_two_periodT :
    AdicCompletion.eval 𝕀 𝕃 2 (BDeRhamPlus.periodT O p ε hε : AdicCompletion 𝕀 𝕃) =
      Submodule.mkQ _
        (algebraMap _ 𝕃 (teichmuller p ((ε : (PreTilt O p)ˣ) : PreTilt O p) - 1)) := by
  have hu := algebraMap_teichmuller_sub_one_mem p ε
  refine (Submodule.Quotient.eq _).2 ?_
  change (∑ k ∈ Finset.range 2, algebraMap ℚ 𝕃 ((-1) ^ k / (k + 1)) * algebraMap _ 𝕃
    (teichmuller p ((ε : (PreTilt O p)ˣ) : PreTilt O p) - 1) ^ (k + 1)) -
      algebraMap _ 𝕃 (teichmuller p ((ε : (PreTilt O p)ˣ) : PreTilt O p) - 1) ∈ _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.cast_zero,
    div_one, map_one, one_mul, pow_one]
  rw [add_sub_cancel_left, smul_eq_mul, Ideal.mul_top]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hu 2)

/-- The relation `g(t) = χ(g) t`, for `χ(g) = a ∈ ℕ`, in the form stateable without the `G_K`-action on
`B_dR⁺`: an endomorphism `f` of `W(R)[1/p]` with `f(ker θ) ⊆ ker θ` and `f[ε] = [ε]^a` (as `g` acts,
`g(ε) = ε^{χ(g)}`) sends `t` to `a t` on `B_dR⁺` (not to `t`, nor to `[ε]^a - 1`).
Catalogue: nt-con-the-period-t-p-adic-analogue-of-2-i. -/
theorem mapRingHom_periodT (f : 𝕃 →+* 𝕃) (hf : Ideal.map f 𝕀 ≤ 𝕀) (a : ℕ)
    (hfε : f (algebraMap _ 𝕃 (teichmuller p ((ε : (PreTilt O p)ˣ) : PreTilt O p))) =
      algebraMap _ 𝕃 (teichmuller p ((ε : (PreTilt O p)ˣ) : PreTilt O p)) ^ a) :
    AdicCompletion.mapRingHom 𝕀 f hf (BDeRhamPlus.periodT O p ε hε : AdicCompletion 𝕀 𝕃) =
      a • (BDeRhamPlus.periodT O p ε hε : AdicCompletion 𝕀 𝕃) := by
  set u : 𝕃 := algebraMap _ 𝕃 (teichmuller p ((ε : (PreTilt O p)ˣ) : PreTilt O p) - 1) with hu_def
  have hu : u ∈ 𝕀 := algebraMap_teichmuller_sub_one_mem p ε
  have hfu : f u = (1 + u) ^ a - 1 := by
    rw [hu_def, map_sub, map_one, map_sub, map_one, hfε, add_sub_cancel]
  refine AdicCompletion.ext_evalₐ fun n => ?_
  have h1 : ∀ x, AdicCompletion.evalₐ 𝕀 n (AdicCompletion.mapRingHom 𝕀 f hf x) =
      Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp (by
        rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n)) (AdicCompletion.evalₐ 𝕀 n x) :=
    fun x => by
      rw [AdicCompletion.mapRingHom, AdicCompletion.evalₐ_liftRingHom]
      · rfl
      · intro m k hle
        ext x
        obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective 𝕀 𝕃 x
        have h := SModEq.sub_mem.mp (s.property hle)
        rw [smul_eq_mul, Ideal.mul_top] at h
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
        rw [Ideal.Quotient.eq, ← map_sub]
        exact Ideal.map_le_iff_le_comap.mp (by
          rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf m) (by rw [← neg_sub]; exact neg_mem h)
  have h2 : ∀ x : AdicCompletion 𝕀 𝕃, AdicCompletion.evalₐ 𝕀 n (a • x) =
      a • AdicCompletion.evalₐ 𝕀 n x := fun x => map_nsmul _ a x
  have h3 : AdicCompletion.evalₐ 𝕀 n (BDeRhamPlus.periodT O p ε hε : AdicCompletion 𝕀 𝕃) =
      Ideal.Quotient.mk _ (aeval u (logTrunc n)) := by
    rw [aeval_logTrunc]
    exact AdicCompletion.evalₐ_mk _ _ _
  refine (h1 _).trans (Eq.trans ?_ (h2 _).symm)
  rw [h3, Ideal.quotientMap_mk, nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk (𝕀 ^ n)), ← map_mul,
    Ideal.Quotient.eq]
  have h4 : f (aeval u (logTrunc n)) = aeval (f u) (logTrunc n) :=
    (Polynomial.aeval_algHom_apply f.toRatAlgHom u _).symm
  rw [h4, hfu]
  exact logSum_pow_sub_mem 𝕀 hu n a

/-- Degenerate case `p = 0` in `O`: `O[1/p] = 0`, so `ker θ_ℚ = ⊤` and Mathlib's `B_dR⁺` is the zero
ring; there `t = 0`.
Catalogue: nt-con-the-period-t-p-adic-analogue-of-2-i. -/
theorem periodT_eq_zero_of_natCast_eq_zero (hp : (p : O) = 0) :
    BDeRhamPlus.periodT O p ε hε = 0 := by
  have hC : Subsingleton (Localization.Away (p : O)) :=
    IsLocalization.subsingleton (M := Submonoid.powers (p : O)) ⟨1, by simp [hp]⟩
  have hI : 𝕀 = ⊤ := (Ideal.eq_top_iff_one _).2 (RingHom.mem_ker.2 (Subsingleton.elim _ _))
  change (BDeRhamPlus.periodT O p ε hε : AdicCompletion 𝕀 𝕃) = 0
  refine AdicCompletion.ext_evalₐ fun n => ?_
  have : Subsingleton (𝕃 ⧸ 𝕀 ^ n) := by
    rw [Ideal.Quotient.subsingleton_iff, hI, Ideal.top_pow]
  exact Subsingleton.elim _ _

end Period

section DdR

variable {E G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B] {V : Type*} [AddCommGroup V] [Module E V]
  (ρ : Representation E G V)

/-- If `Fil^i B = B` then `Fil^i D_dR(V) = D_dR(V)`: the preimage of `⊤` under `D_dR(V) ⊆ B ⊗ V`.
Catalogue: nt-con-the-functor-d-dr-associated-to-a-hypothetical-period-ring-b. -/
theorem periodModuleFil_of_eq_top (F : ℤ → Submodule (FixedPoints.subalgebra E B G) B) (i : ℤ)
    (h : F i = ⊤) : periodModuleFil B ρ F i = Submodule.comap (periodModule B ρ).subtype ⊤ := by
  rw [Submodule.comap_top]
  refine eq_top_iff.2 fun x _ => ?_
  show (x : B ⊗[E] V) ∈ LinearMap.range _
  generalize (x : B ⊗[E] V) = z
  induction z using _root_.TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul b v =>
    have hb : b ∈ F i := by rw [h]; exact Submodule.mem_top
    exact ⟨(⟨b, hb⟩ : F i) ⊗ₜ v, by rw [AlgebraTensorModule.map_tmul]; rfl⟩
  | add y z hy hz => exact add_mem hy hz

/-- If `Fil^i B = 0` then `Fil^i D_dR(V) = 0` (separatedness is inherited).
Catalogue: nt-con-the-functor-d-dr-associated-to-a-hypothetical-period-ring-b. -/
theorem periodModuleFil_of_eq_bot (F : ℤ → Submodule (FixedPoints.subalgebra E B G) B) (i : ℤ)
    (h : F i = ⊥) : periodModuleFil B ρ F i = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨y, hy⟩ := hx
  have key : ∀ z ∈ F i, z = 0 := by
    rw [h]
    intro z hz
    simpa using hz
  have h0 : ∀ z : F i ⊗[E] V, z = 0 := fun z => by
    induction z using _root_.TensorProduct.induction_on with
    | zero => rfl
    | tmul b v => rw [show b = 0 from Subtype.ext (key b b.2), zero_tmul]
    | add y z hy hz => rw [hy, hz, add_zero]
  have hx0 : (periodModule B ρ).subtype x = 0 := by
    rw [← hy, h0 y]
    exact map_zero _
  rw [Submodule.mem_bot]
  exact Subtype.ext hx0

/-- The trivial line is de Rham, `D_dR(ℚ_p) = K`: `α(E) : B ⊗_K D_B(E) → B ⊗_E E` is
bijective, for every `B`.
Catalogue: nt-def-de-rham-representation. -/
theorem isDeRham_trivial : IsDeRham B (trivial E G E) := by
  let one : periodModule B (trivial E G E) :=
    ⟨1 ⊗ₜ 1, (tmul_one_mem_periodModule_trivial_iff B 1).2 (one_mem _)⟩
  have key : ∀ d : periodModule B (trivial E G E),
      ∃ c : FixedPoints.subalgebra E B G, d = c • one := fun d => by
    have hd : (d : B ⊗[E] E) = _root_.TensorProduct.rid E B d ⊗ₜ 1 := by
      rw [← _root_.TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
    have hF : _root_.TensorProduct.rid E B d ∈ FixedPoints.subalgebra E B G :=
      (tmul_one_mem_periodModule_trivial_iff B _).1 (by rw [← hd]; exact d.2)
    refine ⟨⟨_, hF⟩, Subtype.ext (hd.trans ?_)⟩
    change _ = _root_.TensorProduct.rid E B d • ((1 : B) ⊗ₜ[E] (1 : E))
    rw [smul_tmul', smul_eq_mul, mul_one]
  have inv : ∀ y,
      _root_.TensorProduct.rid E B (periodComparison B (trivial E G E) y) ⊗ₜ one = y := by
    intro y
    induction y using _root_.TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, add_tmul, hy, hy']
    | tmul b d =>
      obtain ⟨c, rfl⟩ := key d
      rw [← _root_.TensorProduct.smul_tmul]
      congr 1
      rw [periodComparison, LinearMap.liftBaseChange_tmul]
      change _root_.TensorProduct.rid E B ((c • b) • ((1 : B) ⊗ₜ[E] (1 : E))) = c • b
      rw [smul_tmul', smul_eq_mul, mul_one, _root_.TensorProduct.rid_tmul, one_smul]
  refine ⟨fun y y' h => ?_, fun x => ⟨_root_.TensorProduct.rid E B x ⊗ₜ one, ?_⟩⟩
  · rw [← inv y, ← inv y', h]
  · rw [periodComparison, LinearMap.liftBaseChange_tmul]
    change _root_.TensorProduct.rid E B x • ((1 : B) ⊗ₜ[E] (1 : E)) = x
    rw [smul_tmul', smul_eq_mul, mul_one, ← _root_.TensorProduct.rid_symm_apply,
      LinearEquiv.symm_apply_apply]

/-- On the trivial line, for `B ≠ 0`, de Rham agrees with the dimension form
`dim_K D_dR(E) = dim_E E` (`Module.finrank` over `K = B^G`).
Catalogue: nt-def-de-rham-representation. -/
theorem isDeRham_trivial_iff [Nontrivial B] :
    IsDeRham B (trivial E G E) ↔
      Module.finrank (FixedPoints.subalgebra E B G) (periodModule B (trivial E G E)) =
        Module.finrank E E := by
  rw [finrank_periodModule_trivial, Module.finrank_self]
  exact iff_of_true (isDeRham_trivial B) rfl

/-- For the zero ring `B` every `V` is de Rham (`α` is a map between zero modules): de Rham is
`B`-admissibility, not the dimension form `dim D_B(V) = dim V`, which fails here for `V ≠ 0`;
the two agree only for regular `B`.
Catalogue: nt-def-de-rham-representation. -/
theorem isDeRham_of_subsingleton [Subsingleton B] [FiniteDimensional E V] : IsDeRham B ρ := by
  have h1 : ∀ x : B ⊗[E] V, x = 0 := fun x => by
    induction x using _root_.TensorProduct.induction_on with
    | zero => rfl
    | tmul b v => rw [Subsingleton.elim b 0, zero_tmul]
    | add x x' hx hx' => rw [hx, hx', add_zero]
  have h2 : ∀ x : B ⊗[FixedPoints.subalgebra E B G] periodModule B ρ, x = 0 := fun x => by
    induction x using _root_.TensorProduct.induction_on with
    | zero => rfl
    | tmul b v => rw [Subsingleton.elim b 0, zero_tmul]
    | add x x' hx hx' => rw [hx, hx', add_zero]
  exact ⟨fun x y _ => (h2 x).trans (h2 y).symm, fun x => ⟨0, (map_zero _).trans (h1 x).symm⟩⟩

/-- Non-instance: the sign representation of `{±1}` on `ℚ` is not de Rham for `B = ℚ` with the
trivial action: `D = 0`, so `α` is not onto `ℚ ⊗ ℚ ≠ 0` (though it is injective).
Catalogue: nt-def-de-rham-representation. -/
theorem not_isDeRham_sign : ¬ IsDeRham ℚ signRepr := by
  intro h
  obtain ⟨y, hy⟩ := h.2 (1 ⊗ₜ 1)
  have h0 : ∀ y, periodComparison ℚ signRepr y = 0 := fun y => by
    induction y using _root_.TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul b d =>
      have hd : (d : ℚ ⊗[ℚ] ℚ) = 0 := (Submodule.eq_bot_iff _).1 periodModule_sign_eq_bot d d.2
      rw [periodComparison, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, hd, smul_zero]
    | add y y' hy hy' => rw [map_add, hy, hy', add_zero]
  rw [h0] at hy
  have := congrArg (_root_.TensorProduct.rid ℚ ℚ) hy
  simp at this

/-- Agreement: `D*_dR(E)`, the `G`-maps `E → B`, is `B^G`: `v ↦ v b` is one iff `b ∈ B^G`.
Catalogue: nt-def-the-contravariant-functor-d-dr. -/
theorem toSpanSingleton_mem_dualPeriodModule_trivial_iff (b : B) :
    LinearMap.toSpanSingleton E B b ∈ dualPeriodModule B (trivial E G E) ↔
      b ∈ FixedPoints.subalgebra E B G := by
  constructor
  · intro h g
    have h1 := h g 1
    simp only [trivial_apply, LinearMap.toSpanSingleton_apply, one_smul] at h1
    exact h1.symm
  · intro h g v
    have hg : g • b = b := h g
    simp only [trivial_apply, LinearMap.toSpanSingleton_apply, smul_comm g v b, hg]

variable {ρ}

/-- Degenerate case `r = 0`: the empty wedge `1 ∈ ∧⁰ D_B(V)` goes to `1 ∈ B ⊗ ΛV`.
Catalogue: nt-con-natural-comparison-maps-for-exterior-and-symmetric-powers-of. -/
theorem WedgeComparison.map_ιMulti_zero (c : WedgeComparison B ρ 0)
    (d : Fin 0 → periodModule B ρ) :
    ((⋀[E]^0 V).subtype.lTensor B
      (c.toLinearMap (_root_.exteriorPower.ιMulti (FixedPoints.subalgebra E B G) 0 d)) :
        B ⊗[E] ExteriorAlgebra E V) = 1 :=
  (c.map_ιMulti d).trans (by simp)

/-- For `r = 1`, under `∧^1 V ≅ V` the map sends `d ∈ ∧^1 D_B(V) = D_B(V)` to `d` itself (not to
`0` or `-d`): `D_B(∧^1 V) = D_B(V)`.
Catalogue: nt-con-natural-comparison-maps-for-exterior-and-symmetric-powers-of. -/
theorem WedgeComparison.oneEquiv_map_ιMulti (c : WedgeComparison B ρ 1)
    (d : Fin 1 → periodModule B ρ) :
    (_root_.exteriorPower.oneEquiv E V).toLinearMap.lTensor B
      (c.toLinearMap (_root_.exteriorPower.ιMulti (FixedPoints.subalgebra E B G) 1 d) :
        B ⊗[E] ⋀[E]^1 V) = d 0 := by
  have hcomp : (⋀[E]^1 V).subtype ∘ₗ (_root_.exteriorPower.oneEquiv E V).symm.toLinearMap =
      ExteriorAlgebra.ι E := by
    ext v
    have hv : (_root_.exteriorPower.oneEquiv E V).symm v =
        _root_.exteriorPower.ιMulti E 1 (fun _ => v) :=
      (LinearEquiv.symm_apply_eq _).2
        (_root_.exteriorPower.oneEquiv_ιMulti (R := E) fun _ => v).symm
    simp [hv, _root_.exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  have hlaw := c.map_ιMulti d
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hlaw
  have hinj : Function.Injective ((⋀[E]^1 V).subtype.lTensor B) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hx : (c.toLinearMap (_root_.exteriorPower.ιMulti (FixedPoints.subalgebra E B G) 1 d) :
      B ⊗[E] ⋀[E]^1 V) =
      (_root_.exteriorPower.oneEquiv E V).symm.toLinearMap.lTensor B (d 0) := by
    refine hinj (hlaw.trans ?_)
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hcomp]
  rw [hx, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  simp

/-- Degenerate case `r = 0`: the empty product `1 ∈ Sym⁰ D_B(V)` goes to `1 ∈ B ⊗ Sym V`.
Catalogue: nt-con-natural-comparison-maps-for-exterior-and-symmetric-powers-of. -/
theorem SymComparison.map_prod_zero {ρ0 : Representation E G
    ↥(LinearMap.range (SymmetricAlgebra.ι E V) ^ 0 : Submodule E (SymmetricAlgebra E V))}
    (c : SymComparison B ρ 0 ρ0) (d : Fin 0 → periodModule B ρ) (hd) :
    ((LinearMap.range (SymmetricAlgebra.ι E V) ^ 0 : Submodule E _).subtype.lTensor B
      (c.toLinearMap ⟨(List.ofFn fun i => SymmetricAlgebra.ι _ _ (d i)).prod, hd⟩) :
        B ⊗[E] SymmetricAlgebra E V) = 1 :=
  (c.map_prod d hd).trans (by simp)

/-- For `r = 1`, `ρr` acts on `Sym^1 V = ι(V)` as `ρ` does on `V` (not as its contragredient):
`g · ι(v) = ι(ρ(g) v)`.
Catalogue: nt-con-natural-comparison-maps-for-exterior-and-symmetric-powers-of. -/
theorem SymComparison.rep_ι {ρ1 : Representation E G
    ↥(LinearMap.range (SymmetricAlgebra.ι E V) ^ 1 : Submodule E (SymmetricAlgebra E V))}
    (c : SymComparison B ρ 1 ρ1) (g : G) (v : V) (hv) :
    (ρ1 g ⟨SymmetricAlgebra.ι E V v, hv⟩ : SymmetricAlgebra E V) =
      SymmetricAlgebra.ι E V (ρ g v) := by
  rw [c.rep_eq]
  simp [substSymmetric, SymmetricAlgebra.lift_ι_apply]

end DdR

end DeRhamPeriodRingFontaineSanity
