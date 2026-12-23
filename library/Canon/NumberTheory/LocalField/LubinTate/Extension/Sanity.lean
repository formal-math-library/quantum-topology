import Canon.NumberTheory.LocalField.LubinTate.Extension
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Basic

noncomputable section

open FormalGroup (𝔾ₐ 𝔾ₘ 𝔾ₐ_toPowerSeries 𝔾ₘ_toPowerSeries)

namespace LubinTate.ExtensionSanity

section Helpers

variable {B : Type*} [CommRing B]

/-- `(cX)(f) = c f` for a substitutable `f`. -/
lemma smul_X_subst (c : B) {σ : Type} {f : MvPowerSeries σ B} (hf : PowerSeries.HasSubst f) :
    (c • PowerSeries.X : PowerSeries B).subst f = c • f := by
  rw [PowerSeries.subst_smul hf, PowerSeries.subst_X hf]

/-- `cX` has no constant term. -/
lemma constantCoeff_smul_X (c : B) : (c • PowerSeries.X : PowerSeries B).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_X, smul_zero]

/-- `cX` is an endomorphism of `𝔾_a`. -/
lemma smul_X_map_add (c : B) : (c • PowerSeries.X : PowerSeries B).subst
    (𝔾ₐ (R := B)).toPowerSeries = (𝔾ₐ (R := B)).toPowerSeries.subst
      fun i ↦ (c • PowerSeries.X : PowerSeries B).subst
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) B) := by
  have hs : MvPowerSeries.HasSubst
      fun i : Fin 2 ↦ c • (MvPowerSeries.X i : MvPowerSeries (Fin 2) B) :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ PowerSeries.HasSubst.smul_X c i
  have hf : (fun i ↦ (c • PowerSeries.X : PowerSeries B).subst
      (MvPowerSeries.X i : MvPowerSeries (Fin 2) B)) = fun i ↦ c • MvPowerSeries.X i :=
    funext fun i ↦ smul_X_subst c (PowerSeries.HasSubst.X i)
  rw [hf, smul_X_subst c (PowerSeries.HasSubst.of_constantCoeff_zero 𝔾ₐ.zero_constantCoeff),
    𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_X hs,
    MvPowerSeries.subst_X hs, _root_.smul_add]

variable (A : Type*) [CommRing A] (B : Type*) [CommRing B] [Algebra A B]

/-- The additive formal `A`-module `𝔾_a(X, Y) = X + Y`, `[a](X) = aX`, over `B`. -/
def additive : FormalAModule A B where
  law := { toFormalGroup := 𝔾ₐ }
  smul a := algebraMap A B a • PowerSeries.X
  constantCoeff_smul a := constantCoeff_smul_X _
  smul_map_add a := smul_X_map_add _
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst ![algebraMap A B a • (PowerSeries.X : PowerSeries B),
        algebraMap A B b • PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ by
        fin_cases i
        exacts [PowerSeries.HasSubst.smul_X' _, PowerSeries.HasSubst.smul_X' _]
    show _ = (𝔾ₐ (R := B)).toPowerSeries.subst _
    rw [𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_X hs,
      MvPowerSeries.subst_X hs, map_add, add_smul]
    rfl
  smul_mul a b := by
    rw [smul_X_subst _ (PowerSeries.HasSubst.smul_X' _), map_mul, mul_smul]
  smul_one := by rw [map_one, one_smul]
  coeff_one_smul a := by
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one]

lemma additive_smul (a : A) : (additive A B).smul a = algebraMap A B a • PowerSeries.X := rfl

end Helpers

section Multiplicative

/-- The unit `1 + X` of `ℤ[[X]]`. -/
def onePlusX : (PowerSeries ℤ)ˣ :=
  IsUnit.unit (PowerSeries.isUnit_iff_constantCoeff (φ := (1 + PowerSeries.X : PowerSeries ℤ)).mpr
    (by rw [map_add, map_one, PowerSeries.constantCoeff_X, add_zero]; exact isUnit_one))

/-- Substitution of `g` as a monoid map (for `Units.map`). -/
abbrev substHom {τ : Type} {g : MvPowerSeries τ ℤ} (hg : PowerSeries.HasSubst g) :
    PowerSeries ℤ →* MvPowerSeries τ ℤ :=
  ((PowerSeries.substAlgHom hg : PowerSeries ℤ →ₐ[ℤ] MvPowerSeries τ ℤ) :
    PowerSeries ℤ →+* MvPowerSeries τ ℤ)

lemma val_onePlusX : (onePlusX : PowerSeries ℤ) = 1 + PowerSeries.X := rfl

lemma constantCoeff_onePlusX_zpow (a : ℤ) :
    (↑(onePlusX ^ a) : PowerSeries ℤ).constantCoeff = 1 := by
  have h : Units.map (PowerSeries.constantCoeff (R := ℤ) : PowerSeries ℤ →* ℤ) onePlusX = 1 :=
    Units.ext (by simp [val_onePlusX])
  have h' := Units.coe_map (PowerSeries.constantCoeff (R := ℤ) : PowerSeries ℤ →* ℤ)
    (onePlusX ^ a)
  rw [map_zpow, h, one_zpow, Units.val_one] at h'
  exact h'.symm

lemma coeff_one_onePlusX_zpow_add_one (a : ℤ) :
    PowerSeries.coeff 1 (↑(onePlusX ^ (a + 1)) : PowerSeries ℤ) =
      PowerSeries.coeff 1 (↑(onePlusX ^ a) : PowerSeries ℤ) + 1 := by
  rw [zpow_add_one, Units.val_mul, val_onePlusX, mul_add, mul_one, map_add,
    PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_onePlusX_zpow]

lemma coeff_one_onePlusX_zpow (a : ℤ) :
    PowerSeries.coeff 1 (↑(onePlusX ^ a) : PowerSeries ℤ) = a := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih => rw [coeff_one_onePlusX_zpow_add_one, ih]
  | pred n ih =>
    have h := coeff_one_onePlusX_zpow_add_one (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    omega

/-- `(1 + X)^a` at `g`: the substitution is a ring map, so it sends `(1 + X)^a` to `(1 + g)^a`. -/
lemma subst_onePlusX_zpow {τ : Type} {g : MvPowerSeries τ ℤ} (hg : PowerSeries.HasSubst g)
    (a : ℤ) : (↑(onePlusX ^ a) : PowerSeries ℤ).subst g =
      ↑(Units.map (substHom hg) onePlusX ^ a) := by
  rw [← map_zpow, Units.coe_map, ← PowerSeries.coe_substAlgHom hg]
  rfl

lemma val_map_onePlusX {τ : Type} {g : MvPowerSeries τ ℤ} (hg : PowerSeries.HasSubst g) :
    (↑(Units.map (substHom hg) onePlusX) : MvPowerSeries τ ℤ) = 1 + g := by
  rw [Units.coe_map, val_onePlusX]
  show PowerSeries.substAlgHom hg (1 + PowerSeries.X) = 1 + g
  rw [map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hg]

lemma constantCoeff_onePlusX_zpow_sub_one (a : ℤ) :
    ((↑(onePlusX ^ a) : PowerSeries ℤ) - 1).constantCoeff = 0 := by
  rw [map_sub, constantCoeff_onePlusX_zpow, map_one, sub_self]

lemma hasSubst_onePlusX_zpow_sub_one (a : ℤ) :
    PowerSeries.HasSubst ((↑(onePlusX ^ a) : PowerSeries ℤ) - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_onePlusX_zpow_sub_one a)

lemma subst_onePlusX_zpow_sub_one {τ : Type} {g : MvPowerSeries τ ℤ}
    (hg : PowerSeries.HasSubst g) (a : ℤ) :
    ((↑(onePlusX ^ a) : PowerSeries ℤ) - 1).subst g =
      ↑(Units.map (substHom hg) onePlusX ^ a) - 1 := by
  rw [← PowerSeries.coe_substAlgHom hg, map_sub, map_one, PowerSeries.coe_substAlgHom,
    subst_onePlusX_zpow hg]

/-- The multiplicative formal `ℤ`-module `𝔾̂_m`: law `X + Y + XY`, `[a](X) = (1 + X)^a - 1`
for `a ∈ ℤ`, with `(1 + X)^a` taken in the unit group of `ℤ[[X]]` (so `a < 0` is allowed). -/
def multiplicative : FormalAModule ℤ ℤ where
  law := { toFormalGroup := 𝔾ₘ }
  smul a := ↑(onePlusX ^ a) - 1
  constantCoeff_smul := constantCoeff_onePlusX_zpow_sub_one
  smul_map_add a := by
    have hG := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := ℤ)).zero_constantCoeff
    have hs : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        ((↑(onePlusX ^ a) : PowerSeries ℤ) - 1).subst
          (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
          (constantCoeff_onePlusX_zpow_sub_one a)
    have hw : Units.map (substHom hG) onePlusX =
        Units.map (substHom (PowerSeries.HasSubst.X (0 : Fin 2))) onePlusX *
        Units.map (substHom (PowerSeries.HasSubst.X (1 : Fin 2))) onePlusX := by
      ext1
      rw [Units.val_mul, val_map_onePlusX, val_map_onePlusX, val_map_onePlusX,
        𝔾ₘ_toPowerSeries]
      ring
    show _ = (𝔾ₘ (R := ℤ)).toPowerSeries.subst _
    rw [subst_onePlusX_zpow_sub_one hG, hw, mul_zpow, Units.val_mul, 𝔾ₘ_toPowerSeries,
      MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
      subst_onePlusX_zpow_sub_one (PowerSeries.HasSubst.X 0),
      subst_onePlusX_zpow_sub_one (PowerSeries.HasSubst.X 1)]
    ring
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst ![(↑(onePlusX ^ a) : PowerSeries ℤ) - 1,
        (↑(onePlusX ^ b) : PowerSeries ℤ) - 1] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        exacts [constantCoeff_onePlusX_zpow_sub_one a, constantCoeff_onePlusX_zpow_sub_one b]
    show _ = (𝔾ₘ (R := ℤ)).toPowerSeries.subst _
    rw [𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
      zpow_add, Units.val_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  smul_mul a b := by
    have h : Units.map (substHom (hasSubst_onePlusX_zpow_sub_one b)) onePlusX =
        onePlusX ^ b := by
      ext1
      rw [val_map_onePlusX, add_sub_cancel]
    rw [subst_onePlusX_zpow_sub_one (hasSubst_onePlusX_zpow_sub_one b), h, ← zpow_mul,
      mul_comm]
  smul_one := by rw [zpow_one, val_onePlusX, add_sub_cancel_left]
  coeff_one_smul a := by
    rw [map_sub, coeff_one_onePlusX_zpow, PowerSeries.coeff_one, if_neg one_ne_zero, sub_zero,
      algebraMap_int_eq, eq_intCast, Int.cast_id]

lemma multiplicative_smul_natCast (n : ℕ) :
    multiplicative.smul (n : ℤ) = (1 + PowerSeries.X) ^ n - 1 := by
  show (↑(onePlusX ^ (n : ℤ)) : PowerSeries ℤ) - 1 = _
  rw [zpow_natCast, Units.val_pow_eq_pow_val, val_onePlusX]

end Multiplicative

variable (p : ℕ) [hp : Fact p.Prime]

lemma card_quot_padicInt : Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) = p := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod p)

/-- Test (Milne, Example 2.13): the multiplicative law `X + Y + XY` over `ℤ_p` is a Lubin–Tate
formal group law for `p`, via its endomorphism `(1 + T)^p - 1 ∈ ℰ_p`. -/
theorem isLubinTate_𝔾ₘ_padicInt : (𝔾ₘ : FormalGroup ℤ_[p]).IsLubinTate (p : ℤ_[p]) := by
  have hp' : p.Prime := hp.out
  have hf0 : ((1 + PowerSeries.X) ^ p - 1 : PowerSeries ℤ_[p]).constantCoeff = 0 := by simp
  have hsub {τ : Type} (a : MvPowerSeries τ ℤ_[p]) (ha : PowerSeries.HasSubst a) :
      PowerSeries.subst a ((1 + PowerSeries.X) ^ p - 1 : PowerSeries ℤ_[p]) = (1 + a) ^ p - 1 := by
    rw [← PowerSeries.coe_substAlgHom ha, map_sub, map_pow, map_add, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X ha]
  refine ⟨⟨(1 + PowerSeries.X) ^ p - 1, hf0, ?_⟩, ?_⟩
  · have hs : MvPowerSeries.HasSubst fun i : Fin 2 ↦ PowerSeries.subst
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ_[p])
        ((1 + PowerSeries.X) ^ p - 1 : PowerSeries ℤ_[p]) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _ hf0
    rw [hsub _ (PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := ℤ_[p])).zero_constantCoeff),
      𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
      hsub _ (PowerSeries.HasSubst.X 0), hsub _ (PowerSeries.HasSubst.X 1),
      show (1 + (MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) :
        MvPowerSeries (Fin 2) ℤ_[p]) = (1 + MvPowerSeries.X 0) * (1 + MvPowerSeries.X 1) by ring,
      mul_pow]
    ring
  · have hcoeff (n : ℕ) : PowerSeries.coeff n ((1 + PowerSeries.X) ^ p - 1 : PowerSeries ℤ_[p]) =
        (p.choose n : ℤ_[p]) - if n = 0 then 1 else 0 := by
      rw [map_sub, PowerSeries.coeff_one, ← Polynomial.coe_X, ← Polynomial.coe_one,
        ← Polynomial.coe_add, ← Polynomial.coe_pow, Polynomial.coeff_coe,
        Polynomial.coeff_one_add_X_pow]
    show ((1 + PowerSeries.X) ^ p - 1 : PowerSeries ℤ_[p]) ∈ _
    rw [PowerSeries.lubinTateSeries, Set.mem_ofPred_eq, card_quot_padicInt]
    refine ⟨hf0, ?_, fun n ↦ ?_⟩
    · rw [hcoeff, Nat.choose_one_right, if_neg one_ne_zero, sub_zero]
    · rw [hcoeff, PowerSeries.coeff_X_pow, Ideal.mem_span_singleton]
      rcases Nat.lt_trichotomy n p with h | h | h
      · rcases Nat.eq_zero_or_pos n with h0 | h0
        · rw [h0, if_pos rfl, if_neg hp'.ne_zero.symm, Nat.choose_zero_right, Nat.cast_one,
            sub_self, sub_zero]
          exact dvd_zero _
        · rw [if_neg h0.ne', if_neg h.ne, sub_zero, sub_zero]
          exact Nat.cast_dvd_cast (hp'.dvd_choose_self h0.ne' h)
      · rw [h, if_neg hp'.ne_zero, if_pos rfl, Nat.choose_self, Nat.cast_one, sub_zero, sub_self]
        exact dvd_zero _
      · rw [if_neg (by omega), if_neg h.ne', Nat.choose_eq_zero_of_lt h, Nat.cast_zero, sub_zero,
          sub_zero]
        exact dvd_zero _

/-- Non-instance: the additive law `X + Y` over `ℤ_p` is not Lubin–Tate for `p`. An endomorphism
`α` of `𝔾_a` satisfies `α(X + Y) = α(X) + α(Y)`; the coefficient of `X Y^{p-1}` gives
`p α_p = 0`, so `α_p = 0`, whereas `α ≡ X^p` modulo `p` forces `α_p ≡ 1`. -/
theorem not_isLubinTate_𝔾ₐ_padicInt : ¬ (𝔾ₐ : FormalGroup ℤ_[p]).IsLubinTate (p : ℤ_[p]) := by
  have hp' : p.Prime := hp.out
  have hp2 := hp'.two_le
  rintro ⟨α, hα⟩
  rw [PowerSeries.lubinTateSeries, Set.mem_ofPred_eq, card_quot_padicInt] at hα
  obtain ⟨-, -, hcong⟩ := hα
  have hs : MvPowerSeries.HasSubst fun i : Fin 2 ↦
      α.toPowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ_[p]) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
      PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
        α.constantCoeff_eq_zero
  have h := α.map_add
  rw [𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_X hs,
    MvPowerSeries.subst_X hs] at h
  obtain ⟨e, he⟩ : ∃ e : Fin 2 →₀ ℕ, e = Finsupp.single 0 1 + Finsupp.single 1 (p - 1) :=
    ⟨_, rfl⟩
  have he0 : e 0 = 1 := by simp [he]
  have he1 : e 1 = p - 1 := by simp [he]
  have hne0 : ¬ e = Finsupp.single 0 (e 0) := fun h' ↦ by
    have := DFunLike.congr_fun h' 1
    rw [he1] at this
    simp at this
    omega
  have hne1 : ¬ e = Finsupp.single 1 (e 1) := fun h' ↦ by
    have := DFunLike.congr_fun h' 0
    rw [he0] at this
    simp at this
  have hc := congrArg (MvPowerSeries.coeff e) h
  rw [PowerSeries.coeff_subst_X_zero_add_X_one, map_add, PowerSeries.coeff_subst_single,
    PowerSeries.coeff_subst_single, if_neg hne0, if_neg hne1, _root_.add_zero, he0, he1,
    show 1 + (p - 1) = p by omega, Nat.choose_one_right] at hc
  have ha : PowerSeries.coeff p α.toPowerSeries = 0 :=
    (mul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr hp'.ne_zero)
  have h1 := hcong p
  rw [ha, PowerSeries.coeff_X_pow, if_pos rfl, zero_sub, neg_mem_iff,
    Ideal.mem_span_singleton] at h1
  have hm : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  exact (IsLocalRing.mem_maximalIdeal _).mp hm (isUnit_of_dvd_one h1)

/-- Degenerate parameter: for the unit `ϖ = 1` every formal group law over every `A` is
Lubin–Tate, via the identity endomorphism `X ∈ ℰ_1` (the congruence modulo `(1) = A` is vacuous).
So statements must assume `ϖ` a prime element or a uniformizer. -/
theorem isLubinTate_one {A : Type*} [CommRing A] (F : FormalGroup A) : F.IsLubinTate 1 := by
  refine ⟨FormalGroup.Hom.id F, ?_⟩
  rw [PowerSeries.lubinTateSeries, Set.mem_ofPred_eq]
  refine ⟨(FormalGroup.Hom.id F).constantCoeff_eq_zero, ?_, fun n ↦ ?_⟩
  · simp [FormalGroup.Hom.id]
  · simp [Ideal.span_singleton_one]

/-- Degenerate parameter: no formal group law over `ℤ_p` is Lubin–Tate for `ϖ = 0`. Here
`A/(0) = ℤ_p` is infinite, so `q = 0` and `f ≡ X^0 = 1` modulo `(0)` contradicts `f(0) = 0`. -/
theorem not_isLubinTate_zero_padicInt (F : FormalGroup ℤ_[p]) : ¬ F.IsLubinTate 0 := by
  rintro ⟨f, hf⟩
  rw [PowerSeries.lubinTateSeries, Set.mem_ofPred_eq] at hf
  obtain ⟨-, -, h⟩ := hf
  have : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  have hinf : Infinite (ℤ_[p] ⧸ Ideal.span {(0 : ℤ_[p])}) := by
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    exact Infinite.of_injective _ (RingEquiv.quotientBot ℤ_[p]).symm.injective
  have h0 := h 0
  rw [Nat.card_eq_zero_of_infinite, pow_zero, Ideal.span_singleton_eq_bot.mpr rfl,
    Ideal.mem_bot, PowerSeries.coeff_zero_eq_constantCoeff_apply, f.constantCoeff_eq_zero] at h0
  simp at h0

/-- Instance: `p ∈ ℚ_p` lies in the disc `{α ∈ K^al : |α| < 1}` for `K = ℚ_p` (`|p| = 1/p`). -/
theorem p_mem_disc : (p : ℚ_[p]) ∈ LubinTate.disc ℚ_[p] ℚ_[p] := by
  simp only [LubinTate.disc, Set.mem_ofPred_eq]
  exact ⟨Algebra.IsAlgebraic.isAlgebraic _,
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one⟩

/-- Non-instance: `1 ∈ ℚ_p` is not in the open disc (`|1| = 1`), although it is integral. -/
theorem one_notMem_disc : (1 : ℚ_[p]) ∉ LubinTate.disc ℚ_[p] ℚ_[p] := by
  simp only [LubinTate.disc, Set.mem_ofPred_eq, not_and]
  intro _ h
  unfold IsTopologicallyNilpotent at h
  simp only [one_pow] at h
  exact one_ne_zero (tendsto_const_nhds_iff.mp h)

/-- Agreement on polynomials: the linear series `cX` takes the value `cα` at every `α`. -/
theorem tsumEval_smul_X {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [TopologicalSpace B]
    (c : A) (α : B) : (c • PowerSeries.X : PowerSeries A).tsumEval α = algebraMap A B c * α := by
  rw [PowerSeries.tsumEval, tsum_eq_single 1 fun n hn ↦ by
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_X, if_neg hn, smul_zero, map_zero, zero_mul]]
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one, pow_one]

/-- A genuinely infinite sum: the geometric series `∑ Tⁿ ∈ ℤ[[T]]` at `1/2 ∈ ℝ` is `2`. -/
theorem tsumEval_geometric :
    (PowerSeries.mk fun _ ↦ (1 : ℤ)).tsumEval ((1 : ℝ) / 2) = 2 := by
  simp only [PowerSeries.tsumEval, PowerSeries.coeff_mk, map_one, one_mul]
  exact tsum_geometric_two

/-- Agreement on polynomials: the series of a polynomial `f` takes the value `f(α)` at every `α`. -/
theorem tsumEval_coe {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [TopologicalSpace B]
    (f : Polynomial A) (α : B) : (f : PowerSeries A).tsumEval α = Polynomial.aeval α f := by
  rw [PowerSeries.tsumEval, tsum_eq_sum (s := f.support) fun n hn ↦ by
      rw [Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hn, map_zero, zero_mul],
    Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp only [Polynomial.coeff_coe]

lemma tsumEval_multiplicative_natCast {B : Type*} [CommRing B] [Algebra ℤ B] [TopologicalSpace B]
    (n : ℕ) (α : B) : (multiplicative.smul (n : ℤ)).tsumEval α = (1 + α) ^ n - 1 := by
  rw [multiplicative_smul_natCast,
    show ((1 + PowerSeries.X) ^ n - 1 : PowerSeries ℤ) =
      ((((1 + Polynomial.X) ^ n - 1 : Polynomial ℤ)) : PowerSeries ℤ) by push_cast; rfl,
    tsumEval_coe]
  simp

section TsumAdd

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [TopologicalSpace B]

lemma single_ne : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
  simpa using DFunLike.congr_fun h 0

lemma single_apply_zero_one : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1 = 0 := by simp

lemma single_apply_one_zero : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 = 0 := by simp

/-- `α +_F β = α + β` for the additive law `F = X + Y`. -/
theorem tsumAdd_𝔾ₐ (α β : B) : (𝔾ₐ : FormalGroup A).tsumAdd α β = α + β := by
  have hc (d : Fin 2 →₀ ℕ) : MvPowerSeries.coeff d (𝔾ₐ : FormalGroup A).toPowerSeries =
      (if d = Finsupp.single 0 1 then 1 else 0) + (if d = Finsupp.single 1 1 then 1 else 0) := by
    rw [𝔾ₐ_toPowerSeries, map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  have t0 : MvPowerSeries.coeff (Finsupp.single 0 1) (𝔾ₐ : FormalGroup A).toPowerSeries = 1 := by
    rw [hc, if_pos rfl, if_neg single_ne, _root_.add_zero]
  have t1 : MvPowerSeries.coeff (Finsupp.single 1 1) (𝔾ₐ : FormalGroup A).toPowerSeries = 1 := by
    rw [hc, if_neg single_ne.symm, if_pos rfl, _root_.zero_add]
  rw [FormalGroup.tsumAdd, tsum_eq_sum (s := {Finsupp.single 0 1, Finsupp.single 1 1}),
    Finset.sum_pair single_ne]
  · rw [t0, t1, map_one, Finsupp.single_eq_same, Finsupp.single_eq_same, single_apply_zero_one,
      single_apply_one_zero]
    ring
  · intro d hd
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    rw [hc, if_neg hd.1, if_neg hd.2, _root_.add_zero, map_zero, zero_mul, zero_mul]

/-- `α +_F β = α + β + αβ` for the multiplicative law `F = X + Y + XY` (not the linearised sum). -/
theorem tsumAdd_𝔾ₘ (α β : B) : (𝔾ₘ : FormalGroup A).tsumAdd α β = α + β + α * β := by
  obtain ⟨e, he⟩ : ∃ e : Fin 2 →₀ ℕ, e = Finsupp.single 0 1 + Finsupp.single 1 1 := ⟨_, rfl⟩
  have he0 : e 0 = 1 := by simp [he]
  have he1 : e 1 = 1 := by simp [he]
  have h0e : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ e := fun h ↦ by
    have := DFunLike.congr_fun h 1
    rw [he1] at this
    simp at this
  have h1e : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ e := fun h ↦ by
    have := DFunLike.congr_fun h 0
    rw [he0] at this
    simp at this
  have hX : (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) A) =
      MvPowerSeries.monomial e 1 := by
    rw [he, MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one]
  have hc (d : Fin 2 →₀ ℕ) : MvPowerSeries.coeff d (𝔾ₘ : FormalGroup A).toPowerSeries =
      (if d = Finsupp.single 0 1 then 1 else 0) + (if d = Finsupp.single 1 1 then 1 else 0) +
        (if d = e then 1 else 0) := by
    rw [𝔾ₘ_toPowerSeries, hX, map_add, map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X,
      MvPowerSeries.coeff_monomial]
  have t0 : MvPowerSeries.coeff (Finsupp.single 0 1) (𝔾ₘ : FormalGroup A).toPowerSeries = 1 := by
    rw [hc, if_pos rfl, if_neg single_ne, if_neg h0e, _root_.add_zero, _root_.add_zero]
  have t1 : MvPowerSeries.coeff (Finsupp.single 1 1) (𝔾ₘ : FormalGroup A).toPowerSeries = 1 := by
    rw [hc, if_neg single_ne.symm, if_pos rfl, if_neg h1e, _root_.zero_add, _root_.add_zero]
  have te : MvPowerSeries.coeff e (𝔾ₘ : FormalGroup A).toPowerSeries = 1 := by
    rw [hc, if_neg h0e.symm, if_neg h1e.symm, if_pos rfl, _root_.zero_add, _root_.zero_add]
  rw [FormalGroup.tsumAdd, tsum_eq_sum (s := {Finsupp.single 0 1, Finsupp.single 1 1, e}),
    Finset.sum_insert (by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact not_or.mpr ⟨single_ne, h0e⟩), Finset.sum_pair h1e]
  · rw [t0, t1, te, map_one, Finsupp.single_eq_same, Finsupp.single_eq_same,
      single_apply_zero_one, single_apply_one_zero, he0, he1]
    ring
  · intro d hd
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at hd
    rw [hc, if_neg hd.1, if_neg hd.2.1, if_neg hd.2.2, _root_.add_zero, _root_.add_zero, map_zero,
      zero_mul, zero_mul]

end TsumAdd

section Torsion

variable {A : Type*} [CommRing A] (M : FormalAModule A A) (K : Type*) [Field K] (Ω : Type*)
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [TopologicalSpace Ω]

lemma zero_mem_disc : (0 : Ω) ∈ LubinTate.disc K Ω := by
  simp only [LubinTate.disc, Set.mem_ofPred_eq]
  exact ⟨isAlgebraic_zero, .zero⟩

lemma lubinTateTorsion_eq_of_pow_eq_one {ϖ : A} {n : ℕ} (h : ϖ ^ n = 1) :
    M.lubinTateTorsion K Ω ϖ n = {0} := by
  ext α
  have hX : (PowerSeries.X : PowerSeries A).tsumEval α = α := by
    simpa only [one_smul, map_one, one_mul] using tsumEval_smul_X (1 : A) α
  simp only [FormalAModule.lubinTateTorsion, Set.mem_ofPred_eq, Set.mem_singleton_iff, h,
    M.smul_one, hX]
  constructor
  · exact And.right
  · rintro rfl
    exact ⟨zero_mem_disc K Ω, rfl⟩

/-- Degenerate level `n = 0`: `Λ_0 = {0}` (`[ϖ⁰] = [1]` is the identity). -/
theorem lubinTateTorsion_zero (ϖ : A) : M.lubinTateTorsion K Ω ϖ 0 = {0} :=
  lubinTateTorsion_eq_of_pow_eq_one M K Ω (pow_zero ϖ)

end Torsion

/-- Non-instance: `1` is killed by `[0]` of the additive formal `ℤ_p`-module, but `|1| = 1`, so
`1 ∉ Λ_1` for `ϖ = 0` (torsion points must lie in the open disc). -/
theorem one_notMem_lubinTateTorsion :
    (1 : ℚ_[p]) ∉ (additive ℤ_[p] ℤ_[p]).lubinTateTorsion ℚ_[p] ℚ_[p] 0 1 := by
  intro h
  simp only [FormalAModule.lubinTateTorsion, Set.mem_ofPred_eq] at h
  exact one_notMem_disc p h.1

/-- Instance: for `ϖ = 0` every point of the disc is `ϖ`-torsion; `p ∈ Λ_1` for the additive
formal `ℤ_p`-module. -/
theorem p_mem_lubinTateTorsion_zero :
    (p : ℚ_[p]) ∈ (additive ℤ_[p] ℤ_[p]).lubinTateTorsion ℚ_[p] ℚ_[p] 0 1 := by
  simp only [FormalAModule.lubinTateTorsion, Set.mem_ofPred_eq, additive_smul, tsumEval_smul_X]
  exact ⟨p_mem_disc p, by simp⟩

/-- Non-instance: the additive formal `ℤ_p`-module has no `p`-torsion in `ℚ_p` (`[p](α) = pα`):
`p ∉ Λ_1` for `ϖ = p`. -/
theorem p_notMem_lubinTateTorsion_p :
    (p : ℚ_[p]) ∉ (additive ℤ_[p] ℤ_[p]).lubinTateTorsion ℚ_[p] ℚ_[p] p 1 := by
  simp only [FormalAModule.lubinTateTorsion, Set.mem_ofPred_eq, additive_smul, tsumEval_smul_X,
    not_and]
  intro _
  simp [hp.out.ne_zero]

/-- Test (Milne, Example 3.2, `p = 2`, `n = 1`): `-2 ∈ Λ_1` for `𝔾̂_m` over `ℚ_2`, a root of
`[2](X) = (1 + X)^2 - 1 = X² + 2X` with `|-2| < 1`; `1 + (-2) = -1` is a square root of unity. -/
theorem neg_two_mem_lubinTateTorsion :
    (-2 : ℚ_[2]) ∈ multiplicative.lubinTateTorsion ℚ_[2] ℚ_[2] 2 1 := by
  refine ⟨⟨Algebra.IsAlgebraic.isAlgebraic _,
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_⟩, ?_⟩
  · rw [norm_neg]
    exact_mod_cast Padic.norm_p_lt_one (p := 2)
  · rw [show (2 : ℤ) ^ 1 = ((2 : ℕ) : ℤ) by norm_num, tsumEval_multiplicative_natCast]
    norm_num

section Fields

variable {A : Type*} [CommRing A] (M : FormalAModule A A) (K : Type*) [Field K] (Ω : Type*)
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [TopologicalSpace Ω]

/-- Degenerate level `n = 0`: `K_{π,0} = K(Λ_0) = K(0) = K`. -/
theorem lubinTateField_zero (ϖ : A) : M.lubinTateField K Ω ϖ 0 = ⊥ := by
  rw [FormalAModule.lubinTateField, lubinTateTorsion_zero, IntermediateField.adjoin_eq_bot_iff,
    Set.singleton_subset_iff]
  exact (⊥ : IntermediateField K Ω).zero_mem

/-- Every finite level lies in the Lubin–Tate extension: `K_{π,n} ⊆ K_π`. -/
theorem lubinTateField_le_lubinTateExtension (ϖ : A) (n : ℕ) :
    M.lubinTateField K Ω ϖ n ≤ M.lubinTateExtension K Ω ϖ :=
  le_iSup (fun n ↦ M.lubinTateField K Ω ϖ n) n

/-- Degenerate `ϖ = 1` (a unit): `[1ⁿ] = [1]` has no nonzero torsion, so `K_π = K`. -/
theorem lubinTateExtension_one : M.lubinTateExtension K Ω 1 = ⊥ := by
  rw [FormalAModule.lubinTateExtension]
  refine iSup_eq_bot.mpr fun n ↦ ?_
  rw [FormalAModule.lubinTateField,
    lubinTateTorsion_eq_of_pow_eq_one M K Ω (one_pow n), IntermediateField.adjoin_eq_bot_iff,
    Set.singleton_subset_iff]
  exact (⊥ : IntermediateField K Ω).zero_mem

end Fields

lemma I_div_two_mem : Complex.I / 2 ∈ (additive ℤ ℤ).lubinTateTorsion ℝ ℂ 0 1 := by
  simp only [FormalAModule.lubinTateTorsion, LubinTate.disc, Set.mem_ofPred_eq, additive_smul,
    tsumEval_smul_X]
  refine ⟨⟨Algebra.IsAlgebraic.isAlgebraic _,
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := Complex.I / 2) ?_⟩, ?_⟩
  · rw [norm_div, Complex.norm_I, Complex.norm_two]
    norm_num
  · simp

/-- Instance with `K(Λ_1) ≠ K`: for the additive formal `ℤ`-module, `ϖ = 0`, `K = ℝ` and `Ω = ℂ`,
`i/2 ∈ Λ_1`, so `i/2 ∈ K_{π,1}` and `K_{π,1} ≠ ℝ`. -/
theorem lubinTateField_ne_bot : (additive ℤ ℤ).lubinTateField ℝ ℂ 0 1 ≠ ⊥ := by
  intro h
  have hmem : Complex.I / 2 ∈ (additive ℤ ℤ).lubinTateField ℝ ℂ 0 1 :=
    IntermediateField.subset_adjoin (F := ℝ) (S := (additive ℤ ℤ).lubinTateTorsion ℝ ℂ 0 1)
      I_div_two_mem
  rw [h, IntermediateField.mem_bot] at hmem
  obtain ⟨r, hr⟩ := hmem
  rw [Complex.coe_algebraMap] at hr
  have him := congrArg Complex.im hr
  norm_num at him

/-- Instance: in the same setting `K_π ≠ K`. -/
theorem lubinTateExtension_ne_bot : (additive ℤ ℤ).lubinTateExtension ℝ ℂ 0 ≠ ⊥ := by
  intro h
  apply lubinTateField_ne_bot
  rw [eq_bot_iff, ← h]
  exact lubinTateField_le_lubinTateExtension _ ℝ ℂ 0 1

lemma not_exists_sq_eq_neg_one_padic_two : ¬ ∃ x : ℚ_[2], x ^ 2 = -1 := by
  rintro ⟨x, hx⟩
  have hn : ‖x‖ ≤ 1 := by
    have h := congrArg norm hx
    rw [norm_pow, norm_neg, norm_one] at h
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).mp h]
  set y : ℤ_[2] := ⟨x, hn⟩
  have hy : y ^ 2 = -1 := PadicInt.ext (by push_cast; exact hx)
  have h4 := congrArg (PadicInt.toZModPow (p := 2) 2) hy
  rw [map_pow, map_neg, map_one] at h4
  revert h4
  generalize PadicInt.toZModPow (p := 2) 2 y = z
  revert z
  decide

lemma exists_sq_eq_neg_one_padicAlgCl_two : ∃ i : PadicAlgCl 2, i ^ 2 = -1 :=
  IsAlgClosed.exists_pow_nat_eq (-1) two_pos

lemma sub_one_mem_lubinTateTorsion {i : PadicAlgCl 2} (hi : i ^ 2 = -1) :
    i - 1 ∈ multiplicative.lubinTateTorsion ℚ_[2] (PadicAlgCl 2) 2 2 := by
  refine ⟨⟨Algebra.IsAlgebraic.isAlgebraic _,
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_⟩, ?_⟩
  · have hi1 : ‖i‖ = 1 := by
      have h := congrArg norm hi
      rw [norm_pow, norm_neg, norm_one] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg i) two_ne_zero).mp h
    have h2 : ‖(2 : PadicAlgCl 2)‖ < 1 := by
      rw [show (2 : PadicAlgCl 2) = ((2 : ℚ_[2]) : PadicAlgCl 2) from (map_ofNat _ 2).symm,
        PadicAlgCl.norm_extends]
      exact_mod_cast Padic.norm_p_lt_one (p := 2)
    have hsq : (i - 1) ^ 2 = -(2 * i) := by linear_combination hi
    have h := congrArg norm hsq
    rw [norm_pow, norm_neg, norm_mul, hi1, mul_one] at h
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (h ▸ h2)
  · rw [show (2 : ℤ) ^ 2 = ((4 : ℕ) : ℤ) by norm_num, tsumEval_multiplicative_natCast]
    linear_combination (i ^ 2 - 1) * hi

/-- Test (Milne, Example 3.2, `p = 2`, `n = 2`): `K_{2,2} = ℚ_2(μ_4) ≠ ℚ_2` for `𝔾̂_m`, since
`i - 1 ∈ Λ_2` for `i² = -1` (`(1 + (i - 1))⁴ = 1`, `|i - 1|² = |2| < 1`) and `-1` is not a square
in `ℚ_2`. -/
theorem lubinTateField_multiplicative_ne_bot :
    multiplicative.lubinTateField ℚ_[2] (PadicAlgCl 2) 2 2 ≠ ⊥ := by
  obtain ⟨i, hi⟩ := exists_sq_eq_neg_one_padicAlgCl_two
  intro h
  have hmem : i - 1 ∈ multiplicative.lubinTateField ℚ_[2] (PadicAlgCl 2) 2 2 :=
    IntermediateField.subset_adjoin _ _ (sub_one_mem_lubinTateTorsion hi)
  rw [h, IntermediateField.mem_bot] at hmem
  obtain ⟨q, hq⟩ := hmem
  refine not_exists_sq_eq_neg_one_padic_two
    ⟨q + 1, (algebraMap ℚ_[2] (PadicAlgCl 2)).injective ?_⟩
  rw [map_pow, map_add, map_one, hq, map_neg, map_one, sub_add_cancel, hi]

/-- Test (Milne, Example 3.2, `p = 2`): `K_2 = ℚ_2(μ_{2^∞}) ≠ ℚ_2` for `𝔾̂_m`, as it contains
`K_{2,2}`. -/
theorem lubinTateExtension_multiplicative_ne_bot :
    multiplicative.lubinTateExtension ℚ_[2] (PadicAlgCl 2) 2 ≠ ⊥ := by
  intro h
  apply lubinTateField_multiplicative_ne_bot
  rw [eq_bot_iff, ← h]
  exact lubinTateField_le_lubinTateExtension _ ℚ_[2] (PadicAlgCl 2) 2 2

end LubinTate.ExtensionSanity
