import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The strand system of a torus link

Seen along the axis of the torus, the torus link of type `(p, q)` with `p > 0` is the motion of `p`
equally spaced points of the meridian circle that turn `q / p` times round it in one turn about the
axis.

## Main definitions

* `Canon.StrandSystem.torusSystem`: that motion, with a phase.

## Main results

* `Canon.Link.isIsotopic_torusSystem`: the torus link is isotopic to its link, whatever the phase.
-/

noncomputable section

open Function Fin.NatCast
open scoped Real ContDiff

namespace Canon

namespace StrandSystem

variable (p q : ℕ)

/-- The meridian angle of the point numbered `j` at a time. -/
def torusAngle (c : ℝ) (j : ℕ) (τ : ℝ) : ℝ := 2 * π * (q * τ + j + c) / p

/-- The point of the meridian plane at an angle of the meridian circle. -/
def meridianPoint (φ : ℝ) : ℝ × ℝ := (-Real.log (2 + Real.cos φ), -Real.sin φ)

lemma two_add_cos_pos (φ : ℝ) : 0 < 2 + Real.cos φ := by linarith [Real.neg_one_le_cos φ]

lemma sweep_meridianPoint (τ φ : ℝ) :
    sweep τ (meridianPoint φ) = torusPoint (2 * π * τ) φ := by
  simp [sweep, meridianPoint, torusPoint, Real.exp_log (two_add_cos_pos φ)]

lemma meridianPoint_eq_iff {φ φ' : ℝ} :
    meridianPoint φ = meridianPoint φ' ↔ (φ : Real.Angle) = φ' := by
  simp only [meridianPoint, Prod.mk.injEq, neg_inj]
  refine ⟨fun ⟨h, h'⟩ => Real.Angle.cos_sin_inj ?_ h', fun h => ?_⟩
  · linarith [Real.log_injOn_pos (two_add_cos_pos φ) (two_add_cos_pos φ') h]
  · have hc := congrArg Real.Angle.cos h
    have hs := congrArg Real.Angle.sin h
    simp only [Real.Angle.cos_coe, Real.Angle.sin_coe] at hc hs
    exact ⟨by rw [hc], hs⟩

lemma contDiff_meridianPoint : ContDiff ℝ ∞ meridianPoint :=
  ((contDiff_const.add Real.contDiff_cos).log fun φ => (two_add_cos_pos φ).ne').neg.prodMk
    Real.contDiff_sin.neg

lemma torusAngle_eq {c τ τ' : ℝ} {i j : ℕ} [NeZero p] (z : ℤ)
    (h : (q : ℝ) * τ + i = q * τ' + j + p * z) :
    (torusAngle p q c i τ : Real.Angle) = torusAngle p q c j τ' := by
  refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨z, ?_⟩
  have hp : (p : ℝ) ≠ 0 := NeZero.ne _
  rw [torusAngle, torusAngle]
  field_simp
  linear_combination h

lemma torusAngle_injective [NeZero p] (c τ : ℝ) :
    Injective fun j : Fin p => (torusAngle p q c j τ : Real.Angle) := by
  intro i j h
  obtain ⟨z, hz⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hp : (p : ℝ) ≠ 0 := NeZero.ne _
  have e : (((i : ℕ) : ℤ) : ℝ) = (((j : ℕ) : ℤ) + (p : ℤ) * z : ℤ) := by
    push_cast
    simp only [torusAngle] at hz
    field_simp at hz
    have := Real.pi_pos
    nlinarith
  have e' : ((i : ℕ) : ℤ) = (j : ℕ) + (p : ℤ) * z := by exact_mod_cast e
  refine Fin.ext ?_
  have := congrArg (· % (p : ℤ)) e'
  simp only [Int.add_mul_emod_self_left] at this
  rw [← Int.natCast_mod, ← Int.natCast_mod, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] at this
  exact_mod_cast this

/-- The motion of `p` equally spaced points of the meridian circle, from a phase `c`, that turn
`q / p` times round it in one unit of time. -/
def torusSystem [NeZero p] (c : ℝ) : StrandSystem p where
  perm := Equiv.addRight (q : Fin p)
  point j τ := meridianPoint (torusAngle p q c j τ)
  contDiff j := contDiff_meridianPoint.comp (by unfold torusAngle; fun_prop)
  point_add_one j τ := meridianPoint_eq_iff.2 <| by
    refine torusAngle_eq p q ((((j : ℕ) + q) / p : ℕ) : ℤ) ?_
    have h : ((j + (q : Fin p) : Fin p) : ℕ) = ((j : ℕ) + q) % p := by
      rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
    have h' := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div ((j : ℕ) + q) p)
    push_cast at h'
    show (q : ℝ) * (τ + 1) + _ = q * τ + ((j + (q : Fin p) : Fin p) : ℕ) + _
    rw [h]
    rw [Int.cast_natCast]
    linear_combination -h'
  injective τ i j h := torusAngle_injective p q c τ (meridianPoint_eq_iff.1 h)

lemma val_torusSystem_perm_pow [NeZero p] (c : ℝ) (k : ℕ) (j : Fin p) :
    (((torusSystem p q c).perm ^ k) j : ℕ) = ((j : ℕ) + k * q) % p := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    show ((((torusSystem p q c).perm ^ k) j + (q : Fin p) : Fin p) : ℕ) = _
    rw [Fin.val_add, ih, Fin.val_natCast, ← Nat.add_mod, add_assoc, Nat.succ_mul]

/-- Two points are in one cycle when their numbers agree modulo `gcd p q`. -/
lemma sameCycle_torusSystem_iff [NeZero p] (c : ℝ) (i j : Fin p) :
    (torusSystem p q c).perm.SameCycle i j ↔ (i : ℕ) % p.gcd q = (j : ℕ) % p.gcd q := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
    rw [← hk, val_torusSystem_perm_pow, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left p q), Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.gcd_dvd_right p q) k)]
    simp
  · intro h
    obtain ⟨u, hu⟩ := Nat.modEq_iff_dvd.1 h
    have hb := Nat.gcd_eq_gcd_ab p q
    refine ⟨(((u * Nat.gcdB p q) % (p : ℤ)).toNat : ℕ), ?_⟩
    rw [zpow_natCast]
    refine Fin.ext ?_
    rw [val_torusSystem_perm_pow, ← Nat.mod_eq_of_lt j.isLt]
    refine Nat.modEq_iff_dvd.2 ?_
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (NeZero.ne _))]
    refine ⟨u * Nat.gcdA p q + (u * Nat.gcdB p q / p) * q, ?_⟩
    have hm := Int.mul_ediv_add_emod (u * Nat.gcdB p q) (p : ℤ)
    linear_combination hu + u * hb - (q : ℤ) * hm

lemma turnCount_torusSystem [NeZero p] (c : ℝ) (x : (torusSystem p q c).Component) :
    (torusSystem p q c).turnCount x = p / p.gcd q := by
  have hd : 0 < p.gcd q := Nat.gcd_pos_of_pos_left _ (NeZero.pos p)
  have key : ∀ k, (torusSystem p q c).turnCount x ∣ k ↔ p / p.gcd q ∣ k := fun k => by
    have hcop := Nat.coprime_div_gcd_div_gcd hd
    have hdiv : p ∣ k * q ↔ p / p.gcd q ∣ k := by
      conv_lhs => rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left p q)]
      conv_lhs => arg 2; rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right p q), ← mul_assoc]
      rw [Nat.mul_dvd_mul_iff_right hd, hcop.dvd_mul_right]
    rw [← hdiv, turnCount, ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt,
      Equiv.Perm.iterate_eq_pow, Fin.ext_iff, val_torusSystem_perm_pow]
    conv_lhs => rhs; rw [← Nat.mod_eq_of_lt (Quotient.out x).isLt]
    generalize ((Quotient.out x : Fin p) : ℕ) = a
    constructor
    · intro h
      exact Nat.modEq_zero_iff_dvd.1
        (Nat.ModEq.add_left_cancel' a (show a + k * q ≡ a + 0 [MOD p] by rwa [Nat.add_zero]))
    · rintro ⟨u, hu⟩
      rw [hu, Nat.add_mul_mod_self_left]
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)

end StrandSystem

namespace Link

open StrandSystem

/-- The torus link of type `(p, q)`, `p > 0`, is isotopic to the link of its strand system. -/
theorem isIsotopic_torusSystem (p q : ℕ) [NeZero p] (c : ℝ) :
    (torusLink p q).IsIsotopic (torusSystem p q c).toLink := by
  suffices h : (torusLink p q).IsIsotopic (torusSystem p q 0).toLink by
    refine h.trans (StrandSystem.isIsotopic_of_family
      (H := fun u j τ => meridianPoint (torusAngle p q (u * c) j τ)) (fun j => ?_)
      (fun u _ => (torusSystem p q (u * c)).point_add_one)
      (fun u _ => (torusSystem p q (u * c)).injective) (fun j τ => ?_) (fun j τ => ?_) rfl)
    · exact contDiff_meridianPoint.comp (by unfold torusAngle; fun_prop)
    · show meridianPoint _ = meridianPoint _
      rw [zero_mul]
    · show meridianPoint _ = meridianPoint _
      rw [one_mul]
  set P := torusSystem p q 0
  set d := p.gcd q with hdd
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (NeZero.pos p)
  have hnum : (torusLink p q).numComponents = d := Int.gcd_natCast_natCast p q
  let f : P.Component → Fin (torusLink p q).numComponents :=
    Quotient.lift (fun j : Fin p => ⟨(j : ℕ) % d, hnum ▸ Nat.mod_lt _ hd⟩)
      fun i j h => Fin.ext ((sameCycle_torusSystem_iff p q 0 i j).1 h)
  have hf : Bijective f := by
    refine ⟨fun x y h => ?_, fun k => ?_⟩
    · induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound ((sameCycle_torusSystem_iff p q 0 _ _).2 (congrArg Fin.val h))
    · have hk : (k : ℕ) < d := lt_of_lt_of_eq k.isLt hnum
      exact ⟨Quotient.mk _ ⟨k, hk.trans_le (Nat.gcd_le_left _ (NeZero.pos p))⟩,
        Fin.ext (Nat.mod_eq_of_lt hk)⟩
  let e := Equiv.ofBijective f hf
  have hout : ∀ x : P.Component, ((e x : Fin _) : ℕ) = ((Quotient.out x : Fin p) : ℕ) % d := by
    intro x
    conv_lhs => rw [← Quotient.out_eq x]
    rfl
  have hturn : ∀ x : P.Component, ∃ z w : ℤ,
      (q : ℤ) * z + ((Quotient.out x : Fin p) : ℕ) - ((e x : Fin _) : ℕ) = p * w := fun x => by
    set r := ((Quotient.out x : Fin p) : ℕ)
    obtain ⟨u, hu⟩ : (d : ℤ) ∣ (r : ℤ) - ((e x : Fin _) : ℕ) :=
      Nat.modEq_iff_dvd.1 (show ((e x : Fin _) : ℕ) % d = r % d by rw [hout, Nat.mod_mod])
    refine ⟨-(u * Nat.gcdB p q), u * Nat.gcdA p q, ?_⟩
    linear_combination hu + u * Nat.gcd_eq_gcd_ab p q
  choose z w hzw using hturn
  set A : ℝ := ((p / d : ℕ) : ℝ) with hAd
  set B : ℝ := ((q / d : ℕ) : ℝ) with hBd
  have hA : A ≠ 0 := by
    have := Nat.div_pos (Nat.gcd_le_left q (NeZero.pos p)) hd
    rw [hAd]
    exact_mod_cast this.ne'
  have hpA : (p : ℝ) = d * A := by
    rw [hAd, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)]
  have hqB : (q : ℝ) = d * B := by
    rw [hBd, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hN : A ^ 2 + B ^ 2 ≠ 0 := by
    have := pow_two_pos_of_ne_zero hA
    nlinarith [sq_nonneg B]
  let s : ℕ → ℝ := fun k => k / (d * (A ^ 2 + B ^ 2))
  refine ⟨e.symm.trans P.componentEquiv, .refl, fun i =>
    ⟨fun t => t + ((z (e.symm i) : ℝ) - B * s i) / A, by fun_prop, fun t => by simp,
      fun t => by ring⟩, fun i t => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective i
  show AmbientIsotopy.refl.toFun 1 _ = P.toLink.curve (P.componentEquiv (e.symm (e x))) _
  simp only [AmbientIsotopy.refl, Equiv.symm_apply_apply, P.curve_componentEquiv, sweptCurve]
  rw [show P.turnCount x = p / d from turnCount_torusSystem p q 0 x, ← hAd]
  show torusCurve _ _ _ t = _
  simp only [P, torusSystem, sweep_meridianPoint, torusCurve, Int.gcd_natCast_natCast,
    ← Int.natCast_ediv, Int.cast_natCast, ← hdd, ← hAd, ← hBd]
  refine torusPoint_eq_iff.2 ⟨Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-z x, ?_⟩,
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-w x, ?_⟩⟩
  · simp only [s]
    field_simp
    push_cast
    ring
  · have h' : (q : ℝ) * z x + ((Quotient.out x : Fin p) : ℕ) - ((e x : Fin _) : ℕ) =
        p * w x := by exact_mod_cast hzw x
    simp only [torusAngle, s]
    field_simp
    push_cast
    generalize ((((Quotient.out x : Fin p) : ℕ)) : ℝ) = r at h' ⊢
    generalize (((e x : Fin _) : ℕ) : ℝ) = k at h' ⊢
    generalize (z x : ℝ) = a, (w x : ℝ) = b at h' ⊢
    rw [hpA, hqB] at h' ⊢
    field_simp
    linear_combination (-(A ^ 2 + B ^ 2)) * h'

end Link

end Canon
