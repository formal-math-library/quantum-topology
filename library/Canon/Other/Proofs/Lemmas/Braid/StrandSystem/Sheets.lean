import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Sheets
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The strand system of a braided link

The points in which the rays from the axis meet a braided link, one for each sheet, form a strand
system whose link is isotopic to the given one.

## Main definitions

* `Canon.Link.IsBraided.sheetSystem`: the strand system of a braided link.

## Main results

* `Canon.Link.IsBraided.isIsotopic_sheetSystem`: its link is isotopic to the braided link.
-/

noncomputable section

open scoped ContDiff Real
open Function Complex

namespace Canon.Link.IsBraided

variable {L : Link} (hb : L.IsBraided)
include hb

/-- The continuous logarithm of the shadow is smooth. -/
lemma contDiff_logShadow (i : Fin L.numComponents) : ContDiff ℝ ∞ (L.logShadow i) := by
  have hd : ContDiff ℝ ∞ (deriv (L.shadow i)) :=
    (contDiff_infty_iff_deriv.1 (L.contDiff_shadow_infty i)).2
  have hp : ContDiff ℝ ∞ (L.planePoint i) := by
    have := L.contDiff_shadow_infty i
    unfold planePoint
    exact ((Complex.ofRealCLM.contDiff.comp this.fst)).add
      ((Complex.ofRealCLM.contDiff.comp this.snd).mul contDiff_const)
  refine contDiff_infty_iff_deriv.2
    ⟨fun t => (hb.hasDerivAt_logShadow i t).differentiableAt, ?_⟩
  rw [show deriv (L.logShadow i) = L.logVelocity i from
    funext fun t => (hb.hasDerivAt_logShadow i t).deriv]
  have hn : ContDiff ℝ ∞ fun t =>
      ((deriv (L.shadow i) t).1 : ℂ) + (deriv (L.shadow i) t).2 * I :=
    (Complex.ofRealCLM.contDiff.comp hd.fst).add
      ((Complex.ofRealCLM.contDiff.comp hd.snd).mul contDiff_const)
  unfold logVelocity
  simp only [div_eq_mul_inv]
  exact hn.mul (hp.inv (hb.planePoint_ne_zero i))

/-- The angle of a component, as a change of parameter of the circle after division by the
winding number. -/
def turnReparam (i : Fin L.numComponents) (k : ℝ) : CircleReparam where
  toFun t := (L.turns i t - k) / hb.winding i
  smooth := ((((Complex.imCLM.contDiff.comp (hb.contDiff_logShadow i))).div_const _).sub
    contDiff_const).div_const _
  deriv_pos t := by
    rw [(((hb.hasDerivAt_turns i t).sub_const k).div_const _).deriv]
    exact div_pos (div_pos (hb.logVelocity_im_pos i t) (by positivity))
      (by exact_mod_cast hb.winding_pos i)
  map_add_one t := by
    have : (hb.winding i : ℝ) ≠ 0 := by exact_mod_cast (hb.winding_pos i).ne'
    rw [hb.turns_add_one]
    field_simp
    ring

/-- The parameter at an angle depends smoothly on it. -/
lemma contDiff_paramAt (i : Fin L.numComponents) : ContDiff ℝ ∞ (hb.paramAt i) := by
  have h : hb.paramAt i = fun φ =>
      (hb.turnReparam i 0).toOrderIso.symm (φ / hb.winding i) := funext fun φ => by
    refine (OrderIso.symm_apply_eq _).2 ?_ |>.symm
    show φ / hb.winding i = (L.turns i (hb.paramAt i φ) - 0) / hb.winding i
    rw [hb.turns_paramAt, sub_zero]
  rw [h]
  exact (hb.turnReparam i 0).contDiff_symm.comp (contDiff_id.div_const _)

/-- The sheets, numbered. -/
def sheetOf : Fin (Fintype.card hb.Sheet) ≃ hb.Sheet := (Fintype.equivFin _).symm

/-- The sheet that follows a sheet after one turn. -/
def nextSheet : Equiv.Perm hb.Sheet := Equiv.sigmaCongrRight fun i => finRotate (hb.winding i)

/-- Following a sheet for whole turns adds them to its turn. -/
lemma val_nextSheet_pow (d : ℕ) (a : hb.Sheet) :
    ((hb.nextSheet ^ d) a).1 = a.1 ∧
      (((hb.nextSheet ^ d) a).2 : ℕ) = ((a.2 : ℕ) + d) % hb.winding a.1 := by
  induction d with
  | zero => exact ⟨rfl, (Nat.mod_eq_of_lt a.2.isLt).symm⟩
  | succ d ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    generalize (hb.nextSheet ^ d) a = b at ih
    obtain ⟨i, x⟩ := b
    obtain ⟨j, y⟩ := a
    obtain ⟨rfl, hx⟩ := ih
    refine ⟨rfl, ?_⟩
    have : NeZero (hb.winding i) := ⟨(hb.winding_pos i).ne'⟩
    show ((finRotate (hb.winding i) x : Fin _) : ℕ) = _
    simp only [finRotate_apply, Fin.val_add, Fin.val_one']
    rw [show (x : ℕ) = ((y : ℕ) + d) % hb.winding i from hx, Nat.add_mod_mod, Nat.mod_add_mod,
      add_assoc]

/-- The point of a sheet on the ray at an angle, by the logarithm of its distance from the axis,
negated, and its height. -/
def sheetCoord (a : hb.Sheet) (φ : ℝ) : ℝ × ℝ :=
  (-(L.logShadow a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ)))).re,
    L.curve a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ))) 2)

/-- The first coordinate orders the sheets on a ray by their distance from the axis. -/
lemma sheetCoord_fst_lt_iff (a b : hb.Sheet) (φ : ℝ) :
    (hb.sheetCoord a φ).1 < (hb.sheetCoord b φ).1 ↔
      hb.sheetRadius b φ < hb.sheetRadius a φ := by
  simp [sheetCoord, sheetRadius, radius, Real.exp_lt_exp]

/-- Equal first coordinates are equal distances from the axis. -/
lemma sheetCoord_fst_eq_iff (a b : hb.Sheet) (φ : ℝ) :
    (hb.sheetCoord a φ).1 = (hb.sheetCoord b φ).1 ↔
      hb.sheetRadius a φ = hb.sheetRadius b φ := by
  simp [sheetCoord, sheetRadius, radius]

/-- After one turn a sheet is in the place of the next one. -/
lemma sheetCoord_add_one (a : hb.Sheet) (φ : ℝ) :
    hb.sheetCoord a (φ + 1) = hb.sheetCoord (hb.nextSheet a) φ := by
  obtain ⟨h₁, h₂⟩ := hb.val_nextSheet_pow 1 a
  rw [pow_one] at h₁ h₂
  generalize hb.nextSheet a = b at h₁ h₂
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  obtain rfl : j = i := h₁
  simp only at h₂
  rcases Nat.lt_or_ge ((x : ℕ) + 1) (hb.winding j) with hx | hx
  · rw [Nat.mod_eq_of_lt hx] at h₂
    simp only [sheetCoord, h₂, Nat.cast_add, Nat.cast_one]
    ring_nf
  · have hx' : (x : ℕ) + 1 = hb.winding j := by have := x.isLt; omega
    rw [hx', Nat.mod_self] at h₂
    have he : φ + 1 + (x : ℕ) = φ + hb.winding j := by
      have : ((x : ℕ) : ℝ) + 1 = hb.winding j := by exact_mod_cast hx'
      linarith
    simp only [sheetCoord, h₂, he, Nat.cast_zero, add_zero, hb.paramAt_add_winding]
    rw [(hb.exists_winding j).choose_spec.2, L.periodic j]
    simp

/-- The strand system of a braided link. -/
def sheetSystem : StrandSystem (Fintype.card hb.Sheet) where
  perm := hb.sheetOf.trans (hb.nextSheet.trans hb.sheetOf.symm)
  point p := hb.sheetCoord (hb.sheetOf p)
  contDiff p := by
    set a := hb.sheetOf p
    have hq : ContDiff ℝ ∞ fun φ : ℝ => hb.paramAt a.1 (φ + (a.2 : ℕ)) :=
      (hb.contDiff_paramAt a.1).comp (contDiff_id.add contDiff_const)
    exact (((Complex.reCLM.contDiff.comp (hb.contDiff_logShadow a.1)).comp hq).neg).prodMk
      ((contDiff_euclidean.1 (L.smooth a.1) 2).comp hq)
  point_add_one p t := by simp [hb.sheetCoord_add_one]
  injective t p q h := by
    apply hb.sheetOf.injective
    replace h : hb.sheetCoord (hb.sheetOf p) t = hb.sheetCoord (hb.sheetOf q) t := h
    generalize hb.sheetOf p = a at h ⊢
    generalize hb.sheetOf q = b at h ⊢
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have hs := hb.shadow_pointAt (a := b) (φ := t) (i := a.1)
      (s := hb.paramAt a.1 (t + (a.2 : ℕ))) (k := (a.2 : ℕ)) (by simp [hb.turns_paramAt])
      ((hb.sheetCoord_fst_eq_iff a b t).1 h₁).symm
    simp only [shadow, Prod.ext_iff] at hs
    have hc : L.curve b.1 (hb.paramAt b.1 (t + (b.2 : ℕ))) =
        L.curve a.1 (hb.paramAt a.1 (t + (a.2 : ℕ))) := by
      ext j
      fin_cases j
      · exact hs.1
      · exact hs.2
      · exact h₂.symm
    exact (hb.eq_of_sameParam (L.eq_imp _ _ _ _ hc)).symm

/-- Two sheets are followed into one another exactly when they lie on one component. -/
lemma sameCycle_sheetSystem_iff (p q : Fin (Fintype.card hb.Sheet)) :
    hb.sheetSystem.perm.SameCycle p q ↔ (hb.sheetOf p).1 = (hb.sheetOf q).1 := by
  have hpow : ∀ (d : ℕ) r, hb.sheetOf ((hb.sheetSystem.perm ^ d) r) =
      (hb.nextSheet ^ d) (hb.sheetOf r) := fun d => by
    induction d with
    | zero => simp
    | succ d ih => intro r; simp [pow_succ', sheetSystem, ← ih]
  constructor
  · intro h
    obtain ⟨d, -, -, hd⟩ := h.exists_pow_eq''
    rw [← hd, hpow, (hb.val_nextSheet_pow d _).1]
  · intro h
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (hb.nextSheet ^ d) (hb.sheetOf p) = hb.sheetOf q := by
      generalize hb.sheetOf p = a at h
      generalize hb.sheetOf q = b at h
      obtain ⟨h₁, h₂⟩ := hb.val_nextSheet_pow (hb.winding a.1 - a.2 + b.2) a
      refine ⟨hb.winding a.1 - a.2 + b.2, ?_⟩
      generalize (hb.nextSheet ^ (hb.winding a.1 - (a.2 : ℕ) + (b.2 : ℕ))) a = c at h₁ h₂
      obtain ⟨i, x⟩ := a
      obtain ⟨j, y⟩ := b
      obtain ⟨l, z⟩ := c
      obtain rfl : l = i := h₁
      obtain rfl : l = j := h
      refine congrArg (Sigma.mk l) (Fin.ext ?_)
      simp only at h₂
      have := x.isLt
      rw [show (x : ℕ) + (hb.winding l - x + y) = y + hb.winding l by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt y.isLt] at h₂
      exact h₂
    exact ⟨(d : ℤ), hb.sheetOf.injective (by rw [zpow_natCast, hpow, hd])⟩

/-- The link of the strand system of a braided link is isotopic to it. -/
theorem isIsotopic_sheetSystem : L.IsIsotopic hb.sheetSystem.toLink := by
  set P := hb.sheetSystem
  have hcomp : ∀ c : P.Component, ∀ p, (Quotient.mk'' p : P.Component) = c →
      (hb.sheetOf p).1 = (hb.sheetOf c.out).1 := fun c p hp =>
    (hb.sameCycle_sheetSystem_iff p c.out).1 (Quotient.exact (hp.trans (Quotient.out_eq c).symm))
  let f : P.Component ≃ Fin L.numComponents :=
    { toFun := fun c => (hb.sheetOf c.out).1
      invFun := fun i => Quotient.mk'' (hb.sheetOf.symm (hb.selfSheet i))
      left_inv := fun c => by
        conv_rhs => rw [← Quotient.out_eq c]
        exact Quotient.sound ((hb.sameCycle_sheetSystem_iff _ _).2 (by simp [selfSheet]))
      right_inv := fun i => by
        show (hb.sheetOf (Quotient.mk'' _ : P.Component).out).1 = i
        rw [← hcomp _ _ rfl]
        simp [selfSheet] }
  have hturn : ∀ c, P.turnCount c = hb.winding (f c) := fun c => by
    have hiff : ∀ d, IsPeriodicPt P.perm d c.out ↔ hb.winding (f c) ∣ d := fun d => by
      have hpow : hb.sheetOf ((P.perm ^ d) c.out) = (hb.nextSheet ^ d) (hb.sheetOf c.out) := by
        induction d with
        | zero => simp
        | succ d ih => simp [pow_succ', P, sheetSystem, ← ih]
      rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, ← hb.sheetOf.injective.eq_iff, hpow]
      show _ ↔ hb.winding (hb.sheetOf c.out).1 ∣ d
      generalize hb.sheetOf c.out = a
      obtain ⟨h₁, h₂⟩ := hb.val_nextSheet_pow d a
      generalize (hb.nextSheet ^ d) a = b at h₁ h₂
      obtain ⟨i, x⟩ := a
      obtain ⟨j, y⟩ := b
      obtain rfl : j = i := h₁
      simp only at h₂
      refine ⟨fun h => ?_, fun h => congrArg (Sigma.mk j) (Fin.ext ?_)⟩
      · rw [eq_of_heq (Sigma.mk.inj h).2] at h₂
        exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' (x : ℕ)
          (show (x : ℕ) + d ≡ (x : ℕ) + 0 [MOD hb.winding j] by
            rw [Nat.ModEq, ← h₂, add_zero, Nat.mod_eq_of_lt x.isLt]))
      · obtain ⟨e, rfl⟩ := h
        rw [h₂, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
    exact Nat.dvd_antisymm (((hiff _).2 dvd_rfl).minimalPeriod_dvd)
      ((hiff _).1 (isPeriodicPt_minimalPeriod _ _))
  refine ⟨f.symm.trans P.componentEquiv, .refl,
    fun i => hb.turnReparam i ((hb.sheetOf (f.symm i).out).2 : ℕ), fun i t => ?_⟩
  obtain ⟨c, rfl⟩ := f.surjective i
  show L.curve (f c) t = P.toLink.curve (P.componentEquiv (f.symm (f c)))
    ((hb.turnReparam (f c) (((hb.sheetOf (f.symm (f c)).out).2 : ℕ) : ℝ)).toFun t)
  rw [f.symm_apply_apply, P.curve_componentEquiv]
  have hm : (hb.winding (f c) : ℝ) ≠ 0 := by exact_mod_cast (hb.winding_pos _).ne'
  show L.curve (f c) t = StrandSystem.sweep _ (hb.sheetCoord (hb.sheetOf c.out) _)
  rw [hturn]
  simp only [turnReparam, mul_div_cancel₀ _ hm, sheetCoord, sub_add_cancel,
    show (hb.sheetOf c.out).1 = f c from rfl, hb.paramAt_turns]
  have h0 : L.planePoint (f c) t = Complex.exp (L.logShadow (f c) t) :=
    (hb.exp_logShadow _ t).symm
  have hang : 2 * π * (L.turns (f c) t - ((hb.sheetOf c.out).2 : ℕ)) =
      (L.logShadow (f c) t).im - (((hb.sheetOf c.out).2 : ℕ) : ℤ) * (2 * π) := by
    rw [turns]; push_cast; field_simp
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp [planePoint, shadow, Complex.exp_re, Complex.exp_im] at hre him
  ext j
  fin_cases j
  · simp [StrandSystem.sweep, hang, hre]
  · simp [StrandSystem.sweep, hang, him]
  · simp [StrandSystem.sweep]

end Canon.Link.IsBraided
