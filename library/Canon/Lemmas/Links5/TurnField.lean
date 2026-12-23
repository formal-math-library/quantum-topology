/-
Fields of invertible complex linear maps on the strip that turn the coordinates at the two ends.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignConstant
import Canon.Lemmas.Links5.TurnSystem

/-!
# Turn fields

A turn field is a smooth field of invertible complex linear maps on the strip that is the identity
on the edges and turns each coordinate a whole number of times, at constant speed, at the two ends.
It carries the Cauchy-Riemann operators with diagonal ends to others, whose ends are shifted.  The
index shows that it turns the coordinates equally often at both ends, all together, and this is the
only condition for such a field to exist.

## Main definitions

* `Links5.IsTurnField m n P`: the field `P` turns the coordinates `m` times at the time `-∞` and
  `n` times at the time `+∞`.

## Main results

* `Links5.IsTurnField.isPotential`: the ends of the potential that it makes.
* `Links5.IsTurnField.sum_eq`: the numbers of turns at the two ends have the same sum.
* `Links5.exists_isTurnField`: turn fields exist.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace Links5

variable {d : ℕ} {a b : Fin d → ℝ} {m n m' n' : Fin d → ℤ}
  {S P P' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The field `P` of invertible complex linear maps is the identity on the edges of the strip and
turns the coordinates at constant speeds at the ends, `m` times at the time `-∞` and `n` times at
the time `+∞`. -/
structure IsTurnField (m n : Fin d → ℤ) (P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ P strip
  isUnit : ∀ p ∈ strip, IsUnit (P p)
  commute : ∀ p ∈ strip, Commute (P p) (Gauge.mulI d)
  edge : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → P p = 1
  left : EndLimit P (TR.endRotation (-halfSpeed (m + m))) (-1)
  right : EndLimit P (TR.endRotation (-halfSpeed (n + n))) 1

/-- A field with a rotation as limit shifts the limit of a potential. -/
theorem endLimit_changePotential_rotation {φ e : Fin d → ℝ} {σ : ℤˣ}
    (hP : EndLimit P (TR.endRotation (-φ)) σ) (hS : EndLimit S (fun _ => diagI e) σ) :
    EndLimit (changePotential P S) (fun _ => diagI (e + φ)) σ := by
  have hd : EndLimit (dbarField P) (fun s => derivWithin (TR.endRotation (-φ)) (Icc 0 1) s) σ :=
    ((hP.fderivWithin_apply (1, 0)).add ((EndLimit.const (Gauge.mulI d) σ).mul
      (hP.fderivWithin_apply (0, 1)))).congr_limit fun s _ => by simp
  have hneg : EndLimit (fun p => -dbarField P p)
      (fun s => -derivWithin (TR.endRotation (-φ)) (Icc 0 1) s) σ :=
    hd.comp_contDiff contDiff_neg
  refine ((((hP.mul hS).add hneg).mul (hP.inverse fun s _ => isUnit_endRotation _ s)).congr
    (T₀ := 0) fun p _ _ => by simp [changePotential, sub_eq_add_neg]).congr_limit fun s hs => ?_
  have hc : TR.endRotation (-φ) s * diagI e = diagI e * TR.endRotation (-φ) s :=
    ContinuousLinearMap.ext fun v => endRotation_diagI (-φ) e s v
  beta_reduce
  rw [derivWithin_endRotation _ hs, hc, ← sub_eq_add_neg, ← sub_mul, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_endRotation _ s), mul_one, diagI_neg, sub_neg_eq_add,
    diagI_add]

/-- Turn fields that do not turn are the changes of frame. -/
theorem isTurnField_zero_iff : IsTurnField 0 0 P ↔ IsChange P := by
  have e : ∀ s : ℝ, (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      TR.endRotation (-halfSpeed ((0 : Fin d → ℤ) + 0)) s := fun s => by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [halfSpeed, TR.endRotation_apply]
  refine ⟨fun h => ⟨h.contDiffOn, h.isUnit, h.commute, h.edge, fun σ => ?_⟩, fun h =>
    ⟨h.contDiffOn, h.isUnit, h.commute, h.edge, (h.endLimit _).congr_limit fun s _ => (e s).symm,
      (h.endLimit _).congr_limit fun s _ => (e s).symm⟩⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact h.right.congr_limit fun s _ => e s
  · exact h.left.congr_limit fun s _ => e s

namespace IsTurnField

/-- Turn fields are composed. -/
theorem mul (h : IsTurnField m n P) (h' : IsTurnField m' n' P') :
    IsTurnField (m' + m) (n' + n) fun p => P' p * P p := by
  have e : ∀ (k k' : Fin d → ℤ) (s : ℝ), TR.endRotation (-halfSpeed (k' + k + (k' + k))) s =
      TR.endRotation (-halfSpeed (k' + k')) s * TR.endRotation (-halfSpeed (k + k)) s :=
    fun k k' s => by
      rw [← endRotation_add, ← neg_add, ← halfSpeed_add, add_add_add_comm]
  exact
    { contDiffOn := h'.contDiffOn.mul h.contDiffOn
      isUnit := fun p hp => (h'.isUnit p hp).mul (h.isUnit p hp)
      commute := fun p hp => (h'.commute p hp).mul_left (h.commute p hp)
      edge := fun p hp hs => by rw [h'.edge p hp hs, h.edge p hp hs, mul_one]
      left := (h'.left.mul h.left).congr_limit fun s _ => e m m' s
      right := (h'.right.mul h.right).congr_limit fun s _ => e n n' s }

/-- Turn fields are inverted. -/
theorem inverse (h : IsTurnField m n P) :
    IsTurnField (-m) (-n) fun p => Ring.inverse (P p) := by
  have e : ∀ (k : Fin d → ℤ) (s : ℝ), TR.endRotation (-halfSpeed (-k + -k)) s =
      Ring.inverse (TR.endRotation (-halfSpeed (k + k)) s) := fun k s => by
    rw [eq_comm, ← mul_one (Ring.inverse _), Ring.inverse_mul_eq_iff_eq_mul _ _ _
      (isUnit_endRotation _ s), ← endRotation_add, ← neg_add, ← halfSpeed_add,
      show k + k + (-k + -k) = 0 by abel]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [halfSpeed, TR.endRotation_apply]
  exact
    { contDiffOn := contDiffOn_inverse h.contDiffOn h.isUnit
      isUnit := fun p hp => (h.isUnit p hp).ringInverse
      commute := fun p hp => commute_inverse (h.commute p hp) (h.isUnit p hp)
      edge := fun p hp hs => by simp [h.edge p hp hs]
      left := (h.left.inverse fun s _ => isUnit_endRotation _ s).congr_limit fun s _ => e m s
      right := (h.right.inverse fun s _ => isUnit_endRotation _ s).congr_limit fun s _ => e n s }

/-- A turn field has bounded derivatives. -/
theorem hasBoundedDeriv (h : IsTurnField m n P) : HasBoundedDeriv P strip :=
  hasBoundedDeriv_of_endLimits h.contDiffOn h.right h.left

/-- The ends of the potential after a change by a turn field. -/
theorem isPotential (h : IsTurnField m n P) (hS : IsPotential a b S) :
    IsPotential (a + halfSpeed (m + m)) (b + halfSpeed (n + n)) (changePotential P S) := by
  refine isPotential_of_endLimits (fun q hq => ?_)
    (endLimit_changePotential_rotation h.left hS.endLimit_left)
    (endLimit_changePotential_rotation h.right hS.endLimit_right)
  have hdP : ∀ v : ℝ × ℝ, ContDiffWithinAt ℝ ∞ (fun x => fderivWithin ℝ P strip x v) strip q :=
    fun v => ((h.contDiffOn.fderivWithin uniqueDiffOn_strip le_rfl).clm_apply contDiffOn_const) q hq
  exact (((h.contDiffOn q hq).mul (hS.contDiffOn q hq)).sub
    ((hdP _).add (contDiffWithinAt_const.mul (hdP _)))).mul
      (contDiffOn_inverse h.contDiffOn h.isUnit q hq)

/-- The change of sections by a turn field. -/
def change (h : IsTurnField m n P) :
    SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) :=
  fieldChange (G := fun p => Ring.inverse (P p)) (H := P) h.inverse.hasBoundedDeriv
    h.hasBoundedDeriv
    (fun p hp v => ⟨DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h.isUnit p hp)) v,
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (h.isUnit p hp)) v⟩)
    fun p hp hs v hv => by
      rw [h.edge p hp hs, Ring.inverse_one]
      exact ⟨hv, hv⟩

end IsTurnField

/-- The border `f` carried along by the field `P`. -/
abbrev moveBorder (P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d) : StripBorder d :=
  f.transport (fieldMul P) (fieldMul fun p => Ring.inverse (P p))

namespace IsTurnField

/-- The operators correspond under the change of sections. -/
theorem change_intertwines (h : IsTurnField m n P) (ha : IsGeneric a) (hb : IsGeneric b)
    (hS : IsPotential a b S) :
    h.change.Intertwines (modelOperator S) (modelOperator (changePotential P S)) := by
  have hM := (stripModel d).realises a b S ha hb hS
  refine ⟨hM.isLinearMap, fun u hu => hM.mapsTo ⟨u, hu⟩, fun u hu => ?_⟩
  have hu' : h.change.back u ∈ stripSections d := h.change.bijOn_back.mapsTo hu
  refine Eq.trans (congrArg _ (funext fun p => ?_))
    ((intertwines_changePotential h.contDiffOn h.commute h.isUnit).operator_comp
      (hu'.1.2.1.differentiableOn (by simp)))
  show u p = P p (Ring.inverse (P p) (u p))
  by_cases hp : p ∈ strip
  · exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (h.isUnit p hp)) (u p)).symm
  · rw [hu.1.1 p hp, map_zero, map_zero]

/-- A turn field carries framings to framings. -/
theorem isModelFraming (h : IsTurnField m n P) (ha : IsGeneric a) (hb : IsGeneric b)
    (hS : IsPotential a b S) {f : StripBorder d} (hf : IsModelFraming f S) :
    IsModelFraming (moveBorder P f) (changePotential P S) :=
  h.change.isFraming (h.change_intertwines ha hb hS) hf

end IsTurnField

/-- Generic ends stay generic when the coordinates are turned. -/
theorem isGeneric_turn (ha : IsGeneric a) (m : Fin d → ℤ) : IsGeneric (a + halfSpeed (m + m)) :=
  isGeneric_add ha (halfSpeed_half _)

/-- The jumps of the angles of turned ends. -/
theorem sum_floor_turn (a : Fin d → ℝ) (m : Fin d → ℤ) :
    ∑ k, ⌊(a + halfSpeed (m + m)) k / Real.pi⌋ = ∑ k, ⌊a k / Real.pi⌋ + 2 * ∑ k, m k := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.floor_add_intCast]
  congr 1
  simp only [halfSpeed, Pi.add_apply]
  push_cast
  field_simp
  ring

/-- **The index of a turn field.**  The numbers of turns at the two ends have the same sum. -/
theorem IsTurnField.sum_eq (h : IsTurnField m n P) : ∑ k, m k = ∑ k, n k := by
  have ho : IsGeneric fun _ : Fin d => Real.pi / 2 := isGeneric_halfPi
  obtain ⟨S, hS, -⟩ := exists_static_potential (fun _ : Fin d => Real.pi / 2) fun _ => Real.pi / 2
  obtain ⟨f, hf⟩ : ∃ f : StripBorder d, IsModelFraming f S :=
    (realisation d).exists_framing ((stripModel d).realises _ _ _ ho ho hS)
      ((stripModel d).isFredholm _ _ _ ho ho hS)
  have e := hf.index_eq ho ho hS
  have e' := (h.isModelFraming ho ho hS hf).index_eq (isGeneric_turn ho m) (isGeneric_turn ho n)
    (h.isPotential hS)
  rw [sum_floor_turn, sum_floor_turn] at e'
  have hl : (moveBorder P f).m = f.m ∧ (moveBorder P f).n = f.n := h.change.transport_level f
  rw [hl.1, hl.2] at e'
  linarith

/-- One turn of the first coordinate. -/
def unitTurn (d : ℕ) : Fin d → ℤ := fun i => if (i : ℕ) = 0 then 1 else 0

/-- Shifts of the ends come from turns of the first coordinate. -/
theorem shiftEnd_eq_turn (k : ℤ) (a : Fin d → ℝ) :
    shiftEnd k a = a + halfSpeed (k • unitTurn d + k • unitTurn d) := funext fun i => by
  simp only [shiftEnd, halfSpeed, unitTurn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- In positive dimension the turn of the first coordinate has the sum one. -/
theorem sum_unitTurn [NeZero d] : ∑ k, unitTurn d k = 1 := by
  refine (Finset.sum_eq_single 0 (fun k _ hk => if_neg fun h => hk (Fin.ext ?_))
    fun h => absurd (Finset.mem_univ _) h).trans (if_pos rfl)
  simpa using h

/-- Full turns are the identity on the edge `s = 1`. -/
theorem endRotation_turn_one (m : Fin d → ℤ) : TR.endRotation (-halfSpeed (m + m)) 1 = 1 := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  show Complex.exp _ * v k = v k
  rw [show (((-halfSpeed (m + m)) k : ℝ) : ℂ) * Complex.I * (1 : ℝ) =
    (-m k : ℤ) * (2 * Real.pi * Complex.I) by
      simp only [halfSpeed, Pi.neg_apply, Pi.add_apply]
      push_cast
      ring, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- **Turn fields exist** when the numbers of turns have the same sum, and can be taken constant in
time near the two ends. -/
theorem exists_isTurnField (h : ∑ k, m k = ∑ k, n k) :
    ∃ (P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R : ℝ), IsTurnField m n P ∧
      ∀ s t, (t ≤ -R → P (s, t) = TR.endRotation (-halfSpeed (m + m)) s) ∧
        (R ≤ t → P (s, t) = TR.endRotation (-halfSpeed (n + n)) s) := by
  have h1 : ∀ k : Fin d → ℤ, (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      1 * TR.endRotation (-halfSpeed (k + k)) 1 := fun k => by
    rw [endRotation_turn_one, one_mul]
  have hu : ∀ _ : ℝ × ℝ, IsUnit (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ∧
      Commute (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (Gauge.mulI d) := fun _ =>
    ⟨isUnit_one, Commute.one_left _⟩
  obtain ⟨k, P, hP, hPu, he, hl, hr, hc⟩ := exists_fill (a := fun _ => 1) (b := fun _ => 1)
    contDiff_const contDiff_const (fun _ => rfl) (fun _ => rfl) hu hu (EndLimit.const _ _)
    (EndLimit.const _ _) (EndLimit.const _ _) (EndLimit.const _ _) isUnit_one isUnit_one (h1 m)
    (h1 n)
  simp only [one_mul] at hl hr hc
  have hk : shiftEnd k (-halfSpeed (n + n)) =
      -halfSpeed (n - k • unitTurn d + (n - k • unitTurn d)) := by
    rw [shiftEnd_eq_turn]
    funext i
    simp only [halfSpeed, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    push_cast
    ring
  rw [hk] at hr hc
  have hT : IsTurnField m (n - k • unitTurn d) P :=
    { contDiffOn := hP
      isUnit := fun p hp => (hPu p hp).1
      commute := fun p hp => (hPu p hp).2
      edge := fun p _ hs => by
        rcases hs with e | e
        · rw [show p = (0, p.2) from Prod.ext e rfl]
          exact (he p.2).1
        · rw [show p = (1, p.2) from Prod.ext e rfl]
          exact (he p.2).2
      left := hl
      right := hr }
  have hn : n - k • unitTurn d = n := by
    rcases d.eq_zero_or_pos with rfl | hd
    · exact Subsingleton.elim _ _
    · have := NeZero.mk hd.ne'
      have e := hT.sum_eq
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_unitTurn] at e
      rw [show k = 0 by linarith, zero_smul, sub_zero]
  rw [hn] at hT hc
  obtain ⟨R, hR⟩ := hc 0 fun t => by simp
  exact ⟨P, R, hT, hR⟩

/-- The field of full turns that is constant in time. -/
theorem isTurnField_rotation (m : Fin d → ℤ) :
    IsTurnField m m fun p => TR.endRotation (-halfSpeed (m + m)) p.1 where
  contDiffOn := ((TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn
  isUnit p _ := isUnit_endRotation _ _
  commute p _ := commute_endRotation _ _
  edge p _ hs := by
    rcases hs with e | e
    · rw [e, TR.endRotation_zero]
    · rw [e, endRotation_turn_one]
  left := EndLimit.of_fst (TR.contDiff_endRotation _).contDiffOn _
  right := EndLimit.of_fst (TR.contDiff_endRotation _).contDiffOn _

end Links5
