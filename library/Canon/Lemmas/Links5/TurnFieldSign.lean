/-
The signs by which turn fields change the orientations of Cauchy-Riemann operators.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GaugeSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystemNormal
import Canon.Lemmas.Links5.CommonEndGluing
import Canon.Lemmas.Links5.TurnField

/-!
# The signs of turn fields

A turn field carries the framings of the operators with given diagonal ends to framings of the
operators with the turned ends.  For a system of orientations that is multiplicative under gluing
it changes all orientations by one sign, which depends on the numbers of turns only.  If the system
is invariant under turns that are constant in time, the sign is a character of the difference of
the numbers of turns at the two ends.

## Main definitions

* `Links5.IsTurnSign sgn m n a b η`: the turn fields with `m` and `n` turns change the orientations
  for the ends `a` and `b` by the sign `η`.

## Main results

* `Links5.exists_isTurnSign`: the sign of turn fields exists.
* `Links5.IsTurnSign.eq_mul`: gluing multiplies the signs.
* `Links5.exists_turnCharacter`: the signs are a character.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace Links5

variable {d : ℕ} {a b c : Fin d → ℝ} {m n m' n' r : Fin d → ℤ}
  {S S' P P' C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}

/-- Fields that agree on the strip carry a framing to the same border. -/
theorem moveBorder_congr (hf : IsModelFraming f S) (h : EqOn P' P strip) :
    moveBorder P' f = moveBorder P f :=
  changeBorder_congr hf.1 hf.2.1 (fun _ hp => congrArg Ring.inverse (h hp)) h

/-- Borders carried along by two fields in turn. -/
theorem moveBorder_mul (hf : IsModelFraming f S) (hP : ∀ p ∈ strip, IsUnit (P p))
    (hP' : ∀ p ∈ strip, IsUnit (P' p)) :
    moveBorder P' (moveBorder P f) = moveBorder (fun p => P' p * P p) f := by
  rw [moveBorder, moveBorder, transport_transport]
  refine changeBorder_congr (G' := fun p => Ring.inverse (P p) * Ring.inverse (P' p))
    (H' := fun p => P' p * P p) hf.1 hf.2.1 (fun p hp => ?_) fun _ _ => rfl
  obtain ⟨u, hu⟩ := hP p hp
  obtain ⟨u', hu'⟩ := hP' p hp
  beta_reduce
  rw [← hu, ← hu', ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
    mul_inv_rev, Units.val_mul]

/-- The changed potential depends on values on the strip only. -/
theorem changePotential_congr (h : EqOn P' P strip) (hS : EqOn S' S strip) :
    EqOn (changePotential P' S') (changePotential P S) strip := fun p hp => by
  simp only [changePotential, dbarField, fderivWithin_congr h (h hp), h hp, hS hp]

/-- Potentials changed by two turn fields in turn. -/
theorem changePotential_mul (hP : IsTurnField m n P) (hP' : IsTurnField m' n' P') :
    EqOn (changePotential P' (changePotential P S)) (changePotential (fun p => P' p * P p) S)
      strip := fun _ hp =>
  ((intertwines_changePotential hP.contDiffOn hP.commute hP.isUnit).comp
    (intertwines_changePotential hP'.contDiffOn hP'.commute hP'.isUnit)).eq_changePotential hp
      ((hP.mul hP').isUnit _ hp)

/-- **Changes of frame keep orientations.** -/
theorem sgn_change {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsModelSign a b sgn) (ha : IsGeneric a) (hb : IsGeneric b) (hC : IsChange C)
    (hS : IsPotential a b S) (hf : IsModelFraming f S) :
    sgn (changePotential C S) (moveBorder C f) = sgn S f := by
  obtain ⟨Q, h0, h1, hQ, hQc⟩ := hC.joined_one
  have hfr : ∀ {C}, IsChange C → IsModelFraming (moveBorder C f) (changePotential C S) := fun hC =>
    (isTurnField_zero_iff.2 hC).isModelFraming ha hb hS hf
  have key := h.fieldMul_eq ha hb (S := fun τ => changePotential (Q τ) S)
    (G := fun τ p => Ring.inverse (Q τ p)) (H := Q) (fun τ hτ => (hQ τ hτ).isPotential hS)
    (isSupContinuous_changePotential hQ hQc hS)
    (hQc.1.inverse (fun τ hτ => (hQ τ hτ).isUnit) fun τ hτ => (hQ τ hτ).inverse.exists_bound)
    hQc.1 f hf.1 hf.2.1 fun τ hτ => hfr (hQ τ hτ)
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e0 : EqOn (changePotential (Q 0) S) S strip := fun p hp => by
    rw [changePotential_congr h0 (fun _ _ => rfl) hp]
    simp [changePotential, dbarField]
  have hb0 : moveBorder (Q 0) f = f := by
    rw [moveBorder_congr hf h0]
    obtain ⟨_, _, _, _, _⟩ := f
    simp only [moveBorder, Ring.inverse_one]
    rfl
  have hb1 : moveBorder (Q 1) f = moveBorder C f := moveBorder_congr hf h1
  have f1 := hfr (hQ 1 ho)
  change sgn (changePotential (Q 1) S) (moveBorder (Q 1) f) =
    sgn (changePotential (Q 0) S) (moveBorder (Q 0) f) at key
  rw [hb0, hb1, h.congr ha hb hS e0 hf] at key
  rw [← key, h.congr ha hb ((hQ 1 ho).isPotential hS)
    (fun p hp => (changePotential_congr h1 (fun _ _ => rfl) hp).symm) (hb1 ▸ f1)]

/-- Paths of potentials changed by a turn field stay continuous. -/
theorem isSupContinuous_changePotential_right (hP : IsTurnField m n P) {K : Set ℝ}
    {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsSupContinuous S K) :
    IsSupContinuous (fun τ => changePotential P (S τ)) K := by
  obtain ⟨C, hC⟩ := hP.hasBoundedDeriv.2 0
  obtain ⟨C', hC'⟩ := hP.inverse.hasBoundedDeriv.2 0
  intro τ₀ hτ₀ ε hε
  filter_upwards [h τ₀ hτ₀ (ε / ((|C| + 1) * (|C'| + 1))) (by positivity)] with τ hτ p hp
  have a₁ := hC p hp
  have a₂ := hC' p hp
  rw [norm_iteratedFDerivWithin_zero] at a₁ a₂
  calc ‖changePotential P (S τ) p - changePotential P (S τ₀) p‖
      = ‖P p * ((S τ p - S τ₀ p) * Ring.inverse (P p))‖ := by
        simp only [changePotential, ← sub_mul, sub_sub_sub_cancel_right, ← mul_sub, mul_assoc]
    _ ≤ ‖P p‖ * (‖S τ p - S τ₀ p‖ * ‖Ring.inverse (P p)‖) := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (|C| + 1) * (ε / ((|C| + 1) * (|C'| + 1)) * (|C'| + 1)) := by
        gcongr
        · linarith [le_abs_self C]
        · exact hτ p hp
        · linarith [le_abs_self C']
    _ = ε := by field_simp

section Signs

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
  (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- The turn fields with the numbers `m` and `n` of turns change the orientations for the ends `a`
and `b` by the sign `η`. -/
def IsTurnSign (sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) (m n : Fin d → ℤ)
    (a b : Fin d → ℝ) (η : ℤˣ) : Prop :=
  ∀ P, IsTurnField m n P → ∀ S (f : StripBorder d), IsPotential a b S → IsModelFraming f S →
    sgn (a + halfSpeed (m + m)) (b + halfSpeed (n + n)) (changePotential P S) (moveBorder P f) =
      η * sgn a b S f

/-- Two turn fields with the same numbers of turns change orientations in the same way. -/
theorem sgn_turnField_eq (hs : IsModelSigns sgn) (ha : IsGeneric a) (hb : IsGeneric b)
    (hP : IsTurnField m n P) (hP' : IsTurnField m n P') (hS : IsPotential a b S)
    (hf : IsModelFraming f S) :
    sgn (a + halfSpeed (m + m)) (b + halfSpeed (n + n)) (changePotential P' S) (moveBorder P' f) =
      sgn (a + halfSpeed (m + m)) (b + halfSpeed (n + n)) (changePotential P S)
        (moveBorder P f) := by
  have ha' := isGeneric_turn ha m
  have hb' := isGeneric_turn hb n
  have hC : IsTurnField 0 0 fun p => P' p * Ring.inverse (P p) := by
    have := hP.inverse.mul hP'
    rwa [add_neg_cancel, add_neg_cancel] at this
  have e : EqOn (fun p => P' p * Ring.inverse (P p) * P p) P' strip := fun p hp => by
    beta_reduce
    rw [mul_assoc, Ring.inverse_mul_cancel _ (hP.isUnit p hp), mul_one]
  have e' : EqOn (changePotential P' S) (changePotential (fun p => P' p * Ring.inverse (P p))
      (changePotential P S)) strip := fun p hp => by
    rw [changePotential_mul hP hC hp, changePotential_congr e (fun _ _ => rfl) hp]
  have hf' := hP.isModelFraming ha hb hS hf
  have hC' := isTurnField_zero_iff.1 hC
  have eb : moveBorder (fun p => P' p * Ring.inverse (P p)) (moveBorder P f) = moveBorder P' f := by
    rw [moveBorder_mul hf hP.isUnit hC.isUnit, moveBorder_congr hf e]
  rw [← sgn_change (hs _ _ ha' hb') ha' hb' hC' (hP.isPotential hS) hf', eb]
  exact (hs _ _ ha' hb').congr ha' hb' (hC'.isPotential (hP.isPotential hS)) e'
    (eb ▸ hC.isModelFraming ha' hb' (hP.isPotential hS) hf')

/-- **The sign of turn fields** with given numbers of turns and given ends. -/
theorem exists_isTurnSign (hs : IsModelSigns sgn) (ha : IsGeneric a) (hb : IsGeneric b)
    (hmn : ∑ k, m k = ∑ k, n k) : ∃ η : ℤˣ, IsTurnSign sgn m n a b η := by
  obtain ⟨P, -, hP, -⟩ := exists_isTurnField hmn
  obtain ⟨η, hη, h⟩ := (hs a b ha hb).exists_eq_mul (stripModel d) ha hb
    ((hs _ _ (isGeneric_turn ha m) (isGeneric_turn hb n)).pullback (stripModel d) ha hb hP.change
      (changePotential P) (fun S hS => hP.isPotential hS)
      (fun S hS => isSupContinuous_changePotential_right hP hS)
      fun S hS => (hP.change_intertwines ha hb hS).eq)
  obtain ⟨u, rfl⟩ := Int.isUnit_iff.2 hη
  exact ⟨u, fun P' hP' S f hS hf => (sgn_turnField_eq hs ha hb hP hP' hS hf).trans (h S f hS hf)⟩

section Glue

variable {R T : ℝ}

/-- A glued field near points of the two pieces, which overlap. -/
theorem glueField_eventuallyEq {u : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hR : ∀ s, ∀ t ≥ R, P (s, t) = u s ∧ P' (s, -t) = u s) (hT : |R| < T) (p : ℝ × ℝ) :
    (p.2 ≤ 0 → glueField P P' T =ᶠ[𝓝 p] fun q => P (q.1, q.2 - -T)) ∧
      (0 ≤ p.2 → glueField P P' T =ᶠ[𝓝 p] fun q => P' (q.1, q.2 - T)) := by
  have h := le_abs_self R
  have e : ∀ q : ℝ × ℝ, |R| < T - q.2 → P' (q.1, q.2 - T) = u q.1 := fun q hq => by
    have := (hR q.1 (T - q.2) (by linarith)).2
    rwa [neg_sub] at this
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show p.2 < T - |R| by linarith))] with q hq
    replace hq : q.2 < T - |R| := hq
    rw [glueField, sub_neg_eq_add]
    split_ifs with h0
    · rfl
    · rw [e q (by linarith), (hR q.1 (q.2 + T) (by linarith)).1]
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show -(T - |R|) < p.2 by linarith))] with q hq
    replace hq : -(T - |R|) < q.2 := hq
    rw [glueField]
    split_ifs with h0
    · rw [e q (by linarith), (hR q.1 (q.2 + T) (by linarith)).1]
    · rfl

/-- Turn fields that are constant in time near a common end are glued. -/
theorem isTurnField_glue (hP : IsTurnField m n P) (hP' : IsTurnField n r P')
    (hR : ∀ s, ∀ t ≥ R, P (s, t) = TR.endRotation (-halfSpeed (n + n)) s ∧
      P' (s, -t) = TR.endRotation (-halfSpeed (n + n)) s) (hT : |R| < T) :
    IsTurnField m r (glueField P P' T) := by
  have hs : ∀ {p : ℝ × ℝ} (c : ℝ), p ∈ strip → (p.1, p.2 - c) ∈ strip := fun c hp =>
    ⟨hp.1, mem_univ _⟩
  have key : ∀ {q : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → Prop} {p : ℝ × ℝ}, q (P (p.1, p.2 - -T)) →
      q (P' (p.1, p.2 - T)) → q (glueField P P' T p) := fun {q p} h h' => by
    rw [glueField]
    split_ifs
    · rwa [sub_neg_eq_add] at h
    · exact h'
  have hG : ContDiffOn ℝ ∞ (glueField P P' T) strip := fun p hp => by
    have h := glueField_eventuallyEq hR hT p
    have hm : ∀ {P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (c : ℝ), ContDiffOn ℝ ∞ P strip →
        ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => P (q.1, q.2 - c)) strip p := fun c hP =>
      hP.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
        (fun q hq => hs c hq) p hp
    rcases le_total p.2 0 with h0 | h0
    · exact (hm (-T) hP.contDiffOn).congr_of_eventuallyEq
        ((h.1 h0).filter_mono nhdsWithin_le_nhds) (h.1 h0).self_of_nhds
    · exact (hm T hP'.contDiffOn).congr_of_eventuallyEq
        ((h.2 h0).filter_mono nhdsWithin_le_nhds) (h.2 h0).self_of_nhds
  exact
    { contDiffOn := hG
      isUnit := fun p hp => key (hP.isUnit _ (hs _ hp)) (hP'.isUnit _ (hs _ hp))
      commute := fun p hp => key (q := fun A => Commute A (Gauge.mulI d)) (hP.commute _ (hs _ hp))
        (hP'.commute _ (hs _ hp))
      edge := fun p hp he => key (q := fun A => A = 1) (hP.edge _ (hs _ hp) he)
        (hP'.edge _ (hs _ hp) he)
      left := endLimit_of_convergesAtEnd (R := 0) (hG.mono inter_subset_left)
        (TR.contDiff_endRotation _).contDiffOn (convergesAtEnd_congr_tail
          (convergesAtEnd_translate hP.left.convergesAtEnd (-T)) (R₀ := 0) fun q _ hq => by
            replace hq : q.2 ≤ 0 := by simp at hq; linarith
            simp [glueField, hq])
      right := endLimit_of_convergesAtEnd (R := 0) (hG.mono inter_subset_left)
        (TR.contDiff_endRotation _).contDiffOn (convergesAtEnd_congr_tail
          (convergesAtEnd_translate hP'.right.convergesAtEnd T) (R₀ := 0) fun q _ hq => by
            replace hq : ¬q.2 ≤ 0 := by simp at hq; linarith
            simp [glueField, hq]) }

/-- A glued potential changed by a glued field. -/
theorem changePotential_glueField {u : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hR : ∀ s, ∀ t ≥ R, P (s, t) = u s ∧ P' (s, -t) = u s) (hT : |R| < T) :
    changePotential (glueField P P' T) (glueField S S' T) =
      glueField (changePotential P S) (changePotential P' S') T := by
  funext p
  have h := glueField_eventuallyEq hR hT p
  have hd : ∀ {G P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {c : ℝ},
      (G =ᶠ[𝓝 p] fun q => P (q.1, q.2 - c)) → dbarField G p = dbarField P (p.1, p.2 - c) :=
    fun {G P c} h => by
      rw [dbarField, dbarField, ← fderivWithin_translate,
        (h.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h.self_of_nhds]
  by_cases h0 : p.2 ≤ 0
  · have e := h.1 h0
    simp only [changePotential, hd e, e.self_of_nhds]
    simp only [glueField, if_pos h0, sub_neg_eq_add, changePotential]
  · have e := h.2 (le_of_not_ge h0)
    simp only [changePotential, hd e, e.self_of_nhds]
    simp only [glueField, if_neg h0, changePotential]

/-- A glued border carried along by a glued field, for borders seen in a window. -/
theorem moveBorder_gluedBorder {f' : StripBorder d} {ρ ρ' : ℝ} (hf : IsWindowed f ρ)
    (hf' : IsWindowed f' ρ') (hρ : ρ ≤ T) (hρ' : ρ' ≤ T) :
    moveBorder (glueField P P' T) (gluedBorder f f' T) =
      gluedBorder (moveBorder P f) (moveBorder P' f') T := by
  have key : ∀ {f : StripBorder d} {ρ : ℝ} {P G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (c : ℝ),
      IsWindowed f ρ → (∀ q : ℝ × ℝ, |q.2 - c| < ρ → G q = P (q.1, q.2 - c)) →
      moveBorder G (f.transport (stripShift c) (stripShift (-c))) =
        (moveBorder P f).transport (stripShift c) (stripShift (-c)) := by
    intro f ρ P G c hf hG
    obtain ⟨k, l, ψ, Q, M⟩ := f
    refine congrArg₂ (fun a b => (⟨k, l, a, b, M⟩ : StripBorder d))
      (funext fun j => funext fun q => ?_) (funext fun u => funext fun i => ?_)
    · show G q (ψ j (q.1, q.2 - c)) = P (q.1, q.2 - c) (ψ j (q.1, q.2 - c))
      by_cases hq : |q.2 - c| < ρ
      · rw [hG q hq]
      · rw [show ψ j (q.1, q.2 - c) = 0 from hf.vector j _ (not_lt.1 hq), map_zero, map_zero]
    · obtain ⟨q, ℓ, -, hq, hℓ⟩ := hf.equation i
      have hQ : ∀ v, Q v i = ℓ (v q) := congrFun hℓ
      beta_reduce
      rw [hQ, hQ]
      show ℓ (Ring.inverse (G (q.1, q.2 - -c)) (u (q.1, q.2 - -c))) =
        ℓ (Ring.inverse (P q) (u (q.1, q.2 - -c)))
      rw [hG _ (by simpa using hq)]
      simp
  have h₁ := key (P := P) (G := glueField P P' T) (-T) hf fun q hq => by
    rw [sub_neg_eq_add] at hq ⊢
    exact if_pos (by linarith [(abs_lt.1 hq).2])
  have h₂ := key (P := P') (G := glueField P P' T) T hf' fun q hq =>
    if_neg (by linarith [(abs_lt.1 hq).1])
  rw [neg_neg] at h₁
  rw [gluedBorder, gluedBorder, ← h₁, ← h₂]
  exact transport_append _ _ _ _

/-- Where a field is a rotation that is constant in time it shifts a diagonal potential. -/
theorem changePotential_of_rotation {φ e : Fin d → ℝ} {p : ℝ × ℝ} (hp : p ∈ strip)
    (h : P =ᶠ[𝓝 p] fun q => TR.endRotation (-φ) q.1) (hS : S p = diagI e) :
    changePotential P S p = diagI (e + φ) := by
  have hd := fderivWithin_endRotation (-φ) hp
  have hc : ∀ e, TR.endRotation (-φ) p.1 * diagI e = diagI e * TR.endRotation (-φ) p.1 := fun e =>
    ContinuousLinearMap.ext fun v => endRotation_diagI (-φ) e p.1 v
  rw [changePotential, dbarField, (h.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h.self_of_nhds,
    h.self_of_nhds, hS, hd.1, hd.2, mul_zero, add_zero]
  change (TR.endRotation (-φ) p.1 * diagI e - TR.endRotation (-φ) p.1 * diagI (-φ)) * _ = _
  rw [hc, hc, ← sub_mul, mul_assoc, Ring.mul_inverse_cancel _ (isUnit_endRotation _ _), mul_one,
    diagI_neg, sub_neg_eq_add, diagI_add]

/-- **Gluing multiplies the signs of turn fields.** -/
theorem IsTurnSign.eq_mul (hs : IsSignSystem sgn) (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (hmn : ∑ k, m k = ∑ k, n k) (hnr : ∑ k, n k = ∑ k, r k) {η η₁ η₂ : ℤˣ}
    (hη : IsTurnSign sgn m r a c η) (h₁ : IsTurnSign sgn m n a b η₁)
    (h₂ : IsTurnSign sgn n r b c η₂) : η = η₁ * η₂ := by
  obtain ⟨P, R₁, hP, hPR⟩ := exists_isTurnField hmn
  obtain ⟨P', R₂, hP', hPR'⟩ := exists_isTurnField hnr
  obtain ⟨S, hS, hSR⟩ := exists_static_potential a b
  obtain ⟨S', hS', hSR'⟩ := exists_static_potential b c
  obtain ⟨f, ρ, hf, hfw⟩ := exists_framing_windowed ((stripModel d).realises a b S ha hb hS)
    ((stripModel d).isFredholm a b S ha hb hS)
  obtain ⟨f', ρ', hf', hfw'⟩ := exists_framing_windowed ((stripModel d).realises b c S' hb hc hS')
    ((stripModel d).isFredholm b c S' hb hc hS')
  set R := max (max R₁ R₂) 1 with hRdef
  have hR₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR₂ : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR : ∀ s, ∀ t ≥ R, P (s, t) = TR.endRotation (-halfSpeed (n + n)) s ∧
      P' (s, -t) = TR.endRotation (-halfSpeed (n + n)) s := fun s t ht =>
    ⟨(hPR s t).2 (hR₁.trans ht), (hPR' s (-t)).1 (neg_le_neg (hR₂.trans ht))⟩
  have hRc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R + 1,
      changePotential P S (s, t) = diagI (b + halfSpeed (n + n)) ∧
        changePotential P' S' (s, -t) = diagI (b + halfSpeed (n + n)) := fun s hsI t ht => by
    refine ⟨changePotential_of_rotation ⟨hsI, mem_univ _⟩ ?_ ((hSR s t).2 (by linarith)),
      changePotential_of_rotation ⟨hsI, mem_univ _⟩ ?_ ((hSR' s (-t)).1 (by linarith))⟩
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show R < (s, t).2 by show R < t; linarith))] with q hq
      exact (hR q.1 q.2 (le_of_lt hq)).1
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show (s, -t).2 < -R by show -t < -R; linarith))] with q hq
      have := (hR q.1 (-q.2) (by linarith [show q.2 < -R from hq])).2
      rwa [neg_neg] at this
  obtain ⟨T₁, hT₁⟩ := hs.glue a b c ha hb hc 1 S S' f f' hS hSR hS' hSR' hf hf'
  obtain ⟨T₂, hT₂⟩ := isSignSystem_glue hs (isGeneric_turn ha m) (isGeneric_turn hb n)
    (isGeneric_turn hc r) (hP.isPotential hS) (hP'.isPotential hS') hRc
    (hP.isModelFraming ha hb hS hf) (hP'.isModelFraming hb hc hS' hf')
  set T := max (max T₁ T₂) (max (|R| + 1) (max ρ ρ'))
  have hTR : |R| < T := (lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨hg, e⟩ := hT₁ T ((le_max_left _ _).trans (le_max_left _ _))
  have e' := (hT₂ T ((le_max_right _ _).trans (le_max_left _ _))).2
  have key := hη _ (isTurnField_glue hP hP' hR hTR) _ _ (hS.glue hSR hS' hSR'
    (by rw [abs_one]; exact (hR1.trans (le_abs_self R)).trans_lt hTR)) hg
  have hl : ∀ (P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d),
      (moveBorder P f).m = f.m ∧ (moveBorder P f).n = f.n := fun _ ⟨_, _, _, _, _⟩ => ⟨rfl, rfl⟩
  rw [changePotential_glueField hR hTR, moveBorder_gluedBorder hfw hfw'
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)), e', e,
    h₁ P hP S f hS hf, h₂ P' hP' S' f' hS' hf', (hl P f).1, (hl P' f').1, (hl P' f').2] at key
  refine Units.ext (mul_right_cancel₀ (b := (-1) ^ (f.m * (f'.m + f'.n)) *
    (sgn a b S f * sgn b c S' f')) ?_ (by push_cast; linear_combination -key))
  rcases (hs.isModelSign _ _ ha hb).eq_one_or S f hS hf with h | h <;>
    rcases (hs.isModelSign _ _ hb hc).eq_one_or S' f' hS' hf' with h' | h' <;> simp [h, h']

end Glue

/-- The sign of turn fields is unique. -/
theorem IsTurnSign.unique (hs : IsModelSigns sgn) (ha : IsGeneric a) (hb : IsGeneric b)
    (hmn : ∑ k, m k = ∑ k, n k) {η η' : ℤˣ} (h : IsTurnSign sgn m n a b η)
    (h' : IsTurnSign sgn m n a b η') : η = η' := by
  obtain ⟨P, -, hP, -⟩ := exists_isTurnField hmn
  obtain ⟨S, hS, -⟩ := exists_static_potential a b
  obtain ⟨f, hf⟩ : ∃ f : StripBorder d, IsModelFraming f S :=
    (realisation d).exists_framing ((stripModel d).realises _ _ _ ha hb hS)
      ((stripModel d).isFredholm _ _ _ ha hb hS)
  refine Units.ext (mul_right_cancel₀ ?_ ((h P hP S f hS hf).symm.trans (h' P hP S f hS hf)))
  rcases (hs _ _ ha hb).eq_one_or S f hS hf with e | e <;> simp [e]

/-- The signs of turn fields that follow each other multiply. -/
theorem IsTurnSign.comp (hs : IsModelSigns sgn) (ha : IsGeneric a) (hb : IsGeneric b)
    (hmn : ∑ k, m k = ∑ k, n k) (hmn' : ∑ k, m' k = ∑ k, n' k) {η η' : ℤˣ}
    (h : IsTurnSign sgn m n a b η)
    (h' : IsTurnSign sgn m' n' (a + halfSpeed (m + m)) (b + halfSpeed (n + n)) η') :
    IsTurnSign sgn (m' + m) (n' + n) a b (η' * η) := by
  obtain ⟨P, -, hP, -⟩ := exists_isTurnField hmn
  obtain ⟨P', -, hP', -⟩ := exists_isTurnField hmn'
  intro Q hQ S f hS hf
  have e : ∀ (a : Fin d → ℝ) (m m' : Fin d → ℤ), a + halfSpeed (m' + m + (m' + m)) =
      a + halfSpeed (m + m) + halfSpeed (m' + m') := fun a m m' => by
    rw [add_add_add_comm, add_comm (m' + m'), halfSpeed_add, add_assoc]
  have ha' := isGeneric_turn ha m
  have hb' := isGeneric_turn hb n
  have hS' := hP.isPotential hS
  have hf' := hP.isModelFraming ha hb hS hf
  have hf₂ := hP'.isModelFraming ha' hb' hS' hf'
  rw [sgn_turnField_eq hs ha hb (hP.mul hP') hQ hS hf, ← moveBorder_mul hf hP.isUnit hP'.isUnit, e,
    e, (hs _ _ (isGeneric_turn ha' m') (isGeneric_turn hb' n')).congr (isGeneric_turn ha' m')
      (isGeneric_turn hb' n') (hP'.isPotential hS')
      (fun p hp => (changePotential_mul hP hP' hp).symm) hf₂, h' P' hP' _ _ hS' hf',
    h P hP S f hS hf, Units.val_mul, mul_assoc]

/-- Orientations invariant under turns are kept by the turn fields that are constant in time. -/
theorem isTurnSign_one (hs : IsModelSigns sgn) (hall : IsTurnInvariant sgn) (ha : IsGeneric a)
    (hb : IsGeneric b) (m : Fin d → ℤ) : IsTurnSign sgn m m a b 1 := by
  intro P hP S f hS hf
  set φ := halfSpeed (m + m)
  have hi : ∀ s : ℝ, Ring.inverse (TR.endRotation (-φ) s) = TR.endRotation φ s := fun s => by
    rw [← mul_one (Ring.inverse _), Ring.inverse_mul_eq_iff_eq_mul _ _ _ (isUnit_endRotation _ s)]
    exact ContinuousLinearMap.ext fun v => (endRotation_neg_comp φ s v).symm
  have e : EqOn (changePotential (fun p => TR.endRotation (-φ) p.1) S) (rotatePotential φ S)
      strip := fun p hp => by
    have hd := fderivWithin_endRotation (-φ) hp
    rw [changePotential, dbarField, hd.1, hd.2, mul_zero, add_zero, hi]
    refine ContinuousLinearMap.ext fun v => ?_
    show TR.endRotation (-φ) p.1 (S p (TR.endRotation φ p.1 v)) -
      TR.endRotation (-φ) p.1 (diagI (-φ) (TR.endRotation φ p.1 v)) = TR.endRotation (-φ) p.1
        (S p (TR.endRotation φ p.1 v)) + diagI φ v
    rw [endRotation_diagI, endRotation_neg_comp, diagI_neg, neg_apply, sub_neg_eq_add]
  have eb : moveBorder (fun p => TR.endRotation (-φ) p.1) f =
      f.transport (rotateSection φ) (rotateSection (-φ)) := by
    refine congrArg (f.transport (rotateSection φ)) (funext fun u => funext fun p => ?_)
    show Ring.inverse (TR.endRotation (-φ) p.1) (u p) = TR.endRotation (- -φ) p.1 (u p)
    rw [hi, neg_neg]
  rw [sgn_turnField_eq hs ha hb (isTurnField_rotation m) hP hS hf, eb,
    (hs _ _ (isGeneric_turn ha m) (isGeneric_turn hb m)).congr (isGeneric_turn ha m)
      (isGeneric_turn hb m) (isPotential_rotate hS φ) e
      (isModelFraming_rotate ha hb hS hf (halfSpeed_half _)), hall a b ha hb S f m hS hf]
  simp

/-- **The signs of turn fields are a character.**  For orientations invariant under turns they
depend on the difference of the numbers of turns only, and multiplicatively. -/
theorem exists_turnCharacter (hs : IsSignSystem sgn) (hall : IsTurnInvariant sgn) :
    ∃ δ : AddChar (Fin d → ℤ) ℤˣ, ∀ m n a b, IsGeneric a → IsGeneric b →
      ∑ k, m k = ∑ k, n k → IsTurnSign sgn m n a b (δ (n - m)) := by
  have hM := hs.isModelSign
  have ho : IsGeneric fun _ : Fin d => Real.pi / 2 := isGeneric_halfPi
  -- the difference is made of sum zero by turns of the first coordinate
  let z : (Fin d → ℤ) → Fin d → ℤ := fun l => l - (∑ k, l k) • unitTurn d
  have hz : ∀ l, ∑ k, (0 : Fin d → ℤ) k = ∑ k, z l k := fun l => by
    rcases d.eq_zero_or_pos with rfl | hd
    · rfl
    · have := NeZero.mk hd.ne'
      simp [z, ← Finset.mul_sum, sum_unitTurn]
  have hz0 : ∀ l, ∑ k, l k = 0 → z l = l := fun l hl => by simp only [z, hl, zero_smul, sub_zero]
  have hzadd : ∀ l l', z (l' + l) = z l' + z l := fun l l' => by
    simp only [z, Pi.add_apply, Finset.sum_add_distrib, add_smul]
    abel
  choose θ hθ using fun l => exists_isTurnSign hM ho ho (hz l)
  -- the signs do not depend on the ends
  have hend : ∀ l a b, IsGeneric a → IsGeneric b → IsTurnSign sgn 0 (z l) a b (θ l) :=
    fun l a b ha hb => by
      obtain ⟨ε, hε⟩ := exists_isTurnSign hM ha hb (hz l)
      obtain ⟨ε', hε'⟩ := exists_isTurnSign hM ho hb (hz l)
      have e₁ := hε'.eq_mul hs ho ha hb rfl (hz l) (isTurnSign_one hM hall ho ha 0) hε
      have e₂ := hε'.eq_mul hs ho ho hb (hz l) rfl (hθ l) (isTurnSign_one hM hall ho hb _)
      rw [one_mul] at e₁
      rw [mul_one] at e₂
      rwa [← e₂, e₁]
  have hmul : ∀ l l', θ (l' + l) = θ l' * θ l := fun l l' => by
    have h := (hθ l).comp hM ho ho (hz l) (hz l') (hend l' _ _ (isGeneric_turn ho 0)
      (isGeneric_turn ho _))
    rw [add_zero, ← hzadd] at h
    exact (hθ _).unique hM ho ho (hz _) h
  refine ⟨⟨θ, ?_, fun l l' => hmul l' l⟩, fun m n a b ha hb hmn => ?_⟩
  · have := hmul 0 0
    rwa [add_zero, left_eq_mul] at this
  · have hl : ∑ k, (n - m) k = 0 := by simp [hmn]
    have h := (hend (n - m) a b ha hb).comp hM ha hb (hz _) rfl
      (isTurnSign_one hM hall (isGeneric_turn ha 0) (isGeneric_turn hb _) m)
    rwa [hz0 _ hl, add_zero, add_sub_cancel, one_mul] at h

end Signs

end Links5
