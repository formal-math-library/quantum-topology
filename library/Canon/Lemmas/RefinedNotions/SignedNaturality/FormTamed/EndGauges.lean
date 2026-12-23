/-
Gauges at the ends of the strip for paths of structures that forms tame.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Operator
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.StructureLifts
import Canon.Lemmas.RefinedNotions.SignedNaturality.StructureLifts.CrossingTurns

/-!
# Gauges at the ends of the strip

At an end of the strip a path of complex structures is given that forms tame for which the real
vectors and their rotations are isotropic.  Maps at the crossing turn them to structures that the
standard form tames, and these are scaled to `i`.  The gauges of the scaled structures carry `i` to
them and fix the real vectors on the edges.

## Main definitions

* `RefinedNotions.SignedNaturality.IsFormTamedEnd`: structures at an end that a form tames.
* `RefinedNotions.SignedNaturality.IsEndTurn`: the maps at the crossing.
* `RefinedNotions.SignedNaturality.scaledGauge`: the gauges.
* `RefinedNotions.SignedNaturality.endLift`: the fields that carry `i` to the structures.

## Main results

* `RefinedNotions.SignedNaturality.exists_isEndTurn`: the maps exist.
* `RefinedNotions.SignedNaturality.IsEndTurn.isEdgePath`: the fields.
-/

open scoped ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ}

/-- One alternating form tames the structures, turned by the rotations of speeds `θ`. -/
def IsFormTamedEnd (θ : Fin d → ℝ) (K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, (∀ v, β v v = 0) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ v ≠ 0,
      0 < β v ((TR.endRotation θ s * K s * TR.endRotation θ (-s)) v)) ∧
    IsIsotropicReal β ∧ IsIsotropicReal (β.bilinearComp (TR.endRotation θ 1) (TR.endRotation θ 1))

/-- The standard form does not change under rotations. -/
theorem standardForm_endRotation (θ : Fin d → ℝ) (s : ℝ) :
    (standardForm d).bilinearComp (TR.endRotation θ s) (TR.endRotation θ s) = standardForm d := by
  ext v w
  rw [ContinuousLinearMap.bilinearComp_apply, standardForm_apply, standardForm_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [TR.endRotation_apply, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im]
  simp
  linear_combination ((v k).re * (w k).im - (v k).im * (w k).re) * Real.cos_sq_add_sin_sq (θ k * s)

/-- The real vectors are isotropic for the standard form. -/
theorem isIsotropicReal_standardForm (d : ℕ) : IsIsotropicReal (standardForm d) := fun v w hv hw =>
  (standardForm_apply v w).trans (Finset.sum_eq_zero fun k _ => by simp [hv k, hw k])

/-- The map `A`, turned by the rotations at the time `s`. -/
def turnedMap (θ : Fin d → ℝ) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (s : ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  TR.endRotation θ (-s) * A * TR.endRotation θ s

/-- It is invertible with the map. -/
theorem isUnit_turnedMap {θ : Fin d → ℝ} {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A)
    (s : ℝ) : IsUnit (turnedMap θ A s) :=
  ((isUnit_endRotation θ _).mul hA).mul (isUnit_endRotation θ s)

/-- The rotations back are inverse to the rotations. -/
theorem endRotation_neg_mul (θ : Fin d → ℝ) (s : ℝ) :
    TR.endRotation θ (-s) * TR.endRotation θ s = 1 ∧
      TR.endRotation θ s * TR.endRotation θ (-s) = 1 :=
  ⟨ContinuousLinearMap.ext fun v => TR.endRotation_neg_apply θ s v,
    ContinuousLinearMap.ext fun v => by simpa using TR.endRotation_neg_apply θ (-s) v⟩

/-- The structure `K`, conjugated by a turned map, is the turned conjugate of the turned `K`. -/
theorem turnedMap_conj {θ : Fin d → ℝ} {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A)
    (K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (s : ℝ) :
    turnedMap θ A s * K * Ring.inverse (turnedMap θ A s) = turnedMap θ
      (A * (TR.endRotation θ s * K * TR.endRotation θ (-s)) * Ring.inverse A) s := by
  obtain ⟨h₁, h₂⟩ := endRotation_neg_mul θ s
  have e : Ring.inverse (turnedMap θ A s) = turnedMap θ (Ring.inverse A) s := by
    refine (left_inv_eq_right_inv (a := turnedMap θ A s) ?_
      (Ring.mul_inverse_cancel _ (isUnit_turnedMap hA s))).symm
    calc _ = TR.endRotation θ (-s) * (Ring.inverse A *
          (TR.endRotation θ s * TR.endRotation θ (-s)) * A) * TR.endRotation θ s := by
            simp only [turnedMap, mul_assoc]
      _ = 1 := by rw [h₂, mul_one, Ring.inverse_mul_cancel _ hA, mul_one, h₁]
  rw [e]
  simp only [turnedMap, mul_assoc]

/-- A structure that the standard form tames is tamed after a rotation. -/
theorem isTamedBy_turnedMap {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsTamedBy (standardForm d) A)
    (θ : Fin d → ℝ) (s : ℝ) : IsTamedBy (standardForm d) (turnedMap θ A s) := by
  have := h.conj (isUnit_endRotation θ s) (TR.endRotation_smul_I θ s)
  rwa [standardForm_endRotation, inverse_endRotation] at this

section Family

variable {J : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The gauges of the structures `J s`, scaled to `i` by the parameter `μ`, at `(μ, s)`. -/
def scaledGauge (J : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Gauge.familyGauge (fun p : ℝ × ℝ × ℝ => Scaling.scaleToI p.1 (J p.2.1)) (q.1, q.2, 0)

/-- The scaled structures are a tamed family. -/
theorem isTamedFamily_scaled (hJ : ∀ s ∈ Icc (0 : ℝ) 1, IsTamedBy (standardForm d) (J s)) :
    Gauge.IsTamedFamily fun p : ℝ × ℝ × ℝ => Scaling.scaleToI p.1 (J p.2.1) where
  sq τ hτ s hs _ v := DFunLike.congr_fun ((hJ s hs).scale hτ).sq v
  start s _ _ v := by rw [Scaling.scaleToI_zero]; rfl
  tamed τ hτ s hs _ := ⟨standardForm d, fun v hv => ⟨(isTamingForm_standardForm d).pos v hv,
    ((hJ s hs).scale hτ).pos v hv⟩, fun _ => isIsotropicReal_standardForm d⟩

/-- The gauges are invertible and carry `i` to the scaled structures. -/
theorem scaledGauge_spec (hJ : ∀ s ∈ Icc (0 : ℝ) 1, IsTamedBy (standardForm d) (J s)) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : IsUnit (scaledGauge J q) ∧
      Scaling.scaleToI q.1 (J q.2) * scaledGauge J q = scaledGauge J q * Gauge.mulI d :=
  ⟨(isTamedFamily_scaled hJ).isUnit_familyGauge hq.1 hq.2 0, ContinuousLinearMap.ext fun v =>
    ((isTamedFamily_scaled hJ).familyGauge_I hq.1 hq.2 0 v).symm⟩

/-- They are one at the beginning. -/
theorem scaledGauge_zero (hJ : ∀ s ∈ Icc (0 : ℝ) 1, IsTamedBy (standardForm d) (J s)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : scaledGauge J (0, s) = 1 :=
  (isTamedFamily_scaled hJ).familyGauge_start hs 0

/-- They fix the real vectors on the edges. -/
theorem scaledGauge_real (hJ : ∀ s ∈ Icc (0 : ℝ) 1, IsTamedBy (standardForm d) (J s)) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {v : Fin d → ℂ} (hv : v ∈ realVectors d) :
    scaledGauge J (μ, 0) v = v ∧ scaledGauge J (μ, 1) v = v := by
  simpa only [scaledGauge] using (isTamedFamily_scaled hJ).familyGauge_real hμ 0 hv

/-- For `i` they are one. -/
theorem scaledGauge_eq_one (hJ : ∀ s ∈ Icc (0 : ℝ) 1, J s = Gauge.mulI d) {q : ℝ × ℝ}
    (hq : q.2 ∈ Icc (0 : ℝ) 1) : scaledGauge J q = 1 := by
  have e : ∀ (μ : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, Scaling.scaleToI μ (J s) = Gauge.mulI d :=
    fun μ s hs => by rw [hJ s hs]; exact Scaling.scaleToI_mulI μ
  simp only [scaledGauge, Gauge.familyGauge, Gauge.triple, Gauge.tripleMap, Gauge.edgePoint,
    e _ _ hq, e _ _ (left_mem_Icc.2 zero_le_one), e _ _ (right_mem_Icc.2 zero_le_one),
    Gauge.interiorMap_mulI, Gauge.correction_mulI, mul_one]

/-- They are smooth with the structures. -/
theorem contDiffOn_scaledGauge (hJ : ∀ s ∈ Icc (0 : ℝ) 1, IsTamedBy (standardForm d) (J s))
    (hs : ContDiffOn ℝ ∞ J (Icc 0 1)) :
    ContDiffOn ℝ ∞ (scaledGauge J) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have h : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Scaling.scaleToI p.1 (J p.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun q hq => by
    have h := (hJ q.2.1 hq.2.1).isUnit hq.1
    have hc : ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => J p.2.1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q :=
      ContDiffWithinAt.comp (g := J) (f := fun p : ℝ × ℝ × ℝ => p.2.1) q (hs _ hq.2.1)
        (contDiff_fst.comp contDiff_snd).contDiffWithinAt fun p hp => hp.2.1
    exact ContDiffAt.comp_contDiffWithinAt
      (g := fun p : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI p.1 p.2)
      (f := fun p : ℝ × ℝ × ℝ => (p.1, J p.2.1)) q (Scaling.contDiffAt_scaleToI h.1 h.2)
      (contDiffWithinAt_fst.prodMk hc)
  exact ContDiffOn.comp (g := Gauge.familyGauge fun p : ℝ × ℝ × ℝ => Scaling.scaleToI p.1 (J p.2.1))
    (f := fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ)))
    (Gauge.contDiffOn_familyGauge (isTamedFamily_scaled hJ) h)
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
    fun q hq => ⟨hq.1, hq.2, mem_univ _⟩

/-- They depend continuously on a parameter with the structures. -/
theorem continuousOn_scaledGauge {J : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {A : Set ℝ}
    (hJ : ∀ a ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, IsTamedBy (standardForm d) (J a s))
    (hc : ContinuousOn (fun q : ℝ × ℝ => J q.1 q.2) (A ×ˢ Icc 0 1)) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => scaledGauge (J q.1) q.2)
      (A ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have key : ∀ (m e : ℝ × ℝ → ℝ), Continuous m → Continuous e →
      MapsTo m (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) →
      MapsTo e (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Scaling.scaleToI (m q.2) (J q.1 (e q.2)))
        (A ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := fun m e hm he hm' he' q hq => by
    have h := (hJ q.1 hq.1 _ (he' hq.2)).isUnit (hm' hq.2)
    exact (Scaling.contDiffAt_scaleToI h.1 h.2 (n := 0)).continuousAt.comp_continuousWithinAt
      (f := fun q : ℝ × (ℝ × ℝ) => (m q.2, J q.1 (e q.2)))
      ((hm.comp continuous_snd).continuousWithinAt.prodMk
        ((hc (q.1, e q.2) ⟨hq.1, he' hq.2⟩).comp (f := fun q : ℝ × (ℝ × ℝ) => (q.1, e q.2))
          (continuous_fst.prodMk (he.comp continuous_snd)).continuousWithinAt
          fun p hp => ⟨hp.1, he' hp.2⟩))
  have h₀ := key (fun p => p.1 * Gauge.cutoff₀ p.2) (fun _ => 0)
    (continuous_fst.mul ((Gauge.contDiff_cutoff₀ (n := 0)).continuous.comp continuous_snd))
    continuous_const (fun p hp => (Gauge.mul_cutoff_mem hp.1 p.2).1) fun _ _ => h0
  have h₁ := key (fun p => p.1 * Gauge.cutoff₁ p.2) (fun _ => 1)
    (continuous_fst.mul ((Gauge.contDiff_cutoff₁ (n := 0)).continuous.comp continuous_snd))
    continuous_const (fun p hp => (Gauge.mul_cutoff_mem hp.1 p.2).2) fun _ _ => h1
  have h₂ := key (fun p => p.1) (fun p => p.2) continuous_fst continuous_snd (fun p hp => hp.1)
    fun p hp => hp.2
  intro q hq
  have hF := isTamedFamily_scaled (hJ q.1 hq.1)
  have hu₀ := hF.isUnit_interior (Gauge.mul_cutoff_mem hq.2.1 q.2.2).1 h0 0
  have hu₁ := hF.isUnit_interior (Gauge.mul_cutoff_mem hq.2.1 q.2.2).2 h1 0
  exact (Gauge.contDiffAt_tripleMap (n := 0) (a := (Scaling.scaleToI q.2.1 (J q.1 q.2.2),
    Scaling.scaleToI (q.2.1 * Gauge.cutoff₀ q.2.2) (J q.1 0),
    Scaling.scaleToI (q.2.1 * Gauge.cutoff₁ q.2.2) (J q.1 1))) hu₀
      hu₁).continuousAt.comp_continuousWithinAt (f := fun q : ℝ × (ℝ × ℝ) =>
        (Scaling.scaleToI q.2.1 (J q.1 q.2.2),
          Scaling.scaleToI (q.2.1 * Gauge.cutoff₀ q.2.2) (J q.1 0),
          Scaling.scaleToI (q.2.1 * Gauge.cutoff₁ q.2.2) (J q.1 1)))
      ((h₂ q hq).prodMk ((h₀ q hq).prodMk (h₁ q hq)))

end Family

/-- Maps `U a` that turn the structures `k a` at an end, which forms tame, to structures that the
standard form tames. -/
structure IsEndTurn (θ : Fin d → ℝ) (k : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (U : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  continuousOn : ContinuousOn U (Icc 0 1)
  zero : U 0 = 1
  one : (∀ s ∈ Icc (0 : ℝ) 1, k 1 s = Gauge.mulI d) → U 1 = 1
  isUnit : ∀ a ∈ Icc (0 : ℝ) 1, IsUnit (U a)
  real : ∀ a ∈ Icc (0 : ℝ) 1, ∀ v, U a v - v ∈ realVectors d
  rotated : ∀ a ∈ Icc (0 : ℝ) 1, ∀ v ∈ realVectors d,
    U a (TR.endRotation θ 1 v) = TR.endRotation θ 1 v
  tamed : ∀ a ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, IsTamedBy (standardForm d)
    (U a * (TR.endRotation θ s * k a s * TR.endRotation θ (-s)) * Ring.inverse (U a))

section Ends

variable {θ : Fin d → ℝ} {k : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {U : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- They exist. -/
theorem exists_isEndTurn (hθ : IsGeneric θ)
    (hkc : ContinuousOn (fun q : ℝ × ℝ => k q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hk : ∀ a ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, k a s * k a s = -1)
    (hk₀ : ∀ s ∈ Icc (0 : ℝ) 1, k 0 s = Gauge.mulI d)
    (hform : ∀ a ∈ Icc (0 : ℝ) 1, IsFormTamedEnd θ (k a)) : ∃ U, IsEndTurn θ k U := by
  have hrot : ∀ s, TR.endRotation θ s * Gauge.mulI d * TR.endRotation θ (-s) = Gauge.mulI d :=
    fun s => by
      rw [show TR.endRotation θ s * Gauge.mulI d = Gauge.mulI d * TR.endRotation θ s from
        ContinuousLinearMap.ext fun v => TR.endRotation_smul_I θ s v, mul_assoc,
        (endRotation_neg_mul θ s).2, mul_one]
  have hr : Continuous (TR.endRotation θ) := (TR.contDiff_endRotation θ (n := 0)).continuous
  obtain ⟨U, hUc, hU0, hU1, hU⟩ := exists_crossingTurn hθ
    (κ := fun a s => TR.endRotation θ s * k a s * TR.endRotation θ (-s))
    (((hr.comp continuous_snd).continuousOn.mul hkc).mul
      (hr.comp (continuous_neg.comp continuous_snd)).continuousOn)
    (fun a ha s hs => by
      calc _ = TR.endRotation θ s * (k a s * (TR.endRotation θ (-s) * TR.endRotation θ s) * k a s) *
            TR.endRotation θ (-s) := by simp only [mul_assoc]
        _ = -1 := by
          rw [(endRotation_neg_mul θ s).1, mul_one, hk a ha s hs]
          exact ContinuousLinearMap.ext fun v => (map_neg (TR.endRotation θ s) _).trans
            (congrArg Neg.neg (DFunLike.congr_fun (endRotation_neg_mul θ s).2 v)))
    (fun s hs => by rw [hk₀ s hs, hrot]) fun a ha => hform a ha
  exact ⟨U, hUc, hU0, fun h => hU1 fun s hs => by rw [h s hs, hrot], fun a ha => (hU a ha).1,
    fun a ha => (hU a ha).2.1, fun a ha => (hU a ha).2.2.1, fun a ha => (hU a ha).2.2.2⟩

variable (h : IsEndTurn θ k U) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)

/-- The structures `K s`, carried by the turned map `A`. -/
def endStructure (θ : Fin d → ℝ) (K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (s : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  turnedMap θ A s * K s * Ring.inverse (turnedMap θ A s)

include h ha

/-- They are tamed by the standard form. -/
theorem IsEndTurn.isTamedBy {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsTamedBy (standardForm d) (endStructure θ (k a) (U a) s) := by
  rw [endStructure, turnedMap_conj (h.isUnit a ha)]
  exact isTamedBy_turnedMap (h.tamed a ha s hs) θ s

/-- They are a tamed end. -/
theorem IsEndTurn.isTamedEnd : IsTamedEnd θ (endStructure θ (k a) (U a)) := by
  refine ⟨standardForm d, fun s hs => ?_, isIsotropicReal_standardForm d, ?_⟩
  · have e : TR.endRotation θ s * endStructure θ (k a) (U a) s * TR.endRotation θ (-s) =
        U a * (TR.endRotation θ s * k a s * TR.endRotation θ (-s)) * Ring.inverse (U a) := by
      rw [endStructure, turnedMap_conj (h.isUnit a ha), turnedMap]
      obtain ⟨-, h₂⟩ := endRotation_neg_mul θ s
      rw [mul_assoc, mul_assoc, h₂, mul_one, ← mul_assoc, h₂, one_mul]
    exact e ▸ h.tamed a ha s hs
  · rw [standardForm_endRotation]
    exact isIsotropicReal_standardForm d

/-- At the first edge the map is positive with the structure. -/
theorem IsEndTurn.pos {v : Fin d → ℂ} (hv : v ∈ realVectors d) (hv₀ : v ≠ 0) :
    0 < standardForm d (U a v) (k a 0 v) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hi : ∀ w, Ring.inverse (U a) (U a w) = w :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (h.isUnit a ha))
  have hU : ∀ w ∈ realVectors d, U a w ∈ realVectors d := fun w hw k => by
    have := h.real a ha w k
    rwa [Pi.sub_apply, Complex.sub_im, hw k, sub_zero] at this
  have := (h.tamed a ha 0 h0).pos (U a v) fun e => hv₀ (by rw [← hi v, e, map_zero])
  have e : (U a * (TR.endRotation θ 0 * k a 0 * TR.endRotation θ (-0)) * Ring.inverse (U a))
      (U a v) = k a 0 v + (U a (k a 0 v) - k a 0 v) := by
    rw [neg_zero, TR.endRotation_zero, one_mul, mul_one, add_sub_cancel]
    exact congrArg (fun w => U a (k a 0 w)) (hi v)
  rwa [e, map_add, isIsotropicReal_standardForm d _ _ (hU v hv) (h.real a ha _), add_zero] at this

omit h ha

/-- The field at the end that carries `i` to the structures `k a`. -/
def endLift (θ : Fin d → ℝ) (k : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (U : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (a s : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (turnedMap θ (U a) s) * scaledGauge (endStructure θ (k a) (U a)) (1, s)

/-- The turned maps, their inverses and the structures that they carry are continuous. -/
theorem IsEndTurn.continuousOn_endStructure (h : IsEndTurn θ k U)
    (hkc : ContinuousOn (fun q : ℝ × ℝ => k q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    ContinuousOn (fun q : ℝ × ℝ => turnedMap θ (U q.1) q.2) (Icc 0 1 ×ˢ Icc 0 1) ∧
      ContinuousOn (fun q : ℝ × ℝ => Ring.inverse (turnedMap θ (U q.1) q.2))
        (Icc 0 1 ×ˢ Icc 0 1) ∧
      ContinuousOn (fun q : ℝ × ℝ => endStructure θ (k q.1) (U q.1) q.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hr : Continuous (TR.endRotation θ) := (TR.contDiff_endRotation θ (n := 0)).continuous
  have h₁ : ContinuousOn (fun q : ℝ × ℝ => turnedMap θ (U q.1) q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    ((hr.comp (continuous_neg.comp continuous_snd)).continuousOn.mul
      (h.continuousOn.comp continuous_fst.continuousOn fun q hq => hq.1)).mul
      (hr.comp continuous_snd).continuousOn
  have h₂ := continuousOn_inverse h₁ fun q hq => isUnit_turnedMap (h.isUnit q.1 hq.1) q.2
  exact ⟨h₁, h₂, (h₁.mul hkc).mul h₂⟩

/-- The turned maps and their inverses are smooth. -/
theorem contDiff_turnedMap {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A) :
    ContDiff ℝ ∞ (turnedMap θ A) ∧ ContDiff ℝ ∞ fun s => Ring.inverse (turnedMap θ A s) := by
  have h₁ : ContDiff ℝ ∞ (turnedMap θ A) := (((TR.contDiff_endRotation θ).comp contDiff_neg).mul
    contDiff_const).mul (TR.contDiff_endRotation θ)
  exact ⟨h₁, contDiffOn_univ.1 (contDiffOn_inverse h₁.contDiffOn fun s _ => isUnit_turnedMap hA s)⟩

/-- The structures carried by the turned maps are smooth. -/
theorem IsEndTurn.contDiffOn_endStructure (h : IsEndTurn θ k U) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hk : ContDiffOn ℝ ∞ (k a) (Icc 0 1)) :
    ContDiffOn ℝ ∞ (endStructure θ (k a) (U a)) (Icc 0 1) :=
  ((contDiff_turnedMap (h.isUnit a ha)).1.contDiffOn.mul hk).mul
    (contDiff_turnedMap (h.isUnit a ha)).2.contDiffOn

/-- **The fields at the end** are invertible and carry `i` to the structures. -/
theorem IsEndTurn.isEdgePath (h : IsEndTurn θ k U)
    (hkc : ContinuousOn (fun q : ℝ × ℝ => k q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hks : ∀ a ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (k a) (Icc 0 1)) :
    IsEdgePath (Icc 0 1) k (endLift θ k U) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨-, hinv, hstr⟩ := h.continuousOn_endStructure hkc
  have hJ := fun a (ha : a ∈ Icc (0 : ℝ) 1) s hs => h.isTamedBy ha (s := s) hs
  refine ⟨?_, fun a ha => ?_, fun a ha s hs => ?_, fun a ha s hs => ?_⟩
  · exact hinv.mul ((continuousOn_scaledGauge hJ hstr).comp
      (f := fun q : ℝ × ℝ => (q.1, ((1 : ℝ), q.2))) (by fun_prop) fun q hq => ⟨hq.1, h1, hq.2⟩)
  · exact (contDiff_turnedMap (h.isUnit a ha)).2.contDiffOn.mul ((contDiffOn_scaledGauge (hJ a ha)
      (h.contDiffOn_endStructure ha (hks a ha))).comp (f := fun s : ℝ => ((1 : ℝ), s))
        (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨h1, hs⟩)
  · exact (isUnit_turnedMap (h.isUnit a ha) s).ringInverse.mul
      (scaledGauge_spec (hJ a ha) ⟨h1, hs⟩).1
  · have e := (scaledGauge_spec (q := (1, s)) (hJ a ha) ⟨h1, hs⟩).2
    rw [Scaling.scaleToI_one (hJ a ha s hs).sq ((hJ a ha s hs).isUnit h1).1] at e
    have hu := isUnit_turnedMap (θ := θ) (h.isUnit a ha) s
    rw [endLift, mul_assoc, ← e, endStructure]
    simp only [← mul_assoc]
    rw [Ring.inverse_mul_cancel _ hu, one_mul]

/-- Their values at real vectors on the edges. -/
theorem IsEndTurn.endLift_real (h : IsEndTurn θ k U) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {v : Fin d → ℂ} (hv : v ∈ realVectors d) :
    endLift θ k U a 0 v = Ring.inverse (U a) v ∧ endLift θ k U a 1 v = v := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨e₀, e₁⟩ := scaledGauge_real (fun s hs => h.isTamedBy ha hs) h1 hv
  refine ⟨?_, ?_⟩
  · show Ring.inverse (turnedMap θ (U a) 0) (scaledGauge _ (1, 0) v) = _
    rw [e₀, turnedMap, neg_zero, TR.endRotation_zero, one_mul, mul_one]
  · show Ring.inverse (turnedMap θ (U a) 1) (scaledGauge _ (1, 1) v) = _
    have e : turnedMap θ (U a) 1 v = v := (congrArg (TR.endRotation θ (-1))
      (h.rotated a ha v hv)).trans (TR.endRotation_neg_apply θ 1 v)
    rw [e₁]
    conv_lhs => rw [← e]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (isUnit_turnedMap (h.isUnit a ha) 1)) v

/-- Where nothing moves, the structures are `i` and the fields are one. -/
theorem endLift_eq_one {a : ℝ} (hU : U a = 1) (hk : ∀ s ∈ Icc (0 : ℝ) 1, k a s = Gauge.mulI d) :
    (∀ q : ℝ × ℝ, q.2 ∈ Icc (0 : ℝ) 1 → scaledGauge (endStructure θ (k a) (U a)) q = 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, endLift θ k U a s = 1 := by
  have e : ∀ s, turnedMap θ (U a) s = 1 := fun s => by
    rw [hU, turnedMap, mul_one, (endRotation_neg_mul θ s).1]
  have hq : ∀ q : ℝ × ℝ, q.2 ∈ Icc (0 : ℝ) 1 → scaledGauge (endStructure θ (k a) (U a)) q = 1 :=
    fun q hq => scaledGauge_eq_one (fun s hs => by
      rw [endStructure, e, hk s hs, Ring.inverse_one, one_mul, mul_one]) hq
  exact ⟨hq, fun s hs => by rw [endLift, e, hq _ hs, Ring.inverse_one, one_mul]⟩

end Ends

end RefinedNotions.SignedNaturality
