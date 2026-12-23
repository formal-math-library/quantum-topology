/-
Orientations on the strip along paths of frames that do not move at the ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Coordinates.GaugeChange
import Canon.Lemmas.FloerApplications.Signs.Coordinates.ChangePath

/-!
# Paths of frames over a disc

Two frames along the edges of a disc agree at its ends, and a path of changes of the strip, which is
one at late times, leads from the one to the other.  Then the orientation of the operator is the
same in both.

## Main definitions

* `RefinedNotions.SignedNaturality.IsEqualAtEnds`: two framed pairs of tori agree at the ends.

## Main results

* `RefinedNotions.SignedNaturality.orientationSign_eq_of_path`: equal orientations.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r : StripRep d X} {F F' : FramedTori (d := d) Tα Tβ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {L : ℝ × (ℝ × ℝ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T : ℝ}

/-- At the two ends the framed tori have the same frames and angles. -/
structure IsEqualAtEnds (F F' : FramedTori (d := d) Tα Tβ) (x y : X) : Prop where
  angle_left : F'.angle x = F.angle x
  angle_right : F'.angle y = F.angle y
  frame_left : F'.frameβ x = F.frameβ x
  frame_right : F'.frameβ y = F.frameβ y

/-- Along the two edges of `r` the field `M` changes the frames of `F` to those of `F'`. -/
structure IsDiscChange (F F' : FramedTori (d := d) Tα Tβ) (r : StripRep d X)
    (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  one : ∀ t w, F'.frameα (r.map (1, t)) w = F.frameα (r.map (1, t)) (M (1, t) w)
  zero : ∀ t w, F'.frameβ (r.map (0, t)) w = F.frameβ (r.map (0, t)) (M (0, t) w)

variable (hr : r.IsOver φ) (hc : IsEqualAtEnds F F' x y) (hL : IsChangePath L T)
  (he : IsDiscChange F F' r fun p => L (1, p))
include hr hc hL he

/-- A gauge followed by the change is a gauge for the changed frames. -/
theorem isGauge_mul (hG : IsGauge F r x y k G) :
    IsGauge F' r x y k fun p => G p * L (1, p) := by
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h := hL.isRealChange m1
  have hs : ∀ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (φ : Fin d → ℝ), ContDiffOn ℝ ∞
      (fun s => B.comp (TR.endRotation φ s)) (Icc 0 1) := fun B φ =>
    contDiffOn_const.mul (contDiffOn_rotation φ)
  refine ⟨hG.contDiffOn.clm_comp h.contDiffOn,
    fun p hp => ContinuousLinearMap.isUnit_iff_bijective.1 ((hG.isUnit hp).mul (h.isUnit p hp)),
    fun p hp w => ?_,
    fun t w => (hG.edge_zero t _).trans (he.zero t w).symm,
    fun t w => (hG.edge_one t _).trans (he.one t w).symm, ?_, ?_⟩
  · show r.frame p (G p (L (1, p) (Complex.I • w))) = Complex.I • r.frame p (G p (L (1, p) w))
    rw [commute_mulI_iff.1 (h.commute p hp), hG.map_smul_I p hp]
  · rw [hc.frame_left, hc.angle_left]
    refine EndLimit.convergesAtEnd ((IsGauge.endLimit_frameInChart_mul hr hG hr.2.2.2.2.2.1
      (hs _ _) hG.left).congr (T₀ := |T| + 1) fun p hp h => ?_)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
    show r.frameInChart x p * (G p * L (1, p)) = _
    rw [hL.late 1 m1 p hp (by linarith [le_abs_self T, neg_le_abs p.2]), mul_one]
  · rw [hc.frame_right, hc.angle_right]
    refine EndLimit.convergesAtEnd ((IsGauge.endLimit_frameInChart_mul hr hG hr.2.2.2.2.2.2
      (hs _ _) hG.right).congr (T₀ := |T| + 1) fun p hp h => ?_)
    simp only [Units.val_one, Int.cast_one, one_mul] at h
    show r.frameInChart y p * (G p * L (1, p)) = _
    rw [hL.late 1 m1 p hp (by linarith [le_abs_self T, le_abs_self p.2]), mul_one]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  (hs : ∀ a b, IsGeneric a → IsGeneric b → IsModelSign a b (sgn a b))
  (hF' : F'.ExtendsLocally)
include hs hF'

/-- **The orientation does not change along the path**, at the complex structure. -/
theorem gaugeSign_eq_of_path (hI : IsTamedPath Tα Tβ (complexPath d X)) (hG : IsGauge F r x y k G)
    {f : StripBorder d} (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d)
      (stripTargets d) (stripForms d)) :
    gaugeSign sgn F' r x y k (fun p => G p * L (1, p)) f = gaugeSign sgn F r x y k G f := by
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hG' := isGauge_mul hr hc hL he hG
  obtain ⟨hx, hy⟩ := mem_inter_of_isOver hr
  have gx := F'.isGeneric x hx
  have gy := isGeneric_shiftEnd k (F'.isGeneric y hy)
  have e : ∀ p ∈ strip, gaugeChange (fun p => G p * L (1, p)) G p * L (1, p) = 1 := fun p hp => by
    obtain ⟨g, hg⟩ := hG.isUnit hp
    obtain ⟨m, hm⟩ := hL.isUnit 1 m1 p hp
    simp only [gaugeChange, ← hg, ← hm, ← Units.val_mul, Ring.inverse_unit]
    simp
  refine (gaugeSign_eq_of_hasChangeSign hr hG' hG hI hF' hf ?_).symm
  have hP := hG.isPotential hr
  rw [← hc.angle_left, ← hc.angle_right] at hP ⊢
  have hch := isRealChange_gaugeChange hr hG' hG
  refine hL.hasChangeSign hch gx gy gx gy (hG'.isPotential hr) hP
    (intertwines_gaugeChange hr hG' hG) (hs _ _ gx gy) (hs _ _ gx gy) fun S S' g hS hS' hi hg => ?_
  have hSS : EqOn S' S strip := fun p hp => by
    have h := hi.eq p hp
    have h0 : dbarField (fun p => gaugeChange (fun p => G p * L (1, p)) G p * L (1, p)) p = 0 := by
      simp [dbarField, fderivWithin_congr e (e p hp)]
    rwa [h0, e p hp, mul_one, one_mul, zero_add, eq_comm] at h
  have e' : changeBorder (fun p => gaugeChange (fun p => G p * L (1, p)) G p * L (1, p))
      (fun p => Ring.inverse (gaugeChange (fun p => G p * L (1, p)) G p * L (1, p))) g = g := by
    rw [changeBorder_congr (G := fun _ => 1) (H := fun _ => 1) hg.1 hg.2.1 e fun p hp => by
      rw [e p hp, Ring.inverse_one]]
    exact transport_id g
  rw [e', one_mul]
  exact (hs _ _ gx gy).congr gx gy hS hSS hg

/-- **The orientation does not change along the path.** -/
theorem orientationSign_eq_of_path (hF : F.ExtendsLocally) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsTamedPath Tα Tβ J) (b : StripBorder d) :
    orientationSign sgn F' x y J r b = orientationSign sgn F x y J r b := by
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  obtain ⟨f, hf⟩ := hJ.complex.exists_framing hF hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaling hJ hF hr f b
  rw [orientationSign_eq hJ hF hr hs hG hf hσ, orientationSign_eq hJ hF' hr hs
    (isGauge_mul hr hc hL he hG) hf hσ, gaugeSign_eq_of_path hr hc hL he hs hF' hJ.complex hG hf]

end RefinedNotions.SignedNaturality

end
