/-
Frames along discs that are turned and stand still at early and at late times.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.EndFields

/-!
# Turned frames

A field on the strip that keeps the real vectors on the edges, and that at early and at late times
stands still in the rotated frames of the crossings, turns the frame of a representative of a class
of discs to that of another one.  Its inverse turns it back.

## Main definitions

* `RefinedNotions.SignedNaturality.IsFrameTurn`: such fields.

## Main results

* `RefinedNotions.SignedNaturality.IsFrameTurn.isOver`: the turned representative lies over the class.
* `RefinedNotions.SignedNaturality.IsFrameTurn.isGauge`: the gauge of the turned representative.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ}

/-- The field `N` is smooth and invertible on the strip, keeps the real vectors on the edges, and
beyond the time `R` stands still in the frames that are rotated with the speeds `θm` and `θp`. -/
structure IsFrameTurn (θm θp : Fin d → ℝ) (N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R : ℝ) :
    Prop where
  contDiffOn : ContDiffOn ℝ ∞ N strip
  isUnit : ∀ p ∈ strip, IsUnit (N p)
  image_real : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → N p '' realVectors d = realVectors d
  late : ∃ U U' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
    (t ≤ -R → N (s, t) = TR.endRotation θm (-s) * U * TR.endRotation θm s) ∧
      (R ≤ t → N (s, t) = TR.endRotation θp (-s) * U' * TR.endRotation θp s)

section Turn

variable {θm θp : Fin d → ℝ} {N S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R R' : ℝ}

/-- Beyond the time a turn does not depend on the time. -/
theorem IsFrameTurn.isStill (hN : IsFrameTurn θm θp N R) : IsStill N R := by
  obtain ⟨U, U', h⟩ := hN.late
  exact fun s hs t => ⟨fun ht => ((h s hs t).1 ht).trans ((h s hs _).1 le_rfl).symm,
    fun ht => ((h s hs t).2 ht).trans ((h s hs _).2 le_rfl).symm⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X} {k : ℤ}

/-- **The turned representative** lies over the class. -/
theorem IsFrameTurn.isOver (hN : IsFrameTurn (F.angle x) (shiftEnd k (F.angle y)) N R')
    (hrF : IsFramedRep F r x y k R) (hR : R ≤ R') (hr : r.IsOver φ) (hS : ContDiffOn ℝ ∞ S strip)
    (hSs : IsStatic (F.angle x) (shiftEnd k (F.angle y)) 1 S) : (withFrame r N S).IsOver φ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨U, U', hU⟩ := hN.late
  have hunit : ∀ z ∈ Tβ, IsUnit ((F.frameβ z).restrictScalars ℝ) := fun z hz =>
    ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β z hz)
  have hxy := mem_inter_of_isOver hr
  have hrot : ∀ (θ : Fin d → ℝ) s, TR.endRotation θ s * TR.endRotation θ (-s) = 1 := fun θ s =>
    ContinuousLinearMap.ext fun v => by simpa using TR.endRotation_neg_apply θ (-s) v
  have hzero : ∀ θ : Fin d → ℝ, TR.endRotation θ 0 = 1 := fun θ => by
    ext v k
    simp
  have e₁ : N (0, -R') = U := by
    simpa [hzero] using (hU 0 h0 _).1 le_rfl
  have e₂ : N (0, R') = U' := by
    simpa [hzero] using (hU 0 h0 _).2 le_rfl
  have hlate : ∀ (B V : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ) s,
      B * TR.endRotation θ s * (TR.endRotation θ (-s) * V * TR.endRotation θ s) =
        B * V * TR.endRotation θ s := fun B V θ s => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc B, hrot, mul_one]
  refine ⟨hr.1, fun p hp => ?_, ?_, hS, fun t => ⟨?_, ?_⟩,
    hasEnd_of_still (R := R') ((hunit x hxy.1.2).mul (e₁ ▸ hN.isUnit _ ⟨h0, mem_univ _⟩))
      (F.angle x) fun p hp ht => ?_,
    hasEnd_of_still (R := R') ((hunit y hxy.2.2).mul (e₂ ▸ hN.isUnit _ ⟨h0, mem_univ _⟩))
      (shiftEnd k (F.angle y)) fun p hp ht => ?_⟩
  · have h1 : r.frame p * r.coframe p = 1 := (hr.2.1 p hp).1
    have h2 : r.coframe p * r.frame p = 1 := (hr.2.1 p hp).2
    refine ⟨?_, ?_⟩
    · show r.frame p * N p * (Ring.inverse (N p) * r.coframe p) = 1
      rw [mul_assoc, ← mul_assoc (N p), Ring.mul_inverse_cancel _ (hN.isUnit p hp), one_mul, h1]
    · show Ring.inverse (N p) * r.coframe p * (r.frame p * N p) = 1
      rw [mul_assoc, ← mul_assoc (r.coframe p), h2, one_mul,
        Ring.inverse_mul_cancel _ (hN.isUnit p hp)]
  · exact hr.2.2.1.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, N a.1 a.2))
      (contDiffOn_fst.prodMk ((hN.contDiffOn.comp contDiffOn_fst fun a ha => ha.1).clm_apply
        contDiffOn_snd)).contMDiffOn fun a ha => ⟨ha.1, mem_univ _⟩
  · exact (image_comp (r.frame (1, t)) (N (1, t)) _).trans ((congrArg (r.frame (1, t) '' ·)
      (hN.image_real (1, t) ⟨h1, mem_univ _⟩ (.inr rfl))).trans (hr.2.2.2.2.1 t).1)
  · exact (image_comp (r.frame (0, t)) (N (0, t)) _).trans ((congrArg (r.frame (0, t) '' ·)
      (hN.image_real (0, t) ⟨h0, mem_univ _⟩ (.inl rfl))).trans (hr.2.2.2.2.1 t).2)
  · have ht' : p.2 ≤ -R' := by simp at ht; linarith
    obtain ⟨e1, e2⟩ := hrF.left p.1 hp.1 p.2 (ht'.trans (neg_le_neg hR))
    refine ⟨e1, ?_, (hSs p.1 p.2).1 (ht'.trans (neg_le_neg (hrF.one_le.trans hR)))⟩
    exact (congrArg₂ (· * ·) e2 ((hU p.1 hp.1 p.2).1 ht')).trans (hlate _ _ _ _)
  · have ht' : R' ≤ p.2 := by simpa using ht
    obtain ⟨e1, e2⟩ := hrF.right p.1 hp.1 p.2 (hR.trans ht')
    refine ⟨e1, ?_, (hSs p.1 p.2).2 ((hrF.one_le.trans hR).trans ht')⟩
    exact (congrArg₂ (· * ·) e2 ((hU p.1 hp.1 p.2).2 ht')).trans (hlate _ _ _ _)

/-- **The inverse turn** is a gauge of the turned representative. -/
theorem IsFrameTurn.isGauge {θm θp : Fin d → ℝ} (hN : IsFrameTurn θm θp N R')
    (hrF : IsFramedRep F r x y k R) :
    IsGauge F (withFrame r N S) x y k fun p => Ring.inverse (N p) := by
  have hG := hrF.isGauge
  have hc : ∀ p ∈ strip, (withFrame r N S).frame p * Ring.inverse (N p) = r.frame p :=
    fun p hp => by
      show r.frame p * N p * Ring.inverse (N p) = _
      rw [mul_assoc, Ring.mul_inverse_cancel _ (hN.isUnit p hp), mul_one]
  have hc' : ∀ p ∈ strip, ∀ v, (withFrame r N S).frame p (Ring.inverse (N p) v) = r.frame p v :=
    fun p hp => DFunLike.congr_fun (hc p hp)
  have hchart : ∀ z, ∀ p ∈ strip, ((withFrame r N S).frameInChart z p).comp (Ring.inverse (N p)) =
      (r.frameInChart z p).comp 1 := fun z p hp =>
    (mul_assoc (chartDeriv z (r.map p)) _ _).trans ((congrArg (_ * ·) (hc p hp)).trans
      (mul_one (r.frameInChart z p)).symm)
  refine ⟨contDiffOn_inverse hN.contDiffOn hN.isUnit, fun p hp =>
    ContinuousLinearMap.isUnit_iff_bijective.1 (hN.isUnit p hp).ringInverse, fun p hp v => ?_,
    fun t v => ?_, fun t v => ?_, convergesAtEnd_congr_tail (R₀ := 0) hG.left fun p hp _ =>
      hchart x p hp, convergesAtEnd_congr_tail (R₀ := 0) hG.right fun p hp _ => hchart y p hp⟩
  · rw [hc' p hp, hc' p hp]
    exact hrF.map_smul_I p hp v
  · rw [hc' _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩]
    exact hrF.edge_zero t v
  · rw [hc' _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩]
    exact hrF.edge_one t v

end Turn

end RefinedNotions.SignedNaturality

end
