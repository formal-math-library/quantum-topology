/-
Homotopies of framings of the unit circle of the complex plane.
-/
import Canon.Lemmas.Links3.Submanifold.CircleFraming
import Canon.Published3.Submanifold.StructureHomotopy

/-!
# Homotopies of framings of the unit circle

Two framings of the unit circle are homotopic exactly when they have the same sign on the unit
tangent vectors `I * z`.
-/

open Bundle HigherBord

noncomputable section

namespace Published3.Submanifold.CircleFraming

/-- Two framings of the unit circle are homotopic exactly when they have the same sign on the unit
tangent vectors. -/
theorem nonempty_homotopy_iff (σ τ : CircleFraming) :
    Nonempty (σ.Homotopy τ) ↔ ∀ z, 0 < σ.speed z * τ.speed z := by
  constructor
  · rintro ⟨H⟩ z
    have hc : Continuous fun t : unitInterval => speed (H.stage t) z :=
      continuous_snd.comp ((Bundle.Trivial.homeomorphProd PUnit.{1} ℝ).continuous.comp
        (H.continuous_total.comp (continuous_id.prodMk (continuous_const (y := unitVector z)))))
    have h0 : speed (H.stage 0) z = σ.speed z := by rw [H.stage_zero]
    have h1 : speed (H.stage 1) z = τ.speed z := by rw [H.stage_one]
    by_contra hn
    rw [← h0, ← h1] at hn
    rcases lt_or_gt_of_ne (speed_ne_zero (H.stage 0) z) with h | h
    · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 0) ⟨0, h.le⟩
        ⟨1, by nlinarith [not_lt.1 hn]⟩
      exact speed_ne_zero (H.stage t) z ht
    · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 0)
        ⟨1, by nlinarith [not_lt.1 hn]⟩ ⟨0, h.le⟩
      exact speed_ne_zero (H.stage t) z ht
  · intro h
    have hne : ∀ (t : unitInterval) (z : circle.1),
        (1 - (t : ℝ)) * σ.speed z + t * τ.speed z ≠ 0 := fun t z h0 => by
      have h1 := h z
      have h2 : (1 - (t : ℝ)) * σ.speed z ^ 2 + t * (σ.speed z * τ.speed z) = 0 := by
        linear_combination σ.speed z * h0
      have h3 : 0 < σ.speed z ^ 2 := by have := σ.speed_ne_zero z; positivity
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [← ht] at h2
        linarith
      · have h4 := mul_pos ht h1
        have h5 := mul_nonneg (sub_nonneg.2 t.2.2) h3.le
        linarith
    have hσ := σ.continuous_speed
    have hτ := τ.continuous_speed
    let c (t : unitInterval) : C(circle.1, ℝ) :=
      ⟨fun z => (1 - (t : ℝ)) * σ.speed z + t * τ.speed z, by fun_prop⟩
    refine ⟨⟨fun t => ofSpeed (c t) (hne t), ext_speed fun z => ?_, ext_speed fun z => ?_, ?_⟩⟩
    · rw [speed_ofSpeed]
      simp [c]
    · rw [speed_ofSpeed]
      simp [c]
    · have h : Continuous fun p : unitInterval × TangentBundle circle =>
          ((1 - (p.1 : ℝ)) * σ.speed p.2.1.1 + p.1 * τ.speed p.2.1.1) *
            ((p.2.1.1 : ℂ).re * p.2.1.2.im - (p.2.1.1 : ℂ).im * p.2.1.2.re) := by fun_prop
      exact (Bundle.Trivial.homeomorphProd PUnit.{1} ℝ).symm.continuous.comp
        (continuous_const.prodMk h)

end Published3.Submanifold.CircleFraming
