/-
The perturbed Dirac operator on the blow-up near the boundary.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Quotient

/-!
# The Dirac operator near the boundary of the blow-up

For a tame perturbation on a closed manifold the perturbed Dirac operator at `(a, r, φ)` depends
smoothly on the distance `r` from the boundary, and it is an even function of `r`.

## Main result

* `MonopoleFloer.exists_spinorGradient_eq`: the dependence on the distance.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory SeibergWitten
open FurtherProofs.MonopoleKnot (turnField apply_gaugeField_of_isTame IsSmoothMap
  isSmoothFamily_add_smul exists_quotient)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The gauge transformation `-1` changes the sign of the spinor. -/
theorem gaugeField_neg_one (a : Y → Fin 3 → ℝ) (φ : Y → ℍ[ℝ]) (s : ℝ) :
    gaugeField (e := e) he u (fun _ => -1) (a, s • φ) = (a, (-s) • φ) :=
  Prod.ext (funext fun y => funext fun k => by simp [gaugeField, frameDeriv_fun_const])
    (funext fun y => by simp [gaugeField, spinorSMul])

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **Near the boundary** the perturbed Dirac operator differs from the one without perturbation
by a smooth even function of the distance. -/
theorem exists_spinorGradient_eq {a : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]} (h : IsSmoothField (a, φ)) :
    ∃ g : ℝ × Y → ℍ[ℝ], ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧
      (∀ s y, g (-s, y) = g (s, y)) ∧
        ∀ s y, spinorGradient he u q ⟨a, s, φ⟩ y = diracOperator he u a φ y + g (s, y) := by
  have hn := contMDiff_direction he u hu hu0
  have hneg (s : ℝ) (y : Y) : (q (a, (-s) • φ)).2 y = -(q (a, s • φ)).2 y := by
    have h1 := apply_gaugeField_of_isTame hq hu0 hn (g := fun _ => -1)
      ⟨contMDiff_const, fun _ => by simp⟩ (x := (a, s • φ))
      ⟨h.1, (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h.2⟩
    rw [gaugeField_neg_one] at h1
    rw [h1]
    simp [turnField, spinorSMul]
  have h0 (y : Y) : (q (a, (0 : ℝ) • φ)).2 y = 0 := by
    have h1 := hneg 0 y
    rw [neg_zero, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  have hz := IsSmoothMap.isSmoothFamily hq.smooth
    (isSmoothFamily_add_smul (x := (a, 0)) (h := (0, φ)) ⟨h.1, contMDiff_const⟩
      ⟨contMDiff_const, h.2⟩)
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add] at hz
  obtain ⟨g, hg, hgq⟩ := exists_quotient hz.2
  simp only [h0, zero_add] at hgq
  have hgc (y : Y) : Continuous fun s => g (s, y) := hg.continuous.comp (Continuous.prodMk_left y)
  refine ⟨g, hg, fun s y => ?_, fun s y => ?_⟩
  · rcases eq_or_ne s 0 with rfl | hs
    · rw [neg_zero]
    · refine smul_right_injective _ (neg_ne_zero.2 hs) ?_
      show -s • g (-s, y) = -s • g (s, y)
      rw [← hgq, hneg, hgq, neg_smul]
  · show _ + blownPerturbation q ⟨a, s, φ⟩ y = _
    congr 1
    rcases eq_or_ne s 0 with rfl | hs
    · have hd : HasDerivAt (fun s : ℝ => (q (a, s • φ)).2 y) (g (0, y)) 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        refine (((hgc y).tendsto 0).mono_left nhdsWithin_le_nhds).congr'
          (eventually_nhdsWithin_of_forall fun s (hs : s ≠ 0) => ?_)
        rw [slope, h0, hgq, vsub_eq_sub, sub_zero, sub_zero, smul_smul, inv_mul_cancel₀ hs, one_smul]
      simpa [blownPerturbation] using hd.deriv
    · simp only [blownPerturbation, ne_eq, hs, not_false_eq_true, if_true, BlownUp.blowDown,
        BlownUp.form_mk, BlownUp.spinor_mk, BlownUp.radius_mk]
      rw [hgq, smul_smul, inv_mul_cancel₀ hs, one_smul]

end MonopoleFloer
