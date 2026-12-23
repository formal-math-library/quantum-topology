/-
Static pairs near explicit pairs, in the frames to which an isometry carries them.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedDerivatives
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyMeans

/-!
# Carried pairs near explicit pairs

An isometry carries static pairs and their variations from one frame of a three-manifold to another
one. The variations keep their norms, so pairs near each other are carried to pairs near each other.

## Main result

* `SeibergWitten.VortexSurface.FrameTurn.Carries.isNearbyMean`
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.FrameTurn.Carries

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {T : FrameTurn Y}

/-- **Pairs near an explicit pair** are carried to pairs near the carried explicit pair. -/
theorem isNearbyMean (hT : T.Carries he u he' u') {τ δ ρ : ℝ} {A φ : Y → ℍ[ℝ]}
    {V : Y → SpinorPair} {x x' : MonopoleFloer.Field Y} (h : IsNearbyMean e τ δ ρ A φ V x)
    (hx : ∀ y, imQ (x'.1 y) = T.form (fun _ y => imQ (x.1 y)) 0 y ∧
      x'.2 y = T.spinor (fun _ => x.2) 0 y) :
    IsNearbyMean e' τ δ ρ (T.form (fun _ => A) 0) (T.spinor (fun _ => φ) 0)
      (T.pair (fun _ => V) 0) x' := by
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => V (T.map y) :=
    h.contMDiff.comp T.map.contMDiff
  refine ⟨?_, fun y => ?_, fun y => ?_, fun s => ?_,
    fun y => (hT.norm_turn y _).trans_le (h.norm_snd_le _)⟩
  · have h1 := (contMDiff_turnSpinor hT.contMDiff_matrix (contMDiff_const (c := 1))).clm_apply
      ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV)
    have h2 := hT.contMDiff_turn.clm_apply ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV)
    refine ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ]
      ℍ[ℝ]).symm.toContinuousLinearMap.contMDiff.comp (h1.prodMk_space h2)).congr fun y => ?_
    exact congrArg (fun x => WithLp.toLp 2 (x, _)) (mul_one _).symm
  · rw [(hx y).1, FrameTurn.form, FrameTurn.form, ← h.form_eq, rotQ_sub, add_sub_right_comm]
    congr 2
    change 2 * star (rotQ (T.matrix y) (V (T.map y)).fst) = _
    rw [← rotQ_star, two_mul, two_mul, rotQ_add]
  · rw [(hx y).2, FrameTurn.spinor, FrameTurn.spinor, ← h.spinor_eq, map_add]
    rfl
  · have := isFiniteMeasure_frameVolume he
    have := isFiniteMeasure_frameVolume he'
    refine le_of_eq_of_le ?_ (h.windowFour_le s)
    have h1 := (MeasurePreserving.id (volume : Measure ℝ)).prod hT.measurePreserving_map
    have h2 := h1.setIntegral_preimage_emb ((Homeomorph.refl ℝ).prodCongr
      T.map.toHomeomorph).measurableEmbedding (fun p : ℝ × Y => ‖V p.2‖ ^ 4) (Icc s (s + 1) ×ˢ univ)
    have h3 (y : Y) : ‖T.pair (fun _ => V) 0 y‖ = ‖V (T.map y)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      change ‖rotQ _ _‖ ^ 2 + ‖T.turn y _‖ ^ 2 = _
      rw [norm_rotQ (hT.mul_transpose y), hT.norm_turn]
    rw [windowFour, windowFour, ← h2]
    simp only [h3]
    rfl

end SeibergWitten.VortexSurface.FrameTurn.Carries
