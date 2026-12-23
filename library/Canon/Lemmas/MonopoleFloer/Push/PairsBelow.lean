/-
The pairs below convergent points of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.Push.Basic
import Canon.Lemmas.MonopoleFloer.Push.NearReducible

/-!
# Pairs below convergent points

If points of the blow-up converge with all derivatives, then so do the pairs below them.

## Main result

* `MonopoleFloer.TendsToPair.tendsto_fieldNorm_blowDown`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- **The pairs below convergent points** converge. -/
theorem TendsToPair.tendsto_fieldNorm_blowDown
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {c : ℕ → BlownUp Y}
    {c₀ : BlownUp Y} (h : TendsToPair e c c₀)
    (hc : ∀ i, IsSmoothField ((c i).form, (c i).spinor))
    (hc₀ : IsSmoothField (c₀.form, c₀.spinor)) (m : ℕ) :
    Tendsto (fun i => fieldNorm e m ((c i).blowDown - c₀.blowDown)) atTop (𝓝 0) := by
  have h0 : IsSmoothField ((0, c₀.spinor) : Field Y) := ⟨contMDiff_const, hc₀.2⟩
  have h1 := ((h.tendsto_fieldNorm m).add ((h.tendsto_radius.sub_const 1).abs.mul
    (h.tendsto_fieldNorm m))).add ((h.tendsto_radius.sub_const c₀.radius).abs.mul_const
      (fieldNorm e m (0, c₀.spinor)))
  simp only [sub_self, mul_zero, abs_zero, zero_mul, add_zero] at h1
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun i => ?_) h1
  have h2 : IsSmoothField (((c i).form - c₀.form, (c i).spinor - c₀.spinor) : Field Y) :=
    ⟨(hc i).1.sub hc₀.1, (hc i).2.sub hc₀.2⟩
  have h3 : IsSmoothField ((0, (c i).spinor - c₀.spinor) : Field Y) := ⟨contMDiff_const, h2.2⟩
  have h4 : (c i).blowDown - c₀.blowDown = ((c i).form - c₀.form, (c i).spinor - c₀.spinor) +
      ((c i).radius - 1) • (0, (c i).spinor - c₀.spinor) +
        ((c i).radius - c₀.radius) • (0, c₀.spinor) := by
    refine Prod.ext (by simp [BlownUp.blowDown]) ?_
    simp only [BlownUp.blowDown, Prod.snd_sub, Prod.snd_add, Prod.smul_snd]
    module
  rw [h4]
  refine (fieldNorm_add_le he m ?_ (isSmoothField_smul h0 _)).trans (add_le_add
    ((fieldNorm_add_le he m h2 (isSmoothField_smul h3 _)).trans (add_le_add_right ?_ _))
    (fieldNorm_smul he m h0 _).le)
  · exact ⟨h2.1.add (isSmoothField_smul h3 _).1, h2.2.add (isSmoothField_smul h3 _).2⟩
  · rw [fieldNorm_smul he m h3]
    exact mul_le_mul_of_nonneg_left (fieldNorm_snd_le he h2) (abs_nonneg _)

end MonopoleFloer
