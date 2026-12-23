/-
The length of the image of a segment.
-/
import Canon.Lemmas.Riemannian.LipschitzComplete
import Canon.Published3.Riemannian.Diameter

/-!
# The length of the image of a segment

A parametrised region of a Riemannian manifold, whose parametrisation stretches vectors by a factor
at most `L`, contains for each segment of the parameter space a path of at most `L` times its length
(`Published3.Riemannian.distanceIn_le_of_segment`).
-/

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let `f` be a `C¹` map from an open subset `V` of a normed space to a region `U` of a Riemannian
manifold, which stretches vectors by a factor at most `L`. Then the distance in `U` of the images of
the ends of a segment in `V` is at most `L` times the length of the segment. -/
theorem distanceIn_le_of_segment
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)} {U : Set M}
    {V : Set F} (hV : IsOpen V) {f : F → M} (hf : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 f V)
    (hU : MapsTo f V U) {L : ℝ} (h0 : 0 ≤ L)
    (hL : ∀ z ∈ V, ∀ v : F,
      g.inner (f z) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f z v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f z v) ≤
        (L * ‖v‖) ^ 2) {x y : F} (hxy : segment ℝ x y ⊆ V) :
    distanceIn g U (f x) (f y) ≤ ENNReal.ofReal (L * ‖y - x‖) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let γ : ℝ →ᴬ[ℝ] F := ContinuousAffineMap.lineMap x y
  have hγV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ V :=
    hxy (segment_eq_image_lineMap ℝ x y ▸ ⟨t, ht, rfl⟩)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 γ := γ.contDiff.contMDiff
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (f ∘ γ) (Icc 0 1) := hf.comp hγ.contMDiffOn hγV
  refine (iInf₂_le_of_le (f ∘ γ) ⟨by simp [γ, ContinuousAffineMap.coe_lineMap_eq],
    by simp [γ, ContinuousAffineMap.coe_lineMap_eq]⟩
    (iInf₂_le_of_le (fun t ht => hU (hγV t ht)) hc le_rfl)).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  refine (setLIntegral_mono' measurableSet_Icc (g := fun _ => ENNReal.ofReal (L * ‖y - x‖))
    fun t ht => ?_).trans_eq (by simp)
  have hd : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t (1 : ℝ) : F) = y - x := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (f := γ)).trans
      (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t)).deriv
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (f ∘ γ) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t (1 : ℝ)) :=
    mfderiv_comp_apply t ((hf.contMDiffAt (hV.mem_nhds (hγV t ht))).mdifferentiableAt one_ne_zero)
      (hγ.mdifferentiableAt one_ne_zero) _
  refine (congrArg enorm h1).trans_le ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  rw [← hd]
  exact hL _ (hγV t ht) _

end Published3.Riemannian
