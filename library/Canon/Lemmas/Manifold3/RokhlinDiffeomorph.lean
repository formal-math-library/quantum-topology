/-
The Rokhlin invariant modulo two along diffeomorphisms.
-/
import Canon.Lemmas.Manifold.FramePush
import Canon.Manifold3.Rokhlin

/-!
# The Rokhlin invariant modulo two along diffeomorphisms

An orientation-preserving diffeomorphism between integral homology spheres, over any models and
in any universes, carries every Rokhlin invariant modulo two: the bounding four-manifold is the
same and its boundary map is composed with the diffeomorphism.

## Main results

* `Manifold3.IsRokhlinInvariantMod2.of_diffeomorph`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold3

/-- The Rokhlin invariant modulo two is carried back along an orientation-preserving
diffeomorphism onto an integral homology sphere. -/
theorem IsRokhlinInvariantMod2.of_diffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {c : ZMod 2}
    (hc : IsRokhlinInvariantMod2 o' c) (hM : IsIntegralHomologySphere I M)
    {Φ : M ≃ₘ^∞⟮I, I'⟯ M'} (hΦ : o.Preserves o' Φ) : IsRokhlinInvariantMod2 o c := by
  obtain ⟨hM', hMc, p₀', σ, W, _, _, _, _, oW, j, F, τ, k, h1, h2, hj, hb, hs, rfl⟩ := hc
  have hΦ1 : ContMDiff I I' 1 Φ := Φ.contMDiff.of_le (by simp)
  have h : finrank ℝ E = finrank ℝ E' := hM.1.trans hM'.1.symm
  have := hM.2.2.2.2.1
  obtain ⟨p₀, rfl⟩ : ∃ p, Manifold.OrientedFrameBundle.pushMap hΦ hΦ1 h p = p₀' := by
    refine ⟨Manifold.OrientedFrameBundle.pushMap hΦ.diffeomorph_symm
      (Φ.symm.contMDiff.of_le (by simp)) h.symm p₀', ?_⟩
    refine Subtype.ext (Prod.ext (Φ.apply_symm_apply _) (funext fun i => ?_))
    show tangentMap I I' Φ (tangentMap I' I Φ.symm (p₀'.1.2 i)) = p₀'.1.2 i
    rw [← Function.comp_apply (f := tangentMap I I' Φ),
      ← tangentMap_comp (Φ.mdifferentiable (by simp)) (Φ.symm.mdifferentiable (by simp)),
      show (Φ : M → M') ∘ Φ.symm = id from funext Φ.apply_symm_apply, tangentMap_id]
    rfl
  exact ⟨hM, inferInstance, p₀, Manifold.SpinStructureB.pullMap hΦ hΦ1 h σ, W, inferInstance,
    inferInstance, inferInstance, inferInstance, oW, j ∘ Φ,
    F.comp (Manifold.OrientedFrameBundle.pushMap hΦ hΦ1 h), τ, k, h1, h2, hj.comp Φ.contMDiff,
    hb.pullMap h hΦ hΦ1, hs, rfl⟩

end Manifold3

end
