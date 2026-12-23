/-
Fields that depend on time, carried from coordinates to a manifold.
-/
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.Lemmas.Manifold.TimeFlow

/-!
# Fields in coordinates

A field that depends on time and is given in coordinates near a point is a field on the manifold
near the point.

## Main result

* `WebFoams.exists_timeField_of_coordinates`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace WebFoams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A field that depends on time, carried by coordinates: it is smooth, advances time at unit speed,
vanishes where the given one does, and has the same derivatives of functions. -/
theorem exists_timeField_of_coordinates {ψ : F → M} {V : ℝ × F → F} {t₀ : ℝ} {v₀ : F}
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ ψ v₀)
    (hV : ∀ᶠ z in 𝓝 (t₀, v₀), ContDiffAt ℝ ∞ V z) :
    ∃ W : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p, ∀ᶠ p in 𝓝 (t₀, ψ v₀),
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
        (fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) p ∧
      (W p : ℝ × E).1 = 1 ∧ (V (p.1, hψ.localInverse p.2) = 0 → (W p : ℝ × E).2 = 0) ∧
      ∀ (f : ℝ × M → ℝ) (L : ℝ × F →L[ℝ] ℝ),
        HasFDerivAt (fun z : ℝ × F => f (z.1, ψ z.2)) L (p.1, hψ.localInverse p.2) →
          MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) f p ∧
            mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) f p (W p) =
              L (1, V (p.1, hψ.localInverse p.2)) := by
  set J := 𝓘(ℝ, ℝ).prod I
  set χ := hψ.localInverse
  let Φ : ℝ × M → ℝ × F := fun p => (p.1, χ p.2)
  have hχ : χ (ψ v₀) = v₀ := hψ.localInverse_left_inv hψ.localInverse_mem_target
  have hΦ : Tendsto Φ (𝓝 (t₀, ψ v₀)) (𝓝 (t₀, v₀)) := by
    have h : Tendsto χ (𝓝 (ψ v₀)) (𝓝 (χ (ψ v₀))) := hψ.localInverse_contMDiffAt.continuousAt
    rw [hχ] at h
    exact continuousAt_fst.prodMk_nhds (h.comp continuousAt_snd)
  refine ⟨VectorField.mpullback J 𝓘(ℝ, ℝ × F) Φ fun z => ((1 : ℝ), V z), ?_⟩
  have hs : ∀ᶠ p : ℝ × M in 𝓝 (t₀, ψ v₀), p.2 ∈ χ.source :=
    continuous_snd.continuousAt.eventually
      (hψ.localInverse_open_source.mem_nhds hψ.localInverse_mem_source)
  filter_upwards [hs, hΦ.eventually hV] with p hp hV
  have hl : IsLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ χ p.2 := ⟨χ, hp, fun _ _ => rfl⟩
  have hd : HasMFDerivAt I 𝓘(ℝ, F) χ p.2 (mfderiv I 𝓘(ℝ, F) χ p.2) :=
    (hl.mdifferentiableAt (by simp)).hasMFDerivAt
  have hΦd : HasMFDerivAt J 𝓘(ℝ, ℝ × F) Φ p ((ContinuousLinearMap.fst ℝ ℝ E).prod
      ((mfderiv I 𝓘(ℝ, F) χ p.2 : E →L[ℝ] F).comp (.snd ℝ ℝ E))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (hasMFDerivAt_fst p).prodMk (hd.comp p (hasMFDerivAt_snd p))
  let B : E ≃L[ℝ] F := hl.mfderivToContinuousLinearEquiv (by simp)
  let B' : (ℝ × E) ≃L[ℝ] ℝ × F := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr B
  have hB : mfderiv J 𝓘(ℝ, ℝ × F) Φ p = B'.toContinuousLinearMap := by
    rw [hΦd.mfderiv]
    rfl
  have hi : (mfderiv J 𝓘(ℝ, ℝ × F) Φ p).IsInvertible := ⟨B', hB.symm⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  set W := VectorField.mpullback J 𝓘(ℝ, ℝ × F) Φ fun z => ((1 : ℝ), V z)
  have hW : mfderiv J 𝓘(ℝ, ℝ × F) Φ p (W p) = ((1 : ℝ), V (Φ p)) := hi.self_apply_inverse _
  have hW' : ((W p : ℝ × E).1, B (W p : ℝ × E).2) = ((1 : ℝ), V (Φ p)) := by
    rw [← hW]
    exact (DFunLike.congr_fun hB (W p)).symm
  refine ⟨?_, congrArg Prod.fst hW', fun h0 => ?_, fun f L hL => ?_⟩
  · refine ContMDiffAt.mpullback_vectorField_preimage (n := ∞) ?_ ?_ hi (by simp)
    · exact contMDiffAt_vectorSpace_iff_contDiffAt.2 (contDiffAt_const.prodMk hV)
    · exact contMDiffAt_fst.prodMk_space (hl.contMDiffAt.comp p contMDiffAt_snd)
  · exact B.map_eq_zero_iff.1 ((congrArg Prod.snd hW').trans h0)
  · have h := (hL.hasMFDerivAt.comp p hΦd).congr_of_eventuallyEq (f₁ := f) ?_
    · refine ⟨h.mdifferentiableAt, ?_⟩
      rw [h.mfderiv, ← hW, hΦd.mfderiv]
      rfl
    · filter_upwards [continuous_snd.continuousAt.eventually
        (hψ.localInverse_open_source.mem_nhds hp)] with q hq
      exact congrArg f (Prod.ext rfl (hψ.localInverse_right_inv hq).symm)

end WebFoams
