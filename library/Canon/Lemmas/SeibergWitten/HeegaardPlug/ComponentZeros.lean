/-
Components of spinors vanish only where the spinors are small.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OfficialSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpinorComponents

/-!
# Zeros of components of spinors

For large multiples of the field of a plug the spinors of all solutions of bounded energy are nearly
sections of the line bundle of the vacuum. So a component of a spinor in a direction that is not
orthogonal to this line vanishes only where the spinor is small.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.eventually_norm_alphaPart_lt`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot (IsFlowOn)
open SeibergWitten.LargeField SeibergWitten.SpinorFlow
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L) {A : Set M} {d : M → Fin 3 → ℝ}
  {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **Components vanish only where the spinor is small**, for all solutions of bounded energy and
large multiples of the field. -/
theorem PlugField.eventually_norm_alphaPart_lt (hA : IsClosed A) (hFA : F.handles ⊆ A)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ D : ℝ) {K : Set M}
    (hK : IsCompact K) (hKA : Disjoint K A) {ψ : ℍ[ℝ]}
    (hψ : ∀ y ∈ K, alphaPart (F.field y) (d y) ψ ≠ 0) :
    ∀ᶠ r in atTop, ∀ v, F.IsMotion A f κ v → ∀ z : ℝ → MonopoleFloer.Field M,
      IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z →
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D * r) → ∀ y ∈ K,
          spinorInner (d y) ((z 0).2 y) ψ = 0 →
            ‖alphaPart (F.field y) (d y) ((√r)⁻¹ • (z 0).2 y)‖ ^ 2 < 3 / 4 := by
  by_contra h
  simp only [not_eventually, not_forall, exists_prop] at h
  obtain ⟨Q, z, hQF, rfl, hs, h1⟩ := F.exists_pathSequence_of_frequently hA hFA hd hd1 hf
    (p := fun r z => ∃ y ∈ K, spinorInner (d y) ((z 0).2 y) ψ = 0 ∧
      ¬‖alphaPart (F.field y) (d y) ((√r)⁻¹ • (z 0).2 y)‖ ^ 2 < 3 / 4) h
  obtain ⟨i, hi⟩ := (Q.eventually_norm_betaPart_lt hQF hK
    (fun y hy => hs y (hKA.notMem_of_mem_left hy)) hψ 0).exists
  obtain ⟨hz, y, hy, hψ0, hyα⟩ := h1 i
  have h2 : (Q.path i 0).2 y = (√(Q.strength i))⁻¹ • (z i 0).2 y := by simp [hz]
  refine spinorInner_ne_zero (F.dotProduct_self _ fun h => hKA.notMem_of_mem_left hy (hFA h))
    (hd1 _) (hi y hy fun h3 => hyα ?_) ?_
  · rw [Q.smallSet_eq (hQF i)] at h3
    change ‖alphaPart _ (SeibergWitten.direction _ _ y) _‖ ^ 2 < 3 / 4 at h3
    rwa [ExactField.direction_eq hd1, h2] at h3
  · rw [h2, spinorInner_smul_left, hψ0, mul_zero]

end SeibergWitten.HeegaardPlug
