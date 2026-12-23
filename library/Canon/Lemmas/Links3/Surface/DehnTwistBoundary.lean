import Canon.Lemmas.StableMappingClass.BoundaryTwist.Direction
import Canon.Published3.Surface.DehnTwist

/-!
# The boundary twist of a surface and the free group

The left Dehn twist along the boundary circle of a surface acts on the fundamental group, which is
free, as the Dehn twist about the boundary word.

* `Published3.BoundaryAut.isDehnTwist_conj_surfaceWord`: the conjugation by the boundary word.
* `Published3.BoundaryAut.exists_isDehnTwist_boundaryAction`: the action of the boundary twist.
-/

open scoped Manifold ContDiff
open Set StableMappingClass

namespace Published3.BoundaryAut

/-- The conjugation by the boundary word is the Dehn twist about this word. -/
theorem isDehnTwist_conj_surfaceWord (g : ℕ) :
    IsDehnTwist (FreeGroup.mk (FlatConnection.surfaceWord g))
      (MulAut.conj (FreeGroup.mk (FlatConnection.surfaceWord g))) := by
  refine ⟨1, one_mem _, _, .inl (.refl _), .inr ⟨g, ?_, fun x => ?_⟩⟩
  · rw [List.take_of_length_le (by simp [FlatConnection.surfaceWord, mul_comm])]
    rfl
  · rw [if_pos x.1.2]
    rfl

/-- **The boundary twist.** Let the boundary of an oriented surface be connected, and let `x` be a
point of it. There is a collar of the boundary circle, oriented like the surface, with this
property: if the fundamental group at `x` is identified with the free group and the bottom circle of
the collar becomes the boundary word, then the left boundary twist acts as the Dehn twist about the
boundary word. -/
theorem exists_isDehnTwist_boundaryAction {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (hc : IsPreconnected ((𝓡∂ 2).boundary S))
    {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) :
    ∃ (b : Circle × Icc (0 : ℝ) 1 → S) (hb : Topology.IsEmbedding b) (hbx : b (1, ⊥) = x),
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b ∧
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
      range (bottomCircle hb.continuous) = (𝓡∂ 2).boundary S ∧
      ∀ (g : ℕ) (μ : FundamentalGroup S x ≃* FreeGroup (Fin g × Fin 2)),
        μ (bottomClass hb.continuous hbx) = FreeGroup.mk (FlatConnection.surfaceWord g) →
          IsDehnTwist (FreeGroup.mk (FlatConnection.surfaceWord g))
            (MulAut.congr μ (boundaryAction hx t)) := by
  obtain ⟨b, hb, hbx, h1, h2, h3, h4⟩ := exists_boundaryAction_eq_conj hc ht hx
  refine ⟨b, hb, hbx, h1, h2, h3, fun g μ hμ => ?_⟩
  have h5 : MulAut.congr μ (boundaryAction hx t) =
      MulAut.conj (FreeGroup.mk (FlatConnection.surfaceWord g)) := by
    rw [h4, ← hμ]
    refine MulEquiv.ext fun y => ?_
    change μ (bottomClass hb.continuous hbx * μ.symm y * (bottomClass hb.continuous hbx)⁻¹) = _
    rw [map_mul, map_mul, map_inv, μ.apply_symm_apply, MulAut.conj_apply]
  exact h5 ▸ isDehnTwist_conj_surfaceWord g

end Published3.BoundaryAut
