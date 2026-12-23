/-
Homeomorphisms of manifolds with boundary which extend a given one of the boundaries.
-/
import Canon.Bordism.Relabel
import Canon.Lemmas.SimplyConnectedFour.Boundary.Bordism
import Canon.Lemmas.SimplyConnectedFour.Boundary.CollarCorrection
import Canon.Lemmas.SimplyConnectedFour.Proofs.Boundary.Smoothing

/-!
# Reduction to bordisms with one end

Two manifolds with oriented boundaries and an orientation-preserving homeomorphism `h` of the
boundaries are bordisms to one closed manifold: `h` is isotopic to a diffeomorphism, along which
the second end is relabelled.  A homeomorphism of the bordisms fixing the end, corrected in the
collar by the isotopy, extends `h`.

## Main results

* `SimplyConnectedFour.exists_bordisms_of_isBoundary`: the two bordisms.
-/

open Set Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {X Y M N : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace Y]
  [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y] [IsManifold (𝓡∂ 4) ∞ Y]
  [TopologicalSpace M] [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oX : Orientation (𝓡∂ 4) X} {oY : Orientation (𝓡∂ 4) Y}
  {oM : Orientation (𝓡 3) M} {oN : Orientation (𝓡 3) N} {i : M → X} {j : N → Y}

/-- **Two manifolds with identified boundaries as bordisms to one manifold**: a homeomorphism of
the bordisms which fixes the end gives one of the manifolds which extends `h`. -/
theorem exists_bordisms_of_isBoundary (hi : oM.IsBoundary i oX) (hj : oN.IsBoundary j oY)
    {h : M ≃ₜ N} (hh : oM.HomeomorphPreserves oN h) :
    ∃ (P : BordismB.ClosedOrientedManifold 3)
      (W W' : BordismB (BordismB.ClosedOrientedManifold.empty 3) P)
      (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ X) (ψ' : W'.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Y),
      Nonempty (M ≃ₜ P.carrier) ∧
      W.orientation.Preserves oX ψ ∧ W'.orientation.Preserves oY ψ' ∧
      ∀ F : W.carrier ≃ₜ W'.carrier, (∀ b, F (W.outEnd b) = W'.outEnd b) →
        ∃ f : X ≃ₜ Y, ∀ m, f (i m) = j (h m) := by
  obtain ⟨P, W, e, ψ, he, hψ, hψi⟩ := exists_bordism_of_isBoundary hi
  obtain ⟨P', W₁, e', ψ₁, he', hψ₁, hψj⟩ := exists_bordism_of_isBoundary hj
  obtain ⟨Φ, hΦ, hiso⟩ := exists_preserves_diffeomorph_isotopicB he he' hh
  refine ⟨P, W, W₁.relabelOut Φ.symm fun y => hΦ.diffeomorph_symm y, ψ, ψ₁, ⟨e.toHomeomorph⟩,
    hψ, hψ₁, fun F hF => ?_⟩
  obtain ⟨F', hF', -⟩ := exists_homeomorph_of_isotopicB (W := W) (W' := W₁)
    (h₂ := Φ.toHomeomorph) (F : W.carrier ≃ₜ W₁.carrier) hF hiso
  refine ⟨ψ.toHomeomorph.symm.trans (F'.trans ψ₁.toHomeomorph), fun m => ?_⟩
  show ψ₁ (F' (ψ.symm (i m))) = j (h m)
  rw [← hψi m, ψ.symm_apply_apply, hF']
  simp only [Homeomorph.trans_apply, Diffeomorph.coe_toHomeomorph]
  rw [← hψj (h m)]
  exact congrArg (fun x => ψ₁ (W₁.outEnd (e' (h x)))) (e.symm_apply_apply m)

end SimplyConnectedFour
