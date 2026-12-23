/-
The kinds of atoroidal pieces, given hyperbolisation with torus boundary.
-/
import Canon.Hyperbolic.FiniteVolume
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeAtlas
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Manifold3.Hyperbolisation.Proofs.PieceModel
import Canon.Manifold3.Hyperbolisation.Statements

/-!
# The kinds of the atoroidal pieces

An atoroidal toral piece satisfies the hypotheses of hyperbolisation for manifolds bounded by
tori, so, given that theorem, it is Seifert fibred, as the thickened torus is, or it is an
interval bundle over the Klein bottle, or its interior has a complete hyperbolic structure of
finite volume.

## Main results

* `Manifold3.GromovThurston.nonempty_seifertFibration_thickenedTorus`
* `Manifold3.GromovThurston.seifert_or_kleinBundle_or_finiteVolume`
-/

noncomputable section

open Set Topology TopManifold
open scoped Manifold ContDiff

namespace Manifold3.GromovThurston

/-- The product of the torus and the closed interval is Seifert fibred. -/
theorem nonempty_seifertFibration_thickenedTorus :
    Nonempty (SeifertFibration ((Circle × Circle) × unitInterval)) :=
  ⟨(SeifertFibration.prodCircle ThickenedTorus.hasDiscNhds_annulus
      ThickenedTorus.isOrientableManifold).map
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩

/-- An atoroidal toral piece, given hyperbolisation with torus boundary for it, is Seifert
fibred, an interval bundle over the Klein bottle, or has an interior with a complete hyperbolic
structure of finite volume. -/
theorem seifert_or_kleinBundle_or_finiteVolume {P : Type} [TopologicalSpace P]
    (hX : NormalSurfaces.TorusUniqueness.IsToralPiece P) (hor : IsOrientableManifold P)
    (ha : IsAtoroidal P) (x : P)
    (hstep : ∀ [T2Space P] [SecondCountableTopology P] [ChartedSpace (EuclideanHalfSpace 3) P]
      [IsManifold (𝓡∂ 3) ∞ P] [CompactSpace P] [ConnectedSpace P],
      Manifold.IsOrientableB (𝓡∂ 3) P → IsIrreducible P → HasToroidalBoundary P →
        (TopManifold.boundary 3 P).Nonempty → IsPi1Injective (TopManifold.boundary 3 P) →
        (∀ H : Subgroup (FundamentalGroup P x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
          ∃ C ∈ FundamentalGroup.peripheralStructureB 3 P x, ∃ K ∈ C, H ≤ K) →
        Nonempty (P ≃ₜ (Circle × Circle) × unitInterval) ∨
          (∃ (F : Type) (_ : TopologicalSpace F) (p : P → F),
            Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
          Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 P)ᶜ) :
    Nonempty (SeifertFibration P) ∨
      (∃ (F : Type) (_ : TopologicalSpace F) (p : P → F),
        Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
      ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤ := by
  rcases hX.hyperbolisation_induction hor ha x hstep with ⟨⟨e⟩⟩ | hK | ⟨S, -, -, -, hS⟩
  · exact Or.inl (nonempty_seifertFibration_thickenedTorus.map fun F => F.map e.symm)
  · exact Or.inr (Or.inl hK)
  · exact Or.inr (Or.inr ⟨S, hS.ne⟩)

end Manifold3.GromovThurston
