/-
Toral pieces without essential tori: Seifert fibred or hyperbolic.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Main
import Canon.Manifold3.Hyperbolisation.Proofs.AtoroidalPiece

/-!
# Toral pieces without essential tori

A geometrically atoroidal toral piece is Seifert fibred or has an interior with a complete
hyperbolic structure of finite volume: the torus theorem makes it atoroidal.

The structure is carried to connected covering spaces by
`Hyperbolic.CompleteStructure.exists_completeStructure_of_isCoveringMap`.

## Main results

* `Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal`
-/

noncomputable section

open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal)

namespace Manifold3

/-- **Toral pieces without essential tori.**  A geometrically atoroidal toral piece is Seifert
fibred or has an interior with a complete hyperbolic structure of finite volume. -/
theorem seifert_or_finiteVolume_of_isGeomAtoroidal {X : Type} [TopologicalSpace X]
    (hX : IsToralPiece X) (hg : IsGeomAtoroidal X) :
    Nonempty (SeifertFibration X) ∨
      ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ, S.volume < ⊤ := by
  by_cases hS : Nonempty (SeifertFibration X)
  · exact Or.inl hS
  have hor := TorusTheorem.manifold3_isOrientableManifold hX
  have ha := TorusTheorem.isAtoroidal_of_isGeomAtoroidal hX hg (not_nonempty_iff.1 hS)
  exact (seifert_or_finiteVolume_of_isAtoroidal X hX hor ha).imp_right fun ⟨S, hv⟩ =>
    ⟨S, hv.lt_top⟩

end Manifold3

end
