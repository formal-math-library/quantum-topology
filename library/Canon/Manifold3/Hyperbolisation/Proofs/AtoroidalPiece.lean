/-
Atoroidal pieces are Seifert fibred or hyperbolic.
-/
import Canon.Bridge.Proofs.TorusTheorem.Fibre.VirtuallyBoundary
import Canon.Manifold3.Hyperbolisation.Proofs.PieceModel
import Canon.Manifold3.Hyperbolisation.Proofs.Toral

/-!
# Atoroidal pieces

A toral piece with a boundary group of finite index is Seifert fibred.  The other atoroidal ones
are hyperbolic of finite volume.

## Main results

* `Manifold3.seifert_or_finiteVolume_of_isAtoroidal`
-/

open NormalSurfaces.TorusUniqueness (IsToralPiece IsVirtuallyBoundary)

/-- **Hyperbolisation of atoroidal pieces.**  An orientable atoroidal toral piece is Seifert fibred
or has an interior with a complete hyperbolic structure of finite volume. -/
theorem Manifold3.seifert_or_finiteVolume_of_isAtoroidal (P : Type) [TopologicalSpace P]
    (hX : IsToralPiece P) (hor : IsOrientableManifold P) (ha : IsAtoroidal P) :
    Nonempty (SeifertFibration P) ∨
      ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤ := by
  by_cases hv : IsVirtuallyBoundary P
  · exact .inl (TorusTheorem.nonempty_seifertFibration_of_isVirtuallyBoundary hX hor hv)
  obtain ⟨x, -⟩ := hX.boundary_nonempty
  obtain ⟨S, -, -, -, hS⟩ := hX.hyperbolisation_induction hor ha x
    fun h₁ h₂ h₃ h₄ h₅ h₆ =>
      carriesFiniteVolumeStructure_of_not_isVirtuallyBoundary h₁ h₂ h₃ h₄ h₅ x h₆ hv
  exact .inr ⟨S, hS.ne⟩
