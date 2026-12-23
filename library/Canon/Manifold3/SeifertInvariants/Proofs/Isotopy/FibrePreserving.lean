/-
Fibre-preserving homeomorphisms between the fibrations of one manifold.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.HomeomorphClassification
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Relation

/-!
# Two fibrations of one non-exceptional manifold

Off the exceptional list any two fibrations have equal normalised invariants, so a positive
homeomorphism carries one to the other. The fibrations are thus isotopic as soon as every
positive homeomorphism is isotopic to one keeping a given fibration.

## Main results

* `Manifold3.SeifertFibration.exists_fibrewise_homeomorph_of_not_exceptional`
* `Manifold3.SeifertFibration.isotopicTo_of_forall_isotopic_fibrewise`
-/

open scoped Manifold

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- On a non-exceptional manifold a positive homeomorphism carries any fibration to any other. -/
theorem exists_fibrewise_homeomorph_of_not_exceptional (hX : ¬HasExceptionalSymbol o)
    (S S' : SeifertFibration M) :
    ∃ f : M ≃ₜ M, o.HomeomorphPreserves o f ∧
      ∀ x y, S.fibres x y ↔ S'.fibres (f x) (f y) := by
  obtain ⟨I, ⟨hI, hS⟩, -⟩ := S.existsUnique_normalised o
  obtain ⟨I', ⟨hI', hS'⟩, -⟩ := S'.existsUnique_normalised o
  obtain rfl := NormalSurfaces.SeifertClass.eq_of_homeomorphPreserves hI hS hI' hS' hX
    (Manifold.Orientation.homeomorphPreserves_id o)
  exact hS.exists_homeomorph hS'

/-- If every positive homeomorphism is isotopic to one that keeps `S`, then every fibration is
isotopic to `S`, off the exceptional list. -/
theorem isotopicTo_of_forall_isotopic_fibrewise (hX : ¬HasExceptionalSymbol o)
    (S S' : SeifertFibration M)
    (hkeep : ∀ f : M ≃ₜ M, o.HomeomorphPreserves o f → ∃ g : M ≃ₜ M,
      Homeomorph.IsotopicThrough ⊤ f g ∧ ∀ x y, S.fibres x y ↔ S.fibres (g x) (g y)) :
    S.IsotopicTo S' := by
  obtain ⟨f, hpos, hfib⟩ := exists_fibrewise_homeomorph_of_not_exceptional hX S S'
  obtain ⟨g, hfg, hg⟩ := hkeep f hpos
  exact isotopicTo_of_isotopicThrough_pair hfg.symm hg hfib

end Manifold3.SeifertFibration
