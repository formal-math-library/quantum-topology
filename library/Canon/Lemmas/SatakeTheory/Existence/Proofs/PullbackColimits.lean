import Canon.Lemmas.LanglandsTheory.Sections.Fibres.FibreAdjoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.VertexRestriction

/-!
# Pullback of families of modules preserves colimits

Modules on spaces over the operations form a family over the operators.  Over a tuple of colours the
pullback along a map of spaces restricts coCartesian sections, so it preserves small colimits.

## Main results

* `SatakeTheory.preservesSmallColimits_fibreMap_pullback`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory InfinityCat DerivedGeometry
  LanglandsSpectral LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W W' : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ DGAlgebra k} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ DGAlgebra k}

/-- **Pullback of modules along a map of spaces over the operations preserves small colimits** over
every tuple of colours. -/
theorem preservesSmallColimits_fibreMap_pullback
    [InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k))]
    [InnerFibration (correspondenceFamily.proj ω' β' (moduleFamilyProj k))] (g : W' ⟶ W)
    (hω : g ≫ ω = ω') (hβ : g ≫ β = β') (s : (nerve O) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (fibreMap
      (correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ)
        (correspondenceFamily.pullback_proj (moduleFamilyProj k) g hω hβ) s) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  let σ₀ : ComposableArrows O 0 := s
  have : Quasicategory (tupleFibre ω β (moduleFamilyProj k) σ₀) := quasicategory_fibre _ _
  have : Quasicategory (tupleFibre ω' β' (moduleFamilyProj k) σ₀) := quasicategory_fibre _ _
  have := MarkedPair.quasicategory_sectionsOver hp.1 (vertexBase ω' β' σ₀)
  refine preservesSmallColimits_of_isEquivalence_comp
    (LanglandsTheory.LevelFibre.isEquivalence_toFibre ω β (moduleFamilyProj k) σ₀ hp) ?_
  rw [LanglandsTheory.Sections.toFibre_fibreMap]
  exact PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_restriction_vertexBase ω β σ₀ _ _)
    (LanglandsTheory.LevelFibre.isEquivalence_toFibre ω' β' _ σ₀ hp).preservesSmallColimits

end SatakeTheory
