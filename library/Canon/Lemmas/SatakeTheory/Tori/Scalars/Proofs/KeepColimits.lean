import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepIsofibration
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.VertexRestriction

/-!
# Keeping some colours preserves colimits

Modules on spaces over operations form a family over the operators.  Over a tuple the restriction to
some of its colours restricts coCartesian sections, so it preserves small colimits.

## Main results

* `SatakeTheory.preservesSmallColimits_fibreMapOver_keep`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory InfinityCat DerivedGeometry
  LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O O' : Type (u + 1)} [Category.{0} O]
  [Category.{0} O'] {π : O ⥤ FinPtd.{u + 1}} {π' : O' ⥤ FinPtd.{u + 1}} {Φ : O ⥤ O'}
  (ι : PositionEmbedding Φ π π') {W W' : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ DGAlgebra k} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ DGAlgebra k}
  (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β')

/-- **Keeping some colours preserves small colimits** over every tuple. -/
theorem preservesSmallColimits_fibreMapOver_keep
    [InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k))]
    [InnerFibration (correspondenceFamily.proj ω' β' (moduleFamilyProj k))]
    (s : (nerve O) _⦋0⦌) : SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap Φ)
      (correspondenceFamily.keep ι (moduleFamilyProj k) α hω hβ)
      (correspondenceFamily.keep_proj ι (moduleFamilyProj k) α hω hβ) s) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  let σ₀ : ComposableArrows O 0 := s
  have : Quasicategory (tupleFibre ω β (moduleFamilyProj k) σ₀) := quasicategory_fibre _ _
  have : Quasicategory (tupleFibre ω' β' (moduleFamilyProj k) (σ₀ ⋙ Φ)) := quasicategory_fibre _ _
  have := MarkedPair.quasicategory_sectionsOver hp.1 (vertexBase ω' β' (σ₀ ⋙ Φ))
  have e : keepSections ι (moduleFamilyProj k) α hω hβ σ₀ = MarkedPair.restriction _
      (keepPoints ι α hω σ₀ 0) (keepPoints_base ι α hω hβ σ₀ 0) :=
    MarkedPair.sectionsAt_hom_ext ((whiskerLeft_keepSections ι _ α hω hβ σ₀).trans
      (MarkedPair.restriction_family _ _).symm)
  refine preservesSmallColimits_of_isEquivalence_comp
    (f := keepFibre ι (moduleFamilyProj k) α hω hβ σ₀)
    (LanglandsTheory.LevelFibre.isEquivalence_toFibre ω β (moduleFamilyProj k) σ₀ hp) ?_
  rw [toFibre_keepFibre, e]
  exact PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_restriction_vertexBase ω β σ₀ _ _)
    (LanglandsTheory.LevelFibre.isEquivalence_toFibre ω' β' _ _ hp).preservesSmallColimits

end SatakeTheory
