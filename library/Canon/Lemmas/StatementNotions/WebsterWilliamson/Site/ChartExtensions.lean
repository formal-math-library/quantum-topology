import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtGenerators
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SingleCover

/-!
# Extensions of inverse images, from charts to all sheaves

Let a smooth map of quotient stacks and finitely many classes of extensions of inverse images be
given. If the extensions of the inverse images of the free sheaves of the charts are the sums of
multiples of these classes, so are those of all inverse images.

## Main results

* `WebsterWilliamson.QuotientStack.bijective_extSum_inverseImage`
-/

universe w w'

open CategoryTheory Limits Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth) (R : Type) [CommRing R]

instance : PreservesColimitsOfSize.{0, 0} (inverseImage (F := F) hφ R) := by
  have (q : (Chart T F)ᵒᵖ) : HasLimitsOfShape (StructuredArrow q (chartMap (F := F) hφ).op)
    (ModuleCat.{0} R) := hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  exact ((chartMap hφ).sheafAdjunctionCocontinuous (ModuleCat.{0} R) (etaleTopology S F)
    (etaleTopology T F)).leftAdjoint_preservesColimits

variable {R} [HasExt.{w} (Sheaf (etaleTopology T F) (ModuleCat.{0} R))]
  [HasExt.{w'} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))] {ι : Type*} [Fintype ι] {d : ι → ℕ}
  {M : ι → Sheaf (etaleTopology T F) (ModuleCat.{0} R)}
  {N : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}
  (x : ∀ i, Ext ((inverseImage hφ R).obj (M i)) N (d i))

/-- **From charts to all sheaves**: if classes of extensions of inverse images give all extensions
of the inverse images of the free sheaves of the charts, they give those of all inverse images. -/
theorem bijective_extSum_inverseImage (h : ∀ (p : Chart T F) n, Function.Bijective
      (extSum (inverseImage hφ R) x (Sheaf.freeYoneda _ p (ModuleCat.of R R)) n))
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} R)) (n : ℕ) :
    Function.Bijective (extSum (inverseImage hφ R) x X n) :=
  bijective_extSum _ _ isSeparating_freeYoneda (by rintro _ ⟨p⟩; exact h p) X n

end WebsterWilliamson.QuotientStack
