import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IntegralTransform.SliceDetection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.ICN.Proofs.EquivalenceTransfer
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductPushforward

/-!
# Perfect Artin stacks along equivalences and in products

An equivalence of prestacks carries smooth atlases to smooth atlases and identifies the
quasi-coherent sheaves, so it keeps perfect Artin stacks.  A product of two prestacks is
equivalent to their fibre product over the point, so it is perfect when both factors are.

See more: the paper of D. Ben-Zvi, J. Francis and D. Nadler on integral transforms, Section 3.

## Main results

* `LanglandsSpectral.isPerfectArtinStack_of_equivalence`: perfect Artin stacks.
* `LanglandsSpectral.isPerfectArtinStack_prod_of_perfect`: products of perfect Artin stacks.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X Y : DerivedGeometry.Prestack k}

/-- **An equivalence carries perfect Artin stacks to perfect Artin stacks.** -/
theorem isPerfectArtinStack_of_equivalence (e : X ⟶ Y)
    (he : InfinityCat.IsEquivalence (Hom.points e)) (hX : IsPerfectArtinStack X) :
    IsPerfectArtinStack Y := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := hq.1.1
  have := quasicategory_moduleFamily k
  have : Quasicategory X.obj.left := quasicategory_of_leftFibrations X.property
  have : Quasicategory Y.obj.left := quasicategory_of_leftFibrations Y.property
  obtain ⟨-, g, hg, h₁, h₂⟩ := he.isEquivalenceOver
    (SSet.leftFibrations.isCoCartesianFibration X.property)
    (SSet.leftFibrations.isCoCartesianFibration Y.property) (Over.w e.hom)
  let g' : Y ⟶ X := ObjectProperty.homMk (Over.homMk g hg)
  exact IsPerfectArtinStack.of_isEquivalence hq (fun R => isSymmetricMonoidal_modProj R)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange g'
    (isArtinStack_of_equivalence e he hX.1) hX.2
    (isEquivalence_underlyingPullback_of_isEquivalence g'
      ⟨inferInstance, inferInstance, Hom.points e, h₂.areNaturallyEquivalent.symm,
        h₁.areNaturallyEquivalent.symm⟩)

/-- **The product of two perfect Artin stacks is a perfect Artin stack.** -/
theorem isPerfectArtinStack_prod_of_perfect (hX : IsPerfectArtinStack X)
    (hY : IsPerfectArtinStack Y) : IsPerfectArtinStack (Prestack.prod X Y) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hpt := isPerfectArtinStack_pointPrestack k
  obtain ⟨c, hc, -⟩ := exists_iso_prod_fibreProduct X Y
  refine isPerfectArtinStack_of_equivalence (inv c) ?_ (fibreProduct.isPerfectArtinStack
    (isCoCartesianFamily_moduleFamilyProj k) (toPoint Y) (toPoint X) hY hX hpt)
  have : Quasicategory (Prestack.prod X Y).obj.left :=
    quasicategory_of_leftFibrations (Prestack.prod X Y).property
  have : IsIso (Hom.points (inv c)) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (inv c)))
  have : Quasicategory (Prestack.fibreProduct (toPoint Y) (toPoint X)).obj.left :=
    quasicategory_of_leftFibrations (Prestack.fibreProduct (toPoint Y) (toPoint X)).property
  exact isEquivalence_of_isIso_map (Hom.points (inv c))

end SatakeTheory.RankOne.LanglandsSpectral

end
