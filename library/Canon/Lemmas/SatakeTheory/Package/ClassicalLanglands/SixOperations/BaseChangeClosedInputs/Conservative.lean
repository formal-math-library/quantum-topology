import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.BaseChangeClosedInputs.Vanishing
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DerivedFibrePoint

/-!
# A closed subscheme and its complement detect holonomic complexes

Over an algebraically closed field a bounded complex with holonomic cohomology which vanishes on
an open `V` and whose derived inverse image along a closed immersion `g` vanishes, the image of
`g` being the complement of `V`, is zero: every rational point lies in `V` or factors through `g`.

## Main results

* `ClassicalLanglands.isZero_of_isZero_derivedInverseImage`
-/

universe w w' w₁ u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth Z.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

/-- **A closed subscheme and its complement detect bounded holonomic complexes.** -/
theorem isZero_of_isZero_derivedInverseImage (g : Z ⟶ Y) [IsClosedImmersion g.left]
    {V : Opens Y.left.toTopCat} (hV : ∀ y, y ∉ V → y ∈ Set.range g.left)
    [HasDerivedCategory.{w₁}
      (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf Y)))]
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hL : DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := Y)) L)
    (hrestrict : IsZero ((restrictModules V
      (differentialOperatorSheaf Y)).mapDerivedCategory.obj L))
    (hg : IsZero ((derivedInverseImage g).obj L)) : IsZero L := by
  let pt := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf pt))
  refine isZero_of_derivedTensor_at_points (constantsHom Y) (fun p => transferBimodule p)
    (fun p z V hV n c hz => ⟨_, isInducedRight_transferStalk p hV c hz⟩) hL fun p => ?_
  let x := p.left (IsLocalRing.closedPoint k)
  by_cases hx : x ∈ V
  · exact isZero_derivedInverseImage_of_isZero_restrict p
      (fun z => (Subsingleton.elim (α := PrimeSpectrum k) (IsLocalRing.closedPoint k) z) ▸ hx)
      hrestrict
  obtain ⟨z, hz⟩ := hV x hx
  have hz' : IsClosed ({z} : Set Z.left) := by
    have : IsClosedImmersion p.left := isClosedImmersion_of_comp_eq_id Y.hom _ (Over.w p)
    have hx' : IsClosed ({x} : Set Y.left) := by
      have h : Set.range p.left = {x} := Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, rfl⟩,
        fun _ ⟨w, hw⟩ => hw ▸ congrArg p.left
          (Subsingleton.elim (α := PrimeSpectrum k) w (IsLocalRing.closedPoint k))⟩
      exact h ▸ p.left.isClosedEmbedding.isClosed_range
    have h := hx'.preimage g.left.continuous
    rwa [← hz, ← Set.image_singleton, g.left.isClosedEmbedding.injective.preimage_image] at h
  let q : pt ⟶ Z :=
    Over.homMk (pointOfClosedPoint Z.hom z hz') (pointOfClosedPoint_comp Z.hom z hz')
  have hpq : q ≫ g = p := Over.OverMorphism.ext <| ext_of_apply_closedPoint_eq Y.hom
    (Over.w (q ≫ g)) (Over.w p)
    (show g.left (q.left (IsLocalRing.closedPoint k)) = x by
      rw [show q.left (IsLocalRing.closedPoint k) = z from pointOfClosedPoint_apply Z.hom z hz' _]
      exact hz)
  have h := ((derivedInverseImage q).map_isZero hg).of_iso
    ((derivedInverseImageCompIso q g).app ⟨L, hL.1⟩).symm
  rw [hpq] at h
  exact h

end SatakePackage.ClassicalLanglands
