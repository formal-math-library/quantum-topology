/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Birational.Families
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.LanglandsSatake.Fibre.ParameterProduct
import Canon.Lemmas.LanglandsSatake.Kunneth.ProductChart

/-!
# Products of irreducible subvarieties

A product of irreducible smooth schemes over an algebraically closed field is irreducible, since it
is flat over the first factor with the second one as the fibre over each closed point.

## Main results

* `SatakeTheory.irreducibleSpace_prod`
* `SatakeTheory.range_prod_map_left`: the range of a product of two maps.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ClassicalLanglands LanglandsSatake

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **A product of irreducible smooth schemes** over an algebraically closed field is
irreducible. -/
theorem irreducibleSpace_prod (Z Z' : Over (Spec (CommRingCat.of k))) [Smooth Z.hom]
    [Smooth Z'.hom] [IrreducibleSpace Z.left] [IrreducibleSpace Z'.left] :
    IrreducibleSpace (Z ⨯ Z').left := by
  have H := isPullback_prod_left Z Z'
  have : Smooth (prod.fst : Z ⨯ Z' ⟶ Z).left := MorphismProperty.of_isPullback H.flip ‹_›
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  have : Nonempty (Z ⨯ Z').left := by
    obtain ⟨z⟩ := (inferInstance : Nonempty Z.left)
    obtain ⟨z'⟩ := (inferInstance : Nonempty Z'.left)
    obtain ⟨w, -⟩ := Scheme.exists_preimage_of_isPullback H z z' (Subsingleton.elim _ _)
    exact ⟨w⟩
  refine irreducibleSpace_of_flat (prod.fst : Z ⨯ Z' ⟶ Z).left fun z hz => ?_
  let a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z :=
    Over.homMk (pointOfClosedPoint Z.hom z hz) (pointOfClosedPoint_comp Z.hom z hz)
  have hr : Set.range (prod.map a (𝟙 Z')).left = (prod.fst : Z ⨯ Z' ⟶ Z).left ⁻¹' {z} := by
    refine (range_eq_preimage_of_isPullback
      ((isPullback_prod_map_id_right a Z').map (Over.forget _))).trans (congrArg _ ?_)
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact pointOfClosedPoint_apply Z.hom z hz t
    · rintro _ rfl
      exact ⟨IsLocalRing.closedPoint k, pointOfClosedPoint_apply Z.hom _ hz _⟩
  have : IsIso (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso (prod.snd : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⨯ Z' ⟶ Z').left :=
    (isPullback_prod_left (Over.mk (𝟙 (Spec (CommRingCat.of k)))) Z').isIso_snd_of_isIso
  let q := (prod.snd : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⨯ Z' ⟶ Z').left
  have hq : Set.range (inv q ≫ (prod.map a (𝟙 Z')).left) = Set.range (prod.map a (𝟙 Z')).left :=
    (inv q).surjective.range_comp (prod.map a (𝟙 Z')).left
  rw [← hr, ← hq, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).isPreirreducible.image _
    (inv q ≫ (prod.map a (𝟙 Z')).left).continuous.continuousOn

omit [IsAlgClosed k] in
/-- The range of a product of two maps consists of the points over both ranges. -/
theorem range_prod_map_left {X Y Z Z' : Over (Spec (CommRingCat.of k))} (f : Z ⟶ X) (g : Z' ⟶ Y) :
    Set.range (prod.map f g).left = (prod.fst : X ⨯ Y ⟶ X).left ⁻¹' Set.range f.left ∩
      (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹' Set.range g.left := by
  have h₁ := range_eq_preimage_of_isPullback
    ((isPullback_prod_map_id_right f Y).map (Over.forget _))
  have h₂ := range_eq_preimage_of_isPullback
    ((isPullback_prod_map_id Z g).map (Over.forget _))
  have e : (prod.map f g).left = (prod.map (𝟙 Z) g).left ≫ (prod.map f (𝟙 Y)).left := by
    rw [← Over.comp_left, prod.map_map, Category.id_comp, Category.comp_id]
  have e' : (prod.map f (𝟙 Y)).left ≫ (prod.snd : X ⨯ Y ⟶ Y).left =
      (prod.snd : Z ⨯ Y ⟶ Y).left := by
    rw [← Over.comp_left, prod.map_snd, Category.comp_id]
  rw [e, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  refine (congrArg _ h₂).trans (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨h₁.le ⟨w, rfl⟩, (congrArg (fun q => q w ∈ Set.range g.left) e').mpr hw⟩
  · rintro z ⟨hz, hz'⟩
    obtain ⟨w, rfl⟩ := h₁.ge hz
    exact ⟨w, (congrArg (fun q => q w ∈ Set.range g.left) e').mp hz', rfl⟩

end SatakeTheory
