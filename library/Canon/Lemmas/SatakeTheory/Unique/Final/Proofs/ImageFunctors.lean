import Canon.Lemmas.SatakeTheory.Unique.KeptValues
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.InducedPowers

/-!
# The functors of one label of maps of families

A map from the families of representations that keeps values and colimits gives a functor to the
objects over one label from each such functor to the representations.  It carries sections with sums
of values at one label to such sections, and regular objects to regular objects.

## Main definitions and results

* `SatakeTheory.imageFunctor`: the functor of one label of a map of families.
* `SatakeTheory.preservesFiniteCoproducts_imageFunctor`: it keeps finite sums.
* `SatakeTheory.isValueSection_comp_mapHo`: images of sections.
* `SatakeTheory.isRegularCone_imageFunctor`: images of regular objects.
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory FactorisationOperad
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- CoCartesian edges are kept by the maps of families that keep values. -/
theorem isCoCartesianEdge_of_preservesValuesAndColimits {A B : SSet.{u + 1}}
    {p : A ⟶ nerve FactorisationOperad.{u + 1}} {q : B ⟶ nerve FactorisationOperad.{u + 1}}
    {Φ : A ⟶ B} (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hΦ : PreservesValuesAndColimits p q Φ) {e : A _⦋1⦌} (he : IsCoCartesianEdge p e) :
    IsCoCartesianEdge q (Φ.app _ e) := by
  rw [isCoCartesianEdge_iff_isLocallyCoCartesianEdge hp] at he
  rw [isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq]
  exact hΦ.choose_spec.1 e he

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {A : SSet.{u + 1}} [Quasicategory A] {q : A ⟶ nerve FactorisationOperad.{u + 1}}
  [InnerFibration q] (hq : IsCoCartesianFibration q) (hQ : HasTuples (indexFunctor q)) {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C]
  (F : OneLabelFunctor C (indexFunctor (representationFamily.proj X W)))
  {Φ Ψ : representationFamily X W ⟶ A}
  (hΦ : PreservesValuesAndColimits (representationFamily.proj X W) q Φ)
  (hΨ : PreservesValuesAndColimits (representationFamily.proj X W) q Ψ)

/-- The functor of one label that a map of families gives. -/
@[reducible] def imageFunctor : OneLabelFunctor C (indexFunctor q) :=
  have := (isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  F.map ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hΦ.choose))
    (keepsAt_of_preservesValuesAndColimits (isCoCartesianFibration_representationFamily X W) hq hΦ)
    (hasSheafTuples_representationPoints X W).hasTuples hQ

variable {F}

include hΦ in
/-- Sums over one label go to sums. -/
theorem isFiberSum_mapHo {Λ : Type u}
    {E : Λ → ((truncation 2).obj (representationFamily X W)).HomotopyCategory}
    {K : ((truncation 2).obj (representationFamily X W)).HomotopyCategory} {κ : ∀ l, E l ⟶ K}
    (hK : (indexFunctor (representationFamily.proj X W)).obj K = steps 1)
    (hκ : ∀ l, (indexFunctor (representationFamily.proj X W)).IsHomLift (𝟙 (steps 1)) (κ l))
    (hs : IsFiberSum (indexFunctor (representationFamily.proj X W)) (steps 1) κ) :
    IsFiberSum (indexFunctor q) (steps 1) fun l => (mapHo Φ).map (κ l) :=
  have := (isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  isFiberSum_map_of_preservesValuesAndColimits hΦ
    (isCocomplete_fibre_sheafFamily (leftFibrations_representationPoints X W)) hK hκ hs

/-- **The functor of one label of a map of families** keeps finite sums. -/
theorem preservesFiniteCoproducts_imageFunctor [PreservesFiniteCoproducts F.toFiber] :
    PreservesFiniteCoproducts (imageFunctor hq hQ F hΦ).toFiber :=
  preservesFiniteCoproducts_of_isFiberSum.{_, _, _, _, _, _, u} fun {_ _ _ V'} i ⟨hi⟩ =>
    isFiberSum_mapHo hΦ (F.obj_toFunctor V') (fun l => F.isHomLift_map (i l))
      (isFiberSum_of_preservesFiniteCoproducts (F := F.toFiber) i hi)

variable {S : OneLabelFunctor C (indexFunctor q)}

section

variable (e : ∀ V, S.toFunctor.obj V ≅ (imageFunctor hq hQ F hΦ).toFunctor.obj V)
  (he : ∀ V, (indexFunctor q).IsHomLift (𝟙 (steps 1)) (e V).hom)

include he in
/-- **Sections with sums of values** go to such sections. -/
theorem isValueSection_comp_mapHo {𝓡 : MorphismProperty FactorisationOperad.{u + 1}}
    {H : FactorisationOperad.{u + 1} ⥤
      ((truncation 2).obj (representationFamily X W)).HomotopyCategory}
    (hH : OneLabelFunctor.IsValueSection.{u + 1, u + 1, u + 1, v₁, u₁, u} F 𝓡 H) :
    OneLabelFunctor.IsValueSection.{u + 1, u + 1, u + 1, v₁, u₁, u} S 𝓡 (H ⋙ mapHo Φ) := by
  have := (isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have hi : ∀ V, (indexFunctor q).IsHomLift (𝟙 (steps 1)) (e V).symm.hom := fun V =>
    have := he V
    IsHomLift.lift_id_inv (indexFunctor q) (steps 1) (e V)
  exact OneLabelFunctor.IsValueSection.of_iso (F := imageFunctor hq hQ F hΦ)
    (hH.map _ _ _ hQ fun _ hK hκ hs => isFiberSum_mapHo hΦ hK hκ hs) (fun V => (e V).symm) hi

end

variable (hs : ∀ {Λ : Type u} {E : Λ → ((truncation 2).obj A).HomotopyCategory}
  {K : ((truncation 2).obj A).HomotopyCategory} (κ : ∀ l, E l ⟶ K),
    (∀ l, (indexFunctor q).IsHomLift (𝟙 (steps 1)) (κ l)) →
      IsFiberSum (indexFunctor q) (steps 1) κ → KeepsSums (indexFunctor q) κ)
  {H : FactorisationOperad.{u + 1} ⥤
    ((truncation 2).obj (representationFamily X W)).HomotopyCategory} {D : Cᵒᵖ ⥤ Type u}
  {m : ∀ {V V' : C}, D.obj (op V) → D.obj (op V') → D.obj (op (V ⊗ V'))}
  {κ : ∀ {V : C}, D.obj (op V) → (F.toFunctor.obj V ⟶ H.obj (steps 1))}

include hs in
/-- **Regular objects** that are sums of values go to regular objects. -/
theorem isRegularCone_imageFunctor [PreservesFiniteCoproducts F.toFiber]
    (hH : IsExteriorSection (indexFunctor (representationFamily.proj X W)) H)
    (hκ : F.IsRegularCone m H κ) {B : Type u} {V : B → C} {ξ : ∀ b, D.obj (op (V b))}
    (hξ : IsGenerated ξ)
    (hsum : KeepsSums (indexFunctor (representationFamily.proj X W)) fun b => κ (ξ b)) :
    (imageFunctor hq hQ F hΦ).IsRegularCone m (H ⋙ mapHo Φ) fun ξ => (mapHo Φ).map (κ ξ) := by
  have := (isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have hR := (hasSheafTuples_representationPoints X W).hasTuples
  have := preservesFiniteCoproducts_imageFunctor hq hQ hΦ (F := F)
  have hl := fun b => hκ.isHomLift (ξ b)
  have hK : (indexFunctor (representationFamily.proj X W)).obj (H.obj (steps 1)) = steps 1 :=
    congrArg (fun T => T.obj (steps 1)) hH.comp_eq
  have hT : mapHo Φ ⋙ indexFunctor q = indexFunctor (representationFamily.proj X W) :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hΦ.choose)
  have hk := keepsAt_of_preservesValuesAndColimits
    (isCoCartesianFibration_representationFamily X W) hq hΦ
  have hc := hκ.toIsCone.map hT hk hH hR hQ
  refine hc.isRegularCone_of_keepsSums (hH.map hT hk) hQ hξ ?_
  exact hs _ (fun b => hc.isHomLift (ξ b)) (isFiberSum_mapHo hΦ hK hl fun D hD φ hφ =>
    hsum.isSumOver hK hl (𝟙 (steps 1)) (fun _ => Option.some_ne_none _) hD φ hφ)

end SatakeTheory

end
