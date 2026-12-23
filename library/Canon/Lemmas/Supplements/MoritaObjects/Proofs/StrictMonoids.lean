import Canon.InfinityCat.NDelta
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.StrictDiagrams
import Canon.Lemmas.InfinityCat.Proofs.SpacesLocalization
import Canon.Lemmas.InfinityCat.SpacesTimes.Proofs.CartesianStructure
import Canon.Lemmas.Links2.Proofs.HigherCat.KTuplyMonoidal

/-!
# Strict monoids are monoid diagrams

A diagram of Kan complexes indexed by `n` simplices has `n` compatible multiplications exactly when
the diagram in the infinity-category of spaces that it gives is a monoid in each direction.

## Main definition and result

* `Supplements.strictDiagram Y h`: the diagram of spaces that a diagram of Kan complexes gives.
* `Supplements.isMonoidDiagram_strictDiagram_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat
open SSet (hoObj truncation)
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace Supplements

variable {n : ℕ}

/-- The diagram of spaces that a diagram of Kan complexes gives. -/
def strictDiagram (Y : NUpleSimplicialSpace.{u} n) (h : ∀ I, SSet.KanComplex (Y.obj I)) :
    NDelta.{u + 1} n ⟶ SimplicialNerve Kan.{u} :=
  { app _ := ↾fun x => x ⋙ Functor.op { obj := DeltaN.shape, map := fun f => f } ⋙
      ObjectProperty.lift _ Y h
    naturality _ _ _ := rfl } ≫ CoherentNerve.ofNerve Kan.{u}

/-- A space as an (∞,0)-category. -/
def constantSpace : Kan.{u} ⥤ InftyNCat.{u} 0 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Functor.const _) fun X =>
    ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun _ => X.property, fun i => i.elim0⟩

/-- The space of an (∞,0)-category. -/
def spaceValue : InftyNCat.{u} 0 ⥤ Kan.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (evaluation _ _).obj (op (zeroIndex 0)))
    fun X => X.property.2.1 _

/-- An (∞,0)-category is constant on its space. -/
instance isEquivalence_constantSpace : constantSpace.{u}.IsEquivalence where
  faithful := ⟨fun {X Y f g} h => ObjectProperty.hom_ext _
    (congrArg (fun t => t.hom.app (op (zeroIndex 0))) h)⟩
  full := ⟨fun {X Y} f => ⟨ObjectProperty.homMk (f.hom.app (op (zeroIndex 0))), by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun k => ?_))
    obtain rfl : k = op (zeroIndex 0) := Subsingleton.elim _ _
    rfl⟩⟩
  essSurj := ⟨fun Z => ⟨spaceValue.obj Z, ⟨ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun k => Z.obj.mapIso (eqToIso (Subsingleton.elim _ k))) fun {k l} f =>
      (Category.id_comp _).trans ((congrArg Z.obj.map (Quiver.Hom.unop_inj
        (funext fun i => i.elim0))).trans (Z.obj.map_comp _ f)))⟩⟩⟩

/-- The homotopy category of spaces is that of (∞,0)-categories. -/
theorem isLocalization_spaceValue_comp :
    (spaceValue.{u} ⋙ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map
      (CoherentNerve.ofNerve Kan.{u}))).IsLocalization (levelwiseWeakEquivalences 0) := by
  let G := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map
    (CoherentNerve.ofNerve Kan.{u}))
  let W : MorphismProperty Kan.{u} := fun _ _ f => IsHomotopyEquivalence f.hom
  have : G.IsLocalization W := isLocalization_nerveToHo_comp isLocalizationAt_ofNerve_kan
  refine Functor.IsLocalization.of_equivalence_source G W (spaceValue ⋙ G) _
    constantSpace.asEquivalence (fun X Z f hf => MorphismProperty.le_isoClosure _ _ fun _ => ?_)
    (fun X Z f hf => Localization.inverts G W _ ?_)
    (NatIso.ofComponents fun X => Iso.refl _)
  · exact IsHomotopyEquivalence.isWeakEquivalence hf
  · have := (spaceValue.obj X).property
    have := (spaceValue.obj Z).property
    exact isHomotopyEquivalence_of_isWeakEquivalence (hf _)

/-- **Strict monoids are monoid diagrams.** -/
theorem isMonoidDiagram_strictDiagram_iff {Y : NUpleSimplicialSpace.{u} n}
    (h : ∀ I, SSet.KanComplex (Y.obj I)) :
    IsMonoidDiagram (strictDiagram Y h) ↔ IsKMonoidal n 0 Y := by
  let F : (Fin n → SimplexCategory)ᵒᵖ ⥤ InftyNCat.{u} 0 :=
    ObjectProperty.lift _ Y h ⋙ constantSpace
  have e : (joinLevels n 0).obj (F ⋙ ObjectProperty.ι _) = Y :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
      (Category.comp_id (Y.map f)).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hK : IsKMonoidal n 0 Y ↔ IsIteratedMonoid n (k := 0) Y :=
    (Published2.Links.HigherCat.isKTuplyMonoidal_iff_isHybrid (k := n) (n := 0)).symm.trans
      Published2.Links.HigherCat.isKTuplyMonoidal_iff_isIteratedMonoid
  have := isLocalization_spaceValue_comp.{u}
  have key := isIteratedMonoid_joinLevels_iff F (spaceValue.{u} ⋙ nerveToHo ⋙
    mapHomotopyCategory ((truncation 2).map (CoherentNerve.ofNerve Kan.{u})))
  rw [e] at key
  rw [hK, key]
  refine forall_congr' fun a => (isProductCone_fan_iff_bijective (fun m a => ?_) _).trans ?_
  · exact ComplementaryLemmas.CartesianStructure.exists_isProductCone
      SpacesTimes.isCartesianStructure_memberProduct a
  have hv (b : Fin n → SimplexCategory) : (strictDiagram Y h).app _ (NDelta.pt b) =
      (CoherentNerve.ofNerve Kan.{u}).app (op ⦋0⦌) (nerveEquiv.symm ⟨Y.obj (op b), h _⟩) :=
    congrArg ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  refine forall_bijective_comp_iff_of_arrow_eq (congrArg hoObj (hv a))
    (funext fun _ => congrArg hoObj (hv _)) _ _ fun c => ?_
  exact SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
    ((NDelta.cellEdge a c).map (strictDiagram Y h)).toTruncated
    ((nerve.edgeMk (spaceValue.map (F.map (gridCell a c).op))).map
      (CoherentNerve.ofNerve Kan.{u})).toTruncated
    (congrArg ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))

end Supplements

end
