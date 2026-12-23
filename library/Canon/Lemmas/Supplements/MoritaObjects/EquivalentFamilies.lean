import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.InfinityCat.LocalAlongTransformation
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Lemmas.Supplements.MoritaObjects.FamilyLifts

/-!
# Lifts of naturally equivalent families

Naturally equivalent families of diagrams in a quasicategory have equivalent spaces of lifts along a
left fibration: both are equivalent to the lifts of the natural equivalence.

## Main definitions

* `Supplements.cylinderOver H`: the cylinders on the simplicial sets over the source of `H`.
* `Supplements.coreFamily`: the family of all diagrams, over their core.

## Main results

* `Supplements.exists_equivalences_liftFamilies`
* `Supplements.areWeaklyEquivalent_liftedCells_of_homotopy`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat InfinityCat SSet
open CobordismProgram (AreWeaklyEquivalent)

noncomputable section

namespace Supplements

variable {Y B E : SSet.{u}}

/-- The cylinders on the simplicial sets over the source of a homotopy. -/
def cylinderOver (H : Y ⊗ Δ[1] ⟶ B) : Over Y ⥤ Over B where
  obj A := Over.mk ((A.hom ▷ Δ[1]) ≫ H)
  map {A A'} f := Over.homMk (U := Over.mk ((A.hom ▷ Δ[1]) ≫ H))
    (V := Over.mk ((A'.hom ▷ Δ[1]) ≫ H)) (f.left ▷ Δ[1]) (by
      refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
      exact congrArg (fun t => (t ▷ Δ[1]) ≫ H) (Over.w f))
  map_id A := Over.OverMorphism.ext (id_whiskerRight _ _)
  map_comp f g := Over.OverMorphism.ext (comp_whiskerRight _ _ _)

/-- The bottom of the cylinders. -/
def cylinderBottom (H : Y ⊗ Δ[1] ⟶ B) : Over.map (ι₀ ≫ H) ⟶ cylinderOver H where
  app A := Over.homMk (U := Over.mk (A.hom ≫ ι₀ ≫ H)) (V := Over.mk ((A.hom ▷ Δ[1]) ≫ H)) ι₀
    (ι₀_comp_assoc _ _)
  naturality _ _ f := Over.OverMorphism.ext (ι₀_comp f.left).symm

/-- The top of the cylinders. -/
def cylinderTop (H : Y ⊗ Δ[1] ⟶ B) : Over.map (ι₁ ≫ H) ⟶ cylinderOver H where
  app A := Over.homMk (U := Over.mk (A.hom ≫ ι₁ ≫ H)) (V := Over.mk ((A.hom ▷ Δ[1]) ≫ H)) ι₁
    (ι₁_comp_assoc _ _)
  naturality _ _ f := Over.OverMorphism.ext (ι₁_comp f.left).symm

/-- Lifts along a left fibration do not change along a map that it is local along. -/
theorem isWeakEquivalence_liftsOver_map {q : E ⟶ B} (hq : leftFibrations q) {T T' : Over B}
    {g : T ⟶ T'} (hg : IsLocalAlong g (Over.mk q)) :
    HigherCat.IsWeakEquivalence ((liftsOver q).map g.op) := by
  have : KanComplex (mapOver T.hom (Over.mk q).hom) := hq.kanComplex_mapOver T.hom
  have : KanComplex (mapOver T'.hom (Over.mk q).hom) := hq.kanComplex_mapOver T'.hom
  rw [isLocalAlong_iff_isEquivalence_precomp] at hg
  exact (isEquivalence_iff_isWeakEquivalence
    (mapOver.precomp g.left (Over.w g) (Over.mk q).hom)).1 hg

variable {X : SSet.{u}} {n : ℕ}

/-- **Naturally equivalent families have equivalent lifts** along a left fibration. -/
theorem exists_equivalences_liftFamilies [Quasicategory B] {q : E ⟶ B} (hq : leftFibrations q)
    {F F' : X ⊗ NDelta.{u} n ⟶ B} (h : AreNaturallyEquivalent F F') :
    ∃ (D : X.Elements ⥤ NUpleSimplicialSpace.{u} n) (a : D ⟶ liftFamilies F q)
      (b : D ⟶ liftFamilies F' q),
      (∀ x I, HigherCat.IsWeakEquivalence ((a.app x).app I)) ∧
        ∀ x I, HigherCat.IsWeakEquivalence ((b.app x).app I) := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  refine ⟨Functor.curry.obj (familyShapes X n ⋙ (cylinderOver H).op ⋙ liftsOver q),
    Functor.curry.map (Functor.whiskerLeft (familyShapes X n)
      (Functor.whiskerRight (NatTrans.op (cylinderBottom H)) (liftsOver q))),
    Functor.curry.map (Functor.whiskerLeft (familyShapes X n)
      (Functor.whiskerRight (NatTrans.op (cylinderTop H)) (liftsOver q))),
    fun x I => ?_, fun x I => ?_⟩
  · exact isWeakEquivalence_liftsOver_map hq (isLocalAlong_of_leftAnodyne _ (leftAnodyne_ι₀ _) hq)
  · refine isWeakEquivalence_liftsOver_map hq
      (isLocalAlong_ι₁_of_isInvertibleTransformation hq _ (fun k => ?_) (ι₁_comp_assoc _ _))
    rw [lift_whiskerRight_assoc, const_comp]
    exact hH _

/-- Naturally equivalent families have weakly equivalent lifts along a left fibration. -/
theorem areWeaklyEquivalent_liftFamilies [Quasicategory B] {q : E ⟶ B} (hq : leftFibrations q)
    {F F' : X ⊗ NDelta.{u} n ⟶ B} (h : AreNaturallyEquivalent F F') :
    AreWeaklyEquivalent (Functor.uncurry.obj (liftFamilies F q))
      (Functor.uncurry.obj (liftFamilies F' q)) := by
  obtain ⟨D, a, b, ha, hb⟩ := exists_equivalences_liftFamilies hq h
  exact .trans _ (Functor.uncurry.obj D) _
    (.symm _ _ (.rel _ _ ⟨Functor.uncurry.map a, fun x => ha x.1 x.2⟩))
    (.rel _ _ ⟨Functor.uncurry.map b, fun x => hb x.1 x.2⟩)

/-- The family of all diagrams in `B`, over the core of the infinity-category of these. -/
abbrev coreFamily {K B : SSet.{u}} : (core ((ihom K).obj B) : SSet.{u}) ⊗ K ⟶ B :=
  (β_ _ _).hom ≫ MonoidalClosed.uncurry (core _).ι

/-- The family of diagrams that a map to the core classifies. -/
theorem whiskerRight_comp_coreFamily {K B X : SSet.{u}}
    (f : X ⟶ (core ((ihom K).obj B) : SSet.{u})) :
    f ▷ _ ≫ coreFamily = (β_ _ _).hom ≫ MonoidalClosed.uncurry (f ≫ (core _).ι) := by
  rw [MonoidalClosed.uncurry_natural_left]
  exact BraidedCategory.braiding_naturality_left_assoc f _ _

/-- **Equivalent families of diagrams have equivalent lifts** along a left fibration. -/
theorem areWeaklyEquivalent_liftedCells_of_homotopy {T B X : SSet.{u}} {U : T ⟶ B}
    (hU : SSet.leftFibrations U) [SSet.Quasicategory B]
    (H : X ⊗ Δ[1] ⟶ (core ((ihom (NDelta.{u} n)).obj B) : SSet.{u})) :
    AreWeaklyEquivalent
      (Functor.uncurry.obj (liftFamilies ((SSet.ι₀ ≫ H) ▷ _ ≫ coreFamily) U))
      (Functor.uncurry.obj (liftFamilies ((SSet.ι₁ ≫ H) ▷ _ ≫ coreFamily) U)) := by
  rw [whiskerRight_comp_coreFamily, whiskerRight_comp_coreFamily]
  refine areWeaklyEquivalent_liftFamilies hU (AreNaturallyEquivalent.comp_left
    (AreNaturallyEquivalent.uncurry ⟨H ≫ (core _).ι, (Category.assoc _ _ _).symm,
      (Category.assoc _ _ _).symm, fun k => ?_⟩) _)
  exact isInvertibleEdge_of_edge_eq (Functor.map_id_apply _ _ _)
    ((SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)).2 (𝟙 _))

end Supplements

end
