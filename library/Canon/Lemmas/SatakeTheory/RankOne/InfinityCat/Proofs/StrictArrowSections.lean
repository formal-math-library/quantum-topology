import Canon.DerivedGeometry.MappingPrestack.Proofs.ConeMaps
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.InfinityCat.CoherentStrictSquare
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.RanContractible.Proofs.MapComparisonEquivalence

/-!
# Sections of arrows out of an object over a strict diagram

Let `T` be a functor to the category underlying a simplicial category with Kan mapping objects
and let a diagram `P` map levelwise by weak equivalences, compatibly with `T`, to the mapping
objects out of a fixed object `R`.  Then the nerve relative to `P` maps to the arrows out of `R`
over the diagram of `T`, and sections of it are sections of these arrows.

## Main definitions and results

* `InfinityCat.LeftLocalization.exists_iso_mapSpace_fibre`: a fibre of the arrows out of a point is
  a mapping space.
* `CoherentNerve.StrictArrows.toSlice`: the map to the arrows out of `R`.
* `CoherentNerve.StrictArrows.corepresented`: the mapping objects out of `R`, as such a family.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite Limits
open InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.LeftLocalization
open InfinityCat.Monadicity (valueIncl objVertex)
open Export (relativeNerve)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.LeftLocalization

variable {S : SSet.{u}}

/-- **A fibre of the arrows out of a point is a mapping space.** -/
theorem exists_iso_mapSpace_fibre (a b : S _⦋0⦌) :
    ∃ κ : SSet.mapSpace S a b ⟶ pullback (sliceEnd a) (SSet.const (X := Δ[0]) b),
      IsIso κ ∧ ∀ {L : SSet.{u}} (φ : L ⟶ SSet.mapSpace S a b),
        ((Δ[1] : SSet.{u}) ◁ (φ ≫ κ ≫ pullback.fst _ _)) ≫ sliceEval a =
          (β_ _ _).hom ≫ MapSpace.family φ := by
  have h₀ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (SSet.mapSpace S a b)) ≫
      (β_ _ _).hom ≫ mapSpaceEval S a b = SSet.const a := by
    rw [← Category.assoc]
    exact MapSpace.ι₀_eval
  let κ₀ : SSet.mapSpace S a b ⟶ slice a := sliceLift ((β_ _ _).hom ≫ mapSpaceEval S a b) h₀
  have hκ₀ : κ₀ ≫ sliceEnd a = SSet.const b := by
    rw [sliceLift_sliceEnd, ← Category.assoc]
    exact MapSpace.ι₁_eval
  let κ : SSet.mapSpace S a b ⟶ pullback (sliceEnd a) (SSet.const (X := Δ[0]) b) :=
    pullback.lift κ₀ (SSet.stdSimplex.isTerminalObj₀.from _) (hκ₀.trans (SSet.comp_const _ _).symm)
  have heval {L : SSet.{u}} (φ : L ⟶ SSet.mapSpace S a b) :
      ((Δ[1] : SSet.{u}) ◁ (φ ≫ κ ≫ pullback.fst _ _)) ≫ sliceEval a =
        (β_ _ _).hom ≫ MapSpace.family φ := by
    rw [pullback.lift_fst, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_sliceLift_sliceEval, MapSpace.family,
      BraidedCategory.braiding_naturality_right_assoc]
  let f : pullback (sliceEnd a) (SSet.const (X := Δ[0]) b) ⟶ slice a := pullback.fst _ _
  have hf : f ≫ sliceEnd a = SSet.const b := pullback.condition.trans (SSet.comp_const _ _)
  have hf₀ : SSet.ι₀ ≫ (β_ _ _).hom ≫ ((Δ[1] : SSet.{u}) ◁ f) ≫ sliceEval a = SSet.const a := by
    rw [← Category.assoc]
    exact lift_const_whiskerLeft_sliceEval f
  have hf₁ : SSet.ι₁ ≫ (β_ _ _).hom ≫ ((Δ[1] : SSet.{u}) ◁ f) ≫ sliceEval a = SSet.const b := by
    refine Eq.trans ?_ ((congrArg (f ≫ ·) (endIncl_one_sliceEval a)).trans hf)
    simp only [← Category.assoc]
    refine congrArg (· ≫ sliceEval a) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  obtain ⟨l, hl⟩ := MapSpace.exists_family_eq (a := a) (b := b)
    ((β_ _ _).hom ≫ ((Δ[1] : SSet.{u}) ◁ f) ≫ sliceEval a) hf₀ hf₁
  refine ⟨κ, ⟨l, MapSpace.family_hom_ext ?_, ?_⟩, heval⟩
  · refine (cancel_epi (β_ (Δ[1] : SSet.{u}) (SSet.mapSpace S a b)).hom).1 ?_
    rw [MapSpace.family_comp, hl, BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp]
    simpa using heval (𝟙 (SSet.mapSpace S a b))
  · refine pullback.hom_ext (slice_hom_ext ?_) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, heval, hl, Category.id_comp, ← Category.assoc,
      SymmetricCategory.symmetry, Category.id_comp]

end SatakeTheory.RankOne.InfinityCat.LeftLocalization

namespace SatakeTheory.RankOne.CoherentNerve

open SatakeTheory.RankOne _root_.CoherentNerve

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
  {I : Type (u + 1)} [SmallCategory I]

/-- A constant functor gives the constant map at the vertex of its value. -/
theorem nerveToCoherent_const (R : C) :
    nerveToCoherent ((Functor.const I).obj R) = SSet.const (CoherentNerve.vertexOf R) := by
  ext d x
  refine Eq.trans ?_ (congrArg ((SimplicialNerve C).map _)
    (Eq.refl (CoherentNerve.vertexOf R)))
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun a b => (Category.comp_id _).trans rfl

namespace StrictArrows

variable {R : C} {T : I ⥤ C} {P : I ⥤ SSet.{u + 1}}
  (A : StrictArrows ((Functor.const I).obj R) T P)

/-- The arrows out of `R` of a strict family of maps. -/
def toSlice : relativeNerve P ⟶ slice (CoherentNerve.vertexOf R) :=
  sliceLift A.cylinder (by rw [A.lift_zero_cylinder, nerveToCoherent_const, SSet.comp_const])

/-- They end at the diagram. -/
theorem toSlice_sliceEnd :
    A.toSlice ≫ sliceEnd (CoherentNerve.vertexOf R) = relativeNerve.proj P ≫ nerveToCoherent T := by
  rw [toSlice, sliceLift_sliceEnd]
  exact A.lift_one_cylinder

variable [∀ X Y : C, SSet.KanComplex (sHom X Y)]

/-- On the values at an object the arrows are the maps given there. -/
theorem isWeakEquivalence_toSlice_fibre (i : I) (hA : HigherCat.IsWeakEquivalence (A.app i))
    (φ : P.obj i ⟶ pullback (sliceEnd (CoherentNerve.vertexOf R))
      (SSet.const (X := Δ[0]) (CoherentNerve.vertexOf (T.obj i))))
    (hφ : φ ≫ pullback.fst _ _ = valueIncl P i ≫ A.toSlice) :
    HigherCat.IsWeakEquivalence φ := by
  obtain ⟨ν, hν, hνw⟩ := InfinityCat.KanExtensions.exists_mappingUnit R (T.obj i)
  obtain ⟨κ, hκ, heval⟩ := LeftLocalization.exists_iso_mapSpace_fibre (CoherentNerve.vertexOf R)
    (CoherentNerve.vertexOf (T.obj i))
  have key : φ = (A.app i ≫ ν) ≫ κ := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine hφ.trans (slice_hom_ext ?_)
    rw [Category.assoc, heval, MapSpace.family_comp, hν,
      CoherentNerve.BottomAction.comp_nerveMap, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      toSlice, whiskerLeft_sliceLift_sliceEval]
    refine Eq.trans ?_ (congrArg ((β_ (Δ[1] : SSet.{u + 1}) (P.obj i)).hom ≫ ·) (Eq.trans
      (A.nerveMap_eq_cylinder_value i
        (InfinityCat.KanExtensions.isConstantAtZero_const (T.obj i) (snd _ Δ[1]))).symm
      (CoherentNerve.BottomAction.nerveMap_congr _ _ _ (whiskerRight_fst _ _).symm rfl
        (whiskerRight_snd _ _).symm)))
    rw [← Category.assoc]
    refine congrArg (· ≫ A.cylinder) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  rw [key]
  exact (hA.comp ((HigherCat.Bridge.isWeakEquivalence_iff ν).1 hνw)).comp
    (HigherCat.isWeakEquivalence_of_isIso κ)

end StrictArrows

/-- The mapping objects out of an object, in the universe of the coherent nerve. -/
def homsFrom (R : C) : C ⥤ SSet.{u + 1} where
  obj X := liftedHom R X
  map f := SSet.uliftFunctor.{u + 1, u}.map (eHomWhiskerLeft SSet R f)
  map_id X := (congrArg SSet.uliftFunctor.{u + 1, u}.map (eHomWhiskerLeft_id SSet R X)).trans
    (SSet.uliftFunctor.{u + 1, u}.map_id _)
  map_comp f g := (congrArg SSet.uliftFunctor.{u + 1, u}.map
    (eHomWhiskerLeft_comp SSet R f g)).trans (SSet.uliftFunctor.{u + 1, u}.map_comp _ _)

/-- **The mapping objects out of `R` form strict arrows.** -/
def StrictArrows.corepresented (R : C) (T : I ⥤ C) :
    StrictArrows ((Functor.const I).obj R) T (T ⋙ homsFrom R) where
  app _ := 𝟙 _
  natural {i j} g {d} x := by
    have h : constSimplex (((Functor.const I).obj R).map g) d = sId R d := constSimplex_id R d
    rw [h]
    exact (sId_comp _).trans (eHomWhiskerLeft_app R (T.map g) d _)

end SatakeTheory.RankOne.CoherentNerve

end
