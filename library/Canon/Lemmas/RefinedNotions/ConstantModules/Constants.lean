import Canon.DerivedGeometry.DG.SemifreeOperators
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeSection
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PairComplexIso
import Canon.Lemmas.DerivedGeometry.SimplicialModules.TensorTransport
import Canon.Lemmas.InfinityCat.RelativeLocalization.OverFinPtd

/-!
# Complexes of modules as constant simplicial modules

Let `A` be a commutative algebra.  A tuple of semifree complexes of `A`-modules is a constant
simplicial module tuple over `A`.  Constants keep the universal multilinear maps, so they are a
symmetric monoidal functor from the complexes to the modules over `A` in the family of modules over
simplicial algebras.

## Main definitions and results

* `RefinedNotions.ConstantModules.constants A`: the functor to simplicial module tuples;
* `RefinedNotions.ConstantModules.toModules A`: the map to the modules over `A`;
* `RefinedNotions.ConstantModules.isSymMonFunctor_toModules`: it keeps tensor products.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace RefinedNotions.ConstantModules

open DerivedGeometry SimplicialModuleTuple Operators RelativeLocalization

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The levels of a tuple of complexes, all equal, form a simplicial module tuple. -/
theorem isSimplicialModuleTuple_const (X : SemifreeOperators (CommDGAlgCat.ofAlgebra k A)) :
    IsSimplicialModuleTuple (k := k) ((Functor.const SimplexCategoryᵒᵖ).obj X.toModuleTuple) :=
  ⟨fun _ _ hi => if_neg hi, fun _ => ⟨rfl, rfl⟩, fun _ a => ⟨X.obj a, rfl⟩⟩

/-- A tuple of complexes of `A`-modules, as a constant simplicial module tuple. -/
def constants : SemifreeOperators (CommDGAlgCat.ofAlgebra k A) ⥤ SimplicialModuleTuple k where
  obj X := ⟨(Functor.const SimplexCategoryᵒᵖ).obj X.toModuleTuple,
    isSimplicialModuleTuple_const A X⟩
  map F := ObjectProperty.homMk ((Functor.const SimplexCategoryᵒᵖ).map F.1)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The simplicial algebra of the constants is `A`. -/
theorem constants_comp_toSimplicialAlgebra : constants A ⋙ toSimplicialAlgebra k =
    (Functor.const _).obj ((SimplicialObject.const (CommAlgCat.{u} k)).obj A) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X Y F => by
    refine Eq.trans ?_ (Category.id_comp _ |>.trans (Category.comp_id _)).symm
    refine NatTrans.ext (funext fun n => CommAlgCat.hom_ext ?_)
    exact congrArg (fun φ => φ.hom.toAlgHom) F.2

/-- The constants lie over `A`. -/
theorem nerveMap_constants_comp : nerveMap (constants A) ≫ proj k =
    lift (SSet.const (nerveEquiv.symm ((SimplicialObject.const (CommAlgCat.{u} k)).obj A)))
      (SemifreeOperators.toNFin (CommDGAlgCat.ofAlgebra k A)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, proj, lift_fst, lift_fst]
    exact (congrArg nerveMap (constants_comp_toSimplicialAlgebra A)).trans
      (InfinityCat.nerveMap_const _)
  · rw [Category.assoc, proj, lift_snd, lift_snd]
    rfl

/-- The complexes of `A`-modules, with all tuples, as modules over `A` in the family of modules over
simplicial algebras. -/
def toModules : nerve (SemifreeOperators (CommDGAlgCat.ofAlgebra k A)) ⟶
    (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1})
      (nerveEquiv.symm ((SimplicialObject.const (CommAlgCat.{u} k)).obj A)) : SSet.{u + 1}) :=
  Subcomplex.lift (nerveMap (constants A) ≫ relativeLocalization.unit (proj k) (quasiIsoEdges k))
    (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans (((congrArg (nerveMap (constants A) ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) unit_comp_proj))).trans
        (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ fst _ _)
          (nerveMap_constants_comp A)).trans (lift_fst _ _)))))

/-- The map in the family of all modules. -/
theorem toModules_ι : toModules A ≫ (InfinityCat.fibre _ _).ι =
    nerveMap (constants A) ≫ relativeLocalization.unit (proj k) (quasiIsoEdges k) :=
  Subcomplex.lift_ι _ _

variable {R : CommDGAlgCat.{u} k} {X Y : SemifreeOperators R}

/-- A map of tuples of modules through which all multilinear maps factor is a universal arrow. -/
theorem isUniversalArrow_of_isLevelLift (F : X ⟶ Y) (hF : ModuleTuple.IsLevelLift F.1) :
    IsUniversalArrow (SemifreeOperators.toFinPtd _) F := fun Z G β hβ => by
  obtain ⟨χ, ⟨hχ, hβ', hcomp⟩, huniq⟩ := hF Z.toModuleTuple (𝟙 _) β G.1
    (by rw [G.2, F.2]; exact (Category.id_comp _).symm) hβ.symm
  exact ⟨⟨χ, hχ⟩, ⟨hβ', Subtype.ext hcomp⟩, fun χ' h =>
    Subtype.ext (huniq χ'.1 ⟨χ'.2, h.1, congrArg Subtype.val h.2⟩)⟩

/-- **Tensor products of modules**: over every pointed map there is a map out of a tuple of
semifree modules that is universal among all multilinear maps. -/
theorem exists_isLevelLift (X : SemifreeOperators R) {m : FinPtd.{u}} (α : X.index ⟶ m) :
    ∃ (N : Fin m.card → SemifreeModule R.obj) (F : X ⟶ ⟨m, N⟩), F.1.indexHom = α ∧
      ModuleTuple.IsLevelLift F.1 := by
  obtain ⟨N, ε, hεA, hεI, hε⟩ := ModuleTuple.exists_levelLift X.toModuleTuple
    (fun a => ⟨X.obj a, rfl⟩) (𝟙 R) α
  exact ⟨N, ⟨ε, hεA⟩, hεI, hε⟩

/-- A universal arrow between tuples of modules is universal among all multilinear maps. -/
theorem isLevelLift_of_isUniversalArrow (F : X ⟶ Y)
    (hF : IsUniversalArrow (SemifreeOperators.toFinPtd _) F) : ModuleTuple.IsLevelLift F.1 := by
  obtain ⟨N, G, hG, hGl⟩ := exists_isLevelLift X F.1.indexHom
  let P := SemifreeOperators.toFinPtd R
  have hm : P.map G = (P.map F :) := hG
  have h₁ : P.IsStronglyCocartesian (P.map F) G :=
    (isUniversalArrow_of_isLevelLift G hGl).isStronglyCocartesian (hm ▸ IsHomLift.map P G)
  have h₂ : P.IsStronglyCocartesian (P.map F) F := hF.isStronglyCocartesian (IsHomLift.map P F)
  let e := Functor.IsCocartesian.codomainUniqueUpToIso P (P.map F) G F
  have he : G ≫ e.hom = F := Functor.IsCocartesian.fac P (P.map F) G F
  have : IsIso e.hom.1 := ⟨e.inv.1, congrArg Subtype.val e.hom_inv_id,
    congrArg Subtype.val e.inv_hom_id⟩
  rw [← he]
  exact ModuleTuple.IsLevelLift.comp_isIso hGl e.hom.1

/-- **The constants are a symmetric monoidal functor** from the complexes of `A`-modules with
their tensor product to the modules over `A`. -/
theorem isSymMonFunctor_toModules :
    IsSymMonFunctor (SemifreeOperators.toNFin (CommDGAlgCat.ofAlgebra k A))
      (algebraModulesProj ((SimplicialObject.const (CommAlgCat.{u} k)).obj A)) (toModules A) := by
  refine ⟨?_, fun e he => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ simplicialModuleFamilyProj k ≫ snd _ _)
      (toModules_ι A)).trans ((Category.assoc _ _ _).trans
        (((congrArg (nerveMap (constants A) ≫ ·) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ snd _ _) unit_comp_proj))).trans (Category.assoc _ _ _).symm).trans
            ((congrArg (· ≫ snd _ _) (nerveMap_constants_comp A)).trans (lift_snd _ _)))))
  · obtain ⟨X, Y, F, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hF := isLevelLift_of_isUniversalArrow F (isUniversalArrow_of_isStronglyCocartesian
      (RelativeLocalization.isStronglyCocartesian_of_isCoCartesianEdge F he))
    have h := isCoCartesianEdge_unit_app ((constants A).map F)
      (isStronglyCocartesian_of_levelwise _ fun _ => hF)
    refine IsCoCartesianEdge.of_isPullback
      (isPullback_fibre_slice (simplicialModuleFamilyProj k) (nerveEquiv.symm _)) ?_
    refine (congrArg (IsCoCartesianEdge (simplicialModuleFamilyProj k)) ?_).mpr h
    refine (congrArg (fun t : nerve (SemifreeOperators (CommDGAlgCat.ofAlgebra k A)) ⟶
      simplicialModuleFamily k => t.app (op ⦋1⦌) (ComposableArrows.mk₁ F)) (toModules_ι A)).trans ?_
    exact congrArg ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end RefinedNotions.ConstantModules
