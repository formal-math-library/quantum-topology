import Canon.Lemmas.StatementNotions.SatakeTorus.CrystalOfFamily
import Canon.Lemmas.StatementNotions.SatakeTorus.TrivialEquivariance

/-!
# The Satake category on the affine Grassmannian of a torus and its stalks

An object of the Satake category on the functor of points of the affine Grassmannian of a torus is
determined by its values at the rational points, and every finite family of finite-dimensional
spaces occurs: the category is equivalent to that of stalks.

## Main results

* `StatementNotions.SatakeTorus.dModuleEquivalence`: the equivalence.
* `StatementNotions.SatakeTorus.isFibrewise_dModuleEquivalence`: it respects the fibres.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory LanglandsStatement
open scoped Classical

namespace StatementNotions.SatakeTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- A map of crystals commutes with the equivariant structures, as these are the identity. -/
theorem Equivariance.valueMap_comm [CharZero k] [Module.Free ℤ M] [Module.Finite ℤ M]
    {A B : Crystal (loopQuotient k (AddMonoidAlgebra k M))} (EA : Equivariance A)
    (EB : Equivariance B) (φ : A ⟶ B) {R : CommAlgCat.{u} k}
    {g : ArcGroup k (AddMonoidAlgebra k M) (Red R)} {y z : DRPoint k M R}
    (h : IsTranslate (ArcGroup.toLoopGroup k _ _ g) y z) (v : A.value R y) :
    Crystal.valueMap φ R z (EA.act h v) = EB.act h (Crystal.valueMap φ R y v) := by
  rw [EA.act_apply, EB.act_apply]
  obtain rfl := isTranslate_arc_iff.1 h
  rfl

variable [IsAlgClosed k] [CharZero k] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The values at the rational points are finite-dimensional and almost all zero. -/
theorem isTorusSatakeFamily_rationalValue (A : TorusDModule k M) :
    IsTorusSatakeFamily fun y => rationalValue A.crystal y := by
  obtain ⟨hfin, S, hS, hzero⟩ := A.isFiniteHolonomic
  refine ⟨fun y => hfin _, (hS.preimage constPoint_injective.injOn).subset fun y hy => ?_,
    fun y _ g => arc_smul_eq g y⟩
  by_contra hy'
  refine not_nontrivial_iff_subsingleton.2 (hzero _ (inferInstanceAs (Algebra.FiniteType k k)) _
    fun L hL _ f s hs hf => hy' ?_) hy
  obtain ⟨a, rfl⟩ := exists_eq_constPoint s
  have : Nontrivial L := hL.nontrivial
  have hy : constPoint L y = constPoint L a :=
    (pullPoint_constPoint f y).symm.trans (hf.trans (pullPoint_constPoint _ a))
  rwa [Set.mem_preimage, constPoint_injective hy]

variable (k M) in
/-- The family of values at the rational points, as a functor. -/
def rationalValues : TorusDModule k M ⥤ (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory where
  obj A := ⟨fun y => rationalValue A.crystal y, isTorusSatakeFamily_rationalValue A⟩
  map φ := ObjectProperty.homMk fun y => Crystal.valueMap φ.1 (CommAlgCat.of k k) (constPoint _ y)

/-- The object of a family. -/
def TorusDModule.ofFamily (V : (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory) :
    TorusDModule k M where
  crystal := crystalOfFamily V.obj
  isFiniteHolonomic := isFiniteHolonomic_crystalOfFamily V.obj V.property.1 V.property.2.1
  equivariance := trivialEquivariance _

/-- The values at the rational points of the object of a family. -/
def rationalValuesOfFamilyIso (V : (IsTorusSatakeFamily (k := k) (M := M)).FullSubcategory) :
    (rationalValues k M).obj (TorusDModule.ofFamily V) ≅ V :=
  (IsTorusSatakeFamily (k := k) (M := M)).isoMk
    (GradedObject.isoMk _ _ fun y => (familyValueEquiv V.obj y).symm.toModuleIso)

instance : (rationalValues k M).Faithful where
  map_injective {A _ _ _} h := Subtype.ext <| crystalHom_ext A.crystal fun y =>
    congrFun (congrArg InducedCategory.Hom.hom h) y

instance : (rationalValues k M).Full where
  map_surjective {A B} f :=
    ⟨⟨crystalMap (A := A.crystal) (B := B.crystal) f.hom,
        A.equivariance.valueMap_comm B.equivariance _⟩,
      ObjectProperty.hom_ext _ (funext fun y => valueMap_crystalMap f.hom y)⟩

instance : (rationalValues k M).EssSurj where
  mem_essImage V := ⟨TorusDModule.ofFamily V, ⟨rationalValuesOfFamilyIso V⟩⟩

instance : (rationalValues k M).IsEquivalence where

variable (k M) in
/-- **The Satake category on the affine Grassmannian is that of stalks.** -/
def dModuleEquivalence : TorusDModule k M ≌ TorusSatakeCat k M :=
  (rationalValues k M).asEquivalence.trans (familyEquivalence k M)

/-- The stalks of the image are the values. -/
def stalksDModuleIso (A : TorusDModule k M) :
    (TorusSatakeCat.stalks (k := k) (M := M)).obj ((dModuleEquivalence k M).functor.obj A) ≅
      fun y => rationalValue A.crystal y :=
  (IsTorusSatakeFamily (k := k) (M := M)).ι.mapIso
    ((familyEquivalence k M).unitIso.symm.app ((rationalValues k M).obj A))

theorem stalksDModuleIso_naturality {A B : TorusDModule k M} (φ : A ⟶ B)
    (y : TorusGrassmannianPoints k M) :
    (TorusSatakeCat.stalks (k := k) (M := M)).map ((dModuleEquivalence k M).functor.map φ) y ≫
        (stalksDModuleIso B).hom y =
      (stalksDModuleIso A).hom y ≫ Crystal.valueMap φ.1 (CommAlgCat.of k k) (constPoint _ y) :=
  congrArg (fun f => f.hom y)
    ((familyEquivalence k M).unitIso.inv.naturality ((rationalValues k M).map φ))

/-- **The equivalence respects the fibres.** -/
theorem isFibrewise_dModuleEquivalence :
    IsFibrewise (dModuleEquivalence k M).functor := fun y =>
  ⟨NatIso.ofComponents (fun A => (GradedObject.eval y).mapIso (stalksDModuleIso A))
    fun φ => stalksDModuleIso_naturality φ y⟩

end StatementNotions.SatakeTorus

end
