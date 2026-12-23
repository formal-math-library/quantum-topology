/-
The induced module of an equivariant object and the free module on it.
-/
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedTranslation
import Canon.Lemmas.TensorCat.Gauging.FreeEquivariant

/-!
# Induced modules of equivariant objects are free

Let `A` be the regular algebra in an equivariantization, with its points.  For an equivariant
object `X` the induced module of the underlying object of `X` is the free module `A ⊗ X`: the
summand of `x` goes to the point of `x` tensored with `X`, through the structure isomorphism.
This is natural and turns the translations of induced modules into those of free modules.

## Main definitions

* `TensorCat.Gauging.RegularPoints.indFreeIso`: the isomorphism of modules.
* `TensorCat.Gauging.RegularPoints.indFreeNatIso`: it as a natural isomorphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u w

namespace TensorCat.Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {a : GroupAction G C} {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}

namespace RegularPoints

open Equivariant (indFamily indHom indMap indLift)

variable (P : RegularPoints T)

/-- A point of the algebra times an object. -/
noncomputable def freePoint (X : Equivariant a) (x : G) : X.obj ⟶ T.regularAlgebra.X.obj ⊗ X.obj :=
  (λ_ X.obj).inv ≫ P.point x ▷ X.obj

omit [MonoidalPreadditive C] in
/-- A point acts on a free module through the first factor. -/
theorem pointAct_freeModule (X : Equivariant a) (x : G) :
    P.pointAct ((freeModule T).obj X) x =
      ((λ_ T.regularAlgebra.X.obj).inv ≫ P.point x ▷ T.regularAlgebra.X.obj ≫
        (MonObj.mul (X := T.regularAlgebra.X)).1) ▷ X.obj := by
  change (λ_ (T.regularAlgebra.X.obj ⊗ X.obj)).inv ≫
      P.point x ▷ (T.regularAlgebra.X.obj ⊗ X.obj) ≫
        (α_ _ _ _).inv ≫ (MonObj.mul (X := T.regularAlgebra.X)).1 ▷ X.obj = _
  monoidal

/-- A point acts on a point times an object as on the point. -/
@[reassoc]
theorem freePoint_pointAct (X : Equivariant a) (x y : G) :
    P.freePoint X y ≫ P.pointAct ((freeModule T).obj X) x =
      if x = y then P.freePoint X y else 0 := by
  have key : P.point y ≫ (λ_ T.regularAlgebra.X.obj).inv ≫
      P.point x ▷ T.regularAlgebra.X.obj ≫ (MonObj.mul (X := T.regularAlgebra.X)).1 =
        if x = y then P.point y else 0 := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      ← MonoidalCategory.tensorHom_def_assoc,
      P.point_mul]
    split_ifs with hxy
    · subst hxy; simp
    · simp
  have key' : (λ_ X.obj).inv ≫ P.point y ▷ X.obj ≫
      ((λ_ T.regularAlgebra.X.obj).inv ≫ P.point x ▷ T.regularAlgebra.X.obj ≫
        (MonObj.mul (X := T.regularAlgebra.X)).1) ▷ X.obj =
      if x = y then P.freePoint X y else 0 := by
    rw [← comp_whiskerRight, key]
    split_ifs
    · rfl
    · simp
  exact ((Category.assoc _ _ _).trans (congrArg
    (fun t => (λ_ X.obj).inv ≫ P.point y ▷ X.obj ≫ t) (P.pointAct_freeModule X x))).trans key'

/-- The points times an object add up to the unit of the free module. -/
theorem sum_freePoint (X : Equivariant a) :
    ∑ x, P.freePoint X x = (freeUnit T.regularAlgebra.X X).1 := by
  change _ = (λ_ X.obj).inv ≫ (MonObj.one (X := T.regularAlgebra.X)).1 ▷ X.obj
  rw [← P.sum_point, sum_whiskerRight, Preadditive.comp_sum]
  rfl

omit [MonoidalPreadditive C] in
/-- The structure morphisms move the points times an object by left multiplication. -/
theorem map_freePoint (X : Equivariant a) (h x : G) :
    (a.F h).map (P.freePoint X x) ≫ ((T.regularAlgebra.X ⊗ X).u h).hom =
      (X.u h).hom ≫ P.freePoint X (h * x) := by
  change (a.F h).map ((λ_ X.obj).inv ≫ P.point x ▷ X.obj) ≫
    δ (a.F h) T.regularAlgebra.X.obj X.obj ≫
      ((T.regularAlgebra.X.u h).hom ⊗ₘ (X.u h).hom) = _
  rw [Functor.map_comp, Category.assoc, ← δ_natural_left_assoc, MonoidalCategory.tensorHom_def,
    ← comp_whiskerRight_assoc, P.map_point', comp_whiskerRight_assoc, ← whisker_exchange,
    id_whiskerLeft, ← Category.assoc ((η (a.F h)) ▷ _)]
  simp only [Category.assoc, left_unitality_hom_assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

variable [HasFiniteBiproducts C] [∀ g, (a.F g).Additive]

/-- The comparison of the induced module of an equivariant object with the free module on it,
in `C`: on the summand of `x`, the structure isomorphism and the point of `x`. -/
noncomputable def indFreeMap (X : Equivariant a) :
    ⨁ indFamily a X.obj ⟶ T.regularAlgebra.X.obj ⊗ X.obj :=
  biproduct.desc fun x => (X.u x).hom ≫ P.freePoint X x

omit [MonoidalPreadditive C] [∀ g, (a.F g).Additive] in
/-- The comparison on a summand. -/
@[reassoc]
theorem ι_indFreeMap (X : Equivariant a) (x : G) :
    biproduct.ι (indFamily a X.obj) x ≫ P.indFreeMap X = (X.u x).hom ≫ P.freePoint X x :=
  biproduct.ι_desc _ _

omit [MonoidalPreadditive C] in
/-- The comparison is the morphism out of the induced object attached to the point of the unit
element. -/
theorem isHom_indFreeMap (X : Equivariant a) :
    Equivariant.IsHom (Equivariant.ind a X.obj) (T.regularAlgebra.X ⊗ X) (P.indFreeMap X) := by
  have e : P.indFreeMap X = (indLift (A := T.regularAlgebra.X ⊗ X) (P.freePoint X 1)).1 :=
    biproduct.hom_ext' _ _ fun x => (P.ι_indFreeMap X x).trans <| by
      refine Eq.trans ?_ (Equivariant.ι_indLift (A := T.regularAlgebra.X ⊗ X) _ x).symm
      exact ((P.map_freePoint X x 1).trans (by rw [mul_one])).symm
  rw [e]
  exact (indLift (A := T.regularAlgebra.X ⊗ X) (P.freePoint X 1)).2

/-- The inverse of the comparison, in `C`: the coordinate of `x`, then the inverse structure
isomorphism to the summand of `x`. -/
noncomputable def indFreeInv (X : Equivariant a) :
    T.regularAlgebra.X.obj ⊗ X.obj ⟶ ⨁ indFamily a X.obj :=
  ∑ x, P.copoint x ▷ X.obj ≫ (λ_ X.obj).hom ≫ (X.u x).inv ≫ biproduct.ι (indFamily a X.obj) x

omit [∀ g, (a.F g).Additive] in
/-- The inverse of the comparison on a point. -/
@[reassoc]
theorem freePoint_indFreeInv (X : Equivariant a) (x : G) :
    P.freePoint X x ≫ P.indFreeInv X =
      (X.u x).inv ≫ biproduct.ι (indFamily a X.obj) x := by
  rw [freePoint, indFreeInv, Preadditive.comp_sum, Finset.sum_eq_single x]
  · rw [Category.assoc, ← comp_whiskerRight_assoc, P.point_copoint, if_pos rfl, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc]
  · intro y _ hy
    rw [Category.assoc, ← comp_whiskerRight_assoc, P.point_copoint, if_neg (Ne.symm hy),
      MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- The comparison, an isomorphism in `C`. -/
@[simps]
noncomputable def indFreeMapIso (X : Equivariant a) :
    ⨁ indFamily a X.obj ≅ T.regularAlgebra.X.obj ⊗ X.obj where
  hom := P.indFreeMap X
  inv := P.indFreeInv X
  hom_inv_id := biproduct.hom_ext' _ _ fun x => by
    rw [ι_indFreeMap_assoc, freePoint_indFreeInv, Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := P.map_hom_ext_of_points (tensorRight X.obj) fun x => by
    change P.point x ▷ X.obj ≫ _ = P.point x ▷ X.obj ≫ _
    rw [← cancel_epi (λ_ X.obj).inv, Category.comp_id, ← Category.assoc (λ_ X.obj).inv]
    change P.freePoint X x ≫ _ = P.freePoint X x
    rw [freePoint_indFreeInv_assoc, ι_indFreeMap, Iso.inv_hom_id_assoc]

/-- The comparison commutes with the points. -/
theorem indFreeMap_pointAct (X : Equivariant a) (x : G) :
    P.pointAct (P.indModule X.obj) x ≫ P.indFreeMap X =
      P.indFreeMap X ≫ P.pointAct ((freeModule T).obj X) x := by
  rw [P.pointAct_indModule]
  change (biproduct.π (indFamily a X.obj) x ≫ biproduct.ι _ x) ≫ P.indFreeMap X = _
  refine biproduct.hom_ext' _ _ fun y => ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ P.pointAct ((freeModule T).obj X) x) (P.ι_indFreeMap X y)).trans
      ((Category.assoc _ _ _).trans
        (congrArg ((X.u y).hom ≫ ·) (P.freePoint_pointAct X x y))))).symm
  rw [Category.assoc]
  by_cases hxy : x = y
  · subst hxy
    rw [biproduct.ι_π_self_assoc, ι_indFreeMap, if_pos rfl]
    exact rfl
  · rw [biproduct.ι_π_ne_assoc _ (Ne.symm hxy), zero_comp, if_neg hxy]
    exact comp_zero.symm

/-- The induced module of the underlying object of an equivariant object is the free module on
it. -/
noncomputable def indFreeIso (X : Equivariant a) : P.indModule X.obj ≅ (freeModule T).obj X :=
  let e : Equivariant.ind a X.obj ≅ T.regularAlgebra.X ⊗ X :=
    Equivariant.isoMk (X := Equivariant.ind a X.obj) (Y := T.regularAlgebra.X ⊗ X)
      (P.indFreeMapIso X) (P.isHom_indFreeMap X)
  let f : P.indModule X.obj ⟶ (freeModule T).obj X :=
    Mod.Hom.mk' (M := P.indModule X.obj) (N := (freeModule T).obj X) e.hom
      (P.smul_comp_of_pointAct (M := P.indModule X.obj) (N := (freeModule T).obj X) e.hom
        (P.indFreeMap_pointAct X))
  haveI : IsIso f.hom := e.isIso_hom
  haveI : IsIso f := isIso_of_isIso_hom f
  asIso f

/-- The identification with the free module is natural. -/
noncomputable def indFreeNatIso : Equivariant.forget a ⋙ P.indModuleFunctor ≅ freeModule T :=
  NatIso.ofComponents P.indFreeIso fun {X Y} f => by
    refine Mod.hom_ext _ _ (Equivariant.hom_ext (biproduct.hom_ext' _ _ fun x => ?_))
    change biproduct.ι (indFamily a X.obj) x ≫ (biproduct.map fun g => (a.F g).map f.1) ≫
        P.indFreeMap Y =
      biproduct.ι (indFamily a X.obj) x ≫ P.indFreeMap X ≫ T.regularAlgebra.X.obj ◁ f.1
    rw [biproduct.ι_map_assoc, ι_indFreeMap, ι_indFreeMap_assoc, reassoc_of% f.2 x,
      freePoint, freePoint, Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

omit [MonoidalPreadditive C] [HasFiniteBiproducts C] [∀ g, (a.F g).Additive] in
/-- The translations move the points times an object by right multiplication. -/
theorem freePoint_translationEnd (g : G) (X : Equivariant a) (y : G) :
    P.freePoint X y ≫ (translationEnd T g⁻¹).1 ▷ X.obj = P.freePoint X (y * g⁻¹) := by
  have h : P.point y ≫ (translationEnd T g⁻¹).1 = P.point (y * g⁻¹) := by
    change P.point y ≫ (T.regularTranslation g⁻¹⁻¹).hom.1 = _
    rw [inv_inv, P.point_translation]
  rw [freePoint, Category.assoc, ← comp_whiskerRight, h]
  rfl

/-- The identification with the free module carries the translations of induced modules to
those of free modules. -/
theorem indFreeIso_translation (g : G) (X : Equivariant a) :
    (P.indTranslationIso g).inv.app X.obj ≫ P.indModuleFunctor.map (X.u g).hom ≫
        (P.indFreeIso X).hom =
      (T.translationFunctor g).map (P.indFreeIso X).hom ≫ (freeTranslate T g X).hom := by
  refine Mod.hom_ext _ _ (Equivariant.hom_ext (biproduct.hom_ext' _ _ fun y => ?_))
  obtain ⟨x, rfl⟩ : ∃ x, y = x * g := ⟨y * g⁻¹, by simp⟩
  change biproduct.ι (indFamily a X.obj) (x * g) ≫ translationInv g X.obj ≫
      (biproduct.map fun z => (a.F z).map (X.u g).hom) ≫ P.indFreeMap X =
    biproduct.ι (indFamily a X.obj) (x * g) ≫ P.indFreeMap X ≫
      (translationEnd T g⁻¹).1 ▷ X.obj
  rw [ι_translationInv_assoc, biproduct.ι_map_assoc, ι_indFreeMap, ι_indFreeMap_assoc,
    reassoc_of% X.comm x g, Iso.inv_hom_id_app_assoc, P.freePoint_translationEnd,
    mul_inv_cancel_right]

end RegularPoints

end TensorCat.Gauging
