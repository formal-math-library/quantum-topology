import Canon.Lemmas.SatakeTheory.GroundLinear.NerveTransformations
import Canon.Lemmas.SatakeTheory.GroundLinear.UnitProduct
import Canon.InfinityCat.MultilinearTransformation
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.SingleObj

/-!
# Scalars on a complex of modules as a tensor product

The monoid `k` acts on the unit complex and on every complex of `A`-modules.  An object with such
an action is a functor on the category with one object and the endomorphisms `k`.  In these terms
a complex of `A`-modules with the action of the scalars is the pointwise tensor product of the unit
complex with the action and of the same complex of modules with the trivial one.

## Main results

* `SatakeTheory.ActionTuple.isPointwiseTensorOf_orbits`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory.ActionTuple

attribute [local instance] uliftCategory groundModule

variable {k : Type u} [CommRing k]

/-- An object on which the monoid of scalars acts, as a functor. -/
abbrev orbit {D : Type (u + 1)} [Category.{u} D] {d : D} (f : k →* End d) :
    ULift.{u + 1} (SingleObj k) ⥤ D :=
  ULift.downFunctor ⋙ SingleObj.functor f

/-- Multiplication by one. -/
lemma groundScale_one (P : DGModule (groundAlgebra k).obj) : groundScale P 1 = 𝟙 P :=
  DGModule.hom_ext fun x => one_smul k x

/-- Multiplication by a product. -/
lemma groundScale_mul (P : DGModule (groundAlgebra k).obj) (c c' : k) :
    groundScale P (c * c') = groundScale P c' ≫ groundScale P c :=
  DGModule.hom_ext fun x => mul_smul c c' x

/-- The action of the scalars on the unit complex. -/
noncomputable def unitScalars :
    k →* End (⟨FinPtd.of 1, fun _ => unitComplex k⟩ : SemifreeOperators (groundAlgebra k)) where
  toFun c := ⟨familyHom fun _ => groundScale _ c, rfl⟩
  map_one' := Subtype.ext
    ((congrArg familyHom (funext fun _ => groundScale_one _)).trans familyHom_id)
  map_mul' c c' := Subtype.ext ((congrArg familyHom (funext fun _ => groundScale_mul _ c c')).trans
    (familyHom_comp _ _).symm)

variable {A : Type u} [Ring A] [Algebra k A] (K : ChainComplex (ModuleCat.{u} A) ℤ)

/-- The action of the scalars on a complex of `A`-modules. -/
noncomputable def complexScalars : k →* End K where
  toFun c :=
    { f := fun n => ModuleCat.ofHom
        { toFun := fun x => algebraMap k A c • x
          map_add' := smul_add _
          map_smul' := fun b x => by
            rw [RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] }
      comm' := fun i j _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
        (K.d i j).hom.map_smul (algebraMap k A c) x) }
  map_one' := HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (congrArg (· • x) (map_one (algebraMap k A))).trans (one_smul A x))
  map_mul' c c' := HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext
    (LinearMap.ext fun x =>
      (congrArg (· • x) (map_mul (algebraMap k A) c c')).trans (mul_smul _ _ x))

/-- The scalars on the sum of the terms. -/
lemma totalMap_complexScalars (c : k) (y : DirectSum ℤ fun n => K.X n) :
    totalMap (complexScalars K c) y = algebraMap k A c • y := by
  induction y using total_induction with
  | h₀ => rw [map_zero, smul_zero]
  | h₁ n y => exact (totalMap_term _ n y).trans ((term K n).map_smul (algebraMap k A c) y)
  | h₂ y z hy hz => rw [map_add, hy, hz, smul_add]

/-- A scalar on the first member of the pair. -/
noncomputable def firstScale (c : k) : ∀ a : Fin 2,
    ((withUnit (k := k) K).obj a).toDGModule ⟶ ((withUnit (k := k) K).obj a).toDGModule
  | 0 => groundScale _ c
  | 1 => 𝟙 _

/-- The action of the scalars on the first member of the pair. -/
noncomputable def pairScalars : k →* End (withUnit (k := k) K) where
  toFun c := ⟨familyHom (firstScale K c), fun j =>
    ⟨(congrArg (fun S => ∑ a ∈ S, ((withUnit (k := k) K).obj a).isRight.toNat)
        (ModuleTuple.fibre_id j)).trans (Finset.sum_singleton _ _), by
      revert j
      exact Fin.forall_fin_two.2 ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩⟩
  map_one' := by
    have h : firstScale (k := k) K 1 = fun a => 𝟙 ((withUnit (k := k) K).obj a).toDGModule :=
      funext (Fin.forall_fin_two.2 ⟨groundScale_one _, rfl⟩)
    exact Subtype.ext ((congrArg familyHom h).trans familyHom_id)
  map_mul' c c' := by
    have h : firstScale K (c * c') = fun a => firstScale K c' a ≫ firstScale K c a :=
      funext (Fin.forall_fin_two.2 ⟨groundScale_mul _ c c', (Category.id_comp _).symm⟩)
    exact Subtype.ext ((congrArg familyHom h).trans (familyHom_comp _ _).symm)

/-- A scalar on the first member multiplies the product. -/
lemma pairScalars_comp_toModule (c : k) :
    pairScalars K c ≫ toModule K = toModule K ≫ (single k A).map (complexScalars K c) := by
  refine Subtype.ext (ModuleTuple.Hom.ext ((Category.id_comp _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun j x => ?_)
  refine (familyHom_comp_maps (firstScale K c) (toModule K).1 j x).trans (Eq.trans ?_
    (comp_maps_of_not_crosses (toModule K).1 ((single k A).map (complexScalars K c)).1
      (not_crosses_of_target (q := 1) _) j x).symm)
  refine Eq.trans ?_ (totalMap_complexScalars K c (product K x)).symm
  exact mul_smul c (coefficient (x (0 : Fin 2)).val) (x (1 : Fin 2)).val

/-- A scalar on the first member does not change the second. -/
lemma pairScalars_comp_toMember (c : k) : pairScalars K c ≫ toMember K = toMember K :=
  Subtype.ext (ModuleTuple.Hom.ext rfl rfl (familyHom_comp_maps (firstScale K c) (toMember K).1))

/-- A scalar on the first member, after the projection to it. -/
lemma pairScalars_comp_toUnit (c : k) :
    pairScalars K c ≫ toUnit K = toUnit K ≫ (ofComplexes k A).map (unitScalars c) := by
  refine Subtype.ext (ModuleTuple.Hom.ext rfl
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun j x => ?_)
  exact (familyHom_comp_maps (firstScale K c) (toUnit K).1 j x).trans
    (comp_maps_of_not_crosses (toUnit K).1 ((ofComplexes k A).map (unitScalars c)).1
      (not_crosses_of_target (q := 1) _) j x).symm

/-! ### The tensor product -/

open SSet

variable (k A) in
/-- The unit complex with the action of the scalars. -/
noncomputable abbrev unitOrbit : ULift.{u + 1} (SingleObj k) ⥤ ActionTuple k A :=
  orbit unitScalars ⋙ ofComplexes k A

variable (k) in
/-- A complex of modules with the trivial action. -/
noncomputable abbrev constOrbit : ULift.{u + 1} (SingleObj k) ⥤ ActionTuple k A :=
  (Functor.const _).obj K ⋙ single k A

variable (k) in
/-- A complex of modules with the action of the scalars. -/
noncomputable abbrev moduleOrbit : ULift.{u + 1} (SingleObj k) ⥤ ActionTuple k A :=
  orbit (complexScalars K) ⋙ single k A

variable (k A) in
/-- The unit complex with the action has one position. -/
lemma unitOrbit_index :
    unitOrbit k A ⋙ toFinPtd k A = (Functor.const _).obj (FinPtd.of 1) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- A complex of modules with the trivial action has one position. -/
lemma constOrbit_index :
    constOrbit k K ⋙ toFinPtd k A = (Functor.const _).obj (FinPtd.of 1) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- A complex of modules with the action has one position. -/
lemma moduleOrbit_index :
    moduleOrbit k K ⋙ toFinPtd k A = (Functor.const _).obj (FinPtd.of 1) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The pair has two positions. -/
lemma pairOrbit_over : nerveMap (orbit (pairScalars (k := k) K)) ≫ toNFin k A =
    SSet.const (NFin.pt 2) :=
  nerveMap_comp_eq_const (P := toFinPtd k A) (fun _ _ => rfl)
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)

/-- A functor to tuples with one member, as a map to the fibre. -/
noncomputable abbrev toMembers {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ ActionTuple k A)
    (h : F ⋙ toFinPtd k A = (Functor.const J).obj (FinPtd.of 1)) :
    nerve J ⟶ (underlying (toNFin k A) : SSet.{u + 1}) :=
  Subcomplex.lift (nerveMap F) (range_le_fibre (toNFin k A) (NFin.pt 1) (nerveMap F)
    (nerveMap_comp_eq_const (fun _ _ => rfl) h))

/-- The map to the fibre is the nerve of the functor. -/
@[reassoc] lemma toMembers_ι {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ ActionTuple k A)
    (h : F ⋙ toFinPtd k A = (Functor.const J).obj (FinPtd.of 1)) :
    toMembers F h ≫ (underlying (toNFin k A)).ι = nerveMap F :=
  Subcomplex.lift_ι _ _

/-- The projection to the unit complex, with the actions. -/
noncomputable def toUnitOrbit : orbit (pairScalars (k := k) K) ⟶ unitOrbit k A where
  app _ := toUnit K
  naturality _ _ c := pairScalars_comp_toUnit K c

/-- The projection to the complex of modules, with the actions. -/
noncomputable def toConstOrbit : orbit (pairScalars (k := k) K) ⟶ constOrbit k K where
  app _ := toMember K
  naturality _ _ c := (pairScalars_comp_toMember K c).trans
    ((congrArg (toMember K ≫ ·) ((single k A).map_id K)).trans (Category.comp_id _)).symm

/-- The product, with the actions. -/
noncomputable def toModuleOrbit : orbit (pairScalars (k := k) K) ⟶ moduleOrbit k K where
  app _ := toModule K
  naturality _ _ c := pairScalars_comp_toModule K c

/-- The product is a coCartesian transformation. -/
lemma isCoCartesian_toModuleOrbit : IsCoCartesianTransformation (toNFin k A) (NFin.fold 2).edge
    (nerveHomotopy (toModuleOrbit (k := k) K)) :=
  isCoCartesianTransformation_nerveHomotopy (P := toFinPtd k A) (fun _ _ => rfl) _ (FinPtd.fold 2)
    (pairOrbit_over K) (nerveMap_comp_eq_const (fun _ _ => rfl) (moduleOrbit_index K))
    fun _ => (isUniversalMap_toModule K).isStronglyCocartesian

/-- **A complex with the scalars is the tensor product** of the unit complex with the scalars and
of the complex without them. -/
theorem isPointwiseTensorOf_orbits :
    IsPointwiseTensorOf (toNFin k A)
      ![toMembers (unitOrbit k A) (unitOrbit_index k A),
        toMembers (constOrbit k K) (constOrbit_index K)]
      (nerveMap (orbit (pairScalars K)))
      ![nerveHomotopy (toUnitOrbit K), nerveHomotopy (toConstOrbit K)]
      (toMembers (moduleOrbit k K) (moduleOrbit_index K)) (nerveHomotopy (toModuleOrbit K)) :=
  ⟨⟨pairOrbit_over K, Fin.forall_fin_two.2 ⟨ι₀_nerveHomotopy _, ι₀_nerveHomotopy _⟩,
    Fin.forall_fin_two.2 ⟨(ι₁_nerveHomotopy _).trans (toMembers_ι _ (unitOrbit_index k A)).symm,
      (ι₁_nerveHomotopy _).trans (toMembers_ι _ (constOrbit_index K)).symm⟩,
    Fin.forall_fin_two.2
      ⟨isCoCartesianTransformation_nerveHomotopy (P := toFinPtd k A) (fun _ _ => rfl) _
        (FinPtd.rho 2 0) (pairOrbit_over K)
        (nerveMap_comp_eq_const (fun _ _ => rfl) (unitOrbit_index k A))
        fun _ => (isUniversalMap_toUnit K).isStronglyCocartesian,
      isCoCartesianTransformation_nerveHomotopy (P := toFinPtd k A) (fun _ _ => rfl) _
        (FinPtd.rho 2 1) (pairOrbit_over K)
        (nerveMap_comp_eq_const (fun _ _ => rfl) (constOrbit_index K))
        fun _ => (isUniversalMap_toMember K).isStronglyCocartesian⟩⟩,
    ⟨ι₀_nerveHomotopy _, (ι₁_nerveHomotopy _).trans (toMembers_ι _ (moduleOrbit_index K)).symm,
      (isCoCartesian_toModuleOrbit K).1⟩, isCoCartesian_toModuleOrbit K⟩

end SatakeTheory.ActionTuple
