/-
The identification of induced modules with free modules is monoidal.
-/
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedFree
import Canon.Lemmas.TensorCat.Gauging.EquivariantMap
import Canon.Lemmas.TensorCat.Gauging.Recovery.Assembly

/-!
# Induced modules of equivariant objects and monoidal structures

Let `A` be the regular algebra in an equivariantization `C^G`, with its points, and let the
induced-module functor carry the monoidal structure given by the projection onto the diagonal
summands.  The functor from `C^G` to the equivariant modules that it gives, with the comparisons
of the action and the translations, is monoidally isomorphic to the free module functor.

## Main definitions

* `TensorCat.Gauging.RegularPoints.indFreeEquivariantIso`: the isomorphism of functors.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u w

namespace TensorCat.Gauging

/-- A product of two morphisms is killed by a morphism that does not distinguish two
endomorphisms of the factors, one of which fixes one morphism and the other kills the other. -/
theorem tensorHom_comp_eq_zero_of_balanced {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] {X Y M N Q : C} {f : X ⟶ M} {f' : Y ⟶ N}
    {e : M ⟶ M} {e' : N ⟶ N} {p : M ⊗ N ⟶ Q} (hp : e ▷ N ≫ p = M ◁ e' ≫ p)
    (hf : f ≫ e = 0) (hf' : f' ≫ e' = f') : (f ⊗ₘ f') ≫ p = 0 := by
  rw [← hf', ← tensorHom_comp_whiskerLeft, Category.assoc, ← hp,
    ← Category.assoc, tensorHom_comp_whiskerRight, hf, MonoidalPreadditive.zero_tensor, zero_comp]

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {a : GroupAction G C} {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}

namespace RegularPoints

open Equivariant (indFamily indMulHom indComulHom CompatibleWithγ mapFunctor mapObj)

variable (P : RegularPoints T)

section Tensor

variable {P} (hP : P.IsPointFlip) [MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal]
  (h : T.IsRelativeTensor inferInstance inferInstance)

/-- The projection to the tensor product over the algebra of two free modules, in `C`. -/
noncomputable def freeProj (X Y : Equivariant a) :
    (T.regularAlgebra.X.obj ⊗ X.obj) ⊗ (T.regularAlgebra.X.obj ⊗ Y.obj) ⟶
      ((freeModule T).obj X ⊗ (freeModule T).obj Y).X.obj :=
  (proj T ((freeModule T).obj X) ((freeModule T).obj Y)).1

include hP h in
/-- Different points on two free modules are killed by the projection to the tensor product over
the algebra. -/
theorem freePoint_tensor_freePoint_proj (X Y : Equivariant a) {x y : G} (hxy : y ≠ x) :
    (P.freePoint X x ⊗ₘ P.freePoint Y y) ≫ freeProj X Y = 0 :=
  tensorHom_comp_eq_zero_of_balanced
    (pointAct_whiskerRight_proj hP h ((freeModule T).obj X) ((freeModule T).obj Y) y)
    ((P.freePoint_pointAct X y x).trans (if_neg hxy))
    ((P.freePoint_pointAct Y y y).trans (if_pos rfl))

include hP h in
/-- After the projection to the tensor product over the algebra a point tensored with the unit
is that point tensored with itself. -/
theorem freePoint_tensor_freeUnit_proj (X Y : Equivariant a) (x : G) :
    (P.freePoint X x ⊗ₘ ∑ y, P.freePoint Y y) ≫ freeProj X Y =
      (P.freePoint X x ⊗ₘ P.freePoint Y x) ≫ freeProj X Y := by
  rw [tensor_sum, Preadditive.sum_comp]
  exact Finset.sum_eq_single x
    (fun y _ hy => freePoint_tensor_freePoint_proj hP h X Y hy)
    (fun hx => absurd (Finset.mem_univ x) hx)

variable [HasFiniteBiproducts C] [∀ g, (a.F g).Additive]

include hP h in
omit [∀ g, (a.F g).Additive] in
/-- The comparison on the diagonal summands followed by the comparison of free modules. -/
theorem indFreeMap_freeDelta (X Y : Equivariant a) :
    P.indFreeMap (X ⊗ Y) ≫ (freeDelta T X Y).hom.1 =
      indComulHom a X.obj Y.obj ≫ (P.indFreeMap X ⊗ₘ P.indFreeMap Y) ≫
        (proj T ((freeModule T).obj X) ((freeModule T).obj Y)).1 := by
  have hd : (freeDelta T X Y).hom.1 =
      (α_ T.regularAlgebra.X.obj X.obj Y.obj).inv ≫
        (T.regularAlgebra.X.obj ⊗ X.obj) ◁ (∑ y, P.freePoint Y y) ≫ freeProj X Y := by
    rw [P.sum_freePoint Y]
    exact congrArg Subtype.val (freeDelta_hom h X Y)
  have hp (x : G) : P.freePoint (X ⊗ Y) x ≫ (α_ T.regularAlgebra.X.obj X.obj Y.obj).inv =
      P.freePoint X x ▷ Y.obj := by
    change ((λ_ (X.obj ⊗ Y.obj)).inv ≫ P.point x ▷ (X.obj ⊗ Y.obj)) ≫ _ =
      ((λ_ X.obj).inv ≫ P.point x ▷ X.obj) ▷ Y.obj
    monoidal
  have key (x : G) : (δ (a.F x) X.obj Y.obj ≫ ((X.u x).hom ⊗ₘ (Y.u x).hom)) ≫
      P.freePoint X x ▷ Y.obj ≫
        (T.regularAlgebra.X.obj ⊗ X.obj) ◁ (∑ y, P.freePoint Y y) ≫ freeProj X Y =
      δ (a.F x) X.obj Y.obj ≫
        (biproduct.ι (indFamily a X.obj) x ⊗ₘ biproduct.ι (indFamily a Y.obj) x) ≫
          (P.indFreeMap X ⊗ₘ P.indFreeMap Y) ≫ freeProj X Y := by
    rw [tensorHom_comp_tensorHom_assoc, ι_indFreeMap, ι_indFreeMap,
      ← tensorHom_comp_tensorHom_assoc, Category.assoc, ← MonoidalCategory.tensorHom_def_assoc,
      freePoint_tensor_freeUnit_proj hP h]
  refine biproduct.hom_ext' _ _ fun x => ?_
  refine ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (P.ι_indFreeMap (X ⊗ Y) x)).trans (Category.assoc _ _ _))).trans ?_
  refine (congrArg (fun t => ((X ⊗ Y).u x).hom ≫ P.freePoint (X ⊗ Y) x ≫ t) hd).trans ?_
  refine ((congrArg (((X ⊗ Y).u x).hom ≫ ·) ((reassoc_of% hp x) _)).trans (key x)).trans ?_
  exact ((reassoc_of% (Equivariant.ι_indComulHom a X.obj Y.obj x)) _).symm

variable [P.indModuleFunctor.Monoidal]

include hP h in
/-- The identification with free modules carries the tensor comparison of induced modules to
that of free modules. -/
theorem indFreeIso_tensor
    (hμ : ∀ X Y, proj T (P.indModule X) (P.indModule Y) ≫ (μ P.indModuleFunctor X Y).hom =
      P.indMul X Y)
    (X Y : Equivariant a) :
    μ P.indModuleFunctor X.obj Y.obj ≫ (P.indFreeIso (X ⊗ Y)).hom ≫ freeDelta T X Y =
      ((P.indFreeIso X).hom ⊗ₘ (P.indFreeIso Y).hom) := by
  refine Mod.hom_ext _ _ (proj_hom_ext h _ _ (Equivariant.hom_ext ?_))
  have e1 : (proj T (P.indModule X.obj) (P.indModule Y.obj)).1 ≫
      (μ P.indModuleFunctor X.obj Y.obj).hom.1 = indMulHom a X.obj Y.obj :=
    congrArg Subtype.val (hμ X.obj Y.obj)
  have e2 : (P.indFreeMap X ⊗ₘ P.indFreeMap Y) ≫
      (proj T ((freeModule T).obj X) ((freeModule T).obj Y)).1 =
        (proj T (P.indModule X.obj) (P.indModule Y.obj)).1 ≫
          ((P.indFreeIso X).hom ⊗ₘ (P.indFreeIso Y).hom).hom.1 :=
    (congrArg (· ≫ _) (Equivariant.tensorHom_val _ _).symm).trans
      (congrArg Subtype.val (proj_naturality (P.indFreeIso X).hom (P.indFreeIso Y).hom))
  have e3 := indMulHom_indComulHom_proj hP h X.obj Y.obj
  refine Eq.trans ?_ ((congrArg (· ≫ _) e3).trans rfl)
  change (proj T _ _).1 ≫ (μ P.indModuleFunctor X.obj Y.obj).hom.1 ≫
      P.indFreeMap (X ⊗ Y) ≫ (freeDelta T X Y).hom.1 = _
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e1)).trans ?_
  refine (congrArg (indMulHom a X.obj Y.obj ≫ ·) (indFreeMap_freeDelta hP h X Y)).trans ?_
  refine (congrArg (fun t => indMulHom a X.obj Y.obj ≫ indComulHom a X.obj Y.obj ≫ t) e2).trans ?_
  exact (congrArg (indMulHom a X.obj Y.obj ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm

omit [MonoidalPreadditive C] [P.indModuleFunctor.Monoidal]
  [MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal] [∀ g, (a.F g).Additive] in
/-- The unit of the induced objects goes to the unit of the free module. -/
theorem indUnitHom_indFreeMap :
    Equivariant.indUnitHom a ≫ P.indFreeMap (𝟙_ (Equivariant a)) =
      ∑ x, P.freePoint (𝟙_ (Equivariant a)) x := by
  rw [← Category.comp_id (Equivariant.indUnitHom a),
    ← IsBilimit.total (biproduct.isBilimit (indFamily a (𝟙_ C)))]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine (congrArg (fun t => Equivariant.indUnitHom a ≫ biproduct.π (indFamily a (𝟙_ C)) x ≫ t)
    (P.ι_indFreeMap (𝟙_ (Equivariant a)) x)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (Equivariant.indUnitHom_π a x))).trans ?_
  exact Functor.Monoidal.ε_η_assoc (a.F x) _

omit [DecidableEq G] [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
  [∀ g, (a.F g).Additive] [P.indModuleFunctor.Monoidal] in
/-- The unit comparison of free modules on the unit of the free module. -/
theorem freeUnit_eta :
    letI := freeModOplaxMonoidal T
    freeUnit T.regularAlgebra.X (𝟙_ (Equivariant a)) ≫ (η (freeModule T)).hom =
      ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) := by
  let _ := freeModOplaxMonoidal T
  change freeUnit T.regularAlgebra.X (𝟙_ (Equivariant a)) ≫
    T.regularAlgebra.X ◁ ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫
      T.regularAlgebra.X ◁ 𝟙 _ ≫ _ = _
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact (freeHomEquiv T.regularAlgebra.X (𝟙_ (Equivariant a)) _).apply_symm_apply _

include h in
/-- The identification with free modules carries the unit comparison of induced modules to that
of free modules. -/
theorem indFreeIso_unit
    (hε : ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫
      (ε P.indModuleFunctor).hom = ε (Equivariant.indFunctor a)) :
    letI := freeModOplaxMonoidal T
    ε P.indModuleFunctor ≫ (P.indFreeIso (𝟙_ (Equivariant a))).hom ≫ η (freeModule T) =
      𝟙 (𝟙_ (Mod (Equivariant a) T.regularAlgebra.X)) := by
  let _ := freeModOplaxMonoidal T
  refine unit_hom_ext h ?_
  change ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫
      (ε P.indModuleFunctor).hom ≫ (P.indFreeIso (𝟙_ (Equivariant a))).hom.hom ≫
        (η (freeModule T)).hom = _
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hε)).trans ?_
  have e : ε (Equivariant.indFunctor a) ≫ (P.indFreeIso (𝟙_ (Equivariant a))).hom.hom =
      freeUnit T.regularAlgebra.X (𝟙_ (Equivariant a)) :=
    Equivariant.hom_ext (indUnitHom_indFreeMap.trans (P.sum_freePoint _))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans ?_
  exact freeUnit_eta.trans (Category.comp_id _).symm

end Tensor

section Equivariant

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable [HasFiniteBiproducts C] [∀ g, (a.F g).Additive] [IsIdempotentComplete (Equivariant a)]

/-- The induced-module functor with the translations is equivariant. -/
theorem compatibleWithγ_indTranslationIso :
    CompatibleWithγ (T := a) (T' := T.deEquivAction) P.indModuleFunctor P.indTranslationIso :=
  fun g h X => P.indTranslationIso_comp g h X

/-- On equivariant objects the induced-module functor is the free module functor to the
equivariant modules. -/
noncomputable def indFreeEquivariantIso :
    mapFunctor P.compatibleWithγ_indTranslationIso ≅ freeEquivariant T :=
  NatIso.ofComponents
    (fun X => Equivariant.isoMk
      (X := mapObj P.compatibleWithγ_indTranslationIso X) (Y := freeEquivariantObj T X)
      (P.indFreeIso X) fun g => (P.indFreeIso_translation g X).symm.trans
        (Category.assoc _ _ _).symm)
    fun f => Equivariant.hom_ext (P.indFreeNatIso.hom.naturality f)

variable [P.indModuleFunctor.Monoidal]

/-- The monoidal structure of the functor to the equivariant modules given by the induced-module
functor. -/
@[instance_reducible]
noncomputable def indMapMonoidal
    (hm : ∀ g, letI := T.translationMonoidal g; NatTrans.IsMonoidal (P.indTranslationIso g).hom) :
    (mapFunctor P.compatibleWithγ_indTranslationIso).Monoidal :=
  @Equivariant.mapFunctorMonoidal G _ C _ _ (Mod (Equivariant a) T.regularAlgebra.X) _ _ a
    T.deEquivAction P.indModuleFunctor P.indTranslationIso P.compatibleWithγ_indTranslationIso _
    hm

variable [BraidedCategory (Equivariant a)] [IsCommMonObj T.regularAlgebra.X]

/-- The isomorphism with the free module functor is monoidal. -/
theorem isMonoidal_indFreeEquivariantIso (hP : P.IsPointFlip)
    (hβ : ∀ X, T.regularBraiding X = β_ T.regularAlgebra.X X)
    (hμ : ∀ X Y, proj T (P.indModule X) (P.indModule Y) ≫ (μ P.indModuleFunctor X Y).hom =
      P.indMul X Y)
    (hε : ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫
      (ε P.indModuleFunctor).hom = ε (Equivariant.indFunctor a))
    (hm : ∀ g, letI := T.translationMonoidal g; NatTrans.IsMonoidal (P.indTranslationIso g).hom) :
    letI := P.indMapMonoidal hm
    letI := freeEquivariantMonoidal T hβ
    NatTrans.IsMonoidal P.indFreeEquivariantIso.hom := by
  let _ := P.indMapMonoidal hm
  let _ := freeEquivariantMonoidal T hβ
  let _ := freeModOplaxMonoidal T
  obtain ⟨h, -, -⟩ := T.tensorCategory_spec
  constructor
  · rw [← cancel_mono (η (freeEquivariant T)), Category.assoc, Functor.Monoidal.ε_η]
    exact Equivariant.hom_ext (indFreeIso_unit h hε)
  · intro X Y
    rw [← cancel_mono (δ (freeEquivariant T) X Y), Category.assoc, Category.assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]
    refine Equivariant.hom_ext ?_
    refine Eq.trans ?_ ((indFreeIso_tensor hP h hμ X Y).trans
      (Equivariant.tensorHom_val (P.indFreeEquivariantIso.hom.app X)
        (P.indFreeEquivariantIso.hom.app Y)).symm)
    change μ P.indModuleFunctor X.obj Y.obj ≫ (P.indFreeIso (X ⊗ Y)).hom ≫
      δ (freeModule T) X Y = _
    rw [freeModOplax_delta]

end Equivariant

end RegularPoints

end TensorCat.Gauging
