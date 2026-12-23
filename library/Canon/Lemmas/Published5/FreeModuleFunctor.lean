/-
Module functors on a tensor category are determined by their value at the unit object.
-/
import Canon.Published5.CocontinuousModuleFunctor.Category

/-!
# Module functors on a tensor category

Let `C` be a tensor category in the presentable setting and `N` a `C`–`E`-bimodule category. A
`C`-module functor from `C` to `N` is determined by its value at the unit object.

* `Published5.CocontinuousModuleFunctor.free n`: the module functor `c ↦ c ⊙ₗ n`.
* `Published5.CocontinuousModuleFunctor.isoFree F`: the isomorphism `F c ≅ c ⊙ₗ F 𝟙`.
* `Published5.CocontinuousModuleFunctor.evalUnitEquivalence N`: evaluation at the unit object is an
  equivalence from `Fun_C(C, N)` to `N`.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction

open Functor.OplaxLeftLinear

universe u

variable {k : Type u} [Field k] {C E : TensCat k}

namespace CocontinuousModuleFunctor

variable {N : BimodCatB C E}

/-- The isomorphisms `F (c ⊗ c') ≅ c ⊙ₗ F c'` of a module functor on a tensor category. -/
instance instLeftLinearRegular (F : CocontinuousModuleFunctor (BimodCatB.regular C) N) :
    F.functor.LeftLinear C.carrier :=
  F.leftLinear

/-- The module functor `c ↦ c ⊙ₗ n`, with the associators `(c ⊗ c') ⊙ₗ n ≅ c ⊙ₗ (c' ⊙ₗ n)` of the
left action. -/
def free (n : N.carrier) : CocontinuousModuleFunctor (BimodCatB.regular C) N where
  functor := (MonoidalLeftAction.curriedAction C.carrier N.carrier).flip.obj n
  leftLinear := TensorCat.leftLinearOfLineator _ (fun c c' => αₗ c c' n)
    (fun {c₁ c₂} f c => by
      change (f ▷ c) ⊵ₗ n ≫ (αₗ c₂ c n).hom = (αₗ c₁ c n).hom ≫ f ⊵ₗ (c ⊙ₗ n)
      simp)
    (fun c {c₁ c₂} f => by
      change (c ◁ f) ⊵ₗ n ≫ (αₗ c c₂ n).hom = (αₗ c c₁ n).hom ≫ c ⊴ₗ f ⊵ₗ n
      simp)
    (fun c₁ c₂ c => by
      change (αₗ (c₁ ⊗ c₂) c n).hom ≫ (αₗ c₁ c₂ (c ⊙ₗ n)).hom =
        (α_ c₁ c₂ c).hom ⊵ₗ n ≫ (αₗ c₁ (c₂ ⊗ c) n).hom ≫ c₁ ⊴ₗ (αₗ c₂ c n).hom
      simp)
    (fun c => by
      change (αₗ (𝟙_ C.carrier) c n).hom ≫ (λₗ[C.carrier] (c ⊙ₗ n)).hom = (λ_ c).hom ⊵ₗ n
      simp)
  isCocontinuousLinear := N.leftAction_bilinear.2 n

/-- The module functor `c ↦ c ⊙ₗ n` on objects. -/
@[simp]
theorem free_obj (n : N.carrier) (c : C.carrier) : (free n).functor.obj c = c ⊙ₗ n :=
  rfl

/-- The module functor `c ↦ c ⊙ₗ n` on morphisms. -/
@[simp]
theorem free_map (n : N.carrier) {c c' : C.carrier} (f : c ⟶ c') :
    (free n).functor.map f = f ⊵ₗ n :=
  rfl

/-- The isomorphisms `(c ⊗ c') ⊙ₗ n ≅ c ⊙ₗ (c' ⊙ₗ n)` of the module functor `c ↦ c ⊙ₗ n` are the
associators. -/
@[simp]
theorem free_δₗ (n : N.carrier) (c c' : C.carrier) :
    δₗ (free n).functor c c' = (αₗ c c' n).hom :=
  rfl

/-- The morphism of module functors with components `c ⊴ₗ f : c ⊙ₗ n ⟶ c ⊙ₗ n'`. -/
noncomputable def freeMap {n n' : N.carrier} (f : n ⟶ n') : free n ⟶ free n' :=
  homMk ((MonoidalLeftAction.curriedAction C.carrier N.carrier).flip.map f)
    fun c c' => by
      change (αₗ c c' n).hom ≫ c ⊴ₗ c' ⊴ₗ f = (c ⊗ c') ⊴ₗ f ≫ (αₗ c c' n').hom
      simp

/-- The components of `freeMap f`. -/
@[simp]
theorem natTrans_freeMap_app {n n' : N.carrier} (f : n ⟶ n') (c : C.carrier) :
    (natTrans (freeMap f)).app c = c ⊴ₗ f :=
  NatTrans.congr_app (natTrans_homMk (F := free n) (G := free n') _ _) c

variable (N) in
/-- The functor from `N` to `Fun_C(C, N)` that sends `n` to the module functor `c ↦ c ⊙ₗ n`. -/
noncomputable def freeFunctor : N.carrier ⥤ CocontinuousModuleFunctor (BimodCatB.regular C) N where
  obj n := free n
  map f := freeMap f
  map_id n := by
    ext
    simp
  map_comp f g := by
    ext
    simp

/-- A module functor `F` on a tensor category is determined by its value at the unit object:
`F c ≅ c ⊙ₗ F 𝟙`. -/
noncomputable def isoFree (F : CocontinuousModuleFunctor (BimodCatB.regular C) N) :
    F ≅ free (F.functor.obj (𝟙_ C.carrier)) :=
  isoMk (NatIso.ofComponents (fun c : C.carrier => F.functor.mapIso (ρ_ c).symm ≪≫
      (Functor.LeftLinear.μₗIso F.functor c (𝟙_ C.carrier)).symm) fun {c c'} f => by
        change F.functor.map f ≫ F.functor.map (ρ_ c').inv ≫ δₗ F.functor c' (𝟙_ C.carrier) =
          (F.functor.map (ρ_ c).inv ≫ δₗ F.functor c (𝟙_ C.carrier)) ≫
            f ⊵ₗ F.functor.obj (𝟙_ C.carrier)
        have h := δₗ_naturality_left F.functor f (𝟙_ C.carrier)
        rw [Category.assoc, ← h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
        exact congrArg (F.functor.map · ≫ _) (rightUnitor_inv_naturality f)) fun c c' => by
    change δₗ F.functor c c' ≫ c ⊴ₗ (F.functor.map (ρ_ c').inv ≫ δₗ F.functor c' (𝟙_ C.carrier)) =
      (F.functor.map (ρ_ (c ⊗ c')).inv ≫ δₗ F.functor (c ⊗ c') (𝟙_ C.carrier)) ≫
        (αₗ c c' (F.functor.obj (𝟙_ C.carrier))).hom
    have h₁ := δₗ_associativity F.functor c c' (𝟙_ C.carrier)
    have h₂ := δₗ_naturality_right F.functor c (ρ_ c').inv
    rw [Category.assoc, h₁, MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% h₂,
      ← Functor.map_comp_assoc]
    refine congrArg (F.functor.map · ≫ _) ?_
    change c ◁ (ρ_ c').inv = (ρ_ (c ⊗ c')).inv ≫ (α_ c c' (𝟙_ C.carrier)).hom
    simp

/-- The components of `isoFree F`: the isomorphisms `F c ≅ F (c ⊗ 𝟙) ≅ c ⊙ₗ F 𝟙`. -/
@[simp]
theorem natTrans_isoFree_hom_app (F : CocontinuousModuleFunctor (BimodCatB.regular C) N)
    (c : C.carrier) :
    (natTrans (isoFree F).hom).app c =
      F.functor.map (ρ_ c).inv ≫ δₗ F.functor c (𝟙_ C.carrier) :=
  NatTrans.congr_app (natTrans_homMk (F := F) (G := free (F.functor.obj (𝟙_ C.carrier))) _ _) c

variable (N) in
/-- Evaluation at the unit object, as a functor from `Fun_C(C, N)` to `N`. -/
noncomputable abbrev evalUnit : CocontinuousModuleFunctor (BimodCatB.regular C) N ⥤ N.carrier :=
  forget (BimodCatB.regular C) N ⋙ (evaluation C.carrier N.carrier).obj (𝟙_ C.carrier)

variable (N) in
/-- Evaluation at the unit object is an equivalence from the category of cocontinuous module
functors `C → N` to `N`. -/
noncomputable def evalUnitEquivalence :
    CocontinuousModuleFunctor (BimodCatB.regular C) N ≌ N.carrier :=
  CategoryTheory.Equivalence.mk (evalUnit N) (freeFunctor N)
    (NatIso.ofComponents (fun F => isoFree F) fun {F G} η => by
      change η ≫ (isoFree G).hom = (isoFree F).hom ≫ freeMap ((natTrans η).app (𝟙_ C.carrier))
      ext (c : C.carrier)
      have h := isLeftModuleTransformation η c (𝟙_ C.carrier)
      rw [natTrans_comp, natTrans_comp, NatTrans.comp_app, NatTrans.comp_app,
        natTrans_isoFree_hom_app, natTrans_isoFree_hom_app, natTrans_freeMap_app]
      change (natTrans η).app c ≫ G.functor.map (ρ_ c).inv ≫ δₗ G.functor c (𝟙_ C.carrier) =
        (F.functor.map (ρ_ c).inv ≫ δₗ F.functor c (𝟙_ C.carrier)) ≫
          c ⊴ₗ (natTrans η).app (𝟙_ C.carrier)
      rw [Category.assoc, h]
      exact ((natTrans η).naturality_assoc (ρ_ c).inv _).symm)
    (NatIso.ofComponents (fun n => λₗ n) fun {n n'} f => by
      change (natTrans (freeMap f)).app (𝟙_ C.carrier) ≫ (λₗ n').hom = (λₗ n).hom ≫ f
      simp)

end CocontinuousModuleFunctor

end Published5
