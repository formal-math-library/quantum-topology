import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Linear
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.TensorCat.Basic

/-!
# The bicategory of finite semisimple module categories is locally linear

A module transformation between linear module functors on a semisimple category is determined by
its components at finitely many simple objects, so the spaces of module transformations are
finite dimensional, and whiskering is linear because it is computed componentwise.

* `CategoryTheory.SemisimpleModuleCat.locallyLinear`: the instance of `Bicategory.LocallyLinear`.
-/

universe v u w v₁ u₁

open CategoryTheory Limits MonoidalCategory Bicategory

namespace CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {L M N : SemisimpleModuleCat.{v, u} k A}

/-- The functor underlying a 1-morphism is additive. -/
theorem additive_functor (F : M ⟶ N) : F.functor.Additive := F.isRightExactLinear.1

/-- The functor underlying a 1-morphism is linear. -/
theorem linear_functor (F : M ⟶ N) : F.functor.Linear k := F.isRightExactLinear.2.1

/-- Module transformations are equal when their components are. -/
theorem hom₂_ext {F G : M ⟶ N} {s t : F ⟶ G} (h : ∀ m, s.1.app m = t.1.app m) : s = t :=
  Subtype.ext (NatTrans.ext (funext h))

/-- The component at an object, as a linear map on module transformations. -/
noncomputable def appLinearMap (F G : M ⟶ N) (m : M.carrier) :
    (F ⟶ G) →ₗ[k] (F.functor.obj m ⟶ G.functor.obj m) where
  toFun t := t.1.app m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The module transformations between two 1-morphisms form a finite-dimensional space. -/
theorem finite_hom₂ (F G : M ⟶ N) : Module.Finite k (F ⟶ G) := by
  obtain ⟨n, S, -, hall⟩ := TensorCat.IsFiniteAbelian.finite_simples (k := k) (C := M.carrier)
  have : ∀ i, Module.Finite k (F.functor.obj (S i) ⟶ G.functor.obj (S i)) := fun i =>
    TensorCat.IsLocallyFinite.finite_hom _ _
  refine Module.Finite.of_injective (LinearMap.pi fun i => appLinearMap F G (S i))
    fun s t h => hom₂_ext fun m => ?_
  obtain ⟨l, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject m
  have := additive_functor F
  have key : ∀ j, F.functor.map (b.ι j ≫ e.inv) ≫ s.1.app m =
      F.functor.map (b.ι j ≫ e.inv) ≫ t.1.app m := fun j => by
    obtain ⟨i, ⟨f⟩⟩ := hall (T j) (hT j)
    have h' : s.1.app (S i) = t.1.app (S i) := congrFun h i
    have hm : F.functor.map (f.inv ≫ b.ι j ≫ e.inv) ≫ s.1.app m =
        F.functor.map (f.inv ≫ b.ι j ≫ e.inv) ≫ t.1.app m := by
      rw [s.1.naturality, t.1.naturality, h']
    rw [F.functor.map_comp, Category.assoc, Category.assoc] at hm
    exact (cancel_epi (F.functor.map f.inv)).1 hm
  have htot : ∑ j, (e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv = 𝟙 m := by
    have h1 := congrArg (fun z => e.hom ≫ z ≫ e.inv) (IsBilimit.total hb)
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h1
  rw [← Category.id_comp (s.1.app m), ← Category.id_comp (t.1.app m), ← F.functor.map_id, ← htot,
    Functor.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by
    rw [F.functor.map_comp, Category.assoc, Category.assoc, key j]

/-- The bicategory of finite semisimple module categories is locally linear. -/
theorem locallyLinear : Bicategory.LocallyLinear k (SemisimpleModuleCat.{v, u} k A) where
  homFinite _ _ := ⟨finite_hom₂⟩
  whiskerLeft_add _ _ _ _ _ := hom₂_ext fun _ => rfl
  whiskerLeft_smul _ _ _ _ _ := hom₂_ext fun _ => rfl
  add_whiskerRight _ _ h := hom₂_ext fun _ =>
    haveI := additive_functor h
    h.functor.map_add
  smul_whiskerRight _ _ h := hom₂_ext fun _ =>
    haveI := linear_functor h
    h.functor.map_smul _ _

end CategoryTheory.SemisimpleModuleCat
