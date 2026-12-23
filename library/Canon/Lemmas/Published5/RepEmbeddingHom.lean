/-
Morphisms out of the equivariant objects of the representations of a group.
-/
import Canon.Lemmas.TensorCat.Gauging.UnitMultiple
import Canon.TensorCat.Gauging.RepEmbedding

/-!
# Morphisms out of the equivariant objects of representations

Let `V ↦ V ⊗ 𝟙` be the monoidal functor from the finite dimensional representations of a group to
the equivariant objects of a linear monoidal category with an action of the group.

## Main results

* `Published5.isUnitMultiple`: the object `V ⊗ 𝟙` is a direct sum of copies of the unit object.
* `Published5.hom_ext_tensor`: morphisms out of `(V ⊗ 𝟙) ⊗ (W ⊗ 𝟙)` are determined on the vectors.
* `Published5.map_smul_id`: the functors of the action are linear on the multiples of the identity
  of the unit object.
-/

namespace Published5

open CategoryTheory MonoidalCategory TensorCat TensorCat.Gauging
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C}
  {F : Rep.FinDim k G ⥤ Equivariant T} [F.Monoidal]
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)}
  (h : Equivariant.IsRepEmbeddingVia F e)

include h

/-- The object `V ⊗ 𝟙` is a multiple of the unit object through the vectors of `V`. -/
theorem isUnitMultiple (V : Rep.FinDim k G) : IsUnitMultiple (e V) := by
  have : Module.Finite k V.obj.V := V.property
  let b := Module.finBasis k V.obj.V
  have h1 (i) : ∃ p : (F.obj V).obj ⟶ 𝟙_ C, ∀ x, e V x ≫ p = b.repr x i • 𝟙 (𝟙_ C) := by
    obtain ⟨p, hp⟩ := (h.2.1 V (𝟙_ C)).2
      ((LinearMap.toSpanSingleton k (𝟙_ C ⟶ 𝟙_ C) (𝟙 _)).comp (b.coord i))
    exact ⟨p, fun x => LinearMap.congr_fun hp x⟩
  choose p hp using h1
  refine ⟨_, b, p, fun i j => ?_, (h.2.1 V _).1 (LinearMap.ext fun x => ?_)⟩
  · rw [hp, b.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · change e V x ≫ ∑ i, p i ≫ e V (b i) = e V x ≫ 𝟙 _
    rw [Preadditive.comp_sum, Category.comp_id]
    conv_rhs => rw [← b.sum_repr x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [reassoc_of% hp, Linear.smul_comp, Category.id_comp, map_smul]

/-- Morphisms out of `(V ⊗ 𝟙) ⊗ (W ⊗ 𝟙)` are determined on the tensor products of vectors. -/
theorem hom_ext_tensor {V W : Rep.FinDim k G} {X : C} {a b : (F.obj V).obj ⊗ (F.obj W).obj ⟶ X}
    (hab : ∀ x y, (e V x ⊗ₘ e W y) ≫ a = (e V x ⊗ₘ e W y) ≫ b) : a = b := by
  let m : (F.obj V).obj ⊗ (F.obj W).obj ≅ (F.obj (V ⊗ W)).obj :=
    (Equivariant.forget T).mapIso (μIso F V W)
  have hm (x : V.obj.V) (y : W.obj.V) : e (V ⊗ W) (x ⊗ₜ[k] y) ≫ m.inv =
      (λ_ (𝟙_ C)).inv ≫ (e V x ⊗ₘ e W y) := by
    rw [h.2.2.2.2 V W, ← Category.assoc, Iso.comp_inv_eq]
    rfl
  refine (cancel_epi m.inv).1 ((h.2.1 (V ⊗ W) X).1 (TensorProduct.ext' fun x y => ?_))
  change e (V ⊗ W) (x ⊗ₜ[k] y) ≫ m.inv ≫ a = e (V ⊗ W) (x ⊗ₜ[k] y) ≫ m.inv ≫ b
  rw [reassoc_of% hm, reassoc_of% hm, hab]

/-- The functors of the action are linear on the multiples of the identity of the unit object. -/
theorem map_smul_id (g : G) (c : k) : (T.F g).map (c • 𝟙 (𝟙_ C)) = c • 𝟙 _ := by
  let i : 𝟙_ C ≅ (F.obj (𝟙_ _)).obj := (Equivariant.forget T).mapIso (εIso F)
  have hi (a : k) : e (𝟙_ _) a = a • i.hom :=
    (congrArg _ (mul_one a).symm).trans (((e (𝟙_ _)).map_smul a (1 : k)).trans
      (congrArg _ h.2.2.2.1))
  have h1 (a : k) : (T.F g).map (a • i.hom) =
      η (T.F g) ≫ (a • i.hom) ≫ ((F.obj (𝟙_ _)).u g).inv := by
    have h2 := h.2.2.1 (𝟙_ _) g a
    rw [← hi, ← cancel_epi (ε (T.F g)), ← cancel_mono ((F.obj (𝟙_ _)).u g).hom, Category.assoc, h2]
    simp
  rw [← cancel_mono ((T.F g).map i.hom), ← Functor.map_comp, Linear.smul_comp, Linear.smul_comp,
    Category.id_comp, Category.id_comp, h1, ← one_smul k i.hom, h1]
  simp

end Published5
