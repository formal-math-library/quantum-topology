import Canon.Lemmas.MainEquivalence.Kernels.AdditiveValues
import Canon.Lemmas.MainEquivalence.Kernels.PointValuesExistence
import Canon.Lemmas.MainEquivalence.Kernels.PulledValues
import Canon.Lemmas.MainEquivalence.Kernels.SimpleValues
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Values at points of contravariant functors

Let the maps between the values of a contravariant functor `K` on a semisimple category with duals
have products.  If there are no maps from the value at the unit to those at the other simple
objects, and its endomorphisms are the functions on a set, then the opposites of the maps between
values are families of maps over this set.

## Main results

* `CategoryTheory.Functor.eq_zero_of_simple`: maps from the unit to the values of a monoidal functor
  vanish if the opposite ones do.
* `CategoryTheory.exists_pointValues_op`
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Opposite TensorCat

namespace CategoryTheory

/-- **There are no maps from the unit to the values of simple objects** other than the unit if there
are none from these to the unit and the objects have duals. -/
theorem Functor.eq_zero_of_simple {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Abelian C]
    [MonoidalPreadditive C] [IsSemisimple C] [Simple (𝟙_ C)] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
    [MonoidalCategory 𝒜] [Preadditive 𝒜] [MonoidalPreadditive 𝒜] (G : C ⥤ 𝒜) [G.Monoidal]
    [G.Additive] (hC : ∀ X : C, ∃ X' : C, Nonempty (ExactPairing X X'))
    (h : ∀ V : C, Simple V → IsEmpty (V ≅ 𝟙_ C) → ∀ f : G.obj V ⟶ 𝟙_ 𝒜, f = 0) {V : C} [Simple V]
    (hV : IsEmpty (V ≅ 𝟙_ C)) (g : 𝟙_ 𝒜 ⟶ G.obj V) : g = 0 := by
  obtain ⟨W, ⟨_⟩⟩ := hC V
  let _ := Functor.Monoidal.mapExactPairing G V W
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject W
  have h₁ (f : G.obj W ⟶ 𝟙_ 𝒜) : f = 0 := by
    have h₁ : ∑ j, e.hom ≫ (b.π j ≫ b.ι j) ≫ e.inv = 𝟙 W := by
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, Limits.IsBilimit.total hb,
        Category.id_comp, e.hom_inv_id]
    rw [← Category.id_comp f, ← G.map_id, ← h₁, G.map_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Category.assoc, G.map_comp, G.map_comp, Category.assoc, Category.assoc,
      h _ (hS i) ⟨fun j => ?_⟩ (G.map (b.ι i ≫ e.inv) ≫ f), Limits.comp_zero, Limits.comp_zero]
    let u : 𝟙_ C ⟶ W := j.inv ≫ b.ι i ≫ e.inv
    let t := tensorRightHomEquiv (𝟙_ C) V W (𝟙_ C)
    have hu : (λ_ V).inv ≫ t.symm (u ≫ (λ_ W).inv) ≠ 0 := fun h₀ => by
      have h₂ : u ≫ (λ_ W).inv = 0 := by
        rw [← t.apply_symm_apply (u ≫ _),
          (cancel_epi (λ_ V).inv).1 (h₀.trans Limits.comp_zero.symm)]
        simp [t, tensorRightHomEquiv]
      have h₃ : u ≫ e.hom ≫ b.π i ≫ j.hom = 𝟙 _ := by simp [u]
      rw [(cancel_mono (λ_ W).inv).1 (h₂.trans Limits.zero_comp.symm), Limits.zero_comp] at h₃
      exact id_nonzero (𝟙_ C) h₃.symm
    have := isIso_of_hom_simple hu
    exact hV.false (asIso ((λ_ V).inv ≫ t.symm (u ≫ (λ_ W).inv)))
  let t := tensorLeftHomEquiv (𝟙_ 𝒜) (G.obj V) (G.obj W) (𝟙_ 𝒜)
  rw [← cancel_mono (ρ_ _).inv, Limits.zero_comp, ← t.apply_symm_apply (g ≫ _),
    ← Iso.hom_inv_id_assoc (ρ_ (G.obj W)) (t.symm _), h₁ (_ ≫ t.symm _), Limits.comp_zero]
  simp [t, tensorLeftHomEquiv]

variable {k : Type*} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C] [IsSemisimple C]
  [Simple (𝟙_ C)] {D : Type u₂} [Category.{v₂} D] [Preadditive D] {K : Cᵒᵖ ⥤ D} [K.Additive]
  (m : ValueTensor K) {B : Type*}

/-- **Values at points of the maps between values of a contravariant functor.** -/
theorem exists_pointValues_op (hC : ∀ X : C, ∃ X' : C, Nonempty (ExactPairing X X'))
    (h : ∀ V : C, Simple V → IsEmpty (V ≅ 𝟙_ C) →
      ∀ g : K.obj (op (𝟙_ C)) ⟶ K.obj (op V), g = 0)
    (φ : End (K.obj (op (𝟙_ C))) ≃+* (B → k))
    (hφ : ∀ (c : k) (b : B), φ (K.map (c • 𝟙 (𝟙_ C)).op) b = c) :
    Nonempty (PointValues m.op.toValues B) := by
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have := m.op.monoidalPreadditive_of_additive
  have : m.op.toValues.Additive := ⟨K.rightOp.map_add⟩
  let ψ : End (𝟙_ m.op.Values) ≃+* (B → k) :=
    { toFun r := φ (Quiver.Hom.unop r)
      invFun x := (φ.symm x).op
      left_inv r := congrArg Quiver.Hom.op (φ.symm_apply_apply _)
      right_inv x := φ.apply_symm_apply x
      map_mul' r s := (φ.map_mul _ _).trans (mul_comm _ _)
      map_add' r s := φ.map_add _ _ }
  refine exists_pointValues hC (fun X => m.op.toValues.mem_closure_of_simple fun V _ hV =>
    m.op.toValues.eq_zero_of_simple hC (fun W hW hW' f =>
      congrArg Quiver.Hom.op (h W hW hW' (Quiver.Hom.unop f))) hV) ψ fun c b => ?_
  exact (congrArg (φ · b) ((Category.comp_id _).trans (Category.id_comp _))).trans (hφ c b)

end CategoryTheory
