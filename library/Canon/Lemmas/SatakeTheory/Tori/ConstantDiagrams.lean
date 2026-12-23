import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Constant diagrams

Evaluation at a final vertex of `K` is left adjoint to the functor that sends an object to the
constant map on `K`, so this functor is fully faithful.

See more: Lurie, *Higher topos theory*, Section 4.2.4.

## Main results

* `InfinityCat.isFullyFaithful_constFunctor`: simplicial sets that contract to a final vertex.
* `InfinityCat.isFullyFaithful_constFunctor_nerve`: categories with a terminal object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The values of constant maps. -/
theorem whiskerLeft_constFunctor_ev {K L V : SSet.{u}} (c : L ⟶ V) :
    K ◁ (c ≫ constFunctor K V) ≫ (ihom.ev K).app V = snd K L ≫ c := by
  rw [whiskerLeft_comp, Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  exact whiskerLeft_snd _ _

variable {K V : SSet.{u}} [Quasicategory V] {k : K _⦋0⦌} {h : K ⊗ Δ[1] ⟶ K}

/-- **Constant maps are fully faithful** on a simplicial set that contracts to a final vertex. -/
theorem isFullyFaithful_constFunctor (h₀ : ι₀ ≫ h = 𝟙 K) (h₁ : ι₁ ≫ h = SSet.const k)
    (hk : lift (SSet.const k) (𝟙 Δ[1]) ≫ h = SSet.const k) :
    IsFullyFaithful (constFunctor K V) := by
  have hV : Quasicategory ((ihom K).obj V) := inferInstance
  have e₁ : constFunctor K V ≫ evalAt V k = 𝟙 V := by
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]
  have e₂ : precompTransformation V h ≫ evalAt V k = fst _ _ ≫ evalAt V k := by
    have e : lift (SSet.const k) (𝟙 _) ≫ shuffle K ((ihom K).obj V) Δ[1] ≫ h ▷ _ =
        lift (SSet.const k) (fst _ _) := by
      have e' : lift (SSet.const k) (𝟙 _) ≫ shuffle K ((ihom K).obj V) Δ[1] =
          lift (snd _ _ ≫ lift (SSet.const k) (𝟙 _)) (fst _ _) := rfl
      rw [reassoc_of% e', lift_whiskerRight, Category.assoc, hk, comp_const]
    rw [comp_evalAt, comp_evalAt, precompTransformation, MonoidalClosed.uncurry_curry,
      reassoc_of% e, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
  have e₃ : (constFunctor K V ▷ Δ[1]) ≫ precompTransformation V h = fst _ _ ≫ constFunctor K V := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [precompTransformation, ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd]
    have e : K ◁ constFunctor K V ▷ Δ[1] ≫ shuffle K ((ihom K).obj V) Δ[1] ≫ h ▷ _ =
        lift (K ◁ snd _ _ ≫ h) (snd _ _ ≫ fst _ _) ≫ K ◁ constFunctor K V := rfl
    rw [reassoc_of% e, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, lift_snd]
  have e₄ : (MonoidalClosed.pre (SSet.const k : K ⟶ K)).app V = evalAt V k ≫ constFunctor K V := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, whiskerLeft_snd]
    rfl
  let adj : InfinityCat.Adjunction (C := (⟨_, hV⟩ : SSet.QCat.{u})) (D := ⟨V, inferInstance⟩)
      (ObjectProperty.homMk (evalAt V k)) (ObjectProperty.homMk (constFunctor K V)) :=
    { unit := precompTransformation V h
      counit := fst _ _
      ι₀_unit := (lift_const_precompTransformation _ _).trans ((congrArg
        (fun f => (MonoidalClosed.pre f).app V) h₀).trans (by rw [MonoidalClosed.pre_id]; rfl))
      ι₁_unit := (lift_const_precompTransformation _ _).trans ((congrArg
        (fun f => (MonoidalClosed.pre f).app V) h₁).trans e₄)
      ι₀_counit := (ι₀_fst _).trans e₁.symm
      ι₁_counit := ι₁_fst _
      left_triangle := ⟨fst _ _ ≫ evalAt V k, (whiskerLeft_fst_assoc _ _ _).trans e₂.symm,
        (whiskerLeft_fst_assoc _ _ _).trans (whiskerRight_fst _ _).symm,
        whiskerLeft_fst_assoc _ _ _⟩
      right_triangle := ⟨fst _ _ ≫ constFunctor K V, (whiskerLeft_fst_assoc _ _ _).trans e₃.symm,
        whiskerLeft_fst_assoc _ _ _, whiskerLeft_fst_assoc _ _ _⟩ }
  exact adj.isFullyFaithful_of_counit fun v => isInvertibleEdge_of_edge_eq (f := Edge.id v)
    (component_fst_comp (𝟙 V) v).symm (isInvertibleEdge_id _)

/-- **Constant diagrams are fully faithful** on a category with a terminal object. -/
theorem isFullyFaithful_constFunctor_nerve {D : Type u} [Category.{0} D] {t : D}
    (ht : IsTerminal t) : IsFullyFaithful (constFunctor (nerve D) V) := by
  let η : 𝟭 D ⟶ (Functor.const D).obj t :=
    { app := ht.from
      naturality := fun _ _ _ => ht.hom_ext _ _ }
  refine isFullyFaithful_constFunctor (k := nerveEquiv.symm t) (h := nerveHomotopy η)
    (ι₀_nerveHomotopy η) ((ι₁_nerveHomotopy η).trans (nerveMap_const t))
    (SSet.yonedaEquiv.injective ((component_nerveHomotopy η t).trans ?_))
  exact ComposableArrows.ext₁ rfl rfl (ht.hom_ext _ _)

end InfinityCat
