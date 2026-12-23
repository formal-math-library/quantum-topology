/-
Morphisms from a family of objects with scalar endomorphisms.
-/
import Canon.Lemmas.Semisimple.Completeness
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Morphisms out of a Hom-orthogonal family

Let `X : I → C` be a Hom-orthogonal family with scalar endomorphisms such that every object is a
finite direct sum of members. Then `Z ↦ (X i ⟶ Z)_i` is fully faithful, and it takes every
family of finite dimensions when `C` has finite biproducts.

## Main statements

* `CategoryTheory.Semisimple.Decomposition.hom_ext`: faithfulness.
* `CategoryTheory.Semisimple.Decomposition.exists_comp_eq`: fullness.
* `CategoryTheory.Semisimple.finrank_hom_biproduct`: the dimensions of a sum of members.
-/

open CategoryTheory Limits Module

namespace CategoryTheory.Semisimple

universe v u w

variable {C : Type u} [Category.{v} C] [Preadditive C] {I : Type w} {X : I → C}

/-- A morphism out of a decomposed object is determined by its composites with the morphisms from
the members. -/
theorem Decomposition.hom_ext {Z W : C} (D : Decomposition X Z) {f g : Z ⟶ W}
    (h : ∀ i (u : X i ⟶ Z), u ≫ f = u ≫ g) : f = g := by
  rw [← D.total_comp f, ← D.total_comp g]
  exact Finset.sum_congr rfl fun j _ => by rw [h]

variable {k : Type*} [Field k] [Linear k C]

/-- Every family of linear maps between the morphism spaces from the members is given by
composition with a morphism. -/
theorem Decomposition.exists_comp_eq {Z W : C} (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (g : ∀ i, (X i ⟶ Z) →ₗ[k] (X i ⟶ W)) : ∃ f : Z ⟶ W, ∀ i u, u ≫ f = g i u := by
  refine ⟨∑ j, D.π j ≫ g _ (D.ι j), fun i u => ?_⟩
  conv_rhs => rw [← D.comp_total u, map_sum]
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Category.assoc]
  generalize u ≫ D.π j = v
  by_cases hij : i = D.idx j
  · subst hij
    obtain ⟨c, rfl⟩ := hs _ v
    rw [Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp, map_smul]
  · rw [o.eq_zero hij v, zero_comp, zero_comp, map_zero]

/-- In the biproduct of `d i` copies of each member `X i`, the morphisms from `X i` form a space of
dimension `d i`. -/
theorem finrank_hom_biproduct [Fintype I] [HasFiniteBiproducts C] (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (d : I → ℕ)
    (i : I) : finrank k (X i ⟶ ⨁ fun t : (Σ j, Fin (d j)) => X t.1) = d i := by
  classical
  have hfin : ∀ t : (Σ j, Fin (d j)), Module.Finite k (X i ⟶ X t.1) := by
    rintro ⟨j, μ⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨⟨{𝟙 (X i)}, by
        rw [Finset.coe_singleton, Submodule.eq_top_iff']
        exact fun f => Submodule.mem_span_singleton.2 ((hs i f).imp fun c hc => hc.symm)⟩⟩
    · have := o hij
      exact Module.Finite.of_finite
  have he : (X i ⟶ ⨁ fun t : (Σ j, Fin (d j)) => X t.1) ≃ₗ[k]
      ((t : Σ j, Fin (d j)) → (X i ⟶ X t.1)) :=
    { toFun := fun f t => f ≫ biproduct.π _ t
      map_add' := fun f g => funext fun t => Preadditive.add_comp _ _ _ f g _
      map_smul' := fun c f => funext fun t => Linear.smul_comp _ _ _ c f _
      invFun := fun g => biproduct.lift g
      left_inv := fun f => biproduct.hom_ext _ _ fun t => by simp
      right_inv := fun g => funext fun t => by simp }
  rw [he.finrank_eq, finrank_pi_fintype k, Fintype.sum_sigma,
    Finset.sum_eq_single i (fun j _ hji => Finset.sum_eq_zero fun μ _ => ?_)
      (fun h => absurd (Finset.mem_univ i) h)]
  · have h1 : finrank k (X i ⟶ X i) = 1 :=
      finrank_eq_one _ (h0 i) fun f => (hs i f).imp fun c hc => hc.symm
    simp [h1]
  · have := o (Ne.symm hji)
    exact finrank_zero_of_subsingleton

end CategoryTheory.Semisimple
