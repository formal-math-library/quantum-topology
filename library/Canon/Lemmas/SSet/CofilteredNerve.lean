import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.SSet.FilteredContractible
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Nerves of cofiltered categories are weakly contractible

A map from a finite simplicial set to the nerve of a cofiltered category sees only finitely many
objects and arrows, so it lifts to the category under an object lying over all of them, and is
homotopic to a constant map.

## Main results

* `SSet.isContractible_nerve_of_isCofiltered`
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

variable {I : Type (max u v)} [Category.{v} I]

/-- The nerve of a cofiltered category is weakly contractible. -/
theorem isContractible_nerve_of_isCofiltered [IsCofiltered I] : IsContractible (nerve I) := by
  classical
  refine isContractible_of_finite_eqvGen_homotopy fun S _ s => ?_
  have := Fintype.ofFinite (S _⦋0⦌)
  have := Fintype.ofFinite (S _⦋1⦌)
  let O : Finset I := Finset.univ.image fun x : S _⦋0⦌ =>
    (show ComposableArrows I 0 from s.app _ x).obj 0
  have hO : ∀ {d : SimplexCategoryᵒᵖ} (σ : S.obj d) (i : Fin (d.unop.len + 1)),
      (show ComposableArrows I d.unop.len from s.app d σ).obj i ∈ O := fun {d} σ i => by
    refine Finset.mem_image.2
      ⟨S.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ, Finset.mem_univ _, ?_⟩
    rw [NatTrans.naturality_apply]
    rfl
  let H : Finset (Σ' (X Y : I) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    Finset.univ.image fun x : S _⦋1⦌ =>
      ⟨_, _, hO x 0, hO x 1,
        (show ComposableArrows I 1 from s.app _ x).map (homOfLE (Fin.zero_le 1))⟩
  obtain ⟨o, T, hT⟩ := IsCofiltered.inf_exists O H
  have hH : ∀ {d : SimplexCategoryᵒᵖ} (σ : S.obj d) {i j : Fin (d.unop.len + 1)} (f : i ⟶ j),
      T (hO σ i) ≫ (show ComposableArrows I d.unop.len from s.app d σ).map f = T (hO σ j) :=
    fun {d} σ {i j} f => by
    refine hT (hO σ i) (hO σ j) (Finset.mem_image.2
      ⟨S.map (SimplexCategory.mkOfLe i j (leOfHom f)).op σ, Finset.mem_univ _, ?_⟩)
    have key : ∀ (c : ComposableArrows I 1) (h₀ : c.obj 0 ∈ O) (h₁ : c.obj 1 ∈ O)
        (c' : ComposableArrows I 1) (h₀' : c'.obj 0 ∈ O) (h₁' : c'.obj 1 ∈ O), c = c' →
        (⟨_, _, h₀, h₁, c.map (homOfLE (Fin.zero_le 1))⟩ :
          Σ' (X Y : I) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) =
        ⟨_, _, h₀', h₁', c'.map (homOfLE (Fin.zero_le 1))⟩ := by
      intros; subst_vars; rfl
    exact key _ _ _ ((nerve I).map (SimplexCategory.mkOfLe i j (leOfHom f)).op (s.app d σ))
      (hO σ i) (hO σ j) (NatTrans.naturality_apply s _ σ)
  let t : S ⟶ nerve (Under o) :=
    { app := fun d => ↾fun σ =>
        Functor.toUnder (show ComposableArrows I d.unop.len from s.app d σ) o (fun i => T (hO σ i))
          fun f => hH σ f
      naturality := fun d d' φ => by
        refine ConcreteCategory.hom_ext _ _ fun σ => ?_
        have key : ∀ {m : ℕ} (F G : ComposableArrows I m) (hF : ∀ i, F.obj i ∈ O)
            (hG : ∀ i, G.obj i ∈ O) (hF' : ∀ {i j} (f : i ⟶ j), T (hF i) ≫ F.map f = T (hF j))
            (hG' : ∀ {i j} (f : i ⟶ j), T (hG i) ≫ G.map f = T (hG j)), F = G →
            Functor.toUnder F o (fun i => T (hF i)) hF' =
              Functor.toUnder G o (fun i => T (hG i)) hG' := by
          intros; subst_vars; rfl
        exact key _ _ (hO _) (fun i => hO σ (φ.unop.toOrderHom i)) (hH _) (fun f => hH σ _)
          (NatTrans.naturality_apply s φ σ) }
  have ht : t ≫ (nerveMap (Under.forget o) : nerve (Under o) ⟶ nerve I) = s := rfl
  let α : (Functor.const (Under o)).obj o ⟶ Under.forget o :=
    { app := fun z => z.hom
      naturality := fun z z' g => (Category.id_comp _).trans (Under.w g).symm }
  refine ⟨nerveEquiv.symm o, .symm _ _ (.rel _ _
    ⟨RelativeMorphism.Homotopy.mk (t ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α) ?_ ?_
      (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩)⟩
  · rw [ι₀_comp_assoc, InfinityCat.ι₀_nerveHomotopy, InfinityCat.nerveMap_const]
    exact comp_const t _
  · rw [ι₁_comp_assoc, InfinityCat.ι₁_nerveHomotopy, ht]
    rfl

end SSet
