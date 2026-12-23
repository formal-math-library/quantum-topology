import Canon.Lemmas.Bordism.Higher.IntSimplex

/-!
# Homotopies from operations on the values at the vertices

An operation that takes a simplex and a real number for each of its vertices, naturally in the
maps of simplices, is a homotopy between the maps that it gives with all the numbers zero and
with all equal to one: the number of a vertex is its image in the interval.

## Main results

* `TangleGeneral.mk_eq_of_vertexValues`: such maps have the same homotopy class.
-/

open CategoryTheory Simplicial MonoidalCategory

namespace TangleGeneral

variable {X Y : SSet.{0}}

/-- The homotopy given by an operation on the values at the vertices. -/
noncomputable def vertexHomotopy
    (H : ∀ L : SimplexCategoryᵒᵖ, (Fin (L.unop.len + 1) → ℝ) → X.obj L → Y.obj L)
    (hH : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (c : Fin (L.unop.len + 1) → ℝ) (x : X.obj L),
      Y.map φ (H L c x) = H L' (c ∘ φ.unop.toOrderHom) (X.map φ x)) :
    X ⊗ (Δ[1] : SSet.{0}) ⟶ Y where
  app L := TypeCat.ofHom fun p =>
    H L (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) p.1
  naturality L L' φ := by
    ext p : 3
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
    exact (hH φ (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) p.1).symm

/-- **An operation on the values at the vertices joins its maps at zero and at one.** -/
theorem mk_eq_of_vertexValues {f₀ f₁ : X ⟶ Y}
    (H : ∀ L : SimplexCategoryᵒᵖ, (Fin (L.unop.len + 1) → ℝ) → X.obj L → Y.obj L)
    (hH : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (c : Fin (L.unop.len + 1) → ℝ) (x : X.obj L),
      Y.map φ (H L c x) = H L' (c ∘ φ.unop.toOrderHom) (X.map φ x))
    (h₀ : ∀ L x, H L (fun _ => 0) x = f₀.app L x) (h₁ : ∀ L x, H L (fun _ => 1) x = f₁.app L x) :
    HigherCat.HomotopyClass.mk f₀ = HigherCat.HomotopyClass.mk f₁ :=
  HigherCat.HomotopyClass.mk_eq_of_homotopy
    (⟨{ h := vertexHomotopy H hH
        h₀ := by
          refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_
          exact (congrArg (fun c => H L c x) (funext fun _ => Nat.cast_zero)).trans (h₀ L x)
        h₁ := by
          refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_
          exact (congrArg (fun c => H L c x) (funext fun _ => Nat.cast_one)).trans (h₁ L x)
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }⟩ : Nonempty (SSet.Homotopy f₀ f₁)).some

end TangleGeneral
