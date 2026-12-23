import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpan

/-!
# Transformations of strict squares

A transformation of commutative squares of a simplicial category gives a homotopy of the squares of
its coherent nerve. Transformations out of a square are given by four components.

## Main definitions

* `CoherentNerve.strictHomotopy`: the homotopy.
* `CoherentNerve.squareOfHom`: the transformation with given components.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

noncomputable section

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type u} [Category.{v} C]

section Homotopy

variable [SimplicialCategory C] {S S' : Fin 2 × Fin 2 ⥤ C} (τ : S ⟶ S')

/-- The homotopy of squares given by a transformation of commutative squares. -/
def strictHomotopy : ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ SimplicialNerve C where
  app d := ↾fun x => (ofNerve C).app d ((squareVertices x.1).monotone.functor.prod'
    ((stdSimplex.asOrderHom x.2).monotone.functor ⋙ ComposableArrows.mk₁ τ) ⋙
      evaluationUncurried (Fin 2 × Fin 2) C)
  naturality d d' θ := by
    ext x
    exact NatTrans.naturality_apply (ofNerve C) θ ((squareVertices x.1).monotone.functor.prod'
      ((stdSimplex.asOrderHom x.2).monotone.functor ⋙ ComposableArrows.mk₁ τ) ⋙
        evaluationUncurried (Fin 2 × Fin 2) C)

/-- The homotopy starts at the first square. -/
theorem ι₀_strictHomotopy : ι₀ ≫ strictHomotopy τ = strictSquare S := by
  ext d x
  refine congrArg ((ofNerve C).app d) (Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_)
  exact Category.comp_id _

/-- The homotopy ends at the second square. -/
theorem ι₁_strictHomotopy : ι₁ ≫ strictHomotopy τ = strictSquare S' := by
  ext d x
  refine congrArg ((ofNerve C).app d) (Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_)
  exact Category.comp_id _

/-- The components of the homotopy. -/
theorem component_strictHomotopy (i j : Fin 2) :
    yonedaEquiv (lift (SSet.const (unitSquareVertex i j)) (𝟙 (Δ[1] : SSet.{max u v})) ≫
      strictHomotopy τ) = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app (i, j))) := by
  refine congrArg ((ofNerve C).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (· ≫ τ.app (i, j)) (S.map_id (i, j))).trans (Category.id_comp _)

end Homotopy

variable {a b c d : C} {i : a ⟶ b} {f : a ⟶ c} {p : b ⟶ d} {q : c ⟶ d} (w : i ≫ p = f ≫ q)
  {S : Fin 2 × Fin 2 ⥤ C}

/-- The transformation out of a commutative square with given components. -/
def squareOfHom (α : ∀ x, (squareOf w).obj x ⟶ S.obj x)
    (h₁ : i ≫ α (1, 0) =
      α (0, 0) ≫ S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0))))
    (h₂ : f ≫ α (0, 1) =
      α (0, 0) ≫ S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1))))
    (h₃ : p ≫ α (1, 1) =
      α (1, 0) ≫ S.map (homOfLE (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1))))
    (h₄ : q ≫ α (1, 1) =
      α (0, 1) ≫ S.map (homOfLE (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)))) :
    squareOf w ⟶ S where
  app := α
  naturality x y h := by
    have hid (x) (h : x ≤ x) : (squareOf w).map (homOfLE h) ≫ α x = α x ≫ S.map (homOfLE h) :=
      ((congrArg (· ≫ α x) ((squareOf w).map_id x)).trans (Category.id_comp _)).trans
        ((congrArg (α x ≫ ·) (S.map_id x)).trans (Category.comp_id _)).symm
    have k₁ := (congrArg (· ≫ α (1, 0)) (squareOf_first w (by decide))).trans h₁
    have k₂ := (congrArg (· ≫ α (0, 1)) (squareOf_second w (by decide))).trans h₂
    have k₃ := (congrArg (· ≫ α (1, 1)) (squareOf_third w (by decide))).trans h₃
    have k₄ := (congrArg (· ≫ α (1, 1)) (squareOf_fourth w (by decide))).trans h₄
    have hcomp {x y z : Fin 2 × Fin 2} {f : x ≤ y} {g : y ≤ z}
        (hf : (squareOf w).map (homOfLE f) ≫ α y = α x ≫ S.map (homOfLE f))
        (hg : (squareOf w).map (homOfLE g) ≫ α z = α y ≫ S.map (homOfLE g)) :
        (squareOf w).map (homOfLE (f.trans g)) ≫ α z = α x ≫ S.map (homOfLE (f.trans g)) := by
      refine (congrArg (· ≫ α z) ((squareOf w).map_comp (homOfLE f) (homOfLE g))).trans ?_
      refine Eq.trans ?_ (congrArg (α x ≫ ·) (S.map_comp (homOfLE f) (homOfLE g))).symm
      rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]
    have hxy := leOfHom h
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂
    all_goals first
      | exact hid _ hxy
      | exact k₁
      | exact k₂
      | exact k₃
      | exact k₄
      | exact hcomp k₁ k₃
      | exact absurd hxy (by decide)

end CoherentNerve

end
