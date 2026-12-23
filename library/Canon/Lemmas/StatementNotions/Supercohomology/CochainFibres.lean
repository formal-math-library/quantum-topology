import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Maps whose fibres are cochains

A map of simplicial sets whose fibres are the cochains of degree one with values in a fixed set is a
weak equivalence, since the space of these cochains is contractible: a cochain is pushed to a
constant one vertex by vertex.
-/

universe u v

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace StatementNotions

variable {X Y : SSet.{u}} {M : Type v} (f : X ⟶ Y)
  (γ : ∀ n : SimplexCategoryᵒᵖ, X.obj n → Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → M)

/-- A map of simplicial sets whose fibres are the cochains of degree one with values in a set `M` is
a weak equivalence. -/
theorem isWeakEquivalence_of_cochainFibres [Nonempty M]
    (hγ : ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : X.obj m) (a b : Fin (n.unop.len + 1)),
      γ n (X.map θ x) a b = γ m x (θ.unop.toOrderHom a) (θ.unop.toOrderHom b))
    (h : ∀ n, Function.Bijective fun x => (γ n x, f.app n x)) : IsWeakEquivalence f := by
  classical
  obtain ⟨z⟩ := ‹Nonempty M›
  let e (n : SimplexCategoryᵒᵖ) := Equiv.ofBijective _ (h n)
  have he {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
      (g : Fin (m.unop.len + 1) → Fin (m.unop.len + 1) → M) (y : Y.obj m) :
      X.map θ ((e m).symm (g, y)) = (e n).symm (fun a b =>
        g (θ.unop.toOrderHom a) (θ.unop.toOrderHom b), Y.map θ y) := by
    refine ((e n).symm_apply_eq.2 ?_).symm
    have h₁ := (e m).apply_symm_apply (g, y)
    refine Prod.ext (funext₂ fun a b => ?_) ?_
    · exact (congrFun (congrFun (congrArg Prod.fst h₁) _) _).symm.trans (hγ θ _ a b).symm
    · exact (congrArg (Y.map θ) (congrArg Prod.snd h₁)).symm.trans
        (ConcreteCategory.congr_hom (f.naturality θ) _).symm
  have hf (n : SimplexCategoryᵒᵖ) (g : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → M)
      (y : Y.obj n) : f.app n ((e n).symm (g, y)) = y :=
    congrArg Prod.snd ((e n).apply_symm_apply (g, y))
  let s : Y ⟶ X :=
    { app n := ↾fun y => (e n).symm (fun _ _ => z, y)
      naturality m n θ := by
        ext y
        exact (he θ (fun _ _ => z) y).symm }
  refine isWeakEquivalence_of_homotopyInverse f s (HomotopyClass.mk_eq_of_homotopy ?_)
    (congrArg HomotopyClass.mk ?_)
  · exact
      { h :=
          { app n := ↾fun x => (e n).symm (fun a b =>
              if SSet.stdSimplex.asOrderHom x.2 a = 0 then z else γ n x.1 a b, f.app n x.1)
            naturality m n θ := by
              ext ⟨x, ε⟩
              refine Eq.trans ?_ (he θ _ _).symm
              refine congrArg (e n).symm (Prod.ext (funext₂ fun a b => ?_) ?_)
              · exact congrArg (ite _ z) (hγ θ x a b)
              · exact ConcreteCategory.congr_hom (f.naturality θ) x }
        h₀ := by
          ext n x
          refine congrArg (e n).symm (Prod.ext (funext₂ fun a b => ?_) rfl)
          exact (if_pos rfl : (if (0 : Fin 2) = 0 then z else γ n x a b) = z)
        h₁ := by
          ext n x
          refine Eq.trans ?_ ((e n).symm_apply_apply x)
          refine congrArg (e n).symm (Prod.ext (funext₂ fun a b => ?_) rfl)
          exact (if_neg (by decide) : (if (1 : Fin 2) = 0 then z else γ n x a b) = γ n x a b)
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  · ext n y
    exact hf n _ y

end StatementNotions
