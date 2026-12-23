import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.Evaluation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.ToRouquier

/-!
# Evaluating dots and crossings of upward strands

In a representation of Rouquier's algebra the dots and upward crossings of the categorified
quantum group act by the dot and the crossing of the representation, at their place in the
sequence.

## Main statements

* `Canon.CategorifiedQuantumGroup.actionHom_upwardDot`,
  `Canon.CategorifiedQuantumGroup.actionHom_upwardCrossing`: the two evaluations.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe u v w

variable {I : Type u} {X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Field k] {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} [P.IsCyclic]
  {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  {A : TwoKacMoody.Action k C I} {lam : X} {M : C}

namespace CategorifiedQuantumGroup

open SignedIndex
open GradedTwoQuiver hiding degree source target

/-- A generator with strands beside it acts at its place. -/
lemma actionHom_slice (l r : SignedSequence I) (g : Generator I) :
    actionHom (toRouquier R P) A lam M (l ++ g.source ++ r) (l ++ g.target ++ r)
        ((quiver R).slice k l g r) =
      eqToHom (by rw [TwoKacMoody.Action.pathObj_append, TwoKacMoody.Action.pathObj_append]) ≫
        A.pathMap l (A.eval R.toGeneralized (TwoKacMoody.Generator.degree R)
          (lam + (TwoKacMoody.Brundan.qA R).pathWeight r) (A.pathObj r M) g.source g.target
          ((toRouquier R P).map (lam + (quiver R).pathWeight r) g)) ≫
        eqToHom (by rw [TwoKacMoody.Action.pathObj_append, TwoKacMoody.Action.pathObj_append]) := by
  rw [actionHom_apply, TwoPresentation.GeneratorMap.onDiagrams_slice,
    TwoKacMoody.Action.eval_whisker l r
      (homogeneousDiagrams_le _ _ _ _ ((toRouquier R P).map_mem _ g))]

/-- A dot on upward strands is the dot at its place. -/
theorem actionHom_upwardDot (l₁ l₂ : List I) (i : I) {x : SignedSequence I}
    (hx : x = (l₁ ++ i :: l₂).map pos) {a : ℕ} (ha : a = l₁.length) :
    ∀ (h₁ : A.pathObj x M =
        A.pathObj (l₁.map pos) ((A.G (pos i)).obj (A.pathObj (l₂.map pos) M)))
      (h₂ : A.pathObj (l₁.map pos) ((A.G (pos i)).obj (A.pathObj (l₂.map pos) M)) =
        A.pathObj x M),
    actionHom (toRouquier R P) A lam M x x (upwardDot k R (l₁ ++ i :: l₂) a) =
      eqToHom h₁ ≫ A.pathMap (l₁.map pos) ((A.dot i).app (A.pathObj (l₂.map pos) M)) ≫
        eqToHom h₂ := by
  obtain rfl : x = l₁.map pos ++ [pos i] ++ l₂.map pos := by simp [hx]
  intro h₁ h₂
  rw [upwardDot_append _ _ _ ha]
  refine (actionHom_slice (g := Generator.dot (pos i)) _ _).trans ?_
  exact congrArg (fun f => eqToHom h₁ ≫ A.pathMap (l₁.map pos) f ≫ eqToHom h₂)
    (TwoKacMoody.Action.eval_gen (.dot i))

/-- A crossing of upward strands is the crossing at its place. -/
theorem actionHom_upwardCrossing (l₁ l₂ : List I) (i j : I) {x y : SignedSequence I}
    (hx : x = (l₁ ++ i :: j :: l₂).map pos) (hy : y = (l₁ ++ j :: i :: l₂).map pos) {a : ℕ}
    (ha : a = l₁.length) :
    ∀ (h₁ : A.pathObj x M = A.pathObj (l₁.map pos)
        ((A.G (pos i)).obj ((A.G (pos j)).obj (A.pathObj (l₂.map pos) M))))
      (h₂ : A.pathObj (l₁.map pos)
        ((A.G (pos j)).obj ((A.G (pos i)).obj (A.pathObj (l₂.map pos) M))) = A.pathObj y M),
    actionHom (toRouquier R P) A lam M x y (upwardCrossing k R (l₁ ++ i :: j :: l₂) a) =
      eqToHom h₁ ≫ A.pathMap (l₁.map pos) (A.crossApp i j (A.pathObj (l₂.map pos) M)) ≫
        eqToHom h₂ := by
  obtain rfl : x = l₁.map pos ++ [pos i, pos j] ++ l₂.map pos := by simp [hx]
  obtain rfl : y = l₁.map pos ++ [pos j, pos i] ++ l₂.map pos := by simp [hy]
  intro h₁ h₂
  rw [upwardCrossing_append _ _ _ _ ha]
  refine (actionHom_slice (g := Generator.crossUp i j) _ _).trans ?_
  exact congrArg (fun f => eqToHom h₁ ≫ A.pathMap (l₁.map pos) f ≫ eqToHom h₂)
    (TwoKacMoody.Action.eval_gen (.cross i j))

end CategorifiedQuantumGroup

end Canon

end
