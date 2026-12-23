import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.UpwardEval
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Words

/-!
# Evaluating dots and crossings of downward strands

In a representation of Rouquier's algebra the dots and crossings of downward strands of the
categorified quantum group act by the mates of the dot and of the crossing of the representation,
at their place in the sequence.

## Main statements

* `Canon.CategorifiedQuantumGroup.actionHom_slice_downDot`,
  `Canon.CategorifiedQuantumGroup.actionHom_slice_downCross`: the two evaluations.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe u v w

variable {I : Type u} {X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Field k] {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k}
  {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  {A : TwoKacMoody.Action k C I} {lam : X} {M : C}

namespace TwoKacMoody.Action

open SignedIndex

/-- The diagram of a dot on a downward strand evaluates to the mate of the dot. -/
lemma eval_dotDownDiagram (i : I) :
    A.eval R.toGeneralized (Generator.degree R) lam M [neg i] [neg i]
      (Brundan.dotDownDiagram k R i) = A.mateDot i M := by
  simp only [Brundan.dotDownDiagram, GradedTwoQuiver.slice, MonoidAlgebra.single_mul_single,
    mul_one]
  rw [eval_single_one]
  refine (eq_of_heq (evalList_step [] (.unit i) [neg i]
    (evalList_step [neg i] (.dot i) [neg i] (evalList_last [neg i] (.counit i) [])))).trans ?_
  exact congrArg (A.unitApp i _ ≫ ·) ((A.G (neg i)).map_comp _ _).symm

/-- The diagram of a crossing of downward strands evaluates to the mate of the crossing. -/
lemma eval_crossDownDiagram (i j : I) :
    A.eval R.toGeneralized (Generator.degree R) lam M [neg i, neg j] [neg j, neg i]
      (Brundan.crossDownDiagram k R i j) = A.mateCross i j M := by
  simp only [Brundan.crossDownDiagram, GradedTwoQuiver.slice, MonoidAlgebra.single_mul_single,
    mul_one]
  rw [eval_single_one]
  refine (eq_of_heq (evalList_step [] (.unit j) [neg i, neg j]
    (evalList_step [neg j] (.unit i) [pos j, neg i, neg j]
      (evalList_step [neg j, neg i] (.cross i j) [neg i, neg j]
        (evalList_step [neg j, neg i, pos j] (.counit i) [neg j]
          (evalList_last [neg j, neg i] (.counit j) [])))))).trans ?_
  simp only [mateCross, mateCrossInner, Functor.map_comp]
  rfl

end TwoKacMoody.Action

namespace CategorifiedQuantumGroup

open SignedIndex
open GradedTwoQuiver hiding degree source target

variable [P.IsCyclic]

/-- A dot on downward strands is the mate of the dot at its place. -/
theorem actionHom_slice_downDot (q₁ q₂ : List I) (i : I) {x : SignedSequence I}
    (hx : x = (q₁ ++ i :: q₂).map neg) :
    ∀ (h₁ : A.pathObj x M =
        A.pathObj (q₁.map neg) ((A.G (neg i)).obj (A.pathObj (q₂.map neg) M)))
      (h₂ : A.pathObj (q₁.map neg) ((A.G (neg i)).obj (A.pathObj (q₂.map neg) M)) =
        A.pathObj x M),
    actionHom (toRouquier R P) A lam M x x
        ((quiver R).slice k (q₁.map neg) (Generator.dot (neg i)) (q₂.map neg)) =
      eqToHom h₁ ≫ A.pathMap (q₁.map neg) (A.mateDot i (A.pathObj (q₂.map neg) M)) ≫
        eqToHom h₂ := by
  obtain rfl : x = q₁.map neg ++ [neg i] ++ q₂.map neg := by simp [hx]
  intro h₁ h₂
  refine (actionHom_slice (g := Generator.dot (neg i)) _ _).trans ?_
  exact congrArg (fun f => eqToHom h₁ ≫ A.pathMap (q₁.map neg) f ≫ eqToHom h₂)
    (TwoKacMoody.Action.eval_dotDownDiagram i)

/-- A crossing of downward strands is the mate of the crossing at its place. -/
theorem actionHom_slice_downCross (q₁ q₂ : List I) (i j : I) {x y : SignedSequence I}
    (hx : x = (q₁ ++ i :: j :: q₂).map neg) (hy : y = (q₁ ++ j :: i :: q₂).map neg) :
    ∀ (h₁ : A.pathObj x M = A.pathObj (q₁.map neg)
        ((A.G (neg i)).obj ((A.G (neg j)).obj (A.pathObj (q₂.map neg) M))))
      (h₂ : A.pathObj (q₁.map neg)
        ((A.G (neg j)).obj ((A.G (neg i)).obj (A.pathObj (q₂.map neg) M))) = A.pathObj y M),
    actionHom (toRouquier R P) A lam M x y
        ((quiver R).slice k (q₁.map neg) (Generator.crossDown i j) (q₂.map neg)) =
      eqToHom h₁ ≫ A.pathMap (q₁.map neg) (A.mateCross i j (A.pathObj (q₂.map neg) M)) ≫
        eqToHom h₂ := by
  obtain rfl : x = q₁.map neg ++ [neg i, neg j] ++ q₂.map neg := by simp [hx]
  obtain rfl : y = q₁.map neg ++ [neg j, neg i] ++ q₂.map neg := by simp [hy]
  intro h₁ h₂
  refine (actionHom_slice (g := Generator.crossDown i j) _ _).trans ?_
  exact congrArg (fun f => eqToHom h₁ ≫ A.pathMap (q₁.map neg) f ≫ eqToHom h₂)
    (TwoKacMoody.Action.eval_crossDownDiagram i j)

end CategorifiedQuantumGroup

end Canon

end
