/-
Actions of commutative monoids through the bar construction.
-/
import Canon.Lemmas.StatementNotions.Trifunctor.BarConstruction
import Canon.Lemmas.StatementNotions.Trifunctor.SimplicialMap

/-!
# Actions of commutative monoids through the bar construction

The trifunctors out of the bar construction of a commutative monoid are its actions.

## Main results

* `StatementNotions.OneLabel.exists_monoidAction_bar`: a trifunctor gives an action.
* `StatementNotions.OneLabel.hom_pull_toNerve`: an action gives a trifunctor.
-/

universe w v u u₀ t

open CategoryTheory Simplicial HigherCat

namespace StatementNotions.OneLabel

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {S : Type t} [CommMonoid S]

theorem exists_monoidAction_bar (M : Trifunctor (Cocycle.diagram (bar (Additive S))) 𝒯) :
    ∃ a : MonoidAction S (M.obj ⟨⟩), ∀ g, a.F g =
      (M.hom (loops 1) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1)).obj
        ⟨⟨fun _ : Fin 1 => Additive.ofMul g⟩⟩ := by
  obtain ⟨a, ha⟩ := exists_monoidAction (pull ofNerve M (Trifunctor.isSegal_monoidNerve S))
  refine ⟨a, fun g => (ha g).trans (congrArg (fun x : (bar (Additive S)) _⦋1⦌ =>
    (M.hom (loops 1) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1)).obj ⟨⟨x⟩⟩) ?_)⟩
  exact funext fun t : Fin 1 => by
    obtain rfl := Subsingleton.elim t 0
    rfl

theorem hom_pull_toNerve {c : 𝒯.Obj} (a : MonoidAction S c) :
    (pull toNerve a.toTrifunctor (isSegal_bar _)).hom (loops 1) (i := (0 : Fin 2))
      (j := (1 : Fin 2)) (Fin.zero_le 1) =
        ofFun fun x : (bar (Additive S)) _⦋1⦌ => a.F (entries x 0).toMul := by
  have h (x : (bar (Additive S)) _⦋1⦌) :
      a.F (edge (S := S) (toNerve.app _ x) (Fin.zero_le (1 : Fin 2))) = a.F (entries x 0).toMul :=
    congrArg (fun x : Additive S => a.F x.toMul) (sumOn_succ x 0)
  have h' := levelMap_comp_ofFun toNerve (loops 1) fun x : (monoidNerve S) _⦋1⦌ =>
    a.F (edge x (Fin.zero_le (1 : Fin 2)))
  exact h'.trans (congrArg ofFun (funext h))

end StatementNotions.OneLabel
