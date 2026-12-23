import Canon.Lemmas.HigherFusion.FusionTwo.SuperspaceLift
import Canon.Lemmas.StatementNotions.Supercohomology.CochainFibres
import Canon.Lemmas.StatementNotions.Supercohomology.GuWenCocycle
import Canon.Lemmas.StatementNotions.Supercohomology.Torsors

/-!
# Cocycles with a trivialisation of the Majorana layer

Consider the supercohomology cocycles on the simplices with a cochain of degree one whose coboundary
is the Majorana layer.  The cocycles of degree one act freely on these cochains, and the quotient is
`Σ⁴SH`.  On the other hand, such a cocycle is the same as a cocycle of Gu and Wen with two cochains
of degree one, and the space of these cochains is contractible.

## Main definitions

* `StatementNotions.trivialisedCocycles`: the simplicial set of these cocycles.
* `StatementNotions.guWen`: the simplicial set of cocycles of Gu and Wen.

## Main results

* `StatementNotions.isWeakEquivalence_toGuWen`: the two are equivalent.
-/

open CategoryTheory MonoidalCategory Simplicial HigherCat HigherFusion

namespace StatementNotions

open Supercocycle Supersimplex

variable {m n : SimplexCategoryᵒᵖ}

/-- A supercohomology cocycle on a simplex with a cochain whose coboundary is the Majorana layer. -/
@[ext]
structure TrivialisedCocycle (n : SimplexCategoryᵒᵖ) : Type 1 where
  /-- The cocycle. -/
  base : Supersimplex (Fin (n.unop.len + 1))
  /-- The cochain. -/
  cochain : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ZMod 2
  majorana_eq : base.majorana = twist cochain

namespace TrivialisedCocycle

/-- Fermion parity translates the cocycle by a function of the vertices. -/
def translate (p : Fin (n.unop.len + 1) → ZMod 2) (x : TrivialisedCocycle n) :
    TrivialisedCocycle n :=
  ⟨x.base.translate p, x.cochain, x.majorana_eq⟩

/-- A cocycle of degree one is added to the cochain. -/
def shift (z : Shifts n) (x : TrivialisedCocycle n) : TrivialisedCocycle n :=
  ⟨x.base, x.cochain + z.1, x.majorana_eq.trans (funext₃ fun a b c => by
    simp only [twist, Pi.add_apply]
    linear_combination -z.2 a b c)⟩

/-- The restriction to a face. -/
def restrict (θ : m ⟶ n) (x : TrivialisedCocycle m) : TrivialisedCocycle n where
  base := x.base.pullback θ.unop.toOrderHom
  cochain a b := x.cochain (θ.unop.toOrderHom a) (θ.unop.toOrderHom b)
  majorana_eq := funext₃ fun _ _ _ => congrFun (congrFun (congrFun x.majorana_eq _) _) _

end TrivialisedCocycle

/-- The simplicial set of cocycles with a trivialisation of the Majorana layer. -/
def trivialisedCocycles : SSet.{1} where
  obj := TrivialisedCocycle
  map θ := ↾(TrivialisedCocycle.restrict θ)

/-- The map to `Σ⁴SH` that forgets the cochain. -/
def forgetCochain : trivialisedCocycles ⟶ (Superspace.lift.obj supercohomologySpace).X where
  app n := ↾fun x => ⟨x.base⟩

/-- `Σ⁴SH` is the quotient by the cocycles of degree one. -/
def freeQuotientForgetCochain : FreeQuotient shiftSpace.{1} forgetCochain where
  act := { app := fun n => ↾fun x => TrivialisedCocycle.shift (n := n) x.1.down x.2 }
  surjective n := by
    rintro ⟨x⟩
    refine ⟨⟨x, x.majorana 0, funext₃ fun a b c => ?_⟩, rfl⟩
    have h := x.majorana_coboundary 0 a b c
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [twist]
    linear_combination h - (x.majorana 0 b c + x.majorana 0 a c + x.majorana 0 a b) * h2
  act_comp := rfl
  existsUnique {n} x y h := by
    obtain ⟨x, i, hi⟩ := x
    obtain ⟨y, j, hj⟩ := y
    obtain rfl : x = y := congrArg ULift.down h
    refine ⟨⟨fun a b => j a b - i a b, fun a b c => ?_⟩, ?_, fun z hz => ?_⟩
    · have h := congrFun (congrFun (congrFun (hi.symm.trans hj) a) b) c
      simp only [twist] at h
      linear_combination -h
    · exact TrivialisedCocycle.ext rfl (funext₂ fun a b => add_sub_cancel (i a b) (j a b))
    · refine ULift.ext _ _ (Subtype.ext (funext₂ fun a b => eq_sub_of_add_eq' ?_))
      exact congrFun (congrFun (congrArg TrivialisedCocycle.cochain hz) a) b

/-- The pullback of a cocycle of Gu and Wen along a map of vertices. -/
def GuWenCocycle.pullback {ι κ : Type} (φ : κ → ι) (y : GuWenCocycle ι) : GuWenCocycle κ where
  line a b c d := y.line (φ a) (φ b) (φ c) (φ d)
  phase a b c d e := y.phase (φ a) (φ b) (φ c) (φ d) (φ e)
  line_coboundary _ _ _ _ _ := y.line_coboundary _ _ _ _ _
  phase_coboundary _ _ _ _ _ _ := y.phase_coboundary _ _ _ _ _ _

/-- The simplicial set of cocycles of Gu and Wen. -/
def guWen : SSet.{1} where
  obj n := ULift (GuWenCocycle (Fin (n.unop.len + 1)))
  map θ := ↾fun y => ⟨y.down.pullback θ.unop.toOrderHom⟩

/-- The cocycle of Gu and Wen of a supercohomology cocycle. -/
noncomputable def toGuWen : trivialisedCocycles ⟶ guWen where
  app n := ↾fun x => ⟨x.base.guWen x.cochain x.majorana_eq⟩

/-- **Cocycles of Gu and Wen are equivalent** to supercohomology cocycles with a trivialisation of
the Majorana layer. -/
theorem isWeakEquivalence_toGuWen : IsWeakEquivalence toGuWen := by
  refine isWeakEquivalence_of_cochainFibres (M := ZMod 2 × ZMod 2) toGuWen
    (fun n x a b => (x.base.parity a b, x.cochain a b)) (fun _ _ _ _ => rfl) fun n => ⟨?_, ?_⟩
  · rintro ⟨x, i, hx⟩ ⟨y, j, hy⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have hp : x.parity = y.parity :=
      funext₂ fun a b => congrArg Prod.fst (congrFun (congrFun h₁ a) b)
    obtain rfl : i = j := funext₂ fun a b => congrArg Prod.snd (congrFun (congrFun h₁ a) b)
    refine TrivialisedCocycle.ext ?_ rfl
    refine (x.toSupersimplex_guWen i hx).symm.trans (.trans ?_ (y.toSupersimplex_guWen i hy))
    rw [hp]
    exact congrArg (fun z : guWen.obj n => z.down.toSupersimplex _ _) h₂
  · rintro ⟨g, ⟨y⟩⟩
    let γ a b := (g a b).1
    let i a b := (g a b).2
    have hi : (fun a b => γ a b + (γ a b + i a b)) = i :=
      funext₂ fun a b => CharTwo.add_cancel_left (γ a b) (i a b)
    have h := y.guWen_toSupersimplex (γ := γ) (u := fun a b => γ a b + i a b)
    simp only [hi] at h
    exact ⟨⟨y.toSupersimplex γ fun a b => γ a b + i a b, i, congrArg twist hi⟩,
      Prod.ext rfl (congrArg ULift.up h)⟩

end StatementNotions
