import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.StatementNotions.Supercohomology.Boundary
import Canon.Lemmas.StatementNotions.Supercohomology.Kan

/-!
# The zero class of supercohomology

Fermion parity moves the trivialisation of the twist of every cocycle on an edge, so no strictly
equivariant map from a point to the superspace of supercohomology exists.  There is an equivariant
map up to coherent homotopy, and so every superspace has a zero class: the universal space of
`Bℤ/2` has a tautological trivialisation, and the layers are zero.  Another class has the twist as
its Majorana layer.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

open Supercocycle Supersimplex

/-- The zero cocycle with a given trivialisation of its twist. -/
def zeroWith {ι : Type} (p : ι → ι → ZMod 2) : Supersimplex ι where
  parity := p
  twistCocycle := _
  twist_coboundary := twist_closed _
  twistCocycle_eq := rfl
  majorana := (zero ι).majorana
  fermion := (zero ι).fermion
  phase := (zero ι).phase
  majorana_coboundary := (zero ι).majorana_coboundary
  fermion_coboundary _ _ _ _ _ := by simp [zero, fermionCoboundary]
  phase_coboundary _ _ _ _ _ _ := by
    simp [zero, phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary]

/-- The tautological trivialisation on a simplex of the universal space. -/
def universalParity {n : SimplexCategoryᵒᵖ} (z : Fin (n.unop.len + 1) → BZTwo.{0}.X.obj n)
    (i j : Fin (n.unop.len + 1)) : ZMod 2 :=
  potential (z i) i + potential (z i) j

/-- The values of a product of strings are sums. -/
theorem potential_mulApp {n : SimplexCategoryᵒᵖ} (z w : BZTwo.{0}.X.obj n)
    (i : Fin (n.unop.len + 1)) :
    potential (mulApp BZTwo.X z w) i = potential z i + potential w i := rfl

/-- The zero class of a superspace, as an equivariant map up to coherent homotopy. -/
noncomputable def zeroMap (X : Superspace.{0}) [SSet.KanComplex supercohomologySpace.X] :
    (Superspace.mapSpace X supercohomologySpace) _⦋0⦌ :=
  ⟨{ app := fun _ _ => ↾fun p => zeroWith (universalParity p.1)
     naturality := fun {c d} θ _ => by
      ext p
      have h (u v w : ZMod 2) : u - w + (v - w) = u + v := by
        revert u v w
        decide
      refine Supersimplex.ext (funext fun i => funext fun j => ?_) rfl rfl rfl
      exact (congrArg₂ (· + ·) (potential_map θ _ i) (potential_map θ _ j)).trans (h _ _ _) },
    fun c _ z p => by
      refine Supersimplex.ext (funext fun i => funext fun j => ?_) rfl rfl rfl
      have h (u v w k : ZMod 2) : u + v + (w + k) = v + k + (u + w) := by ring
      exact (congrArg₂ (· + ·) (potential_mulApp z _ i) (potential_mulApp z _ j)).trans (h _ _ _ _)⟩

/-- The cocycle whose Majorana layer is the twist. -/
def ofTwist {ι : Type} (γ : ι → ι → ZMod 2) : Supersimplex ι where
  parity := γ
  twistCocycle := _
  twist_coboundary := twist_closed _
  twistCocycle_eq := rfl
  majorana := twist γ
  fermion _ _ _ _ := 0
  phase _ _ _ _ _ := 1
  majorana_coboundary := twist_closed γ
  fermion_coboundary _ _ _ _ _ := by simp [fermionCoboundary, CharTwo.add_self_eq_zero]
  phase_coboundary _ _ _ _ _ _ := by
    simp [phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary, CharTwo.add_self_eq_zero]

/-- The class whose Majorana layer is the twist, as an equivariant map up to coherent homotopy. -/
noncomputable def twistMap (X : Superspace.{0}) [SSet.KanComplex supercohomologySpace.X] :
    (Superspace.mapSpace X supercohomologySpace) _⦋0⦌ :=
  ⟨{ app := fun c b => ↾fun p => ofTwist ((zeroMap X).1.app c b p).parity
     naturality := fun {c d} θ b => by
      ext p
      exact congrArg (fun x => ofTwist (parity x))
        (congrArg (fun m => m p) ((zeroMap X).1.naturality θ b)) },
    fun c b z p => by
      refine (congrArg (fun x => ofTwist (parity x)) ((zeroMap X).2 c b z p)).trans ?_
      exact Supersimplex.ext rfl (twist_add _ _) rfl rfl⟩

end StatementNotions
