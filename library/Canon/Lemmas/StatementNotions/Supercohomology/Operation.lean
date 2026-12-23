import Canon.Lemmas.StatementNotions.Supercohomology.GroupLaw

/-!
# Natural operations on pairs of supercohomology cocycles

An operation that assigns a cocycle to every pair of cocycles, compatible with all maps of vertices
and with fermion parity, gives an operation on supercohomology classes.

## Main definitions

* `StatementNotions.PairOperation`: an operation on pairs of cocycles.
* `StatementNotions.PairOperation.map`: its value on two maps of superspaces up to coherent homotopy.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

open Supercocycle Supersimplex

/-- An operation on pairs of supercohomology cocycles, natural in all maps of vertices and
compatible with fermion parity.  The value has the trivialisation of the twist of the first
cocycle. -/
structure PairOperation where
  /-- The value on two cocycles. -/
  val {ι : Type} (x y : Supersimplex ι) : Supersimplex ι
  /-- The trivialisation of the twist is that of the first cocycle. -/
  parity_val {ι : Type} (x y : Supersimplex ι) : (val x y).parity = x.parity
  /-- Maps of vertices pull the values back. -/
  val_pullback {ι κ : Type} (φ : κ → ι) (x y : Supersimplex ι) :
    val (pullback φ x) (pullback φ y) = pullback φ (val x y)
  /-- The layers do not change if both trivialisations are translated. -/
  val_translate {ι : Type} (p : ι → ZMod 2) (x y : Supersimplex ι) :
    val (translate p x) (translate p y) = translate p (val x y)

namespace PairOperation

variable (D : PairOperation) {X : Superspace.{0}} [SSet.KanComplex supercohomologySpace.X]

/-- The value of an operation on two maps of superspaces up to coherent homotopy. -/
noncomputable def map (f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    (Superspace.mapSpace X supercohomologySpace) _⦋0⦌ :=
  ⟨{ app := fun c b => ↾fun p => D.val (f.1.app c b p) (g.1.app c b p)
     naturality := fun {c d} θ b => by
      ext p
      refine (congrArg₂ D.val (congrArg (fun m => m p) (f.1.naturality θ b))
        (congrArg (fun m => m p) (g.1.naturality θ b))).trans ?_
      exact D.val_pullback θ.unop.toOrderHom _ _ },
    fun c b z p => (congrArg₂ D.val (f.2 c b z p) (g.2 c b z p)).trans (D.val_translate _ _ _)⟩

theorem value_map (f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌)
    {c : SimplexCategoryᵒᵖ}
    (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c) :
    value (D.map f g) p = D.val (value f p) (value g p) := rfl

end PairOperation

end StatementNotions
