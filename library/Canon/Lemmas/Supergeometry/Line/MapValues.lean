import Canon.Lemmas.FurtherTheory.StolzTeichner.Characters
import Canon.Lemmas.Supergeometry.DomainMaps
import Canon.Lemmas.Supergeometry.Line.ConstantMap

/-!
# Points under a map to a manifold

## Main definitions

* `Supermanifold.MapToManifold.SendsTo u y x`: the smooth map `u` sends the point `y` of a
  supermanifold to the point `x` of a manifold.

## Main results

* `Supermanifold.Germ.IsOver.sendsTo_iff`: maps that are compatible with a germ send its points to
  the same points.
* `Supermanifold.Germ.isOver_constant_iff`: a germ is compatible with the constant maps to two
  points only if the points are equal.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open LineWitness (constant)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {M N : Supermanifold.{u}} {A : Set M.space} {B : Set N.space}
  {φ : Germ A B} {x x' : X}

/-- The smooth map `u` sends the point `y` to `x`: the pullback of a function `a` has the value
`a(x)` at `y`. -/
def MapToManifold.SendsTo (u : MapToManifold I X M) (y : M.space) (x : X) : Prop :=
  ∀ a, M.evalAt (⟨y, trivial⟩ : (⊤ : Opens M.space)) (u.pullback a) = a x

theorem MapToManifold.SendsTo.unique {u : MapToManifold I X M} {y : M.space} (h : u.SendsTo y x)
    (h' : u.SendsTo y x') : x = x' := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) I
  exact (Manifold.existsUnique_eq_eval (I := I) (X := X) (Complex.ofRealAm.comp
    ((M.evalAt (⟨y, trivial⟩ : (⊤ : Opens M.space))).comp u.pullback))).unique
      (fun a => congrArg Complex.ofReal (h a)) fun a => congrArg Complex.ofReal (h' a)

theorem MapToManifold.sendsTo_constant (x : X) (y : M.space) : (constant I M x).SendsTo y x :=
  fun a => (M.evalAt _).commutes (a x)

/-- Maps that are compatible with a germ send its points to the same points. -/
theorem Germ.IsOver.sendsTo_iff {v' : MapToManifold I X M} {v : MapToManifold I X N}
    (h : φ.IsOver v' v) (y : A) : v.SendsTo (φ.toFun y).1 x ↔ v'.SendsTo y.1 x := by
  obtain ⟨ψ, rfl, h⟩ := h
  let z : (M.sub ψ.1.domain).space := ⟨y, ψ.2.1 y.2⟩
  refine forall_congr' fun a => iff_of_eq (congrArg (· = a x) ?_)
  exact (evalAt_onGlobal ψ.1.map _ z).symm.trans ((congrArg (fun v => (M.sub ψ.1.domain).evalAt
    (⟨z, trivial⟩ : (⊤ : Opens _)) (MapToManifold.pullback v a)) h).trans
      (evalAt_onGlobal (M.incl ψ.1.domain) _ z))

/-- A germ along a nonempty set is compatible with the constant maps to two points if and only if
the points are equal. -/
theorem Germ.isOver_constant_iff [Nonempty A] :
    φ.IsOver (constant I M x) (constant I N x') ↔ x = x' := by
  refine ⟨fun h => ?_, by rintro rfl; exact φ.isOver_constant x⟩
  exact (MapToManifold.sendsTo_constant x _).unique
    ((h.sendsTo_iff (Classical.arbitrary A)).1 (MapToManifold.sendsTo_constant x' _))

end Supermanifold

end
