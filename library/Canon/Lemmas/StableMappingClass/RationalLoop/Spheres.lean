import Canon.Lemmas.StableMappingClass.RationalLoop.LinearPart
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Homotopy monoids with rationally small homotopy

The input of the rational bound: a homotopy monoid with one component whose spheres are rationally
detected by homology, span nothing in odd degrees and at most a line in each positive even degree.

## Main definitions

* `StableMappingClass.RationalLoop.HasSmallSpheres`: the hypothesis.
* `StableMappingClass.RationalLoop.monomialCount`: the bound, a count of monomials.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace StableMappingClass.RationalLoop

/-- A homotopy monoid with one component such that a sphere of positive dimension with zero image
in rational homology has a null positive multiple, the odd spheres are zero in rational homology,
and in each positive even degree the spheres span at most a line there. -/
structure HasSmallSpheres {X : SSet.{0}} (A : HMonoid X) : Prop where
  edge : ∀ v : X _⦋0⦌, Nonempty (SSet.Edge A.one v)
  null : ∀ (n : ℕ) (b : (∂Δ[n + 2] : SSet.{0}) ⟶ X), mapH b (n + 1) = 0 →
    ∃ k > 0, ∃ c, (∂Δ[n + 2]).ι ≫ c = b ≫ A.power k
  odd : ∀ (m : ℕ) (b : (∂Δ[2 * m + 2] : SSet.{0}) ⟶ X), mapH b (2 * m + 1) = 0
  even : ∀ m : ℕ, ∃ u : homol (freeS.obj X) (2 * m + 2),
    ∀ (b : (∂Δ[2 * m + 3] : SSet.{0}) ⟶ X) (z), mapH b (2 * m + 2) z ∈ Submodule.span ℚ {u}

/-- The number of monomials of weight `d` in variables of weights `2`, `4`, `6`, … -/
def monomialCount (d : ℕ) : ℕ :=
  Nat.card {s : ℕ →₀ ℕ // Finsupp.weight (fun j : ℕ => 2 * (j + 1)) s = d}

/-- A monoid whose spheres are small has one component. -/
theorem HasSmallSpheres.isConnected {X : SSet.{0}} {A : HMonoid X} (h : HasSmallSpheres A) :
    A.IsConnected := fun v => by
  obtain ⟨e⟩ := h.edge v
  have he := zeroClass_boundary (M := freeS.obj X) (simplexElt e.edge)
  rw [SimplicialObject.δ, SimplicialObject.δ, map_simplexElt_face, map_simplexElt_face] at he
  exact (congrArg (fun x => zeroClass (simplexElt x)) e.tgt_eq.symm).trans
    (he.trans (congrArg (fun x => zeroClass (simplexElt x)) e.src_eq))

end StableMappingClass.RationalLoop
