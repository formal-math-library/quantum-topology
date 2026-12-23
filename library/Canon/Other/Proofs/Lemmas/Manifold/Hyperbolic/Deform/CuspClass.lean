import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Defect

/-!
# Cusp classes of cochains

The class of a cochain at a cusp is the lower-left entry, in the frame of the cusp, of its sum over
a path of indices from a point to its translate by the meridian. The cohomological facts on which
the deformation space rests are stated in terms of these classes and of the commutator loops.

## Main results

* `Canon.CoreCover.cuspClass`
* `Canon.CoreCover.HasCuspCohomology`
-/

noncomputable section

open Set
open scoped MatrixGroups

namespace Canon.CoreCover

open UpperHalfSpace3

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ}

/-- The word in the edges read along a path of indices. -/
def pathWord : List (Γ × V) → FreeGroup (Edge V Γ)
  | x :: y :: P => FreeGroup.of (x, y) * pathWord (y :: P)
  | _ => 1

/-- The word of the empty path is trivial. -/
theorem pathWord_nil : pathWord ([] : List (Γ × V)) = 1 := rfl

/-- The word of a path of one index is trivial. -/
theorem pathWord_singleton (x : Γ × V) : pathWord [x] = 1 := rfl

/-- The word of a path starts with its first edge. -/
theorem pathWord_cons_cons (x y : Γ × V) (P : List (Γ × V)) :
    pathWord (x :: y :: P) = FreeGroup.of (x, y) * pathWord (y :: P) := rfl

/-- Consecutive indices of the path have meeting cells and it runs from `x` to `y`. -/
def IsMeetingPath (g : ι → SL(2, ℂ)) (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ) (x y : Γ × V)
    (P : List (Γ × V)) : Prop :=
  P.IsChain (fun p q => Meets g h c r ![p, q]) ∧ P.head? = some x ∧ P.getLast? = some y

/-- The commutator loop of a meridian path `P` and a longitude path `Q` with translations `m` and
`l`. -/
def loopWord (m l : Γ) (P Q : List (Γ × V)) : FreeGroup (Edge V Γ) :=
  pathWord P * translateWord m (pathWord Q) * (translateWord l (pathWord P))⁻¹ * (pathWord Q)⁻¹

/-- The lower-left entry, in the frame `a`, of the sum of a cochain over a word. -/
def cuspClass (a : SL(2, ℂ)) (x : (Fin 2 → Γ × V) → Sl2) (w : FreeGroup (Edge V Γ)) : ℂ :=
  Sl2.adjoint (toIsometryEquiv a⁻¹) (edgeSum x w) 2

/-- The cohomology of the core that the deformations rest on: a closed cochain with vanishing
meridian classes is exact, the classes take all values, and a closed two-cochain whose local
primitives have vanishing classes on the commutator loops is exact. -/
structure HasCuspCohomology (g : ι → SL(2, ℂ)) (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ)
    (m l : ι → Γ) (P Q : ι → List (Γ × V)) (S : ι → Set (Fin 3 → Γ × V)) : Prop where
  exists_coboundary_eq : ∀ x ∈ cochains (Γ := Γ) g h c r 1, coboundary g h c r 1 x = 0 →
    (∀ i, cuspClass (g i) x (pathWord (P i)) = 0) →
      ∃ b ∈ cochains g h c r 0, coboundary g h c r 0 b = x
  exists_cuspClass_eq : ∀ z : ι → ℂ, ∃ x ∈ cochains (Γ := Γ) g h c r 1,
    coboundary g h c r 1 x = 0 ∧ ∀ i, cuspClass (g i) x (pathWord (P i)) = z i
  exists_coboundary_eq_of_loop : ∀ y ∈ cochains (Γ := Γ) g h c r 2, coboundary g h c r 2 y = 0 →
    (∀ i e, (∀ s ∈ S i, coboundary g h c r 1 e s = y s) →
      cuspClass (g i) e (loopWord (m i) (l i) (P i) (Q i)) = 0) →
      ∃ x ∈ cochains g h c r 1, coboundary g h c r 1 x = y

end Canon.CoreCover

end
