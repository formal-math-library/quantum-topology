/-
Traces on the braid representation of an associator and conjugation of braids.
-/
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.Braid.KnotBraid

/-!
# Traces on the braid representation and conjugation

The braid representation of an associator takes values in the semidirect product of the units of
the completed algebra of chord diagrams on `n` strands with the permutations of the strands.  A
family of linear maps `cl s`, one for every permutation `s`, on the algebra of chord diagrams is
a trace on this semidirect product when `cl (s * t) (a * s.b) = cl (t * s) (b * t.a)`; the
closure of the strands along the cycle of the permutation is such a family.  For a trace, and for
a central element `c` that all permutations of the strands fix, the value
`cl s (term of degree k of x * c)` at `(x, s)` is a class function: it takes the same value at
`g * g'` and `g' * g`.  In particular its value at the image of a braid does not change when the
braid is conjugated: this is the invariance under the first Markov move.

Only the permutations that are one cycle through all strands matter here, so the trace property
is asked for these only.
-/

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] {ι μ : Type*} [DecidableEq ι] [DecidableEq μ] [Fintype μ]

/-- An element of the completed algebra of chord diagrams on the strands `ι`, cabled so that all
strands of `μ` lie over the one strand `j`, is central. -/
theorem commute_pull_const (j : ι) (y : CompletedChordAlgebra R ι)
    (x : CompletedChordAlgebra R μ) : Commute (pull R (fun _ : μ => some j) y) x := by
  have h := commute_pull_pull_of_fibre R (fun _ : μ => some j) (some : μ → Option μ) j
    (fun _ _ => rfl) y x
  rwa [pull_some] at h

/-- An element cabled so that all strands of `μ` lie over the one strand `j` is fixed by the
permutations of the strands of `μ`. -/
theorem permute_pull_const (j : ι) (σ : Equiv.Perm μ) (y : CompletedChordAlgebra R ι) :
    permute R σ (pull R (fun _ : μ => some j) y) = pull R (fun _ : μ => some j) y :=
  pull_pull R _ _ y

end CompletedChordAlgebra

namespace BraidRep

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A trace on the semidirect product of the units of the completed algebra of chord diagrams
with the permutations of the strands, twisted by a central element that the permutations fix,
takes the same value at `g * g'` and at `g' * g`. -/
theorem trace_mul_comm {V : Type*} [AddCommGroup V] [Module R V]
    (cl : Equiv.Perm (Fin n) → ChordAlgebra R (Fin n) →ₗ[R] V)
    (hcl : ∀ s t : Equiv.Perm (Fin n), (∀ x y, (s * t).SameCycle x y) → ∀ a b,
      cl (s * t) (a * ChordAlgebra.pull R (fun i => some (s.symm i)) b) =
        cl (t * s) (b * ChordAlgebra.pull R (fun i => some (t.symm i)) a))
    {c : CompletedChordAlgebra R (Fin n)} (hc : ∀ x, Commute c x)
    (hc' : ∀ s : Equiv.Perm (Fin n), permute R s c = c)
    (g g' : (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))
    (hg : ∀ x y, (g * g').right.SameCycle x y) (k : ℕ) :
    cl (g * g').right (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
        ((g * g').left.val * c)) =
      cl (g' * g).right (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
        ((g' * g).left.val * c)) := by
  have e1 : ((g * g').left.val : CompletedChordAlgebra R (Fin n)) * c =
      g.left.val * permute R g.right (g'.left.val * c) := by
    rw [map_mul, hc', ← mul_assoc]
    rfl
  have e2 : ((g' * g).left.val : CompletedChordAlgebra R (Fin n)) * c =
      (g'.left.val * c) * permute R g'.right g.left.val := by
    rw [mul_assoc g'.left.val, (hc _).eq, ← mul_assoc]
    rfl
  rw [e1, e2, GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum, map_sum,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap]
  have h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) p.1
      (permute R g.right (g'.left.val * c)) =
      ChordAlgebra.pull R (fun i => some (g.right.symm i))
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) p.1 (g'.left.val * c)) :=
    component_pull R _ _ _
  have h2 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) p.2
      (permute R g'.right g.left.val) =
      ChordAlgebra.pull R (fun i => some (g'.right.symm i))
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) p.2 g.left.val) :=
    component_pull R _ _ _
  rw [h1, h2]
  exact hcl g.right g'.right hg _ _

variable [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The first Markov move: the value of a trace, twisted by a central element that the
permutations fix, at the image of a braid under the braid representation of an associator does
not change when the braid, whose permutation is one cycle through all strands, is conjugated. -/
theorem trace_braidRep_conj (h : IsAssociator R Φ) {V : Type*} [AddCommGroup V] [Module R V]
    (cl : Equiv.Perm (Fin n) → ChordAlgebra R (Fin n) →ₗ[R] V)
    (hcl : ∀ s t : Equiv.Perm (Fin n), (∀ x y, (s * t).SameCycle x y) → ∀ a b,
      cl (s * t) (a * ChordAlgebra.pull R (fun i => some (s.symm i)) b) =
        cl (t * s) (b * ChordAlgebra.pull R (fun i => some (t.symm i)) a))
    {c : CompletedChordAlgebra R (Fin n)} (hc : ∀ x, Commute c x)
    (hc' : ∀ s : Equiv.Perm (Fin n), permute R s c = c)
    (α γ : BraidGroup n) (hγ : ∀ x y, (toPerm n γ).SameCycle x y) (k : ℕ) :
    cl (toPerm n (α⁻¹ * γ * α)) (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
        ((braidRep h n (α⁻¹ * γ * α)).left.val * c)) =
      cl (toPerm n γ) (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
        ((braidRep h n γ).left.val * c)) := by
  have key := trace_mul_comm cl hcl hc hc' (braidRep h n (α⁻¹ * γ)) (braidRep h n α)
    (by
      rw [← map_mul]
      show ∀ x y, (braidRepOfPair h.isBraidingPair n (α⁻¹ * γ * α)).right.SameCycle x y
      rw [right_braidRepOfPair]
      exact (forall_sameCycle_toPerm_conj α γ).mpr hγ) k
  rw [← map_mul, ← map_mul] at key
  have e : α * (α⁻¹ * γ) = γ := by group
  rw [e] at key
  have r1 : (braidRep h n (α⁻¹ * γ * α)).right = toPerm n (α⁻¹ * γ * α) :=
    right_braidRepOfPair h.isBraidingPair n _
  have r2 : (braidRep h n γ).right = toPerm n γ := right_braidRepOfPair h.isBraidingPair n _
  rw [r1, r2] at key
  exact key

end BraidRep

end StrandChord
