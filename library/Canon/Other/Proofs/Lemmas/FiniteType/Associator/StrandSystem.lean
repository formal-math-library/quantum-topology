import Canon.Other.Proofs.Lemmas.FiniteType.Associator.Substitution

/-!
# Chord diagrams on strands as a strand system

The spaces of chord diagrams with `n` chords on any number of strands form a strand system of
degree `2 * n`.

## Main definitions

* `Canon.FiniteType.FramedChordSpace.strandSystem`: this system.
-/

noncomputable section

namespace Canon.FiniteType.FramedChordSpace

variable {k : Type*} [CommRing k] {a b n : ℕ}

variable (k n) in
/-- The strand system of chord diagrams with `n` chords. -/
def strandSystem : StrandSystem k fun m => FramedChordSpace k (Skeleton.strands m) n where
  degree := 2 * n
  subst σ := substStrands σ
  subst_id := substStrands_id
  subst_subst := substStrands_comp
  alternatingSum := alternatingSum_emptyStrands

@[simp]
theorem strandSystem_degree : (strandSystem k n).degree = 2 * n := rfl

theorem strandSystem_pull (f : Fin b → Fin a)
    (x : FramedChordSpace k (Skeleton.strands a) n) :
    (strandSystem k n).pull f x = pullStrands f x :=
  (pullStrands_eq_subst f x).symm

theorem strandSystem_extend (ι : Fin a ↪ Fin b)
    (x : FramedChordSpace k (Skeleton.strands a) n) :
    (strandSystem k n).extend ι x = extendStrands ι x :=
  (extendStrands_eq_filter ι x).symm

theorem strandSystem_permute (σ : Equiv.Perm (Fin a))
    (x : FramedChordSpace k (Skeleton.strands a) n) :
    (strandSystem k n).permute σ x = permuteStrands σ x :=
  (strandSystem_pull _ x).trans (permuteStrands_eq_pullStrands σ x).symm

end Canon.FiniteType.FramedChordSpace
