/-
The n-fold complete Segal spaces of the iterated definition are the complete n-fold Segal spaces.
-/
import Canon.FusionFieldTheory.Proofs.Extension.ArrowTarget
import Canon.HigherCat.NFoldCompleteSegalSpace
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NFold
import Canon.Lemmas.HigherCat.Contractible

/-!
# Complete Segal spaces in `n` directions

`HigherCat.IsNFoldSegal` asks an n-uple simplicial space for the Segal condition in every direction
and for essential constancy behind every index `0`. `HigherCat.IsNFoldCompleteSegalSpace` repeats
the construction of complete Segal objects `n` times. The second condition is the first one with
completeness: it is enough to ask for completeness with all later indices zero, and it then holds
at every index.

## Main results

* `SharedLemmasB.isNFoldCompleteSegalSpace_iff_isCompleteNFoldSegal`: the iterated condition is
  `HigherCat.IsCompleteNFoldSegal`.
* `SharedLemmasB.isNFoldCompleteSegalSpace_iff`: it is the n-fold Segal condition, for Kan complexes
  as levels, with completeness in every direction at every index.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace SharedLemmasB

open FurtherTheory

/-- The level of an (n+1)-uple simplicial space at the first index `a`, in its two forms. -/
theorem curry_obj_eq_atFirstIndex {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))
    (a : SimplexCategory) : X.curry.obj (op a) = FusionLoops.HigherCat.atFirstIndex X a := by
  have h : FusionLoops.HigherCat.frontIndex (n := n) a = consAt n a :=
    Functor.pi_ext _ _ fun i => Fin.cases rfl (fun _ => rfl) i
  rw [NUpleSimplicialSpace.curry_obj, ← h]
  rfl

/-- **The two forms of a complete n-fold Segal space agree.** -/
theorem isNFoldCompleteSegalSpace_iff_isCompleteNFoldSegal {n : ℕ}
    (X : NUpleSimplicialSpace.{u} n) :
    IsNFoldCompleteSegalSpace X ↔ IsCompleteNFoldSegal X := by
  induction n with
  | zero =>
    rw [IsNFoldCompleteSegalSpace]
    refine ⟨fun h => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun k => ?_, fun i => i.elim0⟩,
      fun h => h.2.1 _⟩
    rwa [Subsingleton.elim k (zeroIndex 0)]
  | succ n ih =>
    have hF := FusionLoops.HigherCat.isNFoldSegal_succ_iff X
    have hC := FusionLoops.HigherCat.isCompleteNFoldSegal_succ_iff_atFirstIndex X
    rw [IsNFoldCompleteSegalSpace]
    simp only [curry_obj_eq_atFirstIndex, ih]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ =>
        hC.2 ⟨hF.2 ⟨fun k => (h₁ k).1, fun a => (h₂ a).1, h₃⟩, h₂, h₁ _⟩,
      fun h => ⟨FusionFieldTheory.isCompleteSegalSpace_slice h 0, (hC.1 h).2.1, (hF.1 h.1).2.2⟩⟩

/-- **What the iterated condition adds to the n-fold Segal condition**: the levels are Kan
complexes, and the simplicial spaces in every direction, at every index, are complete. -/
theorem isNFoldCompleteSegalSpace_iff {n : ℕ} (X : NUpleSimplicialSpace.{u} n) :
    IsNFoldCompleteSegalSpace X ↔ IsNFoldSegal X ∧
      (∀ k : Fin n → SimplexCategory, SSet.KanComplex (X.obj (op k))) ∧
        ∀ i k, IsCompleteSegalSpace (X.slice i k) := by
  rw [isNFoldCompleteSegalSpace_iff_isCompleteNFoldSegal]
  exact ⟨fun h => ⟨h.1, h.2.1, FusionFieldTheory.isCompleteSegalSpace_slice h⟩,
    fun h => ⟨h.1, h.2.1, fun i k => h.2.2 i _⟩⟩

end SharedLemmasB
