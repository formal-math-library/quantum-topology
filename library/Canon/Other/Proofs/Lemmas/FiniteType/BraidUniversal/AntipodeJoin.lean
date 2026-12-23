import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Antipode
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.BlockRelations
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.CapIdeal

/-!
# The antipode at a cap

The antipode turns the relations of a cap into those of a cup.
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra

variable {R : Type*} [CommRing R] {m : ℕ} {a b : Fin m}

/-- The antipode keeps the chords inside a set of strands. -/
theorem antipode_mem_chordsInside {S : Finset (Fin m)} {p : HorizontalChordAlgebra R m}
    (hp : p ∈ chordsInside (R := R) S) : antipode p ∈ chordsInside (R := R) S := by
  induction hp using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, hi, j, hj, rfl⟩ := hz
    rw [antipode_chord]
    exact neg_mem (chord_mem_chordsInside hi hj)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]
    exact Subalgebra.smul_mem _ (one_mem _) r
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | mul u v _ _ hu hv => rw [antipode_mul]; exact mul_mem hv hu

/-- The antipode turns cap relations into cup relations. -/
theorem antipode_mem_cupSubmodule {y : HorizontalChordAlgebra R m}
    (hy : y ∈ capSubmodule (R := R) a b) : antipode y ∈ cupSubmodule (R := R) a b := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, hp, c, hc, z, rfl⟩ := hy
    have hneg : antipode c = -c := by
      rcases hc with rfl | ⟨k, -, rfl⟩
      · exact antipode_chord a b
      · rw [map_add, antipode_chord, antipode_chord, neg_add]
    refine Submodule.subset_span ⟨antipode p, antipode_mem_chordsInside hp, c, hc, -antipode z, ?_⟩
    rw [antipode_mul, antipode_mul, hneg, ← mul_assoc]
    exact congrArg (· * antipode p) ((mul_neg _ c).trans (neg_mul _ c).symm)
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu

end Canon.FiniteType.StrandBlocks

end
