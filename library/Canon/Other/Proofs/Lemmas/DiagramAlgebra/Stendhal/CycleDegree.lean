import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Grading
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CycleTriples
import Canon.Other.Proofs.Lemmas.QuantumGroup.StandardVectorPairing

/-!
# Degrees of cycle words

A cycle word that takes a black strand of colour `j` over other strands has as degree `d j` times
the change along these strands of the value at the coroot of `j` of the weight; one that takes a
red strand over black strands has degree the pairing of their colours with its label.

## Main statements

* `Canon.Stendhal.cycleProd_mul_e_mem_degreePiece`: black strands moving right.
* `Canon.Stendhal.firstCycle_mul_e_mem_degreePiece`: black strands moving left.
* `Canon.Stendhal.cycleProd_red_mul_e_mem_degreePiece`: red strands moving right.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)
open IsCrossingFamily (cycleProd reverseFamily)
open QuantumGroup.HighestWeightTensor (strandWeight redStrands factorValue)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}

/-- Both counts of red strands agree. -/
lemma redCount_eq_redStrands : ∀ l : List (Option I), redCount l = redStrands l
  | [] => rfl
  | none :: l => by simp [redCount, redStrands, redCount_eq_redStrands l]
  | some _ :: l => by simp [redCount, redStrands, redCount_eq_redStrands l]

/-- The label of a red strand is the value of the weight with its index. -/
lemma redValue_eq_factorValue (m : ℕ) (j : I) :
    (redValue lam m j : ℤ) = factorValue lam m j := by
  unfold redValue factorValue
  split_ifs <;> simp

/-- A crossing of a black strand with the strand right of it. -/
lemma crossingDegree_some_cons (A C : List (Option I)) (j : I) (b : Option I) :
    crossingDegree D lam (A ++ some j :: b :: C) A.length =
      D.d j * (strandWeight D lam (A ++ [b]) j - strandWeight D lam A j) := by
  rcases b with _ | i
  · rw [QuantumGroup.HighestWeightTensor.strandWeight_append_none, add_sub_cancel_left,
      ← redCount_eq_redStrands, ← redValue_eq_factorValue]
    simp [crossingDegree]
  · rw [QuantumGroup.HighestWeightTensor.strandWeight_append_some]
    simp [crossingDegree, CartanDatum.dot]

/-- A crossing of a black strand with the strand left of it. -/
lemma crossingDegree_cons_some (A C : List (Option I)) (j : I) (b : Option I) :
    crossingDegree D lam (A ++ b :: some j :: C) A.length =
      D.d j * (strandWeight D lam (A ++ [b]) j - strandWeight D lam A j) := by
  rw [← crossingDegree_some_cons A C j b]
  rcases b with _ | i
  · simp [crossingDegree]
  · simp [crossingDegree, D.dot_comm i j]

/-- Vertical strands have degree zero. -/
lemma e_mem_degreePiece (z : Triple ν ℓ) : e P lam z ∈ StendhalAlgebra.degreePiece P lam ν 0 :=
  Submodule.subset_span (HasDegree.e z)

/-- A crossing passes on the triple above it. -/
lemma mul_tau_mul_e (r : StendhalAlgebra P lam ν) (a : ℕ) (z : Triple ν ℓ) :
    r * e P lam (z.swap a) * (tau P lam ν a * e P lam z) = r * (tau P lam ν a * e P lam z) := by
  rw [mul_assoc r, ← mul_assoc (e P lam _), ← StendhalAlgebra.tau_mul_e, mul_assoc (tau P lam ν _),
    StendhalAlgebra.e_mul_self]

/-- The degree of a cycle word that takes a black strand to the right. -/
theorem cycleProd_mul_e_mem_degreePiece (j : I) : ∀ (B A C : List (Option I)) (z : Triple ν ℓ),
    z.1 = A ++ some j :: B ++ C →
      cycleProd (tau P lam ν) (A.length + B.length) B.length * e P lam z ∈
        StendhalAlgebra.degreePiece P lam ν
          (D.d j * (strandWeight D lam (A ++ B) j - strandWeight D lam A j))
  | [], A, C, z, _ => by
    simpa [cycleProd] using e_mem_degreePiece (P := P) (lam := lam) z
  | b :: B, A, C, z, hz => by
    have hz' : z.1 = A ++ some j :: b :: (B ++ C) := by simp [hz]
    have hsw : (z.swap A.length).1 = (A ++ [b]) ++ some j :: B ++ C := swap_split z hz rfl
    have ih := cycleProd_mul_e_mem_degreePiece j B (A ++ [b]) C (z.swap A.length) hsw
    have hlast : tau P lam ν A.length * e P lam z ∈ StendhalAlgebra.degreePiece P lam ν
        (D.d j * (strandWeight D lam (A ++ [b]) j - strandWeight D lam A j)) := by
      rw [← crossingDegree_some_cons A (B ++ C) j b, ← hz']
      exact Submodule.subset_span (HasDegree.tau _ z)
    have h := SetLike.GradedMul.mul_mem ih hlast
    rw [← mul_add, add_comm, sub_add_sub_cancel', List.append_assoc, List.singleton_append] at h
    rw [List.length_cons, cycleProd, show A.length + (B.length + 1) - 1 - B.length = A.length by
      omega, show A.length + (B.length + 1) = (A ++ [b]).length + B.length by simp; omega]
    convert h using 1
    rw [mul_tau_mul_e, mul_assoc]

/-- The degree of a cycle word of the first strand that takes a black strand to the front. -/
theorem firstCycle_mul_e_mem_degreePiece (j : I) {n : ℕ} : ∀ (A C : List (Option I))
    (z : Triple ν ℓ), z.1 = A ++ some j :: C → A.length ≤ n →
      cycleProd (tauFromRight P lam ν n) n A.length * e P lam z ∈
        StendhalAlgebra.degreePiece P lam ν (D.d j * strandWeight D lam A j) := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    intro C z _ _
    simpa [cycleProd] using e_mem_degreePiece (P := P) (lam := lam) z
  | append_singleton A b ih =>
    intro C z hz hn
    simp only [List.length_append, List.length_singleton] at hn ⊢
    have hz' : z.1 = A ++ b :: some j :: C := by simp [hz]
    have hsw : (z.swap A.length).1 = A ++ some j :: b :: C := Triple.swap_val_append hz' rfl
    have hlast : tau P lam ν A.length * e P lam z ∈ StendhalAlgebra.degreePiece P lam ν
        (D.d j * (strandWeight D lam (A ++ [b]) j - strandWeight D lam A j)) := by
      rw [← crossingDegree_cons_some A C j b, ← hz']
      exact Submodule.subset_span (HasDegree.tau _ z)
    have h := SetLike.GradedMul.mul_mem (ih (b :: C) _ hsw (by omega)) hlast
    rw [← mul_add, add_sub_cancel] at h
    have hT : tauFromRight P lam ν n (n - 1 - A.length) = tau P lam ν A.length := by
      rw [tauFromRight, reverseFamily, if_pos (by omega), show n - 1 - (n - 1 - A.length) =
        A.length by omega]
    rw [cycleProd, hT]
    convert h using 1
    rw [mul_tau_mul_e, mul_assoc]

/-- The degree of a cycle word that takes a red strand to the right over black strands. -/
theorem cycleProd_red_mul_e_mem_degreePiece : ∀ (bs : List I) (A C : List (Option I))
    (z : Triple ν ℓ), z.1 = A ++ none :: bs.map some ++ C →
      cycleProd (tau P lam ν) (A.length + bs.length) bs.length * e P lam z ∈
        StendhalAlgebra.degreePiece P lam ν
          (bs.map fun b => (D.d b : ℤ) * redValue lam (redCount A) b).sum
  | [], A, C, z, _ => by
    simpa [cycleProd] using e_mem_degreePiece (P := P) (lam := lam) z
  | b :: bs, A, C, z, hz => by
    have hz' : z.1 = A ++ none :: some b :: (bs.map some ++ C) := by simp [hz]
    have hsw : (z.swap A.length).1 = (A ++ [some b]) ++ none :: bs.map some ++ C :=
      swap_split z (B := bs.map some) (by simpa using hz) rfl
    have ih := cycleProd_red_mul_e_mem_degreePiece bs (A ++ [some b]) C (z.swap A.length) hsw
    have hdeg : crossingDegree D lam z.1 A.length = (D.d b : ℤ) * redValue lam (redCount A) b := by
      simp [crossingDegree, hz']
    have hlast : tau P lam ν A.length * e P lam z ∈ StendhalAlgebra.degreePiece P lam ν
        ((D.d b : ℤ) * redValue lam (redCount A) b) := by
      rw [← hdeg]
      exact Submodule.subset_span (HasDegree.tau _ z)
    have h := SetLike.GradedMul.mul_mem ih hlast
    rw [List.length_cons, cycleProd, show A.length + (bs.length + 1) - 1 - bs.length = A.length by
      omega, show A.length + (bs.length + 1) = (A ++ [some b]).length + bs.length by simp; omega]
    rw [mul_tau_mul_e, ← mul_assoc] at h
    convert h using 2
    simp [redCount_append, redCount, add_comm]

end Canon.Stendhal

end
