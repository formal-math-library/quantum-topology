import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.FormOnWords
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SerreClasses

/-!
# The quantum Serre relation among classes of colour sequences

For `i ≠ j` and `n = 1 - a i j`, the classes of the projectives of the colour sequences
`i^a j i^(n - a)` satisfy `∑ (-1) ^ a [n, a] [P_(i^a j i^(n - a))] = 0` in the Grothendieck group
of their weight, in the form needed to push the relation along maps of algebras.

## Main statements

* `Canon.KLR.sum_qBinom_of_seqProj_eq_zero`: the relation.
-/

noncomputable section

namespace Canon.KLR

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v}

section field

variable [Field k] (P : KLRParameters D k) {ν : I →₀ ℕ}

/-- The classes of the colour sequences `i^a j i^(n - a)`, `n = 1 - a i j`, satisfy the quantum
Serre relation. -/
theorem sum_qBinom_of_seqProj_eq_zero {i j : I} (hij : i ≠ j) {d : ℕ} (hd : D.a i j = -d)
    (s : ℕ → Seq ν) (hs : ∀ a ≤ d + 1,
      (s a).1 = List.replicate a i ++ j :: List.replicate (d + 1 - a) i) :
    ∑ a ∈ Finset.range (d + 1 + 1),
      ((-1 : LaurentPolynomial ℤ) ^ a * qBinom (qUnit (D.d i)) (d + 1) a) •
        GradedProjective.K0.of (seqProj P (s a)) = 0 := by
  classical
  refine DirectSum.of_injective (β := fun μ => GradedProjective.K0 (degreePiece P μ)) ν ?_
  rw [map_zero, ← DirectSum.lof_eq_of (LaurentPolynomial ℤ), map_sum]
  have key := congrArg (qFactorial (qUnit (D.d i)) (d + 1) • ·)
    (sum_of_seqModule_eq_zero P hij hd)
  simp only [smul_zero, Finset.smul_sum] at key
  refine (Finset.sum_congr rfl fun a ha => ?_).trans key
  have ha' : a ≤ d + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  rw [map_smul]
  show _ • K0.of P (seqProj P (s a)) = _
  have hl : (s a).1.map (fun l => (l, 1)) =
      List.replicate a (i, 1) ++ (j, 1) :: List.replicate (d + 1 - a) (i, 1) := by
    simp [hs a ha']
  rw [← of_seqModule_plain, hl, of_seqModule_serre_term, smul_smul, smul_smul]
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha'
  rw [hb, Nat.add_sub_cancel_left, ← qBinom_mul_qFactorial]
  congr 1
  ring

end field

end Canon.KLR

end
