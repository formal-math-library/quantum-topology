/-
The entries of the R-matrix and the central torus elements generate the quantum group.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeCharacters
import Canon.Lemmas.StatementNotions.GenusOne.LoopImage

/-!
# Generators of the quantum group at a root of unity

The entries of the matrices `R₂₁ R` with one leg in the quantum group `U` generate its even part up
to elements `K_(2 x)`.  At a root of unity of odd order `l` the `K_(l x)` give the rest of `U`.

* `StatementNotions.GenusOne.HalfRMatrix.adjoin_entries_eq_top`: the entries and the `K_(l x)`
  generate `U`.
-/

open QuantumGroup ChainFactorization FurtherTheory.CharacterVariety
open Uq.latticeSpecialization

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- **The entries of `R₂₁ R` and the central torus elements generate the quantum group.** -/
theorem HalfRMatrix.adjoin_entries_eq_top (P : HalfRMatrix G q) (hq : G.IsFrobeniusOrder q) :
    Algebra.adjoin ℂ ({u | ∃ V ξ, entriesOf (P.matrix V) ξ = u} ∪
      Set.range fun y => K ℂ G.weightDatum q (orderOf q • y)) = ⊤ := by
  set A := Algebra.adjoin ℂ ({u | ∃ V ξ, entriesOf (P.matrix V) ξ = u} ∪
    Set.range fun y => K ℂ G.weightDatum q (orderOf q • y))
  have hA {u} (h : ∃ V ξ, ∃ a : ℂ, a ≠ 0 ∧ entriesOf (P.matrix V) ξ = a • u) : u ∈ A := by
    obtain ⟨V, ξ, a, ha, h⟩ := h
    rw [← inv_smul_smul₀ ha u, ← h]
    exact A.smul_mem (Algebra.subset_adjoin (Or.inl ⟨V, ξ, rfl⟩)) _
  obtain ⟨m, hm⟩ := hq.odd
  -- the weights with torus elements in `A` are a group
  let S : AddSubmonoid Λ :=
    { carrier := {x | K ℂ G.weightDatum q x ∈ A}
      zero_mem' := show K ℂ G.weightDatum q 0 ∈ A by
        rw [K_zero]
        exact one_mem A
      add_mem' := fun {x y} hx hy => show K ℂ G.weightDatum q (x + y) ∈ A by
        rw [← K_mul_K]
        exact A.mul_mem hx hy }
  have hl (y : Λ) : (2 * m + 1) • y ∈ S := hm ▸ Algebra.subset_adjoin (Or.inr ⟨y, rfl⟩)
  have hneg {x : Λ} (hx : x ∈ S) : -x ∈ S := by
    have h := S.add_mem (hl (-x)) (S.nsmul_mem hx (2 * m))
    rwa [add_smul, one_smul, smul_neg, neg_add_cancel_comm] at h
  let r : Λ := ∑ i, G.cartan.twoRho i • G.root i
  have h2 (x : Λ) : 2 • x ∈ S := by
    let n : ℕ := ∑ i, (G.coroot i x).natAbs
    have hr (i : I) : G.coroot i (n • r) = 2 * n := by
      rw [map_nsmul, G.coroot_sum_twoRho_smul_root, nsmul_eq_mul, mul_comm]
    have h1 : 2 • (x + n • r) ∈ S := hA (exists_entriesOf_eq_K fun i => by
      have h := Finset.single_le_sum (f := fun i => (G.coroot i x).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [map_add, hr]
      omega)
    have h3 : 2 • n • r ∈ S := hA (exists_entriesOf_eq_K fun i => by rw [hr]; positivity)
    have h := S.add_mem h1 (hneg h3)
    rwa [smul_add, add_neg_cancel_right] at h
  have hK (x : Λ) : K ℂ G.weightDatum q x ∈ A := by
    have h := S.add_mem (hl x) (hneg (h2 (m • x)))
    rwa [add_smul, one_smul, mul_smul, add_neg_cancel_comm] at h
  have hmul {x u} (h : K ℂ G.weightDatum q x * u ∈ A) : u ∈ A := by
    have h1 := A.mul_mem (hK (-x)) h
    rwa [← mul_assoc, K_mul_K, neg_add_cancel, K_zero, one_mul] at h1
  have hgen := exists_entriesOf_eq_generator (P := P) hq G.coroot_sum_twoRho_smul_root
  rw [eq_top_iff, ← adjoin_eq_top]
  refine Algebra.adjoin_le ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩)
  · have h := A.mul_mem (hmul (hA (hgen i).2)) (hK (G.root i))
    rwa [mul_assoc, K_mul_K, neg_add_cancel, K_zero, mul_one] at h
  · exact hmul (hA (hgen i).1)
  · exact hK x

end StatementNotions.GenusOne

end
