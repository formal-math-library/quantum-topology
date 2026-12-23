import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.LocalBasis
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure

/-!
# The signs of the new cells in one old cell

The cells of a subdivision carried by an old cell have the sign of that cell as alternating number.
-/

noncomputable section

open Metric Set Topology

namespace Canon.CellularSubdivision

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] (X' : CellularSubdivision X)

/-- The signs of the new cells carried by an old cell add up to the sign of that cell. -/
theorem sum_cellSign_carrier [Fintype (Σ k, Cell X'.Space k)] [DecidableEq (Σ m, Cell X m)]
    (a : Σ m, Cell X m) :
    ∑ b ∈ Finset.univ.filter (fun b => X'.carrier b = a), cellSign b = cellSign a := by
  obtain ⟨n, a⟩ := a
  obtain ⟨r, -, -, -, h0, hs, hr⟩ := X'.exists_local_basis a
  have key : ∀ M, ∑ k ∈ Finset.range (M + 1), (-1 : ℤ) ^ k * Fintype.card (X'.Fibre a k) =
      (-1) ^ M * r M + if n ≤ M then (-1) ^ n else 0 := by
    intro M
    induction M with
    | zero =>
      rw [Finset.sum_range_one, h0]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp [hn.ne, hn.ne']
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, hs M]
      by_cases h1 : M + 1 = n
      · subst h1
        rw [if_neg (by omega), if_pos le_rfl, if_pos rfl]
        push_cast
        ring
      · rw [if_neg h1]
        by_cases h2 : n ≤ M
        · rw [if_pos h2, if_pos (by omega)]
          push_cast
          ring
        · rw [if_neg h2, if_neg (by omega)]
          push_cast
          ring
  have h := key n
  rw [hr n le_rfl, Nat.cast_zero, mul_zero, zero_add, if_pos le_rfl] at h
  rw [show cellSign (⟨n, a⟩ : Σ m, Cell X m) = (-1 : ℤ) ^ n from rfl, ← h]
  have := fun k => finite_cell (X := X'.Space) k
  let := fun k => Fintype.ofFinite (Cell X'.Space k)
  have e : Finset.univ.filter (fun b => X'.carrier b = ⟨n, a⟩) =
      (Finset.range (n + 1)).sigma fun k =>
        Finset.univ.filter fun c => X'.carrier ⟨k, c⟩ = ⟨n, a⟩ := by
    ext ⟨k, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma, Finset.mem_range]
    refine ⟨fun hb => ⟨?_, hb⟩, fun hb => hb.2⟩
    have := X'.dim_le_carrier ⟨k, c⟩
    rw [hb] at this
    exact Nat.lt_succ_of_le this
  rw [e, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [cellSign, Finset.sum_const]
  rw [Fintype.card_subtype, nsmul_eq_mul, mul_comm]

/-- Summing over the new cells a function of their carriers, with signs, gives the signed sum over
the old cells. -/
theorem sum_cellSign_smul_carrier {G : Type*} [AddCommGroup G] [Fintype (Σ k, Cell X'.Space k)]
    [Fintype (Σ m, Cell X m)] (g : (Σ m, Cell X m) → G) :
    ∑ b, cellSign b • g (X'.carrier b) = ∑ a, cellSign a • g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := X'.carrier) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← X'.sum_cellSign_carrier a, Finset.sum_smul]
  exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2]

end Canon.CellularSubdivision
