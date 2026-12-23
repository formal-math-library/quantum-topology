import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.OppositeCells

/-!
# Semi-infinite orbits of opposite Borel subgroups are transversal

Let `q` be a negative unipotent loop.  If `q t^y` lies in the semi-infinite orbit of `t^z`, then
`z - y` is a sum of positive coroots, and for `z = y` it is the class of `t^y`.

## Main results

* `HopfAlgebra.CellDatum.sub_mem_corootCone_of_mem_semiOrbit`
* `HopfAlgebra.CellDatum.conj_mem_range_of_mem_semiOrbit`
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} (b : D.P.Base)

/-- Products of negative root points of positive roots are negative unipotents. -/
theorem moves_zero_mem_rootSubgroup {R : Type u} [CommRing R] [Algebra k R] {L : List ι}
    (hL : ∀ i ∈ L, b.IsPos i) {G f : ι → R} (hf : ∀ i ∈ L, f i = 0) :
    D.moves G f L ∈ D.rootSubgroup {i | ¬ b.IsPos i} := by
  let := D.P.indexNeg
  refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  rw [hf i hi, neg_zero, D.x_zero, one_mul]
  refine D.x_mem_rootSubgroup (?_ : ¬ b.IsPos (D.opp i)) _
  have h := fun h ↦ (RootPairing.Base.IsPos.neg_iff_not b i).1 h (hL i hi)
  rwa [RootPairing.indexNeg_neg] at h

variable [Finite ι] [D.P.IsReduced]

/-- The coroots of moves of positive roots. -/
theorem shift_mem_corootCone {L : List ι} (hL : ∀ i ∈ L, b.IsPos i) (m : ι → ℕ) :
    D.shift m L ∈ b.corootCone := by
  refine AddSubmonoid.list_sum_mem _ fun v hv ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
  exact nsmul_mem (b.coroot_mem_corootCone_of_isPos (hL i hi)) _

/-- Moves of positive roots that add up to zero are trivial. -/
theorem eq_zero_of_shift_eq_zero {L : List ι} (hL : ∀ i ∈ L, b.IsPos i) {m : ι → ℕ}
    (h : D.shift m L = 0) {i : ι} (hi : i ∈ L) : m i = 0 := by
  have : Module.IsReflexive ℤ Y := .of_isPerfPair D.P.flip.toLinearMap
  have : IsAddTorsionFree Y := .of_isTorsionFree ℤ Y
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hi
  have h1 : m i • D.P.coroot i + D.shift m (L₁ ++ L₂) = 0 := by
    rw [← h]
    simp only [shift, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    abel
  have h2 : -(m i • D.P.coroot i) ∈ b.corootCone := by
    rw [neg_eq_of_add_eq_zero_right h1]
    exact shift_mem_corootCone b (fun j hj ↦ hL j (by
      rcases List.mem_append.1 hj with h | h <;> simp [h])) m
  exact (smul_eq_zero_iff_left (D.P.flip.ne_zero i)).1 (b.eq_zero_of_mem_corootCone
    (nsmul_mem (b.coroot_mem_corootCone_of_isPos (hL i hi)) (m i)) h2)

variable [Infinite k] (hsurj : Function.Surjective D.torus) {q : LoopGroup k H k}
  (hq : q ∈ D.rootSubgroup {i | ¬ b.IsPos i}) {y z : Y}

include hsurj hq

/-- A semi-infinite orbit that meets the opposite orbit of `t^y` is further by positive coroots. -/
theorem sub_mem_corootCone_of_mem_semiOrbit
    (h : q * D.tpow (ofAdd y) ∈ D.semiOrbit b z) : z - y ∈ b.corootCone := by
  obtain ⟨L, hL⟩ := b.exists_convexOrder
  obtain ⟨m, hm⟩ := D.exists_mem_oppositeCell b hL y hq
  rw [D.semiOrbit_unique b hsurj h (D.oppositeCell_subset_semiOrbit b hm), add_sub_cancel_left]
  exact shift_mem_corootCone b (fun i ↦ (hL.2.1 i).1) m

/-- The opposite semi-infinite orbits of `t^y` meet in `t^y` only. -/
theorem conj_mem_range_of_mem_semiOrbit [NeZero (2 : k)] {n : ℕ} (V : WeightRep D.torus n)
    (h : q * D.tpow (ofAdd y) ∈ D.semiOrbit b y) :
    (D.tpow (ofAdd y))⁻¹ * q * D.tpow (ofAdd y) ∈ (ArcGroup.toLoopGroup k H k).range := by
  obtain ⟨L, hL⟩ := b.exists_convexOrder
  have hpos := fun i ↦ (hL.2.1 i).1
  obtain ⟨m, hm⟩ := D.exists_mem_oppositeCell b hL y hq
  have h0 : D.shift m L = 0 :=
    left_eq_add.1 (D.semiOrbit_unique b hsurj h (D.oppositeCell_subset_semiOrbit b hm))
  obtain ⟨G, f, hmov, n', hn, q', hq', he, hqq⟩ := hm
  have h1 := D.moves_tpow hmov
  rw [h0, add_zero] at h1
  have h2 : D.moves G f L ∈ D.rootSubgroup {i | ¬ b.IsPos i} :=
    moves_zero_mem_rootSubgroup b hpos fun i hi ↦ by
      obtain ⟨L₁, L₂, h3⟩ := List.append_of_mem hi
      have h4 := (hmov L₁ i L₂ h3).2
      rwa [if_pos (eq_zero_of_shift_eq_zero b hpos h0 hi)] at h4
  rw [← one_mul (D.moves G f L)] at he
  have h3 := mul_mem h1 (V.inv_mul_mem_range_of_mul_eq b (one_mem _) hn h2 hq' he
    (D.tpow (ofAdd y)))
  rw [← hqq] at h3
  convert h3 using 1
  group

end HopfAlgebra.CellDatum
