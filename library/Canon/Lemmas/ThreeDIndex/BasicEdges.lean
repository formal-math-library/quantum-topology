/-
Basic edges and the summand of a quad choice.
-/
import Canon.Lemmas.ThreeDIndex.BasicWeights
import Canon.Lemmas.ThreeDIndex.LatticeSum
import Canon.Lemmas.ThreeDIndex.OneEfficient
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Basic edges

The summand of a quad choice is the symmetric summand.  The weights killed by the rows of a quad
choice are the redundant ones, so basic edges exist for every quad choice, and the index is well
defined at every row, equivalently at the row zero, exactly for 1-efficient triangulations.
-/

noncomputable section

open Finset HahnSeries

namespace TuraevViro.GluedTetrahedra

open ThreeDIndex

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The symmetric index read from any of its three arguments. -/
theorem symmetricIndex_eq_negVarPow_mul (x : Fin 3 → ℤ) (Q : Fin 3) :
    symmetricIndex (x 0) (x 1) (x 2) =
      negVarPow (-x Q) * tetrahedronIndex (-(x (Q + 1) - x Q)) (x (Q + 2) - x Q) := by
  rw [neg_sub]
  show _ = symmetricIndex (x (Q + 2)) (x Q) (x (Q + 1))
  fin_cases Q
  · exact ((symmetricIndex_rev _ _ _).trans (symmetricIndex_comm_left _ _ _)).symm
  · rfl
  · exact ((symmetricIndex_comm_left _ _ _).trans (symmetricIndex_rev _ _ _)).symm

/-- The summand of a quad choice is the symmetric summand. -/
theorem quadSummand_eq_indexSummand (Q : T.Tet → Fin 3) (ω : T.Tet → Fin 3 → ℤ)
    (k : T.Edge → ℤ) : T.quadSummand Q ω k = T.indexSummand ω k := by
  simp only [quadSummand, indexSummand,
    fun t => symmetricIndex_eq_negVarPow_mul (T.weightedRow k ω t) (Q t)]
  rw [prod_mul_distrib, prod_negVarPow, ← mul_assoc, ← negVarPow_add]
  congr 2
  simp only [weightedRow, mul_sub, sum_sub_distrib, sum_neg_distrib, sum_add_distrib, mul_sum]
  rw [sum_comm]
  simp only [mul_comm _ (2 : ℤ)]
  ring

/-- The rows of a quad choice kill exactly the redundant weights. -/
theorem sum_smul_edgeEquationRow_eq_zero_iff (Q : T.Tet → Fin 3) (k : T.Edge → ℤ) :
    ∑ e, k e • T.edgeEquationRow Q e = 0 ↔ k ∈ T.redundantWeights := by
  have hp (t : T.Tet) (j : Fin 3) : ∑ e, k e * (T.edgeCount e t j : ℤ) = T.pairWeight k t j :=
    GluedTetrahedra.sum_mul_edgeCount T k t j
  have hrow (t : T.Tet) : (∑ e, k e • T.edgeEquationRow Q e) t =
      (T.pairWeight k t (Q t + 2) - T.pairWeight k t (Q t),
        T.pairWeight k t (Q t + 1) - T.pairWeight k t (Q t)) := by
    simp only [← hp, Finset.sum_apply, Pi.smul_apply, edgeEquationRow, Prod.ext_iff, Prod.fst_sum,
      Prod.snd_sum, Prod.smul_mk, smul_eq_mul, mul_sub, sum_sub_distrib, and_self]
  constructor
  · intro h t j
    have h0 := hrow t
    rw [h, Pi.zero_apply, Prod.ext_iff] at h0
    have hall : ∀ i, T.pairWeight k t i = T.pairWeight k t (Q t) := by
      intro i
      have hi : ∀ q i : Fin 3, i = q ∨ i = q + 1 ∨ i = q + 2 := by decide
      rcases hi (Q t) i with rfl | rfl | rfl
      · rfl
      · exact (sub_eq_zero.1 h0.2.symm)
      · exact (sub_eq_zero.1 h0.1.symm)
    rw [hall j, hall 1]
  · intro h
    funext t
    rw [hrow, h t (Q t + 2), h t (Q t + 1), h t (Q t), sub_self]
    rfl

open Classical in
/-- The rows of weights vanishing outside a set of edges. -/
theorem sum_extendWeights_smul (Q : T.Tet → Fin 3) (B : Finset T.Edge)
    (g : {e // e ∈ B} → ℤ) :
    ∑ e, T.extendWeights B g e • T.edgeEquationRow Q e =
      ∑ i, g i • T.edgeEquationRow Q i.1 := by
  rw [← sum_subset (subset_univ B) fun e _ he => by simp [extendWeights, he]]
  conv_lhs => rw [← Finset.sum_attach]
  exact sum_congr rfl fun i _ => by simp [extendWeights]

open Classical in
/-- Weights vanishing on the other edges are extensions. -/
theorem extendWeights_restrict (B : Finset T.Edge) (k : T.Edge → ℤ) (h : ∀ e ∉ B, k e = 0) :
    T.extendWeights B (fun i => k i.1) = k := by
  funext e
  unfold extendWeights
  split_ifs with he
  · rfl
  · exact (h e he).symm

variable {T}

/-- With torus cusps basic edges exist for every quad choice. -/
theorem IsTorusCusped.exists_isBasicEdges (hT : T.IsTorusCusped) (Q : T.Tet → Fin 3) :
    ∃ B, T.IsBasicEdges Q B := by
  classical
  obtain ⟨X, hcard, hinj, hex⟩ := T.exists_omittedEdges
  have hN := hT.card_edge_eq_card_tet
  refine ⟨Xᶜ, ?_, ?_, fun e => ?_⟩
  · have hc : Fintype.card T.Cusp = Fintype.card T.VertexClass :=
      Fintype.card_congr (Equiv.refl _)
    have hle := Finset.card_le_univ X
    rw [card_compl, hc, ← hcard, ← hN]
    omega
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := hinj _ ((T.sum_smul_edgeEquationRow_eq_zero_iff Q _).1
      ((T.sum_extendWeights_smul Q Xᶜ g).trans hg)) fun e he => by
        simp [extendWeights, he]
    simpa [extendWeights, mem_compl.1 i.2] using congrFun h0 i.1
  · obtain ⟨l, hl, hkl⟩ := hex fun e' => if e' = e then 1 else 0
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i => (if i.1 = e then 1 else 0) - l i.1, ?_⟩
    rw [← T.sum_extendWeights_smul Q Xᶜ,
      T.extendWeights_restrict Xᶜ (fun e' => (if e' = e then 1 else 0) - l e') fun e' he => by
        rw [hkl e' (by simpa using he), sub_self]]
    simp only [sub_smul, sum_sub_distrib, (T.sum_smul_edgeEquationRow_eq_zero_iff Q l).2 hl,
      ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true, sub_zero]

/-- The omitted edges of a set of basic edges. -/
theorem IsTorusCusped.isBasicEdges_compl (hT : T.IsTorusCusped) {Q : T.Tet → Fin 3}
    {B : Finset T.Edge} (hB : T.IsBasicEdges Q B) :
    ∃ X : Finset T.Edge, (∀ e, e ∈ X ↔ e ∉ B) ∧ X.card = Fintype.card T.VertexClass ∧
      ∀ k ∈ T.redundantWeights, (∀ e ∈ X, k e = 0) → k = 0 := by
  classical
  obtain ⟨hcard, hind, -⟩ := hB
  refine ⟨Bᶜ, fun e => mem_compl, ?_, fun k hk h0 => ?_⟩
  · have hc : Fintype.card T.Cusp = Fintype.card T.VertexClass :=
      Fintype.card_congr (Equiv.refl _)
    rw [card_compl, hT.card_edge_eq_card_tet]
    omega
  · have hkB := T.extendWeights_restrict B k fun e he => h0 e (mem_compl.2 he)
    have hsum : ∑ i : {e // e ∈ B}, k i.1 • T.edgeEquationRow Q i.1 = 0 := by
      rw [← T.sum_extendWeights_smul Q B fun i => k i.1, hkB,
        (T.sum_smul_edgeEquationRow_eq_zero_iff Q k).2 hk]
    funext e
    by_cases he : e ∈ B
    · exact Fintype.linearIndependent_iff.1 hind _ hsum ⟨e, he⟩
    · exact h0 e (mem_compl.2 he)

/-- The index is well defined at every row for 1-efficient triangulations. -/
theorem IsTorusCusped.isWellDefinedAt (hT : T.IsTorusCusped) (h : T.IsOneEfficient)
    {Q : T.Tet → Fin 3} {B : Finset T.Edge} (hB : T.IsBasicEdges Q B)
    (ω : T.Tet → Fin 3 → ℤ) : T.IsWellDefinedAt Q B ω := by
  classical
  intro n
  obtain ⟨X, hX, -, hinj⟩ := hT.isBasicEdges_compl hB
  refine Set.Finite.of_finite_image
    ((T.finite_basic_of_not_hasObstruction hT.hasFlatLinks (hT.isOneEfficient_iff.1 h) hinj ω n
      ).subset ?_) (f := T.extendWeights B) fun g _ g' _ hgg => ?_
  · rintro _ ⟨g, ⟨j, hj, hne⟩, rfl⟩
    rw [quadSummand_eq_indexSummand] at hne
    exact ⟨fun e he => by simp [extendWeights, (hX e).1 he], j, hj, hne⟩
  · funext i
    simpa [extendWeights, i.2] using congrFun hgg i.1

/-- If the index is well defined at the row zero the triangulation is 1-efficient. -/
theorem IsTorusCusped.isOneEfficient_of_isWellDefinedAt (hT : T.IsTorusCusped)
    {Q : T.Tet → Fin 3} {B : Finset T.Edge} (hB : T.IsBasicEdges Q B)
    (h : T.IsWellDefinedAt Q B 0) : T.IsOneEfficient := by
  classical
  rw [hT.isOneEfficient_iff]
  intro hobs
  obtain ⟨X, hX, hcard, hinj⟩ := hT.isBasicEdges_compl hB
  refine T.infinite_basic_of_hasObstruction hT.hasFlatLinks hobs hcard hinj ?_
  refine ((h 0).image (T.extendWeights B)).subset ?_
  rintro k ⟨hk, j, hj, hne⟩
  refine ⟨fun i => k i.1, ⟨j, hj, ?_⟩, ?_⟩
  · rw [T.extendWeights_restrict B k fun e he => hk e ((hX e).2 he),
      quadSummand_eq_indexSummand]
    exact hne
  · exact T.extendWeights_restrict B k fun e he => hk e ((hX e).2 he)

end TuraevViro.GluedTetrahedra

end
