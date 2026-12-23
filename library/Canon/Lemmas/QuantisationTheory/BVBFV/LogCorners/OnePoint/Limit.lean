/-
The tree of clusters at a point of the closure of the blown-up configurations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Blowup
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Tree

/-!
# The tree of a limit of configurations

On the blown-up configurations the normalised positions of a cluster are centred, of norm one,
and proportional with non-negative factors to the relative positions read in the configuration
and in the normalised positions of larger clusters.  These conditions are closed.  At a point
satisfying them the sets of points with one position and one normalised position in every larger
set are nested or disjoint, and points of such a node with equal normalised positions lie in a
smaller one.  So they form the tree of the point, with axes wherever linear maps given at the
points separate the normalised positions.

## Main definitions

* `QuantisationTheory.BVBFV.IsBlowupLimit`: the closed conditions.
* `QuantisationTheory.BVBFV.IsNodeAt`: the nodes at such a point.

## Main results

* `QuantisationTheory.BVBFV.isBlowupLimit_of_mem_closure`: limits of configurations satisfy the
  conditions.
* `QuantisationTheory.BVBFV.IsBlowupLimit.exists_clusterTree`: the tree with its axes.
-/

open scoped RealInnerProductSpace
open FieldTheoryResults.BVBFV Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {D n m : ℕ}

/-- The factor between the positions `x` relative to `S` and the normalised positions `v` of
`S`. -/
def clusterPairing (x v : Fin m → EuclideanSpace ℝ (Fin D)) (S : Finset (Fin m)) : ℝ :=
  ∑ i, ⟪centredPositions x S i, v i⟫

/-- The closed conditions on the blown-up configurations: the normalised positions of a cluster
are centred, of norm one, and proportional with factor at least zero to the relative positions in
the configuration and in larger clusters. -/
structure IsBlowupLimit (z : BlowupSpace D m) : Prop where
  /-- The normalised positions are centred. -/
  centred : ∀ S i, centredPositions (z.2 S) S i = z.2 S i
  /-- They have norm one. -/
  norm_one : ∀ S : Finset (Fin m), 1 < S.card → ∑ i, ‖z.2 S i‖ ^ 2 = 1
  /-- The relative positions are a multiple of them. -/
  position : ∀ S : Finset (Fin m), 1 < S.card → 0 ≤ clusterPairing z.1 (z.2 S) S ∧
    ∀ i, centredPositions z.1 S i = clusterPairing z.1 (z.2 S) S • z.2 S i
  /-- So are the relative normalised positions in larger clusters. -/
  nested : ∀ S P : Finset (Fin m), 1 < S.card → S ⊆ P → 0 ≤ clusterPairing (z.2 P) (z.2 S) S ∧
    ∀ i, centredPositions (z.2 P) S i = clusterPairing (z.2 P) (z.2 S) S • z.2 S i

/-- Differences of points of `S` do not see the mean. -/
theorem centredPositions_sub {S : Finset (Fin m)} (x : Fin m → EuclideanSpace ℝ (Fin D))
    {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) :
    centredPositions x S i - centredPositions x S j = x i - x j := by
  simp [centredPositions, hi, hj]

theorem continuous_centredPositions {α : Type*} [TopologicalSpace α]
    {f : α → Fin m → EuclideanSpace ℝ (Fin D)} (hf : Continuous f) (S : Finset (Fin m))
    (i : Fin m) : Continuous fun a => centredPositions (f a) S i := by
  by_cases h : i ∈ S
  · simp only [centredPositions, h, if_true]
    have hfi : ∀ j, Continuous fun a => f a j := fun j => (continuous_apply j).comp hf
    fun_prop
  · simp only [centredPositions, h, if_false]
    exact continuous_const

theorem continuous_clusterPairing {α : Type*} [TopologicalSpace α]
    {f g : α → Fin m → EuclideanSpace ℝ (Fin D)} (hf : Continuous f) (hg : Continuous g)
    (S : Finset (Fin m)) : Continuous fun a => clusterPairing (f a) (g a) S :=
  continuous_finsetSum _ fun i _ =>
    (continuous_centredPositions hf S i).inner ((continuous_apply i).comp hg)

/-- The conditions are closed. -/
theorem isClosed_setOf_isBlowupLimit : IsClosed {z : BlowupSpace D m | IsBlowupLimit z} := by
  have hv : ∀ S : Finset (Fin m), Continuous fun z : BlowupSpace D m => z.2 S := fun S =>
    (continuous_apply S).comp continuous_snd
  have hvi : ∀ (S : Finset (Fin m)) (i : Fin m),
      Continuous fun z : BlowupSpace D m => z.2 S i := fun S i =>
    (continuous_apply i).comp (hv S)
  have hmul : ∀ (f : BlowupSpace D m → Fin m → EuclideanSpace ℝ (Fin D)), Continuous f →
      ∀ S : Finset (Fin m), IsClosed {z : BlowupSpace D m | 0 ≤ clusterPairing (f z) (z.2 S) S ∧
        ∀ i, centredPositions (f z) S i = clusterPairing (f z) (z.2 S) S • z.2 S i} := by
    intro f hf S
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_le continuous_const (continuous_clusterPairing hf (hv S) S)).inter
      (isClosed_iInter fun i => isClosed_eq (continuous_centredPositions hf S i)
        ((continuous_clusterPairing hf (hv S) S).smul (hvi S i)))
  have e : {z : BlowupSpace D m | IsBlowupLimit z} =
      (⋂ S, ⋂ i, {z | centredPositions (z.2 S) S i = z.2 S i}) ∩
      (⋂ S : Finset (Fin m), ⋂ _ : 1 < S.card, {z | ∑ i, ‖z.2 S i‖ ^ 2 = 1}) ∩
      (⋂ S : Finset (Fin m), ⋂ _ : 1 < S.card, {z | 0 ≤ clusterPairing z.1 (z.2 S) S ∧
        ∀ i, centredPositions z.1 S i = clusterPairing z.1 (z.2 S) S • z.2 S i}) ∩
      (⋂ S : Finset (Fin m), ⋂ P : Finset (Fin m), ⋂ _ : 1 < S.card, ⋂ _ : S ⊆ P,
        {z | 0 ≤ clusterPairing (z.2 P) (z.2 S) S ∧
          ∀ i, centredPositions (z.2 P) S i = clusterPairing (z.2 P) (z.2 S) S • z.2 S i}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  exact (((isClosed_iInter fun S => isClosed_iInter fun i =>
      isClosed_eq (continuous_centredPositions (hv S) S i) (hvi S i)).inter
    (isClosed_iInter fun S => isClosed_iInter fun _ =>
      isClosed_eq (continuous_finsetSum _ fun i _ => (hvi S i).norm.pow 2) continuous_const)).inter
    (isClosed_iInter fun S => isClosed_iInter fun _ => hmul _ continuous_fst S)).inter
    (isClosed_iInter fun S => isClosed_iInter fun P => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => hmul _ (hv P) S)

/-- Centring in a smaller set forgets centring and scaling in a larger one. -/
theorem centredPositions_smul_of_subset (x : Fin m → EuclideanSpace ℝ (Fin D)) (a : ℝ)
    {S P : Finset (Fin m)} (hS : S.Nonempty) (h : S ⊆ P) (i : Fin m) :
    centredPositions (fun j => a • centredPositions x P j) S i = a • centredPositions x S i := by
  have hc : (S.card : ℝ) ≠ 0 := by simpa using hS.ne_empty
  by_cases hi : i ∈ S
  · have hsum : (∑ j ∈ S, a • centredPositions x P j) =
        ∑ j ∈ S, a • (x j - (P.card : ℝ)⁻¹ • ∑ l ∈ P, x l) :=
      Finset.sum_congr rfl fun j hj => by simp [centredPositions, h hj]
    simp only [centredPositions, if_pos hi, if_pos (h hi)] at hsum ⊢
    rw [hsum]
    simp only [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ]
    match_scalars <;> field_simp
    ring
  · simp [centredPositions, hi]

/-- A blown-up configuration satisfies the conditions. -/
theorem isBlowupLimit_blowupMap {x : Fin m → EuclideanSpace ℝ (Fin D)} (hx : Injective x) :
    IsBlowupLimit (blowupMap x) := by
  have hsq : ∀ S : Finset (Fin m), 1 < S.card →
      clusterScale x S ^ 2 = ∑ i, ⟪centredPositions x S i, centredPositions x S i⟫ := fun S _ => by
    simp [clusterScale, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have hpair : ∀ (S : Finset (Fin m)), 1 < S.card → ∀ (a : ℝ) (f : Fin m → EuclideanSpace ℝ (Fin D)),
      0 ≤ a → (∀ i, centredPositions f S i = a • centredPositions x S i) →
      0 ≤ clusterPairing f ((blowupMap x).2 S) S ∧ ∀ i, centredPositions f S i =
        clusterPairing f ((blowupMap x).2 S) S • (blowupMap x).2 S i := by
    intro S hS a f ha hf
    have hne := (clusterScale_pos hS hx).ne'
    have hp : clusterPairing f ((blowupMap x).2 S) S = a * clusterScale x S := by
      simp only [clusterPairing, blowupMap, hf, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, ← Finset.mul_sum, ← hsq S hS]
      field_simp
    rw [hp]
    refine ⟨mul_nonneg ha (clusterScale_pos hS hx).le, fun i => ?_⟩
    rw [hf, blowupMap, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  refine ⟨fun S i => ?_, fun S hS => ?_, fun S hS => ?_, fun S P hS hSP => ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · simp [blowupMap, centredPositions]
    · exact centredPositions_smul_of_subset x _ hne subset_rfl i
  · have hpos := clusterScale_pos hS hx
    simp only [blowupMap, norm_smul, mul_pow, ← Finset.mul_sum, Real.norm_eq_abs, sq_abs]
    rw [show ∑ i, ‖centredPositions x S i‖ ^ 2 = clusterScale x S ^ 2 by
      simp [clusterScale, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]]
    field_simp
  · exact hpair S hS 1 x zero_le_one fun i => (one_smul _ _).symm
  · exact hpair S hS (clusterScale x P)⁻¹ ((blowupMap x).2 P)
      (inv_nonneg.2 (Real.sqrt_nonneg _)) fun i => centredPositions_smul_of_subset x _
        (Finset.card_pos.1 (zero_lt_one.trans hS)) hSP i

/-- Limits of blown-up configurations satisfy the conditions. -/
theorem isBlowupLimit_of_mem_closure {z : BlowupSpace D m}
    (hz : z ∈ closure (blowupMap '' {x | Injective x})) : IsBlowupLimit z :=
  closure_minimal (Set.image_subset_iff.2 fun _ hx => isBlowupLimit_blowupMap hx)
    isClosed_setOf_isBlowupLimit hz

/-- A node at `z`: at least two points, with one position and with one normalised position in
every larger set. -/
def IsNodeAt (z : BlowupSpace D m) (S : Finset (Fin m)) : Prop :=
  1 < S.card ∧ (∀ i ∈ S, ∀ j ∈ S, z.1 i = z.1 j) ∧
    ∀ U, S ⊂ U → ∀ i ∈ S, ∀ j ∈ S, z.2 U i = z.2 U j

namespace IsBlowupLimit

variable {z : BlowupSpace D m} (hz : IsBlowupLimit z)
include hz

/-- The normalised positions of a set of two or more points are not all equal. -/
theorem exists_ne {S : Finset (Fin m)} (hS : 1 < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, z.2 S i ≠ z.2 S j := by
  by_contra! h
  have h0 : ∀ i, z.2 S i = 0 := fun i => by
    rw [← hz.centred S i, centredPositions]
    split_ifs with hi
    · rw [Finset.sum_congr rfl fun j hj => h j hj i hi, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_smul, sub_self]
    · rfl
  simpa [h0] using hz.norm_one S hS

/-- Two nodes are nested or disjoint. -/
theorem isNodeAt_laminar {S T : Finset (Fin m)} (hS : IsNodeAt z S) (hT : IsNodeAt z T) :
    S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := by
  by_contra! ⟨h1, h2, h3⟩
  obtain ⟨c, hcS, hcT⟩ := Finset.not_disjoint_iff.1 h3
  have hSU : S ⊂ S ∪ T :=
    Finset.subset_union_left.ssubset_of_ne fun e => h2 (e ▸ Finset.subset_union_right)
  have hTU : T ⊂ S ∪ T :=
    Finset.subset_union_right.ssubset_of_ne fun e => h1 (e ▸ Finset.subset_union_left)
  have hcard : 1 < (S ∪ T).card := hS.1.trans_le (Finset.card_le_card Finset.subset_union_left)
  obtain ⟨i, hi, j, hj, hne⟩ := hz.exists_ne hcard
  have key : ∀ l ∈ S ∪ T, z.2 (S ∪ T) l = z.2 (S ∪ T) c := fun l hl => by
    rcases Finset.mem_union.1 hl with hl | hl
    exacts [hS.2.2 _ hSU l hl c hcS, hT.2.2 _ hTU l hl c hcT]
  exact hne ((key i hi).trans (key j hj).symm)

omit hz in
/-- If `x` has one value on `T` and not on `U ⊇ T`, and its relative positions in `U` are a
multiple of the normalised ones, these have one value on `T`. -/
theorem eq_of_multiple {T U : Finset (Fin m)} {x : Fin m → EuclideanSpace ℝ (Fin D)} {a : ℝ}
    (h : ∀ i, centredPositions x U i = a • z.2 U i) (hTU : T ⊆ U)
    (hT : ∀ i ∈ T, ∀ j ∈ T, x i = x j) (hU : ∃ i ∈ U, ∃ j ∈ U, x i ≠ x j) {i j : Fin m}
    (hi : i ∈ T) (hj : j ∈ T) : z.2 U i = z.2 U j := by
  obtain ⟨k, hk, l, hl, hne⟩ := hU
  have e : ∀ p ∈ U, ∀ q ∈ U, x p - x q = a • (z.2 U p - z.2 U q) := fun p hp q hq => by
    rw [← centredPositions_sub x hp hq, h, h, smul_sub]
  have ha : a ≠ 0 := fun h0 => hne (sub_eq_zero.1 (by rw [e k hk l hl, h0, zero_smul]))
  have h0 := e i (hTU hi) j (hTU hj)
  rw [hT i hi j hj, sub_self, eq_comm, smul_eq_zero, sub_eq_zero] at h0
  exact h0.resolve_left ha

open Classical in
/-- Two points with one position lie in a node. -/
theorem exists_isNodeAt_of_eq {i j : Fin m} (hne : i ≠ j) (h : z.1 i = z.1 j) :
    ∃ T, IsNodeAt z T ∧ i ∈ T ∧ j ∈ T := by
  refine ⟨Finset.univ.filter fun l => z.1 l = z.1 i, ⟨Finset.one_lt_card.2 ⟨i, by simp, j,
    by simp [h], hne⟩, fun a ha b hb => ?_, fun U hU a ha b hb => ?_⟩, by simp, by simp [h]⟩
  · exact (Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm
  · obtain ⟨k, hkU, hk⟩ := Finset.exists_of_ssubset hU
    have hU' : 1 < U.card :=
      lt_of_le_of_lt (Finset.card_pos.2 ⟨a, ha⟩) (Finset.card_lt_card hU)
    refine eq_of_multiple (hz.position U hU').2 hU.subset (fun p hp q hq =>
      (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm)
      ⟨k, hkU, i, hU.subset (by simp), fun e => hk (by simp [e])⟩ ha hb

open Classical in
/-- Two points of a node with one normalised position lie in a smaller node. -/
theorem exists_isNodeAt_ssubset {S : Finset (Fin m)} (hS : IsNodeAt z S) {i j : Fin m}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (h : z.2 S i = z.2 S j) :
    ∃ T, IsNodeAt z T ∧ T ⊂ S ∧ i ∈ T ∧ j ∈ T := by
  set T := S.filter fun l => z.2 S l = z.2 S i with hTdef
  have hTS : T ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun e => ?_⟩
    obtain ⟨k, hk, l, hl, hkl⟩ := hz.exists_ne hS.1
    rw [← e] at hk hl
    exact hkl ((Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hl).2.symm)
  have hmem : ∀ p ∈ T, p ∈ S ∧ z.2 S p = z.2 S i := fun p hp => Finset.mem_filter.1 hp
  refine ⟨T, ⟨Finset.one_lt_card.2 ⟨i, by simp [hTdef, hi], j, by simp [hTdef, hj, h], hne⟩,
    fun a ha b hb => hS.2.1 a (hmem a ha).1 b (hmem b hb).1, fun U hU a ha b hb => ?_⟩, hTS,
    by simp [hTdef, hi], by simp [hTdef, hj, h]⟩
  have hU' : 1 < U.card :=
    lt_of_le_of_lt (Finset.card_pos.2 ⟨a, ha⟩) (Finset.card_lt_card hU)
  have hiU : i ∈ U := hU.subset (by simp [hTdef, hi])
  by_cases hUS : U ⊆ S
  · obtain ⟨k, hkU, hk⟩ := Finset.exists_of_ssubset hU
    exact eq_of_multiple (hz.nested U S hU' hUS).2 hU.subset
      (fun p hp q hq => (hmem p hp).2.trans (hmem q hq).2.symm)
      ⟨k, hkU, i, hiU, fun e => hk (by simp [hTdef, hUS hkU, e])⟩ ha hb
  · have hSW : S ⊂ U ∪ S :=
      Finset.subset_union_right.ssubset_of_ne fun e => hUS (e ▸ Finset.subset_union_left)
    have hW := hS.2.2 _ hSW
    by_cases hc : ∀ p ∈ U, z.2 (U ∪ S) p = z.2 (U ∪ S) i
    · obtain ⟨k, hk, l, hl, hkl⟩ := hz.exists_ne (S := U ∪ S)
        (hU'.trans_le (Finset.card_le_card Finset.subset_union_left))
      have key : ∀ p ∈ U ∪ S, z.2 (U ∪ S) p = z.2 (U ∪ S) i := fun p hp =>
        (Finset.mem_union.1 hp).elim (hc p) fun hp => hW p hp i hi
      exact absurd ((key k hk).trans (key l hl).symm) hkl
    · push Not at hc
      obtain ⟨k, hk, hkne⟩ := hc
      exact eq_of_multiple (hz.nested U (U ∪ S) hU' Finset.subset_union_left).2 hU.subset
        (fun p hp q hq => hW p (hmem p hp).1 q (hmem q hq).1) ⟨k, hk, i, hiU, hkne⟩ ha hb

open Classical in
/-- **The tree at `z`**: its nodes are those at `z`; the normalised positions in a node separate
its children and their leader; the positions separate the points which are children of no node;
the axis of a node is its least point with another normalised position than the leader, in a
component where the linear map of the leader separates it with the sign of the axis. -/
theorem exists_clusterTree
    (L : Fin m → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ S, IsNodeAt z S → ∀ l ∈ S, ∀ i ∈ S, z.2 S i ≠ z.2 S l →
      L l (z.2 S i - z.2 S l) ≠ 0) :
    ∃ T : ClusterTree n m, (∀ S, S ∈ T.nodes ↔ IsNodeAt z S) ∧
      (∀ i j, i ≠ j → T.parent i = none → T.parent j = none → z.1 i ≠ z.1 j) ∧
      (∀ S : T.Node, ∀ i, T.IsChild S i → z.2 S.1 i ≠ z.2 S.1 (T.lead S)) ∧
      (∀ S : T.Node, ∀ i j, T.IsChild S i → T.IsChild S j → i ≠ j → z.2 S.1 i ≠ z.2 S.1 j) ∧
      (∀ S : T.Node, ∀ i ∈ S.1, i < T.axisPoint S → z.2 S.1 i = z.2 S.1 (T.lead S)) ∧
      ∀ S : T.Node, 0 < T.axisSign S *
        L (T.lead S) (z.2 S.1 (T.axisPoint S) - z.2 S.1 (T.lead S)) (T.axisComp S) := by
  set N := Finset.univ.filter fun S : Finset (Fin m) => IsNodeAt z S with hN
  have hmem : ∀ {S}, S ∈ N → IsNodeAt z S := fun h => (Finset.mem_filter.1 h).2
  have hcard : ∀ S : {S // S ∈ N}, S.1.Nonempty := fun S =>
    Finset.card_pos.1 (zero_lt_one.trans (hmem S.2).1)
  have hne : ∀ S : {S // S ∈ N},
      (S.1.filter fun i => z.2 S.1 i ≠ z.2 S.1 (S.1.min' (hcard S))).Nonempty := fun S => by
    obtain ⟨i, hi, j, hj, hij⟩ := hz.exists_ne (hmem S.2).1
    by_cases h : z.2 S.1 i = z.2 S.1 (S.1.min' (hcard S))
    · exact ⟨j, Finset.mem_filter.2 ⟨hj, fun e => hij (h.trans e.symm)⟩⟩
    · exact ⟨i, Finset.mem_filter.2 ⟨hi, h⟩⟩
  set ax : {S // S ∈ N} → Fin m := fun S =>
    (S.1.filter fun i => z.2 S.1 i ≠ z.2 S.1 (S.1.min' (hcard S))).min' (hne S) with hax
  have hax1 : ∀ S, ax S ∈ S.1 ∧ z.2 S.1 (ax S) ≠ z.2 S.1 (S.1.min' (hcard S)) := fun S =>
    Finset.mem_filter.1 (Finset.min'_mem _ (hne S))
  have hax2 : ∀ S : {S // S ∈ N}, ∀ i ∈ S.1,
      z.2 S.1 i ≠ z.2 S.1 (S.1.min' (hcard S)) → ax S ≤ i := fun S i hi h =>
    Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hi, h⟩)
  have hcomp : ∀ S, ∃ k, L (S.1.min' (hcard S))
      (z.2 S.1 (ax S) - z.2 S.1 (S.1.min' (hcard S))) k ≠ 0 := fun S => by
    by_contra! h
    exact hL S.1 (hmem S.2) _ (Finset.min'_mem _ _) _ (hax1 S).1 (hax1 S).2
      (PiLp.ext fun k => h k)
  choose k hk using hcomp
  let T : ClusterTree n m :=
    { nodes := N
      one_lt_card := fun S hS => (hmem hS).1
      laminar := fun S hS U hU => hz.isNodeAt_laminar (hmem hS) (hmem hU)
      axisPoint := ax
      axisComp := k
      axisSign := fun S => if 0 < L (S.1.min' (hcard S))
        (z.2 S.1 (ax S) - z.2 S.1 (S.1.min' (hcard S))) (k S) then 1 else -1
      axisSign_sq := fun S => by split_ifs <;> norm_num
      axisPoint_mem := fun S => (hax1 S).1
      axisPoint_not_le := fun S => ⟨_, Finset.min'_mem _ (hcard S),
        lt_of_le_of_ne (Finset.min'_le _ _ (hax1 S).1) fun e => (hax1 S).2 (e ▸ rfl)⟩
      axisPoint_le := fun S U hU hUS hjU l hl => hax2 S l (hUS.subset hl) fun e =>
        (hax1 S).2 (((hmem hU).2.2 _ hUS _ hjU l hl).trans e) }
  have hiff : ∀ S, S ∈ T.nodes ↔ IsNodeAt z S := fun S => by simp [T, hN]
  refine ⟨T, hiff, fun i j hij hi hj e => ?_, fun S i hi e => ?_,
    fun S i j hi hj hij e => ?_, fun S i hi hlt => ?_, fun S => ?_⟩
  · obtain ⟨U, hU, hiU, hjU⟩ := hz.exists_isNodeAt_of_eq hij e
    let U' : T.Node := ⟨U, (hiff U).2 hU⟩
    have key : ∀ p ∈ U, T.parent p = none → p = T.lead U' := fun p hp hnone => by
      by_contra hpl
      obtain ⟨P, hP, -⟩ := ClusterTree.exists_isChild (S := U') hp hpl
      simp [ClusterTree.parent_eq_some.2 hP] at hnone
    exact hij ((key i hiU hi).trans (key j hjU hj).symm)
  · obtain ⟨U, hU, hUS, hiU, hlU⟩ :=
      hz.exists_isNodeAt_ssubset ((hiff _).1 S.2) hi.1 (T.lead_mem S) hi.2.1 e
    have h1 := hi.2.2 ⟨U, (hiff U).2 hU⟩ hUS hiU
    have h2 := T.lead_le ⟨U, (hiff U).2 hU⟩ hlU
    rw [h1] at h2
    exact hi.2.1 (le_antisymm h2 (T.lead_le S hi.1))
  · obtain ⟨U, hU, hUS, hiU, hjU⟩ :=
      hz.exists_isNodeAt_ssubset ((hiff _).1 S.2) hi.1 hj.1 hij e
    exact hij ((hi.2.2 ⟨U, (hiff U).2 hU⟩ hUS hiU).symm.trans
      (hj.2.2 ⟨U, (hiff U).2 hU⟩ hUS hjU))
  · by_contra h
    exact hlt.not_ge (hax2 S i hi h)
  · change 0 < (if 0 < L (S.1.min' (hcard S))
        (z.2 S.1 (ax S) - z.2 S.1 (S.1.min' (hcard S))) (k S) then (1 : ℝ) else -1) *
      L (S.1.min' (hcard S)) (z.2 S.1 (ax S) - z.2 S.1 (S.1.min' (hcard S))) (k S)
    have := hk S
    split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.1 h) this]

end IsBlowupLimit

end QuantisationTheory.BVBFV

end
