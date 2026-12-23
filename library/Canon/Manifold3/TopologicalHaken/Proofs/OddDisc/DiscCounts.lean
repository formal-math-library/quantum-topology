/-
The counts of the disc search read on a complex of tetrahedra.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.DiscMembers
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.CapEdges
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Least

/-!
# The counts of the disc search

For members that are the tetrahedra of a complex, the sums of the search over pairs of labels are
sums over the edges of the complex, so its tests say that the pattern of the coordinates has Euler
number one and an odd number of points on the edges dual to the values.

## Main results

* `NormalSurfaces.Haken.IsMemberList.isEulerOne_iff`, `hasOddCap_iff`, `isSideBits_iff`.

This file contains auxiliary lemmas only.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern NormalSurface TetrahedralGluing Finset

namespace NormalSurfaces.Haken

variable {N : ℕ} {ts : List (List ℕ)} {K : TetraComplex (Fin N)} {s l : List ℕ}

/-- A bound of a folded maximum is one of every term. -/
theorem foldr_max_le_iff {L : List ℕ} {n : ℕ} : L.foldr max 0 ≤ n ↔ ∀ x ∈ L, x ≤ n := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- A point on the edge dual to the values lies on a triangle of the boundary. -/
theorem exists_boundary_incidence_of_countOn_capEdges {P : K.Pattern}
    {w : Fin N → Fin N → ZMod 2} (h : (P.countOn (K.capEdges w) : ZMod 2) = 1) :
    ∃ F x, P.IsIncidence F x ∧ (K.tetsAt F).card = 1 := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (n := P.countOn (K.capEdges w))
    fun e => by simp [e] at h)
  obtain ⟨hxp, hxe⟩ := Finset.mem_filter.1 hx
  obtain ⟨F, hF, hF1⟩ := exists_boundary_of_mem_capEdges hxe
  exact ⟨F, x, isIncidence_of_mem_trianglesAt hxp hF, hF1⟩

/-- The Euler number of the pattern of admissible coordinates. -/
theorem eulerChar_ofVector (hK : K.IsPseudoManifold) {v : Finset (Fin N) → Finset (Fin N) → ℕ}
    (hv : K.IsAdmissible v) :
    2 * (ofVector hK hv).eulerChar +
        ((∑ e ∈ K.edges, K.edgeWeight v e * (K.trianglesAt e).card : ℕ) : ℤ) =
      ((2 * ∑ e ∈ K.edges, K.edgeWeight v e + 2 * ∑ t ∈ K.tets, ∑ U ∈ discParts t, v t U : ℕ) :
        ℤ) := by
  have hpts : (ofVector hK hv).pts.card = ∑ e ∈ K.edges, K.edgeWeight v e :=
    (card_pts_eq_sum_count _).trans (sum_congr rfl fun e he => count_ofVector hK hv he)
  have harcs : 2 * (ofVector hK hv).arcs.card =
      ∑ e ∈ K.edges, K.edgeWeight v e * (K.trianglesAt e).card :=
    (two_mul_card_arcs _).trans (sum_congr rfl fun e he => by rw [count_ofVector hK hv he])
  have hcurves : ∑ t ∈ K.tets, ((ofVector hK hv).curvesIn t).card =
      ∑ t ∈ K.tets, ∑ U ∈ discParts t, v t U :=
    sum_congr rfl fun t ht => ((isReduced_ofVector hK hv).card_curvesIn ht).trans
      (sum_congr rfl fun U hU => coord_ofVector hK hv ht hU)
  rw [← hpts, ← harcs, ← hcurves, eulerChar]
  push_cast
  ring

/-- The weights of the edges depend on the values at the parts only. -/
theorem edgeWeight_congr {v v' : Finset (Fin N) → Finset (Fin N) → ℕ}
    (h : ∀ t ∈ K.tets, ∀ U ∈ discParts t, v t U = v' t U) (e : Finset (Fin N)) :
    K.edgeWeight v e = K.edgeWeight v' e :=
  Finset.sup_congr rfl fun t ht =>
    sum_congr rfl fun U hU => h t (mem_filter.1 ht).1 U (mem_filter.1 hU).1

/-- The count on dual edges of the pattern of admissible coordinates. -/
theorem countOn_ofVector_capEdges (hK : K.IsPseudoManifold)
    {v : Finset (Fin N) → Finset (Fin N) → ℕ} (hv : K.IsAdmissible v)
    (w : Fin N → Fin N → ZMod 2) :
    (ofVector hK hv).countOn (K.capEdges w) =
      ∑ e ∈ K.edges, if e ∈ K.capEdges w then K.edgeWeight v e else 0 := by
  rw [countOn_eq_sum_count, ← sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2
    (show K.capEdges w ⊆ K.edges from fun e he => (mem_filter.1 he).1)]
  exact sum_congr rfl fun e he => count_ofVector hK hv (mem_filter.1 he).1

namespace IsMemberList

variable (h : IsMemberList ts K)
include h

omit h in
/-- A label of a member. -/
theorem mem_memberSet {i : ℕ} {v : Fin N} : v ∈ memberSet N ts i ↔ hasLabel ts i v = true := by
  simp [memberSet]

/-- An edge of the complex. -/
theorem hasEdge_iff {u v : Fin N} (huv : u ≠ v) :
    hasEdge ts u v = true ↔ ({u, v} : Finset (Fin N)) ∈ K.edges := by
  simp only [hasEdge, anyBelow_iff, Bool.and_eq_true, K.mem_edges, h.mem_tets]
  constructor
  · rintro ⟨i, hi, hu, hv⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simp [Finset.insert_subset_iff, memberSet, hu, hv],
      Finset.card_pair huv⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, hsub, -⟩
    exact ⟨i, hi, mem_memberSet.1 (hsub (by simp)), mem_memberSet.1 (hsub (by simp))⟩

/-- The members at three labels are the tetrahedra at their set. -/
theorem coverCount_eq (u v w : Fin N) :
    coverCount ts u v w = (K.tetsAt {u, v, w}).card := by
  have hite : ∀ q : Bool, (bif q then (1 : ℕ) else 0) = if q then 1 else 0 := by decide
  simp only [coverCount, sumBelow_eq, hite, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun i _ => memberSet N ts i) (fun i hi => ?_)
    (fun i hi k hk e => h.memberSet_inj (Finset.mem_range.1 (mem_filter.1 hi).1)
      (Finset.mem_range.1 (mem_filter.1 hk).1) e) fun t ht => ?_
  · obtain ⟨hi, hp⟩ := mem_filter.1 hi
    simp only [Bool.and_eq_true] at hp
    exact mem_filter.2 ⟨h.memberSet_mem (Finset.mem_range.1 hi),
      by simp [Finset.insert_subset_iff, memberSet, hp.1, hp.2.1, hp.2.2]⟩
  · obtain ⟨ht, hsub⟩ := mem_filter.1 ht
    obtain ⟨i, hi, rfl⟩ := h.mem_tets.1 ht
    refine ⟨i, mem_filter.2 ⟨Finset.mem_range.2 hi, ?_⟩, rfl⟩
    simp only [Bool.and_eq_true]
    exact ⟨mem_memberSet.1 (hsub (by simp)), mem_memberSet.1 (hsub (by simp)),
      mem_memberSet.1 (hsub (by simp))⟩

/-- The points of a list on an edge are the weight of its vector. -/
theorem pointCount_eq {u v : Fin N} (huv : u ≠ v) :
    pointCount ts l u v = K.edgeWeight (vectorOfList N ts l) {u, v} := by
  refine le_antisymm (foldr_max_le_iff.2 fun x hx => ?_) (Finset.sup_le fun t ht => ?_)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hi
    by_cases hl : hasLabel ts i u = true ∧ hasLabel ts i v = true
    · rw [hl.1, hl.2, Bool.and_self, cond_true, h.crossCount_eq hi huv]
      exact Finset.le_sup (f := fun t => crossing (vectorOfList N ts l) t {u, v})
        (mem_filter.2 ⟨h.memberSet_mem hi,
          by simp [Finset.insert_subset_iff, memberSet, hl.1, hl.2]⟩)
    · rw [show (hasLabel ts i u && hasLabel ts i v) = false from
        Bool.eq_false_iff.2 fun e => hl (by simpa using e), cond_false]
      exact Nat.zero_le _
  · obtain ⟨ht, hsub⟩ := mem_filter.1 ht
    obtain ⟨i, hi, rfl⟩ := h.mem_tets.1 ht
    refine foldr_max_le_iff.1 le_rfl _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, ?_⟩)
    rw [mem_memberSet.1 (hsub (mem_insert_self u {v})),
      mem_memberSet.1 (hsub (mem_insert_of_mem (mem_singleton_self v))), Bool.and_self, cond_true,
      h.crossCount_eq hi huv]

/-- A sum over pairs of labels with a common member is one over the edges. -/
theorem edgeSum_eq {f : ℕ → ℕ → ℕ} {g : Finset (Fin N) → ℕ}
    (hfg : ∀ u v : Fin N, u < v → ({u, v} : Finset (Fin N)) ∈ K.edges → f u v = g {u, v}) :
    edgeSum N ts f = ∑ e ∈ K.edges, g e := by
  have hite : ∀ (q : Bool) (x : ℕ), (bif q then x else 0) = if q then x else 0 := by
    intro q x
    cases q <;> rfl
  simp only [edgeSum, sumBelow_eq_univ, hite]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin N))) (fun p hp => ?_)
    (fun p hp q hq e => ?_) (fun e he => ?_) fun p hp => ?_
  · simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
      Fin.val_fin_lt] at hp
    exact (h.hasEdge_iff hp.1.ne).1 hp.2
  · simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
      Fin.val_fin_lt] at hp hq
    have h₁ := Finset.ext_iff.1 e p.1
    have h₂ := Finset.ext_iff.1 e p.2
    have h₃ := Finset.ext_iff.1 e q.1
    simp only [mem_insert, mem_singleton, true_or, or_true, true_iff, iff_true] at h₁ h₂ h₃
    have := hp.1
    have := hq.1
    refine Prod.ext ?_ ?_ <;> omega
  · obtain ⟨t, ht, hes, he2⟩ := K.mem_edges.1 he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 he2
    rcases huv.lt_or_gt with hlt | hlt
    · refine ⟨(u, v), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
        Fin.val_fin_lt]
      exact ⟨hlt, (h.hasEdge_iff huv).2 he⟩
    · refine ⟨(v, u), ?_, Finset.pair_comm v u⟩
      simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
        Fin.val_fin_lt]
      exact ⟨hlt, (h.hasEdge_iff huv.symm).2 (Finset.pair_comm v u ▸ he)⟩
  · simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
      Fin.val_fin_lt] at hp
    exact hfg _ _ hp.1 ((h.hasEdge_iff hp.1.ne).1 hp.2)

omit h in
/-- The third label of a triangle at an edge. -/
theorem exists_third {u v : Fin N} (huv : u ≠ v) {F : Finset (Fin N)} (hF : F.card = 3)
    (hsub : ({u, v} : Finset (Fin N)) ⊆ F) : ∃ w, w ≠ u ∧ w ≠ v ∧ F = {u, v, w} := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show (F \ {u, v}).card = 1 by
    rw [Finset.card_sdiff_of_subset hsub, hF, Finset.card_pair huv])
  have hwm : w ∈ F \ {u, v} := hw ▸ Finset.mem_singleton_self w
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hwm
  refine ⟨w, hwm.2.1, hwm.2.2, ?_⟩
  rw [← Finset.union_sdiff_of_subset hsub, hw]
  ext x
  simp

/-- The triangles at an edge, by their third labels. -/
theorem triangleCount_eq {u v : Fin N} (huv : u ≠ v) :
    triangleCount N ts u v = (K.trianglesAt {u, v}).card := by
  have hite : ∀ q : Bool, (bif q then (1 : ℕ) else 0) = if q then 1 else 0 := by decide
  simp only [triangleCount, sumBelow_eq_univ, hite, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun w _ => ({u, v, w} : Finset (Fin N))) (fun w hw => ?_)
    (fun w hw w' hw' e => ?_) fun F hF => ?_
  · simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, decide_eq_true_eq, Fin.val_inj, ne_eq, h.coverCount_eq,
      Finset.card_pos] at hw
    obtain ⟨hwu, hwv, t, ht⟩ := hw
    exact mem_filter.2 ⟨K.mem_triangles.2 ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2,
      Finset.card_eq_three.2 ⟨u, v, w, huv, Ne.symm hwu, Ne.symm hwv, rfl⟩⟩,
        by simp [Finset.insert_subset_iff]⟩
  · simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, Fin.val_inj, ne_eq] at hw
    have := Finset.ext_iff.1 e w
    simp [hw.1, hw.2.1] at this
    exact this
  · obtain ⟨hF, hsub⟩ := mem_filter.1 hF
    obtain ⟨t, ht, hFt, hF3⟩ := K.mem_triangles.1 hF
    obtain ⟨w, hwu, hwv, rfl⟩ := exists_third huv hF3 hsub
    refine ⟨w, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, decide_eq_true_eq, Fin.val_inj, ne_eq, h.coverCount_eq, Finset.card_pos]
    exact ⟨hwu, hwv, t, mem_filter.2 ⟨ht, hFt⟩⟩

/-- The total at an edge is that of the rim values of its boundary triangles. -/
theorem natCast_capTotal {u v : Fin N} (huv : u < v) :
    (capTotal N ts s u v : ZMod 2) =
      ∑ F ∈ K.trianglesAt {u, v} with (K.tetsAt F).card = 1,
        rimValue (bitFun N s) F {u, v} := by
  have hite : ∀ (q : Bool) (x : ℕ), (bif q then x else 0) = if q then x else 0 := by
    intro q x
    cases q <;> rfl
  simp only [capTotal, sumBelow_eq_univ, hite]
  rw [← Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_bij (fun w _ => ({u, v, w} : Finset (Fin N))) (fun w hw => ?_)
    (fun w hw w' hw' e => ?_) (fun F hF => ?_) fun w hw => ?_
  · simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, beq_iff_eq, Fin.val_inj, ne_eq, h.coverCount_eq] at hw
    obtain ⟨hwu, hwv, hone⟩ := hw
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (hone.symm ▸ Nat.one_pos)
    exact mem_filter.2 ⟨mem_filter.2 ⟨K.mem_triangles.2 ⟨t, (mem_filter.1 ht).1,
      (mem_filter.1 ht).2, Finset.card_eq_three.2 ⟨u, v, w, huv.ne, Ne.symm hwu, Ne.symm hwv, rfl⟩⟩,
        by simp [Finset.insert_subset_iff]⟩, hone⟩
  · simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, Fin.val_inj, ne_eq] at hw
    have := Finset.ext_iff.1 e w
    simp [hw.1, hw.2.1] at this
    exact this
  · obtain ⟨hF, hone⟩ := mem_filter.1 hF
    obtain ⟨hF, hsub⟩ := mem_filter.1 hF
    obtain ⟨t, ht, hFt, hF3⟩ := K.mem_triangles.1 hF
    obtain ⟨w, hwu, hwv, rfl⟩ := exists_third huv.ne hF3 hsub
    refine ⟨w, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, beq_iff_eq, Fin.val_inj, ne_eq, h.coverCount_eq]
    exact ⟨hwu, hwv, hone⟩
  · rw [rimValue_eq (bitFun N s) (insert_nonempty u {v, w}) (insert_nonempty u {v}),
      show ({u, v} : Finset (Fin N)).min' (insert_nonempty u {v}) = u from
        (Finset.min'_eq_iff _ _ _).2 ⟨mem_insert_self u {v}, by simp [huv.le]⟩,
      show ({u, v, w} : Finset (Fin N)).min' (insert_nonempty u {v, w}) = min u w from
        (Finset.min'_eq_iff _ _ _).2 ⟨by rcases min_choice u w with e | e <;> simp [e],
          by simp [huv.le]⟩]
    simp [bitFun, Fin.coe_min]

/-- The edges of odd total are the dual edges. -/
theorem mem_capEdges_iff {u v : Fin N} (huv : u < v) (he : ({u, v} : Finset (Fin N)) ∈ K.edges) :
    ({u, v} : Finset (Fin N)) ∈ K.capEdges (bitFun N s) ↔ capTotal N ts s u v % 2 = 1 := by
  simp only [capEdges, mem_filter, he, true_and, ← h.natCast_capTotal huv]
  rw [← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (capTotal N ts s u v) with e | e <;> simp [e]

/-- The sum of the entries is that of the coordinates. -/
theorem discTotal_eq :
    discTotal ts l = ∑ t ∈ K.tets, ∑ U ∈ discParts t, vectorOfList N ts l t U := by
  have htets : K.tets = (range ts.length).image (memberSet N ts) := by
    ext q
    simp [h.mem_tets]
  rw [htets, Finset.sum_image fun i hi k hk e =>
    h.memberSet_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) e, discTotal, sumBelow_eq,
    sum_range_seven_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [h.discParts_memberSet hi, Finset.sum_image fun j hj k hk e =>
    h.memberPart_inj hi (Finset.mem_range.1 hj) (Finset.mem_range.1 hk) e]
  exact sum_congr rfl fun j hj => (h.vectorOfList_apply hi (Finset.mem_range.1 hj)).symm

/-- The tetrahedra are as many as the members. -/
theorem card_tets : K.tets.card = ts.length := by
  have htets : K.tets = (range ts.length).image (memberSet N ts) := by
    ext q
    simp [h.mem_tets]
  rw [htets, Finset.card_image_of_injOn fun i hi k hk e =>
    h.memberSet_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) e, Finset.card_range]

/-- The test of the Euler number. -/
theorem isEulerOne_iff (hK : K.IsPseudoManifold) (hv : K.IsAdmissible (vectorOfList N ts l)) :
    isEulerOne N ts l = true ↔ (ofVector hK hv).eulerChar = 1 := by
  have he := eulerChar_ofVector hK hv
  simp only [isEulerOne, beq_iff_eq]
  rw [h.edgeSum_eq (g := K.edgeWeight (vectorOfList N ts l)) fun u v huv _ =>
      h.pointCount_eq huv.ne,
    h.edgeSum_eq (g := fun e => K.edgeWeight (vectorOfList N ts l) e * (K.trianglesAt e).card)
      fun u v huv _ => by rw [h.pointCount_eq huv.ne, h.triangleCount_eq huv.ne],
    h.discTotal_eq]
  omega

/-- The test of oddness. -/
theorem hasOddCap_iff (hK : K.IsPseudoManifold) (hv : K.IsAdmissible (vectorOfList N ts l)) :
    hasOddCap N ts s l = true ↔
      ((ofVector hK hv).countOn (K.capEdges (bitFun N s)) : ZMod 2) = 1 := by
  simp only [hasOddCap, beq_iff_eq]
  rw [countOn_ofVector_capEdges, h.edgeSum_eq (g := fun e =>
    if e ∈ K.capEdges (bitFun N s) then K.edgeWeight (vectorOfList N ts l) e else 0)
    fun u v huv he => ?_]
  · rw [← ZMod.natCast_mod]
    generalize (∑ e ∈ K.edges,
      if e ∈ K.capEdges (bitFun N s) then K.edgeWeight (vectorOfList N ts l) e else 0) = n
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e]
  · have hc := h.mem_capEdges_iff (s := s) huv he
    by_cases hodd : capTotal N ts s u v % 2 = 1
    · simp [hodd, hc.2 hodd, h.pointCount_eq huv.ne]
    · simp [Bool.cond_eq_ite, hodd, mt hc.1 hodd]

/-- The test of the values on the sides. -/
theorem isSideBits_iff : isSideBits N ts s = true ↔
    ∀ F, K.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
      bitFun N s a b + bitFun N s b c = bitFun N s a c := by
  have hmod : ∀ x y : ℕ, x % 2 = y % 2 ↔ (x : ZMod 2) = y := fun x y =>
    (ZMod.natCast_eq_natCast_iff' x y 2).symm
  have hbit : ∀ a b : Fin N, bitFun N s a b = (s.getD (N * (a : ℕ) + b) 0 : ℕ) := fun a b => by
    simp [bitFun, edgeBit]
  have hpick : ∀ (a b d : Fin N) (i : Fin 3),
      [(a : ℕ), b, d].getD i 0 = (![a, b, d] i : ℕ) := fun a b d i => by fin_cases i <;> rfl
  simp only [isSideBits, allBelow_iff_forall_fin, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Fin.val_fin_lt,
    h.coverCount_eq]
  constructor
  · intro H F hF x hx y hy z hz
    obtain ⟨a, b, d, hab, hbd, rfl⟩ := exists_three (card_of_mem_triangles hF.1)
    have := (H a b d).resolve_left (fun hn => hn ⟨hab, hbd, hF.2⟩)
    simp only [isSideCocycle, allBelow_iff_forall_fin, beq_iff_eq, hmod, Nat.cast_add, hpick,
      ← hbit] at this
    have hpos : ∀ {x}, x ∈ ({a, b, d} : Finset (Fin N)) → ∃ i : Fin 3, ![a, b, d] i = x := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    obtain ⟨i, rfl⟩ := hpos hx
    obtain ⟨j, rfl⟩ := hpos hy
    obtain ⟨k, rfl⟩ := hpos hz
    exact this i j k
  · intro H a b d
    by_cases hs : a < b ∧ b < d ∧ (K.tetsAt {a, b, d}).card = 1
    swap
    · exact Or.inl hs
    obtain ⟨hab, hbd, hone⟩ := hs
    refine Or.inr ?_
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (hone.symm ▸ Nat.one_pos)
    have hF : K.IsBoundaryTriangle {a, b, d} := ⟨K.mem_triangles.2 ⟨t, (mem_filter.1 ht).1,
      (mem_filter.1 ht).2, Finset.card_eq_three.2
        ⟨a, b, d, hab.ne, (hab.trans hbd).ne, hbd.ne, rfl⟩⟩, hone⟩
    simp only [isSideCocycle, allBelow_iff_forall_fin, beq_iff_eq, hmod, Nat.cast_add, hpick,
      ← hbit]
    exact fun i j k => H _ hF _ (by fin_cases i <;> simp) _ (by fin_cases j <;> simp) _
      (by fin_cases k <;> simp)

end IsMemberList

end NormalSurfaces.Haken
