import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Choice
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Fold
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.StraightAcyclic
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Least

/-!
# Counting the glued patterns

Points counted by the two regions on each edge give the counts of the glued patterns. On each
meridian they are oddly many in all, and where it has a single point they are the counts of the old
pattern. A folded band always has a turn.

## Main definitions

* `Canon.TetraComplex.Pattern.Layering.regionCount`: points of a region on an edge, seen from a
  tetrahedron.

## Main results

* `Canon.TetraComplex.Pattern.Layering.isStraight_or_isFold`: the two kinds.
* `Canon.TetraComplex.Pattern.Layering.IsFold.exists_turn`: a fold has a turn.
-/

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {M U : Finset (Finset (Finset V))}

namespace Layering

variable {L L' : P.Layering} {e s : Finset V}

/-- The points of a region on an edge, seen from a tetrahedron. -/
def regionCount (L : P.Layering) (c : ZMod 2) (s e : Finset V) : ℕ :=
  {x ∈ P.pts | x.1 = e ∧ L.region c s x ≠ 0}.card

/-- Disjoint regions have together at most all points of an edge. -/
theorem regionCount_add_le (hd : ∀ s x, L.region 0 s x = 0 ∨ L.region 1 s x = 0) (s e : Finset V) :
    L.regionCount 0 s e + L.regionCount 1 s e ≤ P.count e := by
  classical
  unfold regionCount count
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun x _ h h' =>
    (hd s x).elim h.2 h'.2)]
  exact Finset.card_le_card (Finset.union_subset
    (Finset.monotone_filter_right _ fun _ _ h => h.1)
    (Finset.monotone_filter_right _ fun _ _ h => h.1))

/-- A region and its complement have together all points of an edge. -/
theorem regionCount_add_compl (h : ∀ c, L'.region c = L.region c + P.wholeRegion) (c : ZMod 2)
    (hs : s ∈ K.tetsAt e) : L.regionCount c s e + L'.regionCount c s e = P.count e := by
  classical
  unfold regionCount count
  rw [← Finset.card_filter_add_card_filter_not (s := {x ∈ P.pts | x.1 = e})
    (fun x => L.region c s x ≠ 0), Finset.filter_filter, Finset.filter_filter]
  congr 1
  refine congrArg Finset.card (Finset.filter_congr fun x hx => and_congr_right fun hxe => ?_)
  rw [h c, add_wholeRegion_apply hx (hxe.symm ▸ hs)]
  generalize L.region c s x = a
  revert a
  decide

/-- Mod 2 the two regions' points on an edge are the total of their sum. -/
theorem natCast_regionCount_add (s e : Finset V) :
    ((L.regionCount 0 s e + L.regionCount 1 s e : ℕ) : ZMod 2) =
      P.edgeTotal (L.region 0 + L.region 1) s e := by
  classical
  simp only [edgeTotal, Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add, regionCount]
  congr 1 <;>
    rw [Finset.cast_card, ← Finset.filter_filter, Finset.sum_filter] <;>
    exact Finset.sum_congr rfl fun x _ => (by decide : ∀ a : ZMod 2, ite (a ≠ 0) 1 0 = a) _

/-- On each meridian the two regions take oddly many points. -/
theorem IsComplementary.odd_regionCount (hL : L.IsComplementary M) {μ : Finset (Finset V)}
    (hμ : μ ∈ M) {t : Finset V → Finset V} (ht : ∀ e ∈ μ, t e ∈ K.tetsAt e) :
    ((∑ e ∈ μ, (L.regionCount 0 (t e) e + L.regionCount 1 (t e) e) : ℕ) : ZMod 2) = 1 := by
  rw [Nat.cast_sum, Finset.sum_congr rfl fun e _ => natCast_regionCount_add (t e) e]
  exact hL μ hμ t ht

/-- On a meridian with a single point one region takes it. -/
theorem IsComplementary.regionCount_eq (hL : L.IsComplementary M) {μ : Finset (Finset V)}
    (hμ : μ ∈ M) (h1 : P.countOn μ = 1) {t : Finset V → Finset V}
    (ht : ∀ e ∈ μ, t e ∈ K.tetsAt e) (he : e ∈ μ) :
    L.regionCount 0 (t e) e + L.regionCount 1 (t e) e = P.count e := by
  classical
  let r e := L.regionCount 0 (t e) e + L.regionCount 1 (t e) e
  have hr : ∀ e, r e ≤ 2 * P.count e := fun e => by
    have h : ∀ c, L.regionCount c (t e) e ≤ P.count e := fun c =>
      Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.1)
    have := h 0
    have := h 1
    simp only [r]
    omega
  have hsum : ∑ e ∈ μ, P.count e = 1 := by rw [← countOn_eq_sum_count, h1]
  have hle : ∑ e ∈ μ, r e ≤ 2 := (Finset.sum_le_sum fun e _ => hr e).trans
    (by simp [← Finset.mul_sum, hsum])
  have hone : ∑ e ∈ μ, r e = 1 := by
    have h := hL.odd_regionCount hμ ht
    change ((∑ e ∈ μ, r e : ℕ) : ZMod 2) = 1 at h
    interval_cases hk : ∑ e ∈ μ, r e
    · exact absurd h (by decide)
    · rfl
    · exact absurd h (by decide)
  rw [← Finset.add_sum_erase _ _ he] at hone hsum
  have h0 : ∑ a ∈ μ.erase e, r a ≤ 2 * ∑ a ∈ μ.erase e, P.count a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hr a
  have := hr e
  show r e = P.count e
  omega

/-- A layering is straight or a fold. -/
theorem isStraight_or_isFold (L : P.Layering) : L.IsStraight ∨ L.IsFold := by
  by_cases h : L.IsFold
  · exact Or.inr h
  simp only [IsFold, not_forall] at h
  obtain ⟨g, hg, s, hs, h1⟩ := h
  refine Or.inl fun k hk v hv => ?_
  rw [L.kind_eq hk hg hv hs]
  exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ h1

/-- On the boundary at a meridian one region passes. -/
theorem IsComplementary.exists_boundary (hL : L.IsComplementary M) (hM : K.HasEqualParity M)
    (hne : M.Nonempty) :
    ∃ F x s, P.IsIncidence F x ∧ K.IsBoundaryTriangle F ∧ s ∈ K.tetsAt F ∧
      L.region 0 s x + L.region 1 s x = 1 := by
  classical
  obtain ⟨μ, hμ⟩ := hne
  have h : ∀ e ∈ μ, ∃ F ∈ K.trianglesAt e, ∃ s ∈ K.tetsAt F,
      (K.tetsAt F).card = 1 ∧ s ∈ K.tetsAt e := fun e he => by
    obtain ⟨F, hF, hone⟩ := hM.isBoundaryEdge μ hμ e he
    obtain ⟨s, hs⟩ := tetsAt_nonempty (Finset.mem_filter.1 hF).1
    exact ⟨F, hF, s, hs, hone, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1,
      (Finset.mem_filter.1 hF).2.trans (Finset.mem_filter.1 hs).2⟩⟩
  choose F hF t htF hone ht using h
  let t' (e : Finset V) : Finset V := if he : e ∈ μ then t e he else ∅
  have hsum := hL μ hμ t' fun e he => by simpa [t', he] using ht e he
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hxp, rfl⟩ := Finset.mem_filter.1 hx
  simp only [t', dif_pos he, Pi.add_apply] at hne
  have hi := isIncidence_of_mem_trianglesAt hxp (hF x.1 he)
  exact ⟨F x.1 he, x, t x.1 he, hi, ⟨hi.1, hone x.1 he⟩, htF x.1 he,
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hne⟩

/-- In a fold a gap on a boundary edge has one strip end at most. -/
theorem IsFold.eq_of_flow_ne_zero (hF : L.IsFold) (hL : L.IsComplementary M) (hP : P.IsAcyclic)
    (hM : K.HasEqualParity M) (hne : M.Nonempty) (hc : P.IsConnected)
    {g : (Finset V × ℤ) × (Finset V × ℤ)} (hg : g ∈ P.nodes L.flow)
    (hb : K.IsBoundaryEdge g.1.1) {F G : Finset V} (h₁ : L.flow F g ≠ 0) (h₂ : L.flow G g ≠ 0) :
    F = G := by
  classical
  by_contra hFG
  have hzf := L.isMinimalFlow.1
  by_cases hcl : L.IsCircuit
  · -- a circuit cannot reach the boundary in a fold
    obtain ⟨H, x, s, hi, hH, hs, hone⟩ := hL.exists_boundary hM hne
    obtain ⟨t₀, v₀, -⟩ := hcl.exists_region_value hP hc 0
    obtain ⟨t₁, v₁, -⟩ := hcl.exists_region_value hP hc 1
    rw [v₀ H x hi hH s hs, v₁ H x hi hH s hs] at hone
    obtain ⟨H', hH', hb'⟩ := hb
    obtain ⟨v, hv⟩ := tetsAt_nonempty hb'.1
    have h := hF g hg v (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1,
      (Finset.mem_filter.1 hH').2.trans (Finset.mem_filter.1 hv).2⟩)
    rw [v₀ H' _ (L.incidence_node hg hH') hb' v hv, v₁ H' _ (L.incidence_node hg hH') hb' v hv,
      hone] at h
    exact one_ne_zero h
  · simp only [IsCircuit, not_forall] at hcl
    obtain ⟨h, hh, hodd⟩ := hcl
    have hbh : K.IsBoundaryEdge h.1.1 := by_contra fun hn => hodd (hzf.2.2 h hh hn)
    have hgg := (Finset.mem_filter.1 hg).1
    have two : 2 ≤ flowDegree K L.flow g := by
      rw [← Finset.card_pair hFG]
      refine Finset.card_le_card ?_
      simp [Finset.insert_subset_iff, h₁, h₂, mem_trianglesAt_of_ne_zero hzf h₁,
        mem_trianglesAt_of_ne_zero hzf h₂]
    have hsum := (L.isMinimalFlow.degree L.isReduced).2
    have one : flowDegree K L.flow h % 2 = 1 := by
      refine (Nat.mod_two_eq_zero_or_one _).resolve_left fun e => hodd ?_
      have hcast : ((flowDegree K L.flow h : ℕ) : ZMod 2) = 0 :=
        ZMod.natCast_eq_zero_iff_even.2 (Nat.even_iff.2 e)
      rw [← hcast, flowDegree, ← Finset.sum_boole]
      exact Finset.sum_congr rfl fun F _ => (by decide : ∀ a : ZMod 2, a = ite (a ≠ 0) 1 0) _
    by_cases hgh : g = h
    · subst hgh
      have := Finset.single_le_sum (f := fun g => flowDegree K L.flow g) (fun _ _ => Nat.zero_le _)
        (show g ∈ {g ∈ P.gaps | K.IsBoundaryEdge g.1.1} from Finset.mem_filter.2 ⟨hgg, hb⟩)
      omega
    · have hle : ∑ k ∈ {g, h}, flowDegree K L.flow k ≤ 2 := le_trans
        (Finset.sum_le_sum_of_subset (by simp [Finset.insert_subset_iff, hgg, hh, hb, hbh])) hsum
      rw [Finset.sum_pair hgh] at hle
      omega

/-- Without a turn in a fold, a region would have every point off its lift. -/
theorem IsFold.region_eq_one_of_no_turn (hF : L.IsFold) (hc : P.IsConnected)
    (hno : ∀ g ∈ P.nodes L.flow, ∀ F ∈ K.trianglesAt g.1.1, L.flow F g = 0 →
      L.IsIn 0 F (L.node 0 g))
    (c : ZMod 2) {x : Finset V × ℤ} (hx : x ∈ P.pts) (hs : s ∈ K.tetsAt x.1)
    (hn : ∀ g ∈ P.nodes L.flow, L.node c g ≠ x) : L.region c s x = 1 := by
  classical
  let R : Finset V → Finset V × ℤ → ZMod 2 := fun s x =>
    if s ∈ K.tets ∧ x ∈ P.ptsIn s ∧ ∀ g ∈ P.nodes L.flow, L.node c g ≠ x then L.region c s x + 1
    else 0
  -- outside the region an arc from a lift point leads to a lift point
  have mem : ∀ {s F x}, s ∈ K.tetsAt F → P.IsIncidence F x → L.region c s x = 0 →
      (∃ g ∈ P.nodes L.flow, L.node c g = x) →
      ∃ g ∈ P.nodes L.flow, L.node c g = P.partner F x := by
    rintro s F x hs hi h0 ⟨g, hg, rfl⟩
    have hFg : F ∈ K.trianglesAt g.1.1 := Finset.mem_filter.2
      ⟨hi.1, (liftPoint_spec (Finset.mem_filter.1 hg).1 c).2 ▸ hi.2.2⟩
    by_cases hz : L.flow F g = 0
    · exact absurd h0 ((isIn_node_iff hg hFg hz hs).1 ((hF.isIn_iff hg hFg hz c).2
        (hno g hg F hFg hz)))
    · exact ⟨P.mate F g, (mem_nodes L.isMinimalFlow.1).2 ⟨F, (L.flow_mate hz).1⟩,
        (L.partner_node hz).symm⟩
  have hR : R ∈ P.regions := by
    refine ⟨fun t y h => if_neg fun e => h.elim (fun h => h e.1) fun h => h e.2.1,
      fun t F y ht hi hFt => ?_⟩
    have h₁ : y ∈ P.ptsIn t := Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFt⟩
    have h₂ : P.partner F y ∈ P.ptsIn t :=
      Finset.mem_filter.2 ⟨hi.partner.2.1, hi.partner.2.2.trans hFt⟩
    have htF : t ∈ K.tetsAt F := Finset.mem_filter.2 ⟨ht, hFt⟩
    have e := (L.region_mem (c := c)).2 t F y ht hi hFt
    simp only [R, ht, h₁, h₂, true_and, e]
    by_cases h0 : L.region c t y = 0
    · refine if_congr ⟨fun h g hg he => ?_, fun h g hg he => ?_⟩ rfl rfl
      · obtain ⟨k, hk, hk'⟩ := mem htF hi h0 ⟨g, hg, he⟩
        exact h k hk hk'
      · obtain ⟨k, hk, hk'⟩ := mem htF hi.partner (e.trans h0) ⟨g, hg, he⟩
        rw [hi.partner_partner] at hk'
        exact h k hk hk'
    · simp [(by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ h0, (show (1 : ZMod 2) + 1 = 0 from rfl)]
  obtain ⟨t, ht⟩ := eq_zero_or_one_of_frontier_eq_zero L.isPseudoManifold hc hR fun F y hi hb => by
    rw [frontier_apply hi]
    by_cases hny : ∀ g ∈ P.nodes L.flow, L.node c g ≠ y
    · obtain ⟨a, b, hab, hpair⟩ :=
        Finset.card_eq_two.1 (L.isPseudoManifold.card_tetsAt_eq hi.1 hb)
      have ha : a ∈ K.tetsAt F := by simp [hpair]
      have hb' : b ∈ K.tetsAt F := by simp [hpair]
      have at_y : ∀ v ∈ K.tetsAt F, v ∈ K.tets ∧ y ∈ P.ptsIn v := fun v hv =>
        ⟨(Finset.mem_filter.1 hv).1, Finset.mem_filter.2
          ⟨hi.2.1, hi.2.2.trans (Finset.mem_filter.1 hv).2⟩⟩
      rw [hpair, Finset.sum_pair hab]
      simp only [R]
      rw [if_pos ⟨(at_y a ha).1, (at_y a ha).2, hny⟩, if_pos ⟨(at_y b hb').1, (at_y b hb').2, hny⟩,
        L.region_eq_of_tetsAt hi (pushFlow_eq_zero L.isMinimalFlow (fun _ _ h => h) hny F) ha hb']
      exact CharTwo.add_self_eq_zero _
    · exact Finset.sum_eq_zero fun v _ => if_neg fun h => hny h.2.2
  obtain ⟨g, hg⟩ := L.isMinimalFlow.nodes_nonempty
  obtain ⟨hp, he⟩ := liftPoint_spec (u := L.lift) (Finset.mem_filter.1 hg).1 c
  obtain ⟨w, hw, hwe, -⟩ := K.mem_edges.1 (P.mem_edges _ hp)
  have ht0 : t = 0 := by
    rw [← ht w hw _ (Finset.mem_filter.2 ⟨hp, hwe⟩)]
    exact if_neg fun h => h.2.2 g hg rfl
  have hxs : x ∈ P.ptsIn s := Finset.mem_filter.2 ⟨hx, (Finset.mem_filter.1 hs).2⟩
  have h := ht s (Finset.mem_filter.1 hs).1 x hxs
  simp only [R, if_pos (⟨(Finset.mem_filter.1 hs).1, hxs, hn⟩ : _ ∧ _ ∧ _), ht0] at h
  exact (by decide : ∀ a : ZMod 2, a + 1 = 0 → a = 1) _ h

/-- A fold has a turn. -/
theorem IsFold.exists_turn (hF : L.IsFold) (hL : L.IsComplementary M) (hM : K.HasEqualParity M)
    (hne : M.Nonempty) (hc : P.IsConnected) :
    ∃ g ∈ P.nodes L.flow, ∃ F ∈ K.trianglesAt g.1.1, L.flow F g = 0 ∧
      ¬ L.IsIn 0 F (L.node 0 g) := by
  classical
  by_contra hno
  have hno' : ∀ g ∈ P.nodes L.flow, ∀ F ∈ K.trianglesAt g.1.1, L.flow F g = 0 →
      L.IsIn 0 F (L.node 0 g) := fun g hg F hFg h0 =>
    by_contra fun h => hno ⟨g, hg, F, hFg, h0, h⟩
  -- off its lift a region has every point, so both miss equally many points of every edge
  have hcount : ∀ c e, ∀ s ∈ K.tetsAt e, L.regionCount c s e +
      {g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region 0 s (L.node 0 g) = 0}.card = P.count e := by
    intro c e s hs
    rw [Finset.filter_congr fun g hg => and_congr_right fun he => by
      rw [← hF.region_eq hg (he.symm ▸ hs) c]]
    unfold regionCount count
    rw [← Finset.card_filter_add_card_filter_not (s := {x ∈ P.pts | x.1 = e})
      (fun x => L.region c s x ≠ 0), Finset.filter_filter, Finset.filter_filter]
    congr 1
    refine Finset.card_bij (fun g _ => L.node c g) (fun g hg => ?_)
      (fun g hg h hh he => L.node_inj (Finset.mem_filter.1 hg).1 (Finset.mem_filter.1 hh).1 he)
      fun x hx => ?_
    · obtain ⟨hg, hge, h0⟩ := Finset.mem_filter.1 hg
      obtain ⟨hp, he⟩ := liftPoint_spec (u := L.lift) (Finset.mem_filter.1 hg).1 c
      exact Finset.mem_filter.2 ⟨hp, he.trans hge, not_not.2 h0⟩
    · obtain ⟨hx, hxe, h0⟩ := Finset.mem_filter.1 hx
      by_contra hn
      refine one_ne_zero ((hF.region_eq_one_of_no_turn hc hno' c hx (hxe.symm ▸ hs)
        fun g hg e' => hn ⟨g, Finset.mem_filter.2 ⟨hg, ?_, ?_⟩, e'⟩).symm.trans (not_not.1 h0))
      · exact ((liftPoint_spec (u := L.lift) (Finset.mem_filter.1 hg).1 c).2.symm.trans
          (congrArg Prod.fst e')).trans hxe
      · exact e'.symm ▸ not_not.1 h0
  obtain ⟨μ, hμ⟩ := hne
  let t (e : Finset V) : Finset V := if h : (K.tetsAt e).Nonempty then h.choose else ∅
  have ht : ∀ e ∈ μ, t e ∈ K.tetsAt e := fun e he => by
    obtain ⟨s, hs, hes, -⟩ := K.mem_edges.1 (hM.mem_edges μ hμ e he)
    have h : (K.tetsAt e).Nonempty := ⟨s, Finset.mem_filter.2 ⟨hs, hes⟩⟩
    simp only [t, dif_pos h]
    exact h.choose_spec
  have h := hL.odd_regionCount hμ ht
  rw [Nat.cast_sum, Finset.sum_eq_zero fun e he => ?_] at h
  · exact absurd h (by decide)
  · rw [Nat.add_right_cancel ((hcount 0 e _ (ht e he)).trans (hcount 1 e _ (ht e he)).symm),
      Nat.cast_add, CharTwo.add_self_eq_zero]

end Layering

end Canon.TetraComplex.Pattern
