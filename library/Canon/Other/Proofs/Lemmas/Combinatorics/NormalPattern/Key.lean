import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.FoldAcyclic
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.FoldDelete
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Splice
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Vertex

/-!
# A least essential pattern splits evenly

The two lifts of a flow of least support of a least essential pattern are frontiers of regions
which share out the points of every edge. Glued straight the regions would otherwise give a lighter
or a more uneven pattern, and a fold always gives a lighter one. So a least essential pattern gives
a primitive vertex of the admissible coordinates.

## Main results

* `Canon.TetraComplex.Pattern.IsLeast.exists_even_regions`.
* `Canon.TetraComplex.exists_vertex_isSpanning`: one point on each meridian.
* `Canon.TetraComplex.exists_vertex_isOddSpanning`: oddly many points on one set of edges.
-/

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {M U : Finset (Finset (Finset V))} {L L' : P.Layering}

/-- Both members straight: they weigh and spread as the least pattern, edge by edge. -/
theorem IsLeast.count_eq_of_pair (h : P.IsLeast M U) {Q Q' : K.Pattern} (hQ : Q.IsEssential M U)
    (hQ' : Q'.IsEssential M U) (hsum : ∀ e ∈ K.edges, Q.count e + Q'.count e = 2 * P.count e) :
    ∀ e ∈ K.edges, Q.count e = P.count e := by
  have hw : Q.weight + Q'.weight = 2 * P.weight := by
    simp only [weight, card_pts_eq_sum_count, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl hsum
  obtain ⟨h₁, h₁'⟩ := h.2 Q hQ
  obtain ⟨h₂, h₂'⟩ := h.2 Q' hQ'
  have hle : ∀ e ∈ K.edges, 2 * P.count e ^ 2 ≤ Q.count e ^ 2 + Q'.count e ^ 2 := fun e he => by
    nlinarith [hsum e he, sq_nonneg ((Q.count e : ℤ) - Q'.count e)]
  have htot : ∑ e ∈ K.edges, 2 * P.count e ^ 2 = ∑ e ∈ K.edges,
      (Q.count e ^ 2 + Q'.count e ^ 2) := by
    refine le_antisymm (Finset.sum_le_sum hle) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, two_mul]
    exact add_le_add (h₁' (by omega)) (h₂' (by omega))
  intro e he
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 htot e he
  have hs := hsum e he
  have hz : ((Q.count e : ℤ) - Q'.count e) ^ 2 = 0 := by
    have heq' : (2 * (P.count e : ℤ) ^ 2) = (Q.count e : ℤ) ^ 2 + (Q'.count e : ℤ) ^ 2 := by
      exact_mod_cast heq
    have hs' : (Q.count e : ℤ) + Q'.count e = 2 * P.count e := by exact_mod_cast hs
    linear_combination (-2 : ℤ) * heq' - ((Q.count e : ℤ) + Q'.count e + 2 * P.count e) * hs'
  have hd := pow_eq_zero_iff two_ne_zero |>.1 hz
  omega

/-- A pattern glued straight from complementary regions is essential. -/
theorem Layering.IsStraight.isEssential (hS : L.IsStraight) (hP : P.IsEssential M U)
    (hM : K.HasEqualParity M) (hne : M.Nonempty) (hc : P.IsConnected)
    (hL : L.IsComplementary M) : (L.straight hS).IsEssential M U := by
  obtain ⟨F, x, s, hi, hb, hs, hone⟩ := hL.exists_boundary hM hne
  let t (e : Finset V) : Finset V := if h : (K.tetsAt e).Nonempty then h.choose else ∅
  have ht : ∀ μ ∈ M, ∀ e ∈ μ, t e ∈ K.tetsAt e := fun μ hμ e he => by
    obtain ⟨v, hv, hev, -⟩ := K.mem_edges.1 (hM.mem_edges μ hμ e he)
    have h : (K.tetsAt e).Nonempty := ⟨v, Finset.mem_filter.2 ⟨hv, hev⟩⟩
    simp only [t, dif_pos h]
    exact h.choose_spec
  refine ⟨hS.isAcyclic hP.isAcyclic fun hcl =>
    hcl.exists_frontier_eq hP.isAcyclic hc hi hb hs hone, fun μ hμ => ?_, fun μ hμ hU => ?_⟩
  · rw [countOn_eq_sum_count, Finset.sum_congr rfl fun e he => L.count_straight hS (ht μ hμ e he)]
    exact hL.odd_regionCount hμ (ht μ hμ)
  · rw [← hP.single μ hμ hU, countOn_eq_sum_count, countOn_eq_sum_count]
    exact Finset.sum_congr rfl fun e he => (L.count_straight hS (ht μ hμ e he)).trans
      (hL.regionCount_eq hμ (hP.single μ hμ hU) (ht μ hμ) he)

/-- A fold of complementary regions loses its band and gives an essential pattern. -/
theorem Layering.IsFold.exists_essential (hF : L.IsFold) (hP : P.IsEssential M U)
    (hM : K.HasEqualParity M) (hne : M.Nonempty) (hc : P.IsConnected)
    (hL : L.IsComplementary M) :
    ∃ Q : K.Pattern, Q.IsEssential M U ∧ ∀ e, ∀ s ∈ K.tetsAt e,
      Q.count e + 2 * {g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region 0 s (L.node 0 g) ≠ 0}.card =
        L.regionCount 0 s e + L.regionCount 1 s e := by
  classical
  obtain ⟨F, x, s, hi, hb, hs, hone⟩ := hL.exists_boundary hM hne
  obtain ⟨g, hg, G, hG, -, hin⟩ := hF.exists_turn hL hM hne hc
  obtain ⟨Q, hQ, hcount⟩ := hF.exists_deleted
    (hF.isAcyclic_fold hP.isAcyclic
      (fun hcl => hcl.exists_frontier_eq hP.isAcyclic hc hi hb hs hone)
      fun g hg hbe F G => hF.eq_of_flow_ne_zero hL hP.isAcyclic hM hne hc hg hbe) hg hG hin
  have hform : ∀ e, ∀ s ∈ K.tetsAt e,
      Q.count e + 2 * {g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region 0 s (L.node 0 g) ≠ 0}.card =
        L.regionCount 0 s e + L.regionCount 1 s e := by
    intro e s hs
    have h := hcount e
    rw [hF.count_fold, L.card_supp 0 hs, L.card_supp 1 hs] at h
    have h1 : {g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region 1 s (L.node 1 g) = 0} =
        {g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region 0 s (L.node 0 g) = 0} :=
      Finset.filter_congr fun g hg => and_congr_right fun he => by
        rw [hF.region_eq hg (he.symm ▸ hs) 1]
    rw [h1, ← Finset.card_filter_add_card_filter_not (s := {g ∈ P.nodes L.flow | g.1.1 = e})
      (fun g => L.region 0 s (L.node 0 g) = 0), Finset.filter_filter, Finset.filter_filter] at h
    unfold Layering.regionCount
    simp only [ne_eq] at h ⊢
    omega
  let t (e : Finset V) : Finset V := if h : (K.tetsAt e).Nonempty then h.choose else ∅
  have ht : ∀ μ ∈ M, ∀ e ∈ μ, t e ∈ K.tetsAt e := fun μ hμ e he => by
    obtain ⟨v, hv, hev, -⟩ := K.mem_edges.1 (hM.mem_edges μ hμ e he)
    have h : (K.tetsAt e).Nonempty := ⟨v, Finset.mem_filter.2 ⟨hv, hev⟩⟩
    simp only [t, dif_pos h]
    exact h.choose_spec
  refine ⟨Q, ⟨hQ, fun μ hμ => ?_, fun μ hμ hU => ?_⟩, hform⟩
  · have h := hL.odd_regionCount hμ (ht μ hμ)
    rwa [Finset.sum_congr rfl fun e he => (hform e _ (ht μ hμ e he)).symm, Finset.sum_add_distrib,
      ← countOn_eq_sum_count, ← Finset.mul_sum, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, add_zero] at h
  · rw [← hP.single μ hμ hU, countOn_eq_sum_count, countOn_eq_sum_count]
    refine Finset.sum_congr rfl fun e he => ?_
    have h0 : {g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region 0 (t e) (L.node 0 g) ≠ 0} = ∅ :=
      Finset.filter_eq_empty_iff.2 fun g hg hh =>
        gap_notMem (Finset.mem_filter.1 hg).1 (hP.single μ hμ hU) (hh.1.symm ▸ he)
    have h := hform e _ (ht μ hμ e he)
    rw [h0, Finset.card_empty, mul_zero, add_zero] at h
    exact h.trans (hL.regionCount_eq hμ (hP.single μ hμ hU) (ht μ hμ) he)

/-- At a gap of the flow the region of a complementary layering takes the other value. -/
theorem Layering.region_node_compl {L L' : P.Layering} (hu : L'.lift = L.lift)
    (hreg : ∀ c, L'.region c = L.region c + P.wholeRegion) (c : ZMod 2)
    {g : (Finset V × ℤ) × (Finset V × ℤ)} (hg : g ∈ P.nodes L.flow) {s : Finset V}
    (hs : s ∈ K.tetsAt g.1.1) :
    L'.region c s (L'.node c g) = L.region c s (L.node c g) + 1 := by
  classical
  obtain ⟨hp, he⟩ := liftPoint_spec (u := L.lift) (Finset.mem_filter.1 hg).1 c
  simp only [Layering.node, hu, hreg, add_wholeRegion_apply hp (he.symm ▸ hs)]

/-- A least pattern has no two complementary folds. -/
theorem IsLeast.not_isFold_of_pair (h : P.IsLeast M U) (hM : K.HasEqualParity M) (hne : M.Nonempty)
    (hc : P.IsConnected) (hz : L'.flow = L.flow) (hu : L'.lift = L.lift)
    (hL : L.IsComplementary M) (hL' : L'.IsComplementary M)
    (hreg : ∀ c, L'.region c = L.region c + P.wholeRegion) : ¬ L.IsFold := by
  classical
  intro hF
  have hF' : L'.IsFold := fun g hg v hv => by
    rw [hz] at hg
    rw [Layering.region_node_compl hu hreg 0 hg hv, Layering.region_node_compl hu hreg 1 hg hv]
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a + 1 + (b + 1) = 0) _ _ (hF g hg v hv)
  obtain ⟨Q, hQ, hQc⟩ := hF.exists_essential h.1 hM hne hc hL
  obtain ⟨Q', hQ', hQc'⟩ := hF'.exists_essential h.1 hM hne hc hL'
  have hsum : ∀ e ∈ K.edges,
      Q.count e + Q'.count e + 2 * {g ∈ P.nodes L.flow | g.1.1 = e}.card = 2 * P.count e := by
    intro e he
    obtain ⟨v, hv, hev, -⟩ := K.mem_edges.1 he
    have hv' : v ∈ K.tetsAt e := Finset.mem_filter.2 ⟨hv, hev⟩
    have a := hQc e v hv'
    have b := hQc' e v hv'
    have h₀ := Layering.regionCount_add_compl hreg 0 hv'
    have h₁ := Layering.regionCount_add_compl hreg 1 hv'
    have hflip : {g ∈ P.nodes L'.flow | g.1.1 = e ∧ L'.region 0 v (L'.node 0 g) ≠ 0} =
        {g ∈ P.nodes L.flow | g.1.1 = e ∧ ¬ L.region 0 v (L.node 0 g) ≠ 0} := by
      rw [hz]
      refine Finset.filter_congr fun g hg => and_congr_right fun hge => ?_
      rw [Layering.region_node_compl hu hreg 0 hg (hge.symm ▸ hv')]
      generalize L.region 0 v (L.node 0 g) = r
      revert r
      decide
    rw [hflip] at b
    rw [← Finset.card_filter_add_card_filter_not (s := {g ∈ P.nodes L.flow | g.1.1 = e})
      (fun g => L.region 0 v (L.node 0 g) ≠ 0), Finset.filter_filter, Finset.filter_filter]
    omega
  obtain ⟨g₀, hg₀⟩ := L.isMinimalFlow.nodes_nonempty
  have hg₀e : g₀.1.1 ∈ K.edges := P.mem_edges _ (gap_spec (Finset.mem_filter.1 hg₀).1).1
  have hpos : 0 < ∑ e ∈ K.edges, {g ∈ P.nodes L.flow | g.1.1 = e}.card :=
    Nat.pos_of_ne_zero fun h0 => by
      have h1 := (Finset.sum_eq_zero_iff.1 h0) _ hg₀e
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
      exact h1 hg₀ rfl
  have tot := Finset.sum_congr rfl hsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← card_pts_eq_sum_count, ← card_pts_eq_sum_count, ← card_pts_eq_sum_count] at tot
  have := (h.2 Q hQ).1
  have := (h.2 Q' hQ').1
  simp only [weight] at *
  omega

/-- The two lifts of a flow of least support of a least essential pattern bound regions which share
out the points of every edge. -/
theorem IsLeast.exists_even_regions (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) (hex : K.IsExact) (hM : K.HasEqualParity M) (hne : M.Nonempty)
    (h : P.IsLeast M U) {z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}
    (hz : P.IsMinimalFlow z) :
    ∃ X ∈ P.regions, ∃ Y ∈ P.regions,
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier X F x + P.frontier Y F x = P.sides z F x) ∧
      ∀ s ∈ K.tets, ∀ e ⊆ s, e.card = 2 →
        {x ∈ P.pts | x.1 = e ∧ X s x = 1}.card + {x ∈ P.pts | x.1 = e ∧ Y s x = 1}.card =
          P.count e := by
  classical
  have hR := h.isReduced hK
  have hc := h.isConnected hM hne
  obtain ⟨L, rfl, hL, hpair⟩ := h.1.exists_layering hK hε hex hM hne hR hc hz
  suffices hcount : ∀ e ∈ K.edges, ∀ s ∈ K.tetsAt e,
      L.regionCount 0 s e + L.regionCount 1 s e = P.count e by
    refine ⟨L.region 0, L.region_mem, L.region 1, L.region_mem, fun F x hi hb => ?_,
      fun s hs e hes he2 => ?_⟩
    · rw [L.frontier_region hi hb, L.frontier_region hi hb, ← sides_eq_add]
    · rw [← hcount e (K.mem_edges.2 ⟨s, hs, hes, he2⟩) s (Finset.mem_filter.2 ⟨hs, hes⟩)]
      simp only [Layering.regionCount, (by decide : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1)]
  have tet : ∀ e ∈ K.edges, ∃ s, s ∈ K.tetsAt e := fun e he =>
    let ⟨s, hs, hes, _⟩ := K.mem_edges.1 he; ⟨s, Finset.mem_filter.2 ⟨hs, hes⟩⟩
  rcases L.isStraight_or_isFold with hS | hF
  · intro e he s hs
    refine (L.count_straight hS hs).symm.trans ?_
    have hQ := hS.isEssential h.1 hM hne hc hL
    rcases hpair with ⟨L', hz', hu', hL', hreg⟩ | hd
    · have hS' : L'.IsStraight := fun g hg v hv => by
        rw [hz'] at hg
        rw [Layering.region_node_compl hu' hreg 0 hg hv,
          Layering.region_node_compl hu' hreg 1 hg hv]
        exact (by decide : ∀ a b : ZMod 2, a + b = 1 → a + 1 + (b + 1) = 1) _ _ (hS g hg v hv)
      refine h.count_eq_of_pair hQ (hS'.isEssential h.1 hM hne hc hL') (fun e' he' => ?_) e he
      obtain ⟨v, hv⟩ := tet e' he'
      have h₀ := Layering.regionCount_add_compl hreg 0 hv
      have h₁ := Layering.regionCount_add_compl hreg 1 hv
      rw [L.count_straight hS hv, L'.count_straight hS' hv]
      unfold Layering.regionCount at h₀ h₁
      omega
    · have hle : ∀ e' ∈ K.edges, (L.straight hS).count e' ≤ P.count e' := fun e' he' => by
        obtain ⟨v, hv⟩ := tet e' he'
        exact (L.count_straight hS hv).trans_le (Layering.regionCount_add_le hd v e')
      refine (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) ?_) e he
      rw [← card_pts_eq_sum_count, ← card_pts_eq_sum_count]
      exact (h.2 _ hQ).1
  · -- a fold would be lighter
    refine absurd ?_ (lt_irrefl P.weight)
    obtain ⟨g₀, hg₀⟩ := hz.nodes_nonempty
    have hg₀e : g₀.1.1 ∈ K.edges := P.mem_edges _ (gap_spec (Finset.mem_filter.1 hg₀).1).1
    obtain ⟨Q, hQ, hQc⟩ := hF.exists_essential h.1 hM hne hc hL
    rcases hpair with ⟨L', hz', hu', hL', hreg⟩ | hd
    · exact absurd hF (h.not_isFold_of_pair hM hne hc hz' hu' hL hL' hreg)
    · have hle : ∀ e ∈ K.edges, Q.count e ≤ P.count e := fun e he => by
        obtain ⟨v, hv⟩ := tet e he
        have := hQc e v hv
        have := Layering.regionCount_add_le hd v e
        omega
      obtain ⟨F, hne'⟩ := (mem_nodes L.isMinimalFlow.1).1 hg₀
      obtain ⟨v, hv, h1⟩ := L.isIn_node (c := 0) hne'
      have hv' : v ∈ K.tetsAt g₀.1.1 := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1,
        (Finset.mem_filter.1 (mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hne')).2.trans
          (Finset.mem_filter.1 hv).2⟩
      have hlt : Q.count g₀.1.1 < P.count g₀.1.1 := by
        have := hQc _ v hv'
        have := Layering.regionCount_add_le hd v g₀.1.1
        have : 0 < {g ∈ P.nodes L.flow | g.1.1 = g₀.1.1 ∧ L.region 0 v (L.node 0 g) ≠ 0}.card :=
          Finset.card_pos.2 ⟨g₀, Finset.mem_filter.2 ⟨hg₀, rfl, h1⟩⟩
        omega
      refine lt_of_le_of_lt (h.2 Q hQ).1 ?_
      rw [weight, weight, card_pts_eq_sum_count, card_pts_eq_sum_count]
      exact Finset.sum_lt_sum hle ⟨_, hg₀e, hlt⟩

end Pattern

open Pattern in
/-- An essential pattern exists only if some primitive vertex of the admissible coordinates gives a
connected one. -/
theorem exists_vertex_isEssential {V : Type*} [LinearOrder V] {K : TetraComplex V}
    (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2} (hε : K.IsOrientation ε) (hex : K.IsExact)
    {M U : Finset (Finset (Finset V))} (hM : K.HasEqualParity M) (hne : M.Nonempty)
    (h : ∃ P : K.Pattern, P.IsEssential M U) :
    ∃ v, ∃ hv : K.IsAdmissible v, K.IsVertexVector v ∧ K.IsPrimitive v ∧
      (ofVector hK hv).IsEssential M U ∧ (ofVector hK hv).IsConnected :=
  exists_isVertexVector_isEssential hK hM hne h fun _ hL _ hz =>
    hL.exists_even_regions hK hε hex hM hne hz

open Pattern in
/-- A spanning pattern exists only if some vertex of the admissible coordinates gives a connected
one. -/
theorem exists_vertex_isSpanning {V : Type*} [LinearOrder V] {K : TetraComplex V}
    (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2} (hε : K.IsOrientation ε) (hex : K.IsExact)
    {M : Finset (Finset (Finset V))} (hM : K.HasEqualParity M) (hne : M.Nonempty)
    (h : ∃ P : K.Pattern, P.IsSpanning M) :
    ∃ v, ∃ hv : K.IsAdmissible v, K.IsVertexVector v ∧ (ofVector hK hv).IsSpanning M ∧
      (ofVector hK hv).IsConnected := by
  obtain ⟨v, hv, hvec, -, hess, hc⟩ := exists_vertex_isEssential hK hε hex hM hne
    (U := M) (h.imp fun _ => isEssential_self_iff.2)
  exact ⟨v, hv, hvec, isEssential_self_iff.1 hess, hc⟩

open Pattern in
/-- An odd spanning pattern for edges on the boundary exists only if some primitive vertex of the
admissible coordinates gives a connected one. -/
theorem exists_vertex_isOddSpanning {V : Type*} [LinearOrder V] {K : TetraComplex V}
    (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2} (hε : K.IsOrientation ε) (hex : K.IsExact)
    {μ : Finset (Finset V)}
    (hμ : ∀ e ∈ μ, e ∈ K.edges ∧ ∃ F ∈ K.trianglesAt e, (K.tetsAt F).card = 1)
    (h : ∃ P : K.Pattern, P.IsOddSpanning μ) :
    ∃ v, ∃ hv : K.IsAdmissible v, K.IsVertexVector v ∧ K.IsPrimitive v ∧
      (ofVector hK hv).IsOddSpanning μ ∧ (ofVector hK hv).IsConnected := by
  obtain ⟨v, hv, hvec, hprim, hess, hc⟩ := exists_vertex_isEssential hK hε hex
    (M := {μ}) (U := ∅) ⟨fun ν hν e he => (hμ e (Finset.mem_singleton.1 hν ▸ he)).1,
      fun ν hν e he => (hμ e (Finset.mem_singleton.1 hν ▸ he)).2,
      fun _ _ ν hν ν' hν' => by rw [Finset.mem_singleton.1 hν, Finset.mem_singleton.1 hν']⟩
    (Finset.singleton_nonempty μ) (h.imp fun _ => isEssential_singleton_iff.2)
  exact ⟨v, hv, hvec, hprim, isEssential_singleton_iff.1 hess, hc⟩

end Canon.TetraComplex
