/-
A vertex for the odd discs that avoid given edges.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.VertexDisc

/-!
# Vertices for odd spanning patterns off given edges

The patterns that a least odd spanning pattern is compared with have no more points on any edge
without points than it has.  So the least one among those without points on given edges splits
evenly as well, and gives a vertex of the admissible coordinates without points on these edges.

## Main definitions and results

* `NormalSurfaces.Haken.IsLeastOff`.
* `NormalSurfaces.Haken.exists_vertex_isOddSpanning_off`.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace NormalSurfaces.Haken

variable {V G : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} [Group G]
  {a : V → V → G} {μ : Finset (Finset V)} {Z : Finset (Finset V)}

/-- An odd spanning pattern without points on given edges, of least weight and then with the most
uneven counts among these. -/
structure IsLeastOff (P : K.Pattern) (μ Z : Finset (Finset V)) : Prop where
  isEssential : P.IsEssential {μ} ∅
  count_eq_zero : ∀ e ∈ Z, P.count e = 0
  least : ∀ Q : K.Pattern, Q.IsEssential {μ} ∅ → (∀ e ∈ Z, Q.count e = 0) →
    P.weight ≤ Q.weight ∧
      (Q.weight = P.weight → ∑ e ∈ K.edges, Q.count e ^ 2 ≤ ∑ e ∈ K.edges, P.count e ^ 2)

/-- If an odd spanning pattern without points on given edges exists then a least one exists. -/
theorem exists_isLeastOff
    (h : ∃ P : K.Pattern, P.IsEssential {μ} ∅ ∧ ∀ e ∈ Z, P.count e = 0) :
    ∃ P : K.Pattern, IsLeastOff P μ Z := by
  classical
  have hle : ∀ Q : K.Pattern, ∑ e ∈ K.edges, Q.count e ^ 2 ≤ Q.weight ^ 2 := fun Q => by
    rw [weight, sq Q.pts.card]
    conv_rhs => rw [card_pts_eq_sum_count, Finset.sum_mul]
    exact Finset.sum_le_sum fun e _ => (sq (Q.count e)).le.trans
      (Nat.mul_le_mul le_rfl ((Finset.card_filter_le _ _).trans (card_pts_eq_sum_count Q).le))
  let f : K.Pattern → ℕ ×ₗ ℕ := fun Q =>
    toLex (Q.weight, Q.weight ^ 2 - ∑ e ∈ K.edges, Q.count e ^ 2)
  obtain ⟨P, hP, hmin⟩ := (InvImage.wf f wellFounded_lt).has_min
    {Q : K.Pattern | Q.IsEssential {μ} ∅ ∧ ∀ e ∈ Z, Q.count e = 0} h
  refine ⟨P, hP.1, hP.2, fun Q hQ hQZ => ?_⟩
  have hnot : ¬ f Q < f P := hmin Q ⟨hQ, hQZ⟩
  rw [Prod.Lex.toLex_lt_toLex] at hnot
  push Not at hnot
  exact ⟨hnot.1, fun e => by have := hnot.2 e; have := hle Q; have := hle P; rw [e] at *; omega⟩

/-- An edge where a layering has no points gets none from its regions. -/
theorem regionCount_eq_zero (L : P.Layering) {e : Finset V} (he : P.count e = 0) (c : ZMod 2)
    (s : Finset V) : L.regionCount c s e = 0 :=
  Nat.eq_zero_of_le_zero (he ▸ Finset.card_le_card fun _ hx =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2.1⟩)

/-- Off the edges there are no points. -/
theorem count_eq_zero_of_notMem (Q : K.Pattern) {e : Finset V} (he : e ∉ K.edges) :
    Q.count e = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx h => he (h ▸ Q.mem_edges x hx))

/-- A pattern glued straight has no points where the one it comes from has none. -/
theorem count_straight_eq_zero {L : P.Layering} (hS : L.IsStraight) {e : Finset V}
    (he : P.count e = 0) : (L.straight hS).count e = 0 := by
  by_cases hK : e ∈ K.edges
  · obtain ⟨s, hs, hes, -⟩ := K.mem_edges.1 hK
    exact (L.count_straight hS (Finset.mem_filter.2 ⟨hs, hes⟩)).trans
      (Nat.add_eq_zero_iff.2 ⟨regionCount_eq_zero L he 0 s, regionCount_eq_zero L he 1 s⟩)
  · exact count_eq_zero_of_notMem _ hK

/-- A fold of complementary regions loses its band and keeps the edges without points. -/
theorem exists_essential_fold_off {L : P.Layering} (hF : L.IsFold) (h : IsLeastOff P μ Z)
    (hM : K.HasEqualParity {μ}) (hc : P.IsConnected) (hL : L.IsComplementary {μ}) :
    ∃ Q : K.Pattern, Q.IsEssential {μ} ∅ ∧ (∀ e ∈ Z, Q.count e = 0) ∧ ∀ e, ∀ s ∈ K.tetsAt e,
      Q.count e + 2 * {g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region 0 s (L.node 0 g) ≠ 0}.card =
        L.regionCount 0 s e + L.regionCount 1 s e := by
  obtain ⟨Q, hQ, hQc⟩ :=
    hF.exists_essential h.isEssential hM (Finset.singleton_nonempty μ) hc hL
  refine ⟨Q, hQ, fun e he => ?_, hQc⟩
  by_cases hK : e ∈ K.edges
  · obtain ⟨s, hs, hes, -⟩ := K.mem_edges.1 hK
    have := hQc e s (Finset.mem_filter.2 ⟨hs, hes⟩)
    rw [regionCount_eq_zero L (h.count_eq_zero e he), regionCount_eq_zero L (h.count_eq_zero e he)]
      at this
    omega
  · exact count_eq_zero_of_notMem _ hK

/-- A least pattern off given edges is reduced. -/
theorem IsLeastOff.isReduced (hK : K.IsPseudoManifold) (h : IsLeastOff P μ Z) : P.IsReduced := by
  classical
  by_contra hred
  obtain ⟨Q, -, hQa, -, hlt, hcount⟩ := exists_isReduced hK h.isEssential.isAcyclic
  refine absurd (h.least Q ⟨hQa, fun ν hν => ?_, fun _ _ hU => absurd hU (Finset.notMem_empty _)⟩
    fun e he => ?_).1 (hlt hred).not_ge
  · obtain ⟨k, hk⟩ := hcount ν
    have := h.isEssential.odd ν hν
    rwa [← hk, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at this
  · obtain ⟨k, hk⟩ := hcount {e}
    rw [countOn_eq_sum_count, countOn_eq_sum_count, Finset.sum_singleton, Finset.sum_singleton,
      h.count_eq_zero e he] at hk
    omega

/-- A least pattern off given edges is connected. -/
theorem IsLeastOff.isConnected (h : IsLeastOff P μ Z) :
    P.IsConnected := by
  classical
  obtain ⟨z₀, hz₀, -⟩ := h.isEssential.exists_mem (Finset.mem_singleton_self μ)
  refine ⟨⟨z₀, hz₀⟩, fun f hf => ?_⟩
  let S (b : ZMod 2) := {z ∈ P.pts | f z = b}
  have hcl : ∀ b F x, P.IsIncidence F x → x ∈ S b → P.partner F x ∈ S b := fun b F x hi hx =>
    Finset.mem_filter.2 ⟨hi.partner.2.1, (hf F x hi).trans (Finset.mem_filter.1 hx).2⟩
  let Q (b : ZMod 2) := P.ofClosed (S b) (Finset.filter_subset _ _) (hcl b)
  have hs : (Q 0).countOn μ + (Q 1).countOn μ = P.countOn μ := by
    show ({z ∈ S 0 | z.1 ∈ μ}).card + ({z ∈ S 1 | z.1 ∈ μ}).card = _
    rw [countOn, ← Finset.card_filter_add_card_filter_not
      (s := {z ∈ P.pts | z.1 ∈ μ}) (fun z => f z = 0)]
    congr 1 <;> refine congrArg Finset.card (Finset.ext fun z => ?_)
    · simp only [S, Finset.mem_filter]
      tauto
    · simp only [S, Finset.mem_filter, (by decide : ∀ b : ZMod 2, b = 1 ↔ ¬ b = 0)]
      tauto
  obtain ⟨b, hb⟩ : ∃ b, ((Q b).countOn μ : ZMod 2) = 1 := by
    have h₁ := h.isEssential.odd μ (Finset.mem_singleton_self μ)
    rw [← hs, Nat.cast_add] at h₁
    exact ((by decide : ∀ p q : ZMod 2, p + q = 1 → p = 1 ∨ q = 1) _ _ h₁).elim
      (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  have hfull : S b = P.pts := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (h.least (Q b) ⟨h.isEssential.isAcyclic.ofClosed,
      fun ν hν => Finset.mem_singleton.1 hν ▸ hb, fun _ _ hU => absurd hU (Finset.notMem_empty _)⟩
      fun e he => Nat.eq_zero_of_le_zero (h.count_eq_zero e he ▸ Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))).1
  intro x hx y hy
  rw [← hfull] at hx hy
  exact (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm

/-- Both members straight: they weigh and spread as the least pattern, edge by edge. -/
theorem IsLeastOff.count_eq_of_pair (h : IsLeastOff P μ Z) {Q Q' : K.Pattern}
    (hQ : Q.IsEssential {μ} ∅) (hQZ : ∀ e ∈ Z, Q.count e = 0) (hQ' : Q'.IsEssential {μ} ∅)
    (hQZ' : ∀ e ∈ Z, Q'.count e = 0)
    (hsum : ∀ e ∈ K.edges, Q.count e + Q'.count e = 2 * P.count e) :
    ∀ e ∈ K.edges, Q.count e = P.count e := by
  have hw : Q.weight + Q'.weight = 2 * P.weight := by
    simp only [weight, card_pts_eq_sum_count, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl hsum
  obtain ⟨h₁, h₁'⟩ := h.least Q hQ hQZ
  obtain ⟨h₂, h₂'⟩ := h.least Q' hQ' hQZ'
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

/-- A least pattern has no two complementary folds. -/
theorem IsLeastOff.not_isFold_of_pair {L L' : P.Layering} (h : IsLeastOff P μ Z)
    (hM : K.HasEqualParity {μ}) (hc : P.IsConnected) (hz : L'.flow = L.flow) (hu : L'.lift = L.lift)
    (hL : L.IsComplementary {μ}) (hL' : L'.IsComplementary {μ})
    (hreg : ∀ c, L'.region c = L.region c + P.wholeRegion) : ¬ L.IsFold := by
  classical
  intro hF
  have hF' : L'.IsFold := fun g hg v hv => by
    rw [hz] at hg
    rw [Layering.region_node_compl hu hreg 0 hg hv, Layering.region_node_compl hu hreg 1 hg hv]
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a + 1 + (b + 1) = 0) _ _ (hF g hg v hv)
  obtain ⟨Q, hQ, hQZ, hQc⟩ := exists_essential_fold_off hF h hM hc hL
  obtain ⟨Q', hQ', hQZ', hQc'⟩ := exists_essential_fold_off hF' h hM hc hL'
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
  have := (h.least Q hQ hQZ).1
  have := (h.least Q' hQ' hQZ').1
  simp only [weight] at *
  omega

/-- The two lifts of a flow of least support of a least pattern off given edges bound regions
which share out the points of every edge. -/
theorem exists_even_regions_off (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) (ha : IsDiscLabelling K a) (hM : K.HasEqualParity {μ})
    (h : IsLeastOff P μ Z) {z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}
    (hz : P.IsMinimalFlow z) :
    ∃ X ∈ P.regions, ∃ Y ∈ P.regions,
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier X F x + P.frontier Y F x = P.sides z F x) ∧
      ∀ s ∈ K.tets, ∀ e ⊆ s, e.card = 2 →
        {x ∈ P.pts | x.1 = e ∧ X s x = 1}.card + {x ∈ P.pts | x.1 = e ∧ Y s x = 1}.card =
          P.count e := by
  classical
  have hR := h.isReduced hK
  have hc := h.isConnected
  have hne := Finset.singleton_nonempty μ
  obtain ⟨L, rfl, hL, hpair⟩ :=
    exists_layering_of_discLabelling hK hε ha hM hne h.isEssential hR hc hz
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
    have hQ := hS.isEssential h.isEssential hM hne hc hL
    have hQZ := fun e' he' => count_straight_eq_zero hS (h.count_eq_zero e' he')
    rcases hpair with ⟨L', hz', hu', hL', hreg⟩ | hd
    · have hS' : L'.IsStraight := fun g hg v hv => by
        rw [hz'] at hg
        rw [Layering.region_node_compl hu' hreg 0 hg hv,
          Layering.region_node_compl hu' hreg 1 hg hv]
        exact (by decide : ∀ a b : ZMod 2, a + b = 1 → a + 1 + (b + 1) = 1) _ _ (hS g hg v hv)
      refine h.count_eq_of_pair hQ hQZ (hS'.isEssential h.isEssential hM hne hc hL')
        (fun e' he' => count_straight_eq_zero hS' (h.count_eq_zero e' he')) (fun e' he' => ?_)
        e he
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
      exact (h.least _ hQ hQZ).1
  · -- a fold would be lighter
    refine absurd ?_ (lt_irrefl P.weight)
    obtain ⟨g₀, hg₀⟩ := hz.nodes_nonempty
    have hg₀e : g₀.1.1 ∈ K.edges := P.mem_edges _ (gap_spec (Finset.mem_filter.1 hg₀).1).1
    obtain ⟨Q, hQ, hQZ, hQc⟩ := exists_essential_fold_off hF h hM hc hL
    rcases hpair with ⟨L', hz', hu', hL', hreg⟩ | hd
    · exact absurd hF (h.not_isFold_of_pair hM hc hz' hu' hL hL' hreg)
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
      refine lt_of_le_of_lt (h.least Q hQ hQZ).1 ?_
      rw [weight, weight, card_pts_eq_sum_count, card_pts_eq_sum_count]
      exact Finset.sum_lt_sum hle ⟨_, hg₀e, hlt⟩

/-- **The vertex of an odd disc off given edges.** -/
theorem exists_vertex_isOddSpanning_off (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) (ha : IsDiscLabelling K a)
    (hμ : ∀ e ∈ μ, e ∈ K.edges ∧ ∃ F ∈ K.trianglesAt e, (K.tetsAt F).card = 1)
    (h : ∃ P : K.Pattern, P.IsOddSpanning μ ∧ ∀ e ∈ Z, P.count e = 0) :
    ∃ v, ∃ hv : K.IsAdmissible v, K.IsVertexVector v ∧ K.IsPrimitive v ∧
      (ofVector hK hv).IsOddSpanning μ ∧ (ofVector hK hv).IsConnected ∧
        ∀ e ∈ Z, (ofVector hK hv).count e = 0 := by
  have hM : K.HasEqualParity {μ} :=
    ⟨fun ν hν e he => (hμ e (Finset.mem_singleton.1 hν ▸ he)).1,
      fun ν hν e he => (hμ e (Finset.mem_singleton.1 hν ▸ he)).2,
      fun _ _ ν hν ν' hν' => by rw [Finset.mem_singleton.1 hν, Finset.mem_singleton.1 hν']⟩
  obtain ⟨P, hL⟩ := exists_isLeastOff (h.imp fun _ hP => ⟨isEssential_singleton_iff.2 hP.1, hP.2⟩)
  have hR := hL.isReduced hK
  have hc := hL.isConnected
  have hvv := hR.isVertexVector_coord hK hc fun z hz =>
    exists_even_regions_off hK hε ha hM hL hz
  have hv := hR.isAdmissible_coord
  obtain ⟨F₀, x₀, hi₀, hF₀⟩ :=
    exists_boundary_incidence hL.isEssential hM (Finset.singleton_nonempty μ)
  have hχ := (hc.isAcyclic_iff_eulerChar_eq_one hK ⟨F₀, x₀, hi₀, hF₀.2⟩).1 hL.isEssential.isAcyclic
  have hprim := hR.isPrimitive_coord hK hc.1 hχ
  refine ⟨P.coord, hv, hvv, hprim, ?_⟩
  set Q := ofVector hK hv
  have hQR : Q.IsReduced := isReduced_ofVector hK hv
  have hcount : ∀ e, Q.count e = P.count e := fun e => by
    by_cases he : e ∈ K.edges
    · obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 he
      rw [count_ofVector hK hv he, hv.edgeWeight_eq hK hs hes he2,
        hR.count_eq_crossing hs hes he2]
    · rw [count_eq_zero_of_notMem Q he, count_eq_zero_of_notMem P he]
  have hodd : (Q.countOn μ : ZMod 2) = 1 := by
    have h1 := hL.isEssential.odd μ (Finset.mem_singleton_self μ)
    rw [countOn_eq_sum_count] at h1 ⊢
    rwa [Finset.sum_congr rfl fun e _ => hcount e]
  obtain ⟨z, hzp, hzμ⟩ : ∃ z ∈ Q.pts, z.1 ∈ μ := by
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (n := Q.countOn μ) fun e => by
      simp [e] at hodd)
    exact ⟨z, Finset.mem_filter.1 hz⟩
  have hQc : Q.IsConnected := hQR.isConnected_of_indecomposable ⟨z, hzp⟩
    fun u u' hu _ hadd => hvv.eq_zero_or_eq_zero hprim hu fun s hs U hU =>
      (hadd s hs U hU).trans (coord_ofVector hK hv hs hU)
  obtain ⟨F, hF, hone⟩ := (hμ z.1 hzμ).2
  refine ⟨⟨(hQc.isAcyclic_iff_eulerChar_eq_one hK
    ⟨F, z, isIncidence_of_mem_trianglesAt hzp hF, hone⟩).2 ?_, hodd⟩, hQc,
    fun e he => (hcount e).trans (hL.count_eq_zero e he)⟩
  rw [← hχ]
  have hpts : Q.pts.card = P.pts.card := by
    rw [card_pts_eq_sum_count, card_pts_eq_sum_count]
    exact Finset.sum_congr rfl fun e _ => hcount e
  have harcs : Q.arcs.card = P.arcs.card := by
    have e₁ := two_mul_card_arcs Q
    have e₂ := two_mul_card_arcs P
    rw [Finset.sum_congr rfl fun e _ => by rw [hcount e]] at e₁
    omega
  rw [eulerChar, eulerChar, hpts, harcs]
  refine congrArg _ (Finset.sum_congr rfl fun s hs => congrArg Nat.cast ?_)
  rw [hQR.card_curvesIn hs, hR.card_curvesIn hs]
  exact Finset.sum_congr rfl fun U hU => coord_ofVector hK hv hs hU

end NormalSurfaces.Haken
