import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.LayerCycles
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Least

/-!
# Choosing the two regions and the pushing

Over a flow of least support of a connected essential pattern there are regions on the two lifts
which together take an odd number of the points of each meridian; where a meridian has one point,
exactly one region takes it. They or their complements can be pushed apart into two layers; if only
one pair can, its two regions are disjoint.

## Main definitions

* `Canon.TetraComplex.Pattern.Layering.IsComplementary`: complementary at the meridians.

## Main results

* `Canon.TetraComplex.Pattern.IsEssential.exists_layering`: the layerings over a flow.
-/

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {M U : Finset (Finset (Finset V))} {z : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}
  {u : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2} {t : Finset V × ℤ → ZMod 2}

/-- On a set of edges with a single point there are no gaps. -/
theorem gap_notMem {g : (Finset V × ℤ) × (Finset V × ℤ)} (hg : g ∈ P.gaps)
    {μ : Finset (Finset V)} (h : P.countOn μ = 1) : g.1.1 ∉ μ := fun hmem => by
  obtain ⟨h₁, h₂, he, -, -⟩ := gap_spec hg
  exact (isAdjacent_gap hg).ne (Finset.card_le_one.1 h.le g.1
    (Finset.mem_filter.2 ⟨h₁, hmem⟩) g.2 (Finset.mem_filter.2 ⟨h₂, he ▸ hmem⟩))

/-- The complement of a region at a point of its tetrahedron. -/
theorem add_wholeRegion_apply {X : Finset V → Finset V × ℤ → ZMod 2} {x : Finset V × ℤ}
    (hx : x ∈ P.pts) {s : Finset V} (hs : s ∈ K.tetsAt x.1) :
    (X + P.wholeRegion) s x = X s x + 1 := by
  classical
  simp [wholeRegion, (Finset.mem_filter.1 hs).1, ptsIn, hx, (Finset.mem_filter.1 hs).2]

/-- A region has one value at all lift points of the other lift, when no point lies on both. -/
theorem eq_on_lift (hK : K.IsPseudoManifold) (hz : P.IsMinimalFlow z) (hu : P.IsLift z u)
    {c d : ZMod 2} (hcd : ∀ g ∈ P.nodes z, ∀ h ∈ P.nodes z, liftPoint u c h ≠ liftPoint u d g)
    {X : Finset V → Finset V × ℤ → ZMod 2} (hX : X ∈ P.regions)
    (hfr : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier X F x = P.pushFlow u c z F x) :
    ∃ b, ∀ g ∈ P.nodes z, ∀ s ∈ K.tetsAt g.1.1, X s (liftPoint u d g) = b := by
  classical
  have star : ∀ g ∈ P.nodes z, ∀ s ∈ K.tetsAt g.1.1, ∀ v ∈ K.tetsAt g.1.1,
      X s (liftPoint u d g) = X v (liftPoint u d g) := by
    intro g hg
    obtain ⟨hp, he⟩ := liftPoint_spec (u := u) (Finset.mem_filter.1 hg).1 d
    refine hK.star_connected g.1.1 (he ▸ P.mem_edges _ hp) (X · (liftPoint u d g))
      fun F hF s hs v hv => ?_
    rcases eq_or_ne s v with rfl | hne
    · rfl
    have hi : P.IsIncidence F (liftPoint u d g) :=
      isIncidence_of_mem_trianglesAt hp (he.symm ▸ hF)
    have hpair : ({s, v} : Finset (Finset V)) ⊆ K.tetsAt F := by
      simp [Finset.insert_subset_iff, hs, hv]
    have hb : ¬ K.IsBoundaryTriangle F := fun hb => by
      have := Finset.card_le_card hpair
      rw [Finset.card_pair hne, hb.2] at this
      omega
    have h := hfr F _ hi hb
    rw [pushFlow_eq_zero hz (fun _ _ h => h) (fun k hk => hcd g hg k hk) F, frontier_apply hi,
      ← Finset.eq_of_subset_of_card_le hpair
        (by rw [hK.card_tetsAt_eq hi.1 hb, Finset.card_pair hne]), Finset.sum_pair hne] at h
    exact CharTwo.add_eq_zero.1 h
  let φ : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun g =>
    if h : (K.tetsAt g.1.1).Nonempty then X h.choose (liftPoint u d g) else 0
  have hφ : ∀ g ∈ P.nodes z, ∀ s ∈ K.tetsAt g.1.1, φ g = X s (liftPoint u d g) := by
    intro g hg s hs
    have h : (K.tetsAt g.1.1).Nonempty := ⟨s, hs⟩
    simp only [φ, dif_pos h]
    exact star g hg _ h.choose_spec s hs
  obtain ⟨g₀, hg₀⟩ := hz.nodes_nonempty
  refine ⟨φ g₀, fun g hg s hs => ?_⟩
  rw [← hφ g hg s hs]
  obtain ⟨F, hF⟩ := (mem_nodes hz.1).1 hg
  obtain ⟨G, hG⟩ := (mem_nodes hz.1).1 hg₀
  refine hz.eq_of_constant (φ := fun _ g => φ g) (fun F g hne => ?_)
    (fun _ _ _ _ _ _ => rfl) hF hG
  obtain ⟨hst, -⟩ := isStrip_of_ne_zero hz.1 hne
  have hne' : z F (P.mate F g) ≠ 0 := by rwa [hz.1.2.1 F g hst]
  have hg := (mem_nodes hz.1).2 ⟨F, hne⟩
  obtain ⟨s, hs⟩ := tetsAt_nonempty hst.2.1.1
  obtain ⟨hst', hFs⟩ := Finset.mem_filter.1 hs
  have at_edge : ∀ k, z F k ≠ 0 → s ∈ K.tetsAt k.1.1 := fun k hk => Finset.mem_filter.2
    ⟨hst', ((isStrip_of_ne_zero hz.1 hk).1.2.1.2.2).trans hFs⟩
  obtain ⟨hp, he⟩ := liftPoint_spec (u := u) (Finset.mem_filter.1 hg).1 d
  show φ (P.mate F g) = φ g
  rw [hφ g hg s (at_edge g hne), hφ _ ((mem_nodes hz.1).2 ⟨F, hne'⟩) s (at_edge _ hne')]
  unfold liftPoint
  rw [← hu.partner_chosen hne d]
  exact hX.2 s F _ hst' ⟨hst.2.1.1, hp, he.symm ▸ hst.2.1.2.2⟩ hFs

/-- Regions on the two lifts, each zero at the other lift, are disjoint. -/
theorem disjoint_of_eq_zero_on_lift (hK : K.IsPseudoManifold) (hc : P.IsConnected)
    (hz : P.IsMinimalFlow z) {X Y : Finset V → Finset V × ℤ → ZMod 2} (hX : X ∈ P.regions)
    (hY : Y ∈ P.regions)
    (hfX : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier X F x = P.pushFlow u 0 z F x)
    (hfY : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier Y F x = P.pushFlow u 1 z F x)
    (hX1 : ∀ g ∈ P.nodes z, ∀ s ∈ K.tetsAt g.1.1, X s (liftPoint u 1 g) = 0)
    (hY0 : ∀ g ∈ P.nodes z, ∀ s ∈ K.tetsAt g.1.1, Y s (liftPoint u 0 g) = 0) :
    ∀ s x, X s x = 0 ∨ Y s x = 0 := by
  classical
  let R : Finset V → Finset V × ℤ → ZMod 2 := fun s x => X s x * Y s x
  have hR : R ∈ P.regions := ⟨fun s x h => by simp [R, hX.1 s x h], fun s F x hs hi hFs => by
    simp [R, hX.2 s F x hs hi hFs, hY.2 s F x hs hi hFs]⟩
  obtain ⟨b, hb⟩ := eq_zero_or_one_of_frontier_eq_zero hK hc hR fun F x hi hF => by
    obtain ⟨s, v, hne, hpair⟩ := Finset.card_eq_two.1 (hK.card_tetsAt_eq hi.1 hF)
    have at_x : ∀ w ∈ K.tetsAt F, w ∈ K.tetsAt x.1 := fun w hw => Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 hw).1, hi.2.2.trans (Finset.mem_filter.1 hw).2⟩
    have hs : s ∈ K.tetsAt F := by simp [hpair]
    have hv : v ∈ K.tetsAt F := by simp [hpair]
    have eX := hfX F x hi hF
    have eY := hfY F x hi hF
    rw [frontier_apply hi, hpair, Finset.sum_pair hne] at eX eY ⊢
    show X s x * Y s x + X v x * Y v x = 0
    by_cases h₀ : ∃ g ∈ P.nodes z, liftPoint u 0 g = x
    · obtain ⟨g, hg, rfl⟩ := h₀
      have he := (liftPoint_spec (u := u) (Finset.mem_filter.1 hg).1 0).2
      simp [hY0 g hg s (he ▸ at_x s hs), hY0 g hg v (he ▸ at_x v hv)]
    by_cases h₁ : ∃ g ∈ P.nodes z, liftPoint u 1 g = x
    · obtain ⟨g, hg, rfl⟩ := h₁
      have he := (liftPoint_spec (u := u) (Finset.mem_filter.1 hg).1 1).2
      simp [hX1 g hg s (he ▸ at_x s hs), hX1 g hg v (he ▸ at_x v hv)]
    push Not at h₀ h₁
    rw [pushFlow_eq_zero hz (fun _ _ h => h) h₀ F] at eX
    rw [pushFlow_eq_zero hz (fun _ _ h => h) h₁ F] at eY
    rw [CharTwo.add_eq_zero.1 eX, CharTwo.add_eq_zero.1 eY]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨g, hg⟩ := hz.nodes_nonempty
  obtain ⟨hp, he⟩ := liftPoint_spec (u := u) (Finset.mem_filter.1 hg).1 0
  obtain ⟨w, hw, hwe, -⟩ := K.mem_edges.1 (P.mem_edges _ hp)
  have hw' : w ∈ K.tetsAt g.1.1 := Finset.mem_filter.2 ⟨hw, he ▸ hwe⟩
  have hb0 : b = 0 := by
    rw [← hb w hw _ (Finset.mem_filter.2 ⟨hp, hwe⟩)]
    simp [R, hY0 g hg w hw']
  intro s x
  by_cases h : s ∈ K.tets ∧ x ∈ P.ptsIn s
  · exact mul_eq_zero.1 ((hb s h.1 x h.2).trans hb0)
  · exact Or.inl (hX.1 s x (by tauto))

/-- A region takes with the whole region all the points of an edge. -/
theorem edgeTotal_add_wholeRegion {X : Finset V → Finset V × ℤ → ZMod 2} {e s : Finset V}
    (hs : s ∈ K.tetsAt e) :
    P.edgeTotal (X + P.wholeRegion) s e = P.edgeTotal X s e + P.count e := by
  have h : ∀ x ∈ {x ∈ P.pts | x.1 = e}, (X + P.wholeRegion) s x = X s x + 1 := fun x hx =>
    add_wholeRegion_apply (Finset.mem_filter.1 hx).1 ((Finset.mem_filter.1 hx).2.symm ▸ hs)
  unfold edgeTotal count
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, nsmul_one]

/-- The regions are complementary at the meridians: together they take an odd number of the points
of each, counted in any tetrahedra at its edges. -/
def Layering.IsComplementary (L : P.Layering) (M : Finset (Finset (Finset V))) : Prop :=
  ∀ μ ∈ M, ∀ t : Finset V → Finset V, (∀ e ∈ μ, t e ∈ K.tetsAt e) →
    ∑ e ∈ μ, P.edgeTotal (L.region 0 + L.region 1) (t e) e = 1

open Classical in
/-- On the two lifts of a flow there are regions complementary at the meridians. -/
theorem IsEssential.exists_regions (hK : K.IsPseudoManifold) (hM : K.HasEqualParity M)
    (hne : M.Nonempty) (hS : P.IsEssential M U) (hR : P.IsReduced) (hc : P.IsConnected)
    (hz : P.IsMinimalFlow z) (hu : P.IsLift z u) :
    ∃ X ∈ P.regions, ∃ Y ∈ P.regions,
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier X F x = P.pushFlow u 0 z F x) ∧
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier Y F x = P.pushFlow u 1 z F x) ∧
      ∀ μ ∈ M, ∀ t : Finset V → Finset V, (∀ e ∈ μ, t e ∈ K.tetsAt e) →
        ∑ e ∈ μ, P.edgeTotal (X + Y) (t e) e = 1 := by
  have hzf := hz.1
  have reg : ∀ c, ∃ X ∈ P.regions, ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier X F x = P.pushFlow u c z F x := fun c =>
    exists_region_of_relCycle hK hS.isAcyclic hc (pushFlow_mem_chains hz hR hu (fun _ _ h => h)
      (fun F g h => hzf.2.1 F g (isStrip_of_ne_zero hzf h).1) c) fun x hx => by
        rw [boundary_pushFlow]
        refine Finset.sum_eq_zero fun g hg => ?_
        obtain ⟨hg', he⟩ := Finset.mem_filter.1 hg
        exact hzf.2.2 g hg' ((liftPoint_spec hg' c).2 ▸ he.symm ▸ hx)
  obtain ⟨X, hX, hfX⟩ := reg 0
  obtain ⟨Y₀, hY₀, hfY₀⟩ := reg 1
  obtain ⟨μ₀, hμ₀⟩ := hne
  let t₀ : Finset V → Finset V := fun e => if h : (K.tetsAt e).Nonempty then h.choose else ∅
  have ht₀ : ∀ e ∈ K.edges, t₀ e ∈ K.tetsAt e := fun e he => by
    obtain ⟨s, hs, hes, -⟩ := K.mem_edges.1 he
    have h : (K.tetsAt e).Nonempty := ⟨s, Finset.mem_filter.2 ⟨hs, hes⟩⟩
    simp only [t₀, dif_pos h]
    exact h.choose_spec
  -- the total on a meridian is the same for all, and turns with the whole region
  have main : ∀ Y ∈ P.regions, (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier Y F x = P.pushFlow u 1 z F x) → ∀ μ ∈ M, ∀ t : Finset V → Finset V,
      (∀ e ∈ μ, t e ∈ K.tetsAt e) →
      ∑ e ∈ μ, P.edgeTotal (X + Y) (t e) e = ∑ e ∈ μ₀, P.edgeTotal (X + Y) (t₀ e) e := by
    intro Y hY hfY μ hμ t ht
    have hfr : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier (X + Y) F x = P.sides z F x := fun F x hi hb => by
      rw [map_add, Pi.add_apply, Pi.add_apply, hfX F x hi hb, hfY F x hi hb, ← sides_eq_add]
    have hn : ∀ e ∈ K.edges, ∀ s ∈ K.tetsAt e,
        P.edgeTotal (X + Y) (t₀ e) e = P.edgeTotal (X + Y) s e := fun e he s hs =>
      edgeTotal_eq hK hfr he (ht₀ e he) hs
    rw [← hM.sum_eq (fun e => P.edgeTotal (X + Y) (t₀ e) e) (fun F hF => ?_) μ hμ μ₀ hμ₀]
    · exact Finset.sum_congr rfl fun e he => (hn e (hM.mem_edges μ hμ e he) _ (ht e he)).symm
    · obtain ⟨s, hs⟩ := tetsAt_nonempty hF
      obtain ⟨hst, hFs⟩ := Finset.mem_filter.1 hs
      rw [Finset.sum_congr rfl fun e he => hn e (K.mem_edges.2 ⟨s, hst,
        (Finset.mem_powersetCard.1 he).1.trans hFs, (Finset.mem_powersetCard.1 he).2⟩) s
        (Finset.mem_filter.2 ⟨hst, (Finset.mem_powersetCard.1 he).1.trans hFs⟩)]
      exact sum_edgeTotal_rim (add_mem hX hY) hst hF hFs
  rcases (by decide : ∀ a : ZMod 2, a = 1 ∨ a + 1 = 1)
      (∑ e ∈ μ₀, P.edgeTotal (X + Y₀) (t₀ e) e) with h | h
  · exact ⟨X, hX, Y₀, hY₀, hfX, hfY₀, fun μ hμ t ht => (main Y₀ hY₀ hfY₀ μ hμ t ht).trans h⟩
  have hfY : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier (Y₀ + P.wholeRegion) F x = P.pushFlow u 1 z F x := fun F x hi hb => by
    simp [hfY₀ F x hi hb, frontier_wholeRegion hK hi, if_neg hb]
  refine ⟨X, hX, _, add_mem hY₀ wholeRegion_mem, hfX, hfY, fun μ hμ t ht =>
    (main _ (add_mem hY₀ wholeRegion_mem) hfY μ hμ t ht).trans ?_⟩
  rw [← add_assoc, Finset.sum_congr rfl fun e he =>
      edgeTotal_add_wholeRegion (X := X + Y₀) (ht₀ e (hM.mem_edges μ₀ hμ₀ e he)),
    Finset.sum_add_distrib, ← Nat.cast_sum, ← countOn_eq_sum_count, hS.odd μ₀ hμ₀]
  exact h

open Classical in
/-- Over every flow of least support of a connected essential pattern there is a layering with
regions complementary at the meridians; either the complementary regions make a layering too or
the two regions are disjoint. -/
theorem IsEssential.exists_layering (hK : K.IsPseudoManifold) {ε : Finset V → ZMod 2}
    (hε : K.IsOrientation ε) (hex : K.IsExact) (hM : K.HasEqualParity M) (hne : M.Nonempty)
    (hS : P.IsEssential M U) (hR : P.IsReduced) (hc : P.IsConnected)
    (hz : P.IsMinimalFlow z) :
    ∃ L : P.Layering, L.flow = z ∧ L.IsComplementary M ∧
      ((∃ L' : P.Layering, L'.flow = z ∧ L'.lift = L.lift ∧ L'.IsComplementary M ∧
          ∀ c, L'.region c = L.region c + P.wholeRegion) ∨
        ∀ s x, L.region 0 s x = 0 ∨ L.region 1 s x = 0) := by
  obtain ⟨t, ht⟩ := exists_coorientation hS.isAcyclic
  obtain ⟨u, hu⟩ := hz.exists_lift hK hε hex hS.isAcyclic hR ht
  obtain ⟨X, hX, Y, hY, hfX, hfY, hcompl⟩ := hS.exists_regions hK hM hne hR hc hz hu
  have hzf := hz.1
  have whole : ∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
      P.frontier P.wholeRegion F x = 0 := fun F x hi hb => by
    rw [frontier_wholeRegion hK hi, if_neg hb]
  let X' := X + P.wholeRegion
  let Y' := Y + P.wholeRegion
  let member (k : ZMod 2) : (Finset V → Finset V × ℤ → ZMod 2) ×
      (Finset V → Finset V × ℤ → ZMod 2) := if k = 0 then (X, Y) else (X', Y')
  have hmember : ∀ k, (member k).1 ∈ P.regions ∧ (member k).2 ∈ P.regions ∧
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier (member k).1 F x = P.pushFlow u 0 z F x) ∧
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier (member k).2 F x = P.pushFlow u 1 z F x) ∧
      ∀ μ ∈ M, ∀ t : Finset V → Finset V, (∀ e ∈ μ, t e ∈ K.tetsAt e) →
        ∑ e ∈ μ, P.edgeTotal ((member k).1 + (member k).2) (t e) e = 1 := by
    intro k
    simp only [member]
    split_ifs
    · exact ⟨hX, hY, hfX, hfY, hcompl⟩
    · refine ⟨add_mem hX wholeRegion_mem, add_mem hY wholeRegion_mem,
        fun F x hi hb => by simp [X', hfX F x hi hb, whole F x hi hb],
        fun F x hi hb => by simp [Y', hfY F x hi hb, whole F x hi hb],
        fun μ hμ τ hτ => ?_⟩
      show ∑ e ∈ μ, P.edgeTotal (X + P.wholeRegion + (Y + P.wholeRegion)) (τ e) e = 1
      rw [show X + P.wholeRegion + (Y + P.wholeRegion) = X + Y from funext fun s => funext fun x =>
        (add_add_add_comm _ _ _ _).trans (by simp [CharTwo.add_self_eq_zero])]
      exact hcompl μ hμ τ hτ
  let mk (k η : ZMod 2)
      (h₁ : ∀ g ∈ P.nodes z, facing t u 0 g = η ∨ ∀ s, (member k).2 s (liftPoint u 0 g) = 0)
      (h₂ : ∀ g ∈ P.nodes z, facing t u 1 g = η + 1 ∨ ∀ s, (member k).1 s (liftPoint u 1 g) = 0) :
      P.Layering :=
    { flow := z, lift := u, coor := t, fst := (member k).1, snd := (member k).2, push := η
      isPseudoManifold := hK, isReduced := hR, isMinimalFlow := hz, isLift := hu
      isCoorientation := ht, fst_mem := (hmember k).1, snd_mem := (hmember k).2.1
      frontier_fst := (hmember k).2.2.1, frontier_snd := (hmember k).2.2.2.1
      nearest_fst := h₁, nearest_snd := h₂ }
  have reg0 : ∀ k η h₁ h₂, (mk k η h₁ h₂).region 0 = (member k).1 := fun _ _ _ _ => if_pos rfl
  have reg1 : ∀ k η h₁ h₂, (mk k η h₁ h₂).region 1 = (member k).2 := fun _ _ _ _ =>
    if_neg one_ne_zero
  have mk_compl : ∀ k η h₁ h₂, (mk k η h₁ h₂).IsComplementary M := fun k η h₁ h₂ => by
    intro μ hμ τ hτ
    rw [reg0, reg1]
    exact (hmember k).2.2.2.2 μ hμ τ hτ
  have pair : ∀ η₀ η₁ a b c d, ∃ L : P.Layering, L.flow = z ∧ L.IsComplementary M ∧
      ((∃ L' : P.Layering, L'.flow = z ∧ L'.lift = L.lift ∧ L'.IsComplementary M ∧
          ∀ c, L'.region c = L.region c + P.wholeRegion) ∨
        ∀ s x, L.region 0 s x = 0 ∨ L.region 1 s x = 0) := fun η₀ η₁ a b c d =>
    ⟨mk 0 η₀ a b, rfl, mk_compl _ _ _ _, Or.inl ⟨mk 1 η₁ c d, rfl, rfl, mk_compl _ _ _ _,
      fun e => by
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) e with rfl | rfl
        · rw [reg0, reg0]; rfl
        · rw [reg1, reg1]; rfl⟩⟩
  obtain ⟨g₀, hg₀⟩ := hz.nodes_nonempty
  have hfc : ∀ c, ∀ g ∈ P.nodes z, facing t u c g = facing t u c g₀ := fun c g hg =>
    facing_eq hz hR ht hu c hg hg₀
  by_cases hτ : facing t u 1 g₀ = facing t u 0 g₀ + 1
  · exact pair (facing t u 0 g₀) (facing t u 0 g₀) (fun g hg => Or.inl (hfc 0 g hg))
      (fun g hg => Or.inl ((hfc 1 g hg).trans hτ)) (fun g hg => Or.inl (hfc 0 g hg))
      (fun g hg => Or.inl ((hfc 1 g hg).trans hτ))
  -- otherwise every point is the side of one gap at most
  have hsame : facing t u 1 g₀ = facing t u 0 g₀ :=
    (by decide : ∀ a b : ZMod 2, a ≠ b + 1 → a = b) _ _ hτ
  have hdis : ∀ F g, z F g ≠ 0 → t g.1 + t g.2 = 1 := fun F g hne => by
    have hg := (mem_nodes hzf).2 ⟨F, hne⟩
    have h := (hfc 1 g hg).trans (hsame.trans (hfc 0 g hg).symm)
    simp only [facing, liftPoint, chosen] at h
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (u g) with e | e <;>
      simp only [e, add_zero, zero_add, one_ne_zero, if_true, if_false,
        (show (1 : ZMod 2) + 1 = 0 from rfl)] at h <;>
      revert h <;> generalize t g.1 = p, t g.2 = q <;> revert p q <;> decide
  have hside : ∀ g c, g.1 = liftPoint u c g ∨ g.2 = liftPoint u c g := fun g c => by
    unfold liftPoint chosen
    split_ifs <;> simp
  have hsep : ∀ c d : ZMod 2, c ≠ d → ∀ g ∈ P.nodes z, ∀ h ∈ P.nodes z,
      liftPoint u c h ≠ liftPoint u d g := by
    intro c d hcd g hg h hh he
    obtain ⟨F, hF⟩ := (mem_nodes hzf).1 hg
    obtain ⟨G, hG⟩ := (mem_nodes hzf).1 hh
    obtain rfl := eq_of_side ht hR hz hdis hG hF (hside h c) (he ▸ hside g d)
    have hlt := (isAdjacent_gap (Finset.mem_filter.1 hh).1).ne
    simp only [liftPoint, chosen] at he
    split_ifs at he with e₁ e₂ e₂
    · exact hcd (add_left_cancel (e₁.trans e₂.symm))
    · exact hlt he
    · exact hlt he.symm
    · exact hcd ((by decide : ∀ a c d : ZMod 2, ¬ a + c = 0 → ¬ a + d = 0 → c = d) _ _ _ e₁ e₂)
  obtain ⟨a, ha⟩ := eq_on_lift hK hz hu (hsep 0 1 (by decide)) hX hfX
  obtain ⟨b, hb⟩ := eq_on_lift hK hz hu (hsep 1 0 (by decide)) hY hfY
  have zeroX : ∀ k, a + k = 0 → ∀ g ∈ P.nodes z, ∀ s, (member k).1 s (liftPoint u 1 g) = 0 := by
    intro k hk g hg s
    by_cases hs : s ∈ K.tetsAt g.1.1
    · obtain ⟨hp, he⟩ := liftPoint_spec (u := u) (Finset.mem_filter.1 hg).1 1
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) k with rfl | rfl
      · simpa [member, ha g hg s hs] using hk
      · simp only [member, one_ne_zero, if_false, X']
        rw [add_wholeRegion_apply hp (he.symm ▸ hs), ha g hg s hs, hk]
    · refine (hmember k).1.1 s _ (not_and_or.1 fun h => hs ?_)
      exact Finset.mem_filter.2 ⟨h.1,
        (liftPoint_spec (u := u) (Finset.mem_filter.1 hg).1 1).2 ▸ (Finset.mem_filter.1 h.2).2⟩
  have zeroY : ∀ k, b + k = 0 → ∀ g ∈ P.nodes z, ∀ s, (member k).2 s (liftPoint u 0 g) = 0 := by
    intro k hk g hg s
    by_cases hs : s ∈ K.tetsAt g.1.1
    · obtain ⟨hp, he⟩ := liftPoint_spec (u := u) (Finset.mem_filter.1 hg).1 0
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) k with rfl | rfl
      · simpa [member, hb g hg s hs] using hk
      · simp only [member, one_ne_zero, if_false, Y']
        rw [add_wholeRegion_apply hp (he.symm ▸ hs), hb g hg s hs, hk]
    · refine (hmember k).2.1.1 s _ (not_and_or.1 fun h => hs ?_)
      exact Finset.mem_filter.2 ⟨h.1,
        (liftPoint_spec (u := u) (Finset.mem_filter.1 hg).1 0).2 ▸ (Finset.mem_filter.1 h.2).2⟩
  set η := facing t u 0 g₀
  have p₁ : ∀ k, a + k = 0 → (∀ g ∈ P.nodes z, facing t u 0 g = η ∨
      ∀ s, (member k).2 s (liftPoint u 0 g) = 0) ∧ ∀ g ∈ P.nodes z, facing t u 1 g = η + 1 ∨
      ∀ s, (member k).1 s (liftPoint u 1 g) = 0 :=
    fun k hk => ⟨fun g hg => Or.inl (hfc 0 g hg), fun g hg => Or.inr (zeroX k hk g hg)⟩
  have p₂ : ∀ k, b + k = 0 → (∀ g ∈ P.nodes z, facing t u 0 g = η + 1 ∨
      ∀ s, (member k).2 s (liftPoint u 0 g) = 0) ∧ ∀ g ∈ P.nodes z, facing t u 1 g = η + 1 + 1 ∨
      ∀ s, (member k).1 s (liftPoint u 1 g) = 0 :=
    fun k hk => ⟨fun g hg => Or.inr (zeroY k hk g hg), fun g hg => Or.inl (((hfc 1 g hg).trans
      hsame).trans ((by decide : ∀ x : ZMod 2, x = x + 1 + 1) η))⟩
  rcases (by decide : ∀ a b : ZMod 2, a + 0 = 0 ∧ b + 1 = 0 ∨ b + 0 = 0 ∧ a + 1 = 0 ∨ a = b) a b
    with ⟨h, h'⟩ | ⟨h, h'⟩ | hab
  · exact pair η (η + 1) (p₁ 0 h).1 (p₁ 0 h).2 (p₂ 1 h').1 (p₂ 1 h').2
  · exact pair (η + 1) η (p₂ 0 h).1 (p₂ 0 h).2 (p₁ 1 h').1 (p₁ 1 h').2
  · have hk : a + a = 0 := CharTwo.add_self_eq_zero a
    refine ⟨mk a η (p₁ a hk).1 (p₁ a hk).2, rfl, mk_compl _ _ _ _, Or.inr fun s x => ?_⟩
    rw [reg0, reg1]
    exact disjoint_of_eq_zero_on_lift hK hc hz (hmember a).1 (hmember a).2.1 (hmember a).2.2.1
      (hmember a).2.2.2.1 (fun g hg s _ => zeroX a hk g hg s)
      (fun g hg s _ => zeroY a (hab ▸ hk) g hg s) s x

end Canon.TetraComplex.Pattern
