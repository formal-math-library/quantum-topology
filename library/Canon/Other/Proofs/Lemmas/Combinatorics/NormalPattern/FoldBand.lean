import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Fold
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.LayerCycles

/-!
# The band of a fold

The turns and strips of a fold make a band between the two layers. Round a gap the tetrahedra in
which neither layer passes are the sectors of the band; summing over sectors shows that every cycle
on the band bounds.

## Main definitions

* `Canon.TetraComplex.Pattern.Layering.IsBand`: chains on the band.
* `Canon.TetraComplex.Pattern.Layering.bandPiece`: the band on one tetrahedron at some gaps.
-/

namespace Canon.TetraComplex.Pattern.Layering

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {L : P.Layering}
  {F G H s u v : Finset V} {q : Finset V × ℤ} {g : (Finset V × ℤ) × (Finset V × ℤ)} {c : ZMod 2}
  {D E : Finset V → Finset V × ℤ → ZMod 2} {hS : L.IsFold}

variable (L) in
/-- Each gap on the boundary has a single strip of the flow. -/
def HasSimpleEnds : Prop :=
  ∀ g ∈ P.nodes L.flow, K.IsBoundaryEdge g.1.1 →
    ∀ F G, L.flow F g ≠ 0 → L.flow G g ≠ 0 → F = G

/-- The two values of a region at a gap differ exactly across the strips there. -/
theorem region_add_of_ne (hg : g ∈ P.nodes L.flow) (hF : F ∈ K.trianglesAt g.1.1)
    (hu : u ∈ K.tetsAt F) (hv : v ∈ K.tetsAt F) (hne : u ≠ v) :
    L.region c u (L.node c g) + L.region c v (L.node c g) = L.flow F g := by
  rw [(L.region_add_region (L.incidence_node hg hF) hu hv hne).1,
    pushFlow_apply L.isMinimalFlow L.isReduced L.isCoorientation L.isLift (fun _ _ h => h) hg]

/-- Two triangles at an edge in a tetrahedron are all there are. -/
theorem eq_or_eq_of_trianglesAt {e : Finset V} (hs : s ∈ K.tetsAt e) (he : e.card = 2)
    (hF : F ∈ K.trianglesAt e) (hFs : F ⊆ s) (hG : G ∈ K.trianglesAt e) (hGs : G ⊆ s)
    (hne : F ≠ G) (hH : H ∈ K.trianglesAt e) (hHs : H ⊆ s) : H = F ∨ H = G := by
  have h : ({F, G} : Finset (Finset V)) = {X ∈ K.trianglesAt e | X ⊆ s} :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hF, hFs, hG, hGs])
      (by rw [sum_trianglesAt_in hs he, Finset.card_pair hne])
  have hH' : H ∈ ({F, G} : Finset (Finset V)) := h.symm ▸ Finset.mem_filter.2 ⟨hH, hHs⟩
  simpa using hH'

/-- A labelling of the tetrahedra round a gap that lives where neither layer passes and jumps only
at the strips is a multiple of this set of tetrahedra. -/
theorem eq_mul_out (hnode : L.HasSimpleEnds) (hg : g ∈ P.nodes L.flow) {d : Finset V → ZMod 2}
    (hin : ∀ v ∈ K.tetsAt g.1.1, L.region 0 v (L.node 0 g) ≠ 0 → d v = 0)
    (hjump : ∀ H ∈ K.trianglesAt g.1.1, L.flow H g = 0 →
      ∀ u ∈ K.tetsAt H, ∀ v ∈ K.tetsAt H, d u = d v) :
    ∃ k : ZMod 2, ∀ v ∈ K.tetsAt g.1.1, d v = k * (1 + L.region 0 v (L.node 0 g)) := by
  classical
  have hzf := L.isMinimalFlow.1
  have he : g.1.1.card = 2 := P.card_fst (gap_spec (Finset.mem_filter.1 hg).1).1
  have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  let J : Finset V → ZMod 2 := fun H => ∑ v ∈ K.tetsAt H, d v
  have sub : ∀ {H}, H ∈ K.trianglesAt g.1.1 → K.tetsAt H = {v ∈ K.tetsAt g.1.1 | H ⊆ v} :=
    fun hH => by
      ext v
      simp only [tetsAt, Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, (Finset.mem_filter.1 hH).2.trans h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have same : ∀ F G, L.flow F g ≠ 0 → L.flow G g ≠ 0 → J F = J G := by
    intro F G hF hG
    rcases eq_or_ne F G with rfl | hne
    · rfl
    have hb : ¬ K.IsBoundaryEdge g.1.1 := fun hb => hne (hnode g hg hb F G hF hG)
    have htot : ∑ H ∈ K.trianglesAt g.1.1, J H = 0 := by
      rw [Finset.sum_congr rfl fun H hH => show J H = ∑ v ∈ K.tetsAt g.1.1,
        if H ⊆ v then d v else 0 by rw [← Finset.sum_filter, ← sub hH], Finset.sum_comm]
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [← Finset.sum_filter, Finset.sum_const, sum_trianglesAt_in hv he, two_nsmul]
      exact CharTwo.add_self_eq_zero _
    have hpair : ({F, G} : Finset (Finset V)) = {H ∈ K.trianglesAt g.1.1 | L.flow H g ≠ 0} := by
      refine Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hF, hG,
        mem_trianglesAt_of_ne_zero hzf hF, mem_trianglesAt_of_ne_zero hzf hG]) ?_
      rw [Finset.card_pair hne]
      have h := (L.isMinimalFlow.degree L.isReduced).1 g (Finset.mem_filter.1 hg).1 hb
      simp only [flowDegree] at h
      omega
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun H => L.flow H g ≠ 0), ← hpair,
      Finset.sum_pair hne, Finset.sum_eq_zero (s := {H ∈ K.trianglesAt g.1.1 | ¬ L.flow H g ≠ 0})
        fun H hH => ?_, add_zero] at htot
    · exact CharTwo.add_eq_zero.1 htot
    obtain ⟨hH, h0⟩ := Finset.mem_filter.1 hH
    obtain ⟨u, w, huw, hp⟩ := Finset.card_eq_two.1 (L.isPseudoManifold.card_tetsAt_eq
      (Finset.mem_filter.1 hH).1 fun h => hb ⟨H, hH, h⟩)
    simp only [J, hp, Finset.sum_pair huw,
      hjump H hH (not_not.1 h0) u (by simp [hp]) w (by simp [hp])]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨F₀, hF₀⟩ := (mem_nodes hzf).1 hg
  refine ⟨J F₀, fun v hv => ?_⟩
  let d' : Finset V → ZMod 2 := fun v => d v + J F₀ * (1 + L.region 0 v (L.node 0 g))
  have hconst := L.isPseudoManifold.star_connected g.1.1
    (P.mem_edges _ (gap_spec (Finset.mem_filter.1 hg).1).1) d' fun H hH u hu w hw => by
    rcases eq_or_ne u w with rfl | hne
    · rfl
    have hr := region_add_of_ne (c := 0) hg hH hu hw hne
    by_cases h0 : L.flow H g = 0
    · simp only [d', hjump H hH h0 u hu w hw, CharTwo.add_eq_zero.1 (hr.trans h0)]
    · have hpair : ({u, w} : Finset (Finset V)) = K.tetsAt H :=
        Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hu, hw]) (by
          rw [L.isPseudoManifold.card_tetsAt_eq (Finset.mem_filter.1 hH).1
            (isStrip_of_ne_zero hzf h0).2, Finset.card_pair hne])
      have hJ : d u + d w = J F₀ := by
        rw [same F₀ H hF₀ h0]
        simp only [J, ← hpair, Finset.sum_pair hne]
      rw [hone _ h0] at hr
      exact (by decide : ∀ a b x y j : ZMod 2, a + b = j → x + y = 1 →
        a + j * (1 + x) = b + j * (1 + y)) _ _ _ _ _ hJ hr
  obtain ⟨t, ht, hti⟩ := L.isIn_node (c := 0) hF₀
  have htt : t ∈ K.tetsAt g.1.1 := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1,
    (Finset.mem_filter.1 (mem_trianglesAt_of_ne_zero hzf hF₀)).2.trans (Finset.mem_filter.1 ht).2⟩
  have h := hconst v hv t htt
  simp only [d'] at h
  rw [hin t htt hti, hone _ hti] at h
  exact (by decide : ∀ a j x : ZMod 2, a + j * (1 + x) = 0 + j * (1 + 1) → a = j * (1 + x)) _ _ _ h

variable (L) in
/-- A chain on the band: it lives at the copies at gaps, takes one value on both, and only in
triangles with a tetrahedron in which neither layer passes the gap. -/
structure IsBand (D : Finset V → Finset V × ℤ → ZMod 2) : Prop where
  eq_zero : ∀ F q, (∀ c, ∀ g ∈ P.nodes L.flow, L.pos c (L.node c g) ≠ q) → D F q = 0
  symm : ∀ g ∈ P.nodes L.flow, ∀ F c,
    D F (L.pos c (L.node c g)) = D F (L.pos 0 (L.node 0 g))
  out : ∀ g ∈ P.nodes L.flow, ∀ F, D F (L.pos 0 (L.node 0 g)) ≠ 0 →
    F ∈ K.trianglesAt g.1.1 ∧ ∃ s ∈ K.tetsAt F, L.region 0 s (L.node 0 g) = 0

/-- Chains on the band add up. -/
theorem IsBand.add (hD : L.IsBand D) (hE : L.IsBand E) : L.IsBand (D + E) where
  eq_zero F q h := by simp [hD.eq_zero F q h, hE.eq_zero F q h]
  symm g hg F c := by simp [hD.symm g hg F c, hE.symm g hg F c]
  out g hg F h := by
    by_cases h' : D F (L.pos 0 (L.node 0 g)) = 0
    · exact hE.out g hg F fun e => h (by simp [h', e])
    · exact hD.out g hg F h'

/-- A cycle on the band has evenly many ends at each gap. -/
theorem IsBand.sum_eq_zero (hcyc : D ∈ (L.fold hS).cycles) (hg : g ∈ P.nodes L.flow) :
    ∑ F ∈ K.trianglesAt g.1.1, D F (L.pos 0 (L.node 0 g)) = 0 := by
  classical
  rw [← (liftPoint_spec (u := L.lift) (Finset.mem_filter.1 hg).1 0).2]
  exact congrFun (LinearMap.mem_ker.1 hcyc.2) (L.pos 0 (L.node 0 g))

/-- A chain of the fold has one value at both ends of a strip. -/
theorem fold_chain_mate (hD : D ∈ (L.fold hS).chains) (hne : L.flow F g ≠ 0) :
    D F (L.pos c (L.node c (P.mate F g))) = D F (L.pos c (L.node c g)) := by
  have hg : g ∈ P.nodes L.flow := (mem_nodes L.isMinimalFlow.1).2 ⟨F, hne⟩
  have hi := L.incidence_node (c := c) hg (mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hne)
  have h := hD.2 F (L.pos c (L.node c g))
    ⟨hi.1, L.mem_foldPts.2 ⟨c, _, L.node_mem_supp hg, rfl⟩, hi.2.2⟩
  have e : (L.fold hS).partner F (L.pos c (L.node c g)) = L.pos c (L.node c (P.mate F g)) := by
    show L.foldPartner F _ = _
    rw [L.foldPartner_of_isIn (L.isIn_node hne), L.partner_node hne]
  rwa [e] at h

variable (L) in
open Classical in
/-- The band on one tetrahedron at some gaps. -/
noncomputable def bandPiece (s : Finset V) (σ : Finset ((Finset V × ℤ) × (Finset V × ℤ)))
    (F : Finset V) (q : Finset V × ℤ) : ZMod 2 :=
  if ∃ c, ∃ g ∈ σ, F ∈ K.trianglesAt g.1.1 ∧ F ⊆ s ∧ L.pos c (L.node c g) = q then 1 else 0

variable {σ : Finset ((Finset V × ℤ) × (Finset V × ℤ))}

open Classical in
/-- The band on one tetrahedron at the copies at gaps. -/
theorem bandPiece_node (hσ : σ ⊆ P.nodes L.flow) (hg : g ∈ P.nodes L.flow) :
    L.bandPiece s σ F (L.pos c (L.node c g)) =
      if g ∈ σ ∧ F ∈ K.trianglesAt g.1.1 ∧ F ⊆ s then 1 else 0 := by
  refine if_congr ⟨?_, fun h => ⟨c, g, h.1, h.2.1, h.2.2, rfl⟩⟩ rfl rfl
  rintro ⟨d, k, hk, h₁, h₂, e⟩
  obtain ⟨-, rfl⟩ := pos_node_inj (hσ hk) hg e
  exact ⟨hk, h₁, h₂⟩

/-- At gaps which no layer passes in a tetrahedron and which are closed under its strips, the band
there is a cycle on that tetrahedron. -/
theorem bandPiece_spec (hs : s ∈ K.tets) (hσ : σ ⊆ P.nodes L.flow)
    (hout : ∀ g ∈ σ, g.1.1 ⊆ s ∧ L.region 0 s (L.node 0 g) = 0)
    (hcl : ∀ g ∈ σ, ∀ F, F ⊆ s → L.flow F g ≠ 0 → P.mate F g ∈ σ) :
    L.bandPiece s σ ∈ (L.fold hS).cyclesIn s ∧ L.IsBand (L.bandPiece s σ) := by
  classical
  let p : Finset V → Finset V × ℤ → Prop := fun F q =>
    ∃ c, ∃ g ∈ σ, F ∈ K.trianglesAt g.1.1 ∧ F ⊆ s ∧ L.pos c (L.node c g) = q
  have hfst : ∀ {g}, g ∈ σ → ∀ c, (L.pos c (L.node c g)).1 = g.1.1 := fun hg c =>
    (liftPoint_spec (Finset.mem_filter.1 (hσ hg)).1 c).2
  have hinc : ∀ F q, p F q → (L.fold hS).IsIncidence F q := by
    rintro F q ⟨c, g, hg, hF, -, rfl⟩
    exact isIncidence_of_mem_trianglesAt (P := L.fold hS)
      (L.mem_foldPts.2 ⟨c, _, L.node_mem_supp (hσ hg), rfl⟩) ((hfst hg c).symm ▸ hF)
  have hstep : ∀ F q, p F q → p F ((L.fold hS).partner F q) := by
    rintro F q ⟨c, g, hg, hF, hFs, rfl⟩
    show p F (L.foldPartner F (L.pos c (L.node c g)))
    by_cases h0 : L.flow F g = 0
    · have hsF : s ∈ K.tetsAt F := Finset.mem_filter.2 ⟨hs, hFs⟩
      have hin : ¬ L.IsIn c F (L.node c g) := by
        rw [isIn_node_iff (hσ hg) hF h0 hsF,
          hS.region_eq (hσ hg) (Finset.mem_filter.2 ⟨hs, (hout g hg).1⟩) c, not_not]
        exact (hout g hg).2
      exact ⟨c + 1, g, hg, hF, hFs, (L.foldPartner_node (hσ hg) hin).symm⟩
    · exact ⟨c, P.mate F g, hcl g hg F hFs h0,
        mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 (L.flow_mate h0).1, hFs,
        by rw [L.foldPartner_of_isIn (L.isIn_node h0), L.partner_node h0]⟩
  refine ⟨⟨⟨⟨fun F q h => if_neg fun hp => h (hinc F q hp), fun F q hi =>
      if_congr ⟨fun hp => ?_, hstep F q⟩ rfl rfl⟩, LinearMap.mem_ker.2 (funext fun q => ?_)⟩,
      fun F q hF => if_neg fun ⟨_, _, _, _, hFs, _⟩ => hF hFs⟩,
    ⟨fun F q h => if_neg fun ⟨c, g, hg, _, _, e⟩ => h c g (hσ hg) e, fun g hg F c => by
      rw [bandPiece_node hσ hg, bandPiece_node hσ hg], fun g hg F h => ?_⟩⟩
  · have := hstep F _ hp
    rwa [hi.partner_partner] at this
  · show ∑ F ∈ K.trianglesAt q.1, L.bandPiece s σ F q = 0
    by_cases hq : ∃ c, ∃ g ∈ σ, L.pos c (L.node c g) = q
    · obtain ⟨c, g, hg, rfl⟩ := hq
      rw [hfst hg c, Finset.sum_congr rfl fun F hF =>
        (bandPiece_node hσ (hσ hg)).trans (if_congr
          (⟨fun h => h.2.2, fun h => ⟨hg, hF, h⟩⟩ : _ ↔ F ⊆ s) rfl rfl),
        Finset.sum_boole, sum_trianglesAt_in (Finset.mem_filter.2 ⟨hs, (hout g hg).1⟩)
          (P.card_fst (gap_spec (Finset.mem_filter.1 (hσ hg)).1).1)]
      rfl
    · exact Finset.sum_eq_zero fun F _ => if_neg fun ⟨c, g, hg, _, _, e⟩ => hq ⟨c, g, hg, e⟩
  · rw [bandPiece_node hσ hg, ite_ne_right_iff] at h
    obtain ⟨⟨hgσ, hF, hFs⟩, -⟩ := h
    exact ⟨hF, s, Finset.mem_filter.2 ⟨hs, hFs⟩, (hout g hgσ).2⟩

/-- In a tetrahedron where neither layer passes a gap, a cycle on the band has one value on two
strips. -/
theorem IsBand.eq_of_two_strips (hnode : L.HasSimpleEnds) (hD : L.IsBand D)
    (hcyc : D ∈ (L.fold hS).cycles) (hg : g ∈ P.nodes L.flow) (hs : s ∈ K.tetsAt g.1.1)
    (hout : L.region 0 s (L.node 0 g) = 0) (hF : L.flow F g ≠ 0) (hFs : F ⊆ s)
    (hG : L.flow G g ≠ 0) (hGs : G ⊆ s) :
    D F (L.pos 0 (L.node 0 g)) = D G (L.pos 0 (L.node 0 g)) := by
  classical
  rcases eq_or_ne F G with rfl | hne
  · rfl
  have hFe := mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hF
  have hGe := mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hG
  have he : g.1.1.card = 2 := P.card_fst (gap_spec (Finset.mem_filter.1 hg).1).1
  obtain ⟨k, hk⟩ := eq_mul_out hnode hg (d := fun v => if v = s then 1 else 0)
    (fun v _ hv => if_neg fun (e : v = s) => hv (e ▸ hout)) fun H hH h0 u hu w hw => by
    have hno : ∀ v ∈ K.tetsAt H, v ≠ s := by
      rintro v hv rfl
      rcases eq_or_eq_of_trianglesAt hs he hFe hFs hGe hGs hne hH (Finset.mem_filter.1 hv).2
        with rfl | rfl
      exacts [hF h0, hG h0]
    show (if u = s then (1 : ZMod 2) else 0) = if w = s then 1 else 0
    rw [if_neg (hno u hu), if_neg (hno w hw)]
  have hk1 : k = 1 := by simpa [hout] using (hk s hs).symm
  have hband : ∀ H ∈ K.trianglesAt g.1.1, H ∉ ({F, G} : Finset (Finset V)) →
      D H (L.pos 0 (L.node 0 g)) = 0 := by
    intro H hH hn
    by_contra hne'
    obtain ⟨-, v, hv, hvo⟩ := hD.out g hg H hne'
    obtain ⟨hvt, hHv⟩ := Finset.mem_filter.1 hv
    have := hk v (Finset.mem_filter.2 ⟨hvt, (Finset.mem_filter.1 hH).2.trans hHv⟩)
    simp [hk1, hvo] at this
    subst this
    rcases eq_or_eq_of_trianglesAt hs he hFe hFs hGe hGs hne hH hHv with rfl | rfl <;> simp at hn
  have h := IsBand.sum_eq_zero hcyc hg
  rw [← Finset.sum_subset (by simp [Finset.insert_subset_iff, hFe, hGe]) hband,
    Finset.sum_pair hne] at h
  exact CharTwo.add_eq_zero.1 h

/-- Any two turns at a gap differ by a boundary. -/
theorem arcChain_add_arcChain_mem (hnode : L.HasSimpleEnds) (hg : g ∈ P.nodes L.flow)
    (hF : F ∈ K.trianglesAt g.1.1) (hFn : ¬ L.IsIn 0 F (L.node 0 g))
    (hG : G ∈ K.trianglesAt g.1.1) (hGn : ¬ L.IsIn 0 G (L.node 0 g)) :
    (L.fold hS).arcChain G (L.pos 0 (L.node 0 g)) +
      (L.fold hS).arcChain F (L.pos 0 (L.node 0 g)) ∈ (L.fold hS).boundaries := by
  classical
  set Q := L.fold hS
  set a := L.pos 0 (L.node 0 g)
  have he : g.1.1.card = 2 := P.card_fst (gap_spec (Finset.mem_filter.1 hg).1).1
  have turn : ∀ {X}, ¬ L.IsIn 0 X (L.node 0 g) → L.flow X g = 0 ∧
      (∀ v ∈ K.tetsAt X, L.region 0 v (L.node 0 g) = 0) ∧
      Q.partner X a = L.pos 1 (L.node 1 g) := fun {X} hX =>
    ⟨by_contra fun h => hX (L.isIn_node h), fun v hv => by_contra fun h => hX ⟨v, hv, h⟩,
      L.foldPartner_node hg hX⟩
  -- two turns in one tetrahedron
  have two : ∀ {X Y v}, X ∈ K.trianglesAt g.1.1 → ¬ L.IsIn 0 X (L.node 0 g) →
      Y ∈ K.trianglesAt g.1.1 → ¬ L.IsIn 0 Y (L.node 0 g) → v ∈ K.tets → X ⊆ v → Y ⊆ v →
      Q.arcChain X a + Q.arcChain Y a ∈ Q.boundaries := by
    intro X Y v hX hXn hY hYn hv hXv hYv
    rcases eq_or_ne X Y with rfl | hne
    · have : Q.arcChain X a + Q.arcChain X a = 0 :=
        funext fun _ => funext fun _ => CharTwo.add_self_eq_zero (R := ZMod 2) _
      rw [this]
      exact zero_mem _
    have hvv : v ∈ K.tetsAt X := Finset.mem_filter.2 ⟨hv, hXv⟩
    have hve : v ∈ K.tetsAt g.1.1 :=
      Finset.mem_filter.2 ⟨hv, (Finset.mem_filter.1 hX).2.trans hXv⟩
    have hspec := (bandPiece_spec (hS := hS) hv (σ := {g}) (by simpa using hg)
      (by simp [(Finset.mem_filter.1 hve).2, (turn hXn).2.1 v hvv]) fun k hk Z hZv hZ => by
        obtain rfl := Finset.mem_singleton.1 hk
        rcases eq_or_eq_of_trianglesAt hve he hX hXv hY hYv hne
          (mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hZ) hZv with rfl | rfl
        exacts [absurd (turn hXn).1 hZ, absurd (turn hYn).1 hZ]).1
    refine Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem hv ?_)
    convert hspec using 1
    funext Z q
    simp only [Pi.add_apply, arcChain, bandPiece]
    have hiff : (∃ c, ∃ k ∈ ({g} : Finset _), Z ∈ K.trianglesAt k.1.1 ∧ Z ⊆ v ∧
        L.pos c (L.node c k) = q) ↔
        (Z = X ∨ Z = Y) ∧ (q = a ∨ q = L.pos 1 (L.node 1 g)) := by
      constructor
      · rintro ⟨c, k, hk, hZ, hZv, rfl⟩
        obtain rfl := Finset.mem_singleton.1 hk
        refine ⟨eq_or_eq_of_trianglesAt hve he hX hXv hY hYv hne hZ hZv, ?_⟩
        rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) c with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      · rintro ⟨hZ, hq⟩
        rcases hq with rfl | rfl <;> [refine ⟨0, g, ?_⟩; refine ⟨1, g, ?_⟩] <;>
          rcases hZ with rfl | rfl <;> simp [hX, hXv, hY, hYv, a]
    simp only [hiff, (turn hXn).2.2, (turn hYn).2.2]
    by_cases hq : q = a ∨ q = L.pos 1 (L.node 1 g) <;> by_cases h₁ : Z = X <;>
      by_cases h₂ : Z = Y <;> simp_all
  let d : Finset V → ZMod 2 := fun v => if ∃ X ∈ K.trianglesAt g.1.1,
    ¬ L.IsIn 0 X (L.node 0 g) ∧ X ⊆ v ∧ Q.arcChain X a + Q.arcChain F a ∈ Q.boundaries then 1 else 0
  have reach : ∀ X ∈ K.trianglesAt g.1.1, ¬ L.IsIn 0 X (L.node 0 g) → ∀ v ∈ K.tetsAt X,
      d v ≠ 0 → Q.arcChain X a + Q.arcChain F a ∈ Q.boundaries := by
    intro X hX hXn v hv hd
    obtain ⟨⟨Y, hY, hYn, hYv, hYm⟩, -⟩ := ite_ne_right_iff.1 hd
    obtain ⟨hvt, hXv⟩ := Finset.mem_filter.1 hv
    have := add_mem (two hX hXn hY hYn hvt hXv hYv) hYm
    rwa [show Q.arcChain X a + Q.arcChain Y a + (Q.arcChain Y a + Q.arcChain F a) =
      Q.arcChain X a + Q.arcChain F a from funext fun Z => funext fun q =>
        (by decide : ∀ x y z : ZMod 2, x + y + (y + z) = x + z) _ _ _] at this
  obtain ⟨k, hk⟩ := eq_mul_out hnode hg (d := d)
    (fun v hv hvn => if_neg fun ⟨X, _, hXn, hXv, _⟩ =>
      hvn ((turn hXn).2.1 v (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1, hXv⟩)))
    fun X hX h0 u hu w hw => by
      by_cases hXn : L.IsIn 0 X (L.node 0 g)
      · have hnn : ∀ v ∈ K.tetsAt X, d v = 0 := fun v hv => if_neg fun ⟨Y, _, hYn, hYv, _⟩ =>
          (isIn_node_iff hg hX h0 hv).1 hXn
            ((turn hYn).2.1 v (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1, hYv⟩))
        rw [hnn u hu, hnn w hw]
      · have step : ∀ u ∈ K.tetsAt X, ∀ w ∈ K.tetsAt X, d u ≠ 0 → d w = 1 := fun u hu w hw h =>
          if_pos ⟨X, hX, hXn, (Finset.mem_filter.1 hw).2, reach X hX hXn u hu h⟩
        exact (by decide : ∀ p q : ZMod 2, (p ≠ 0 → q = 1) → (q ≠ 0 → p = 1) → p = q) _ _
          (step u hu w hw) (step w hw u hu)
  have htet : ∀ {X}, X ∈ K.trianglesAt g.1.1 → ∃ v, v ∈ K.tetsAt X ∧ v ∈ K.tetsAt g.1.1 :=
    fun hX => by
      obtain ⟨v, hv⟩ := tetsAt_nonempty (Finset.mem_filter.1 hX).1
      exact ⟨v, hv, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1,
        (Finset.mem_filter.1 hX).2.trans (Finset.mem_filter.1 hv).2⟩⟩
  obtain ⟨v, hvF, hve⟩ := htet hF
  have hk1 : k = 1 := by
    have h := hk v hve
    rw [(turn hFn).2.1 v hvF, add_zero, mul_one] at h
    exact h.symm.trans (if_pos ⟨F, hF, hFn, (Finset.mem_filter.1 hvF).2,
      two hF hFn hF hFn (Finset.mem_filter.1 hvF).1 (Finset.mem_filter.1 hvF).2
        (Finset.mem_filter.1 hvF).2⟩)
  obtain ⟨w, hwG, hwe⟩ := htet hG
  refine reach G hG hGn w hwG ?_
  simp [hk w hwe, hk1, (turn hGn).2.1 w hwG]

/-- A cycle on the turns alone bounds. -/
theorem IsBand.mem_boundaries_of_turns (hnode : L.HasSimpleEnds) (hD : L.IsBand D)
    (hcyc : D ∈ (L.fold hS).cycles)
    (hturn : ∀ g ∈ P.nodes L.flow, ∀ F, L.flow F g ≠ 0 → D F (L.pos 0 (L.node 0 g)) = 0) :
    D ∈ (L.fold hS).boundaries := by
  classical
  set Q := L.fold hS
  have isTurn : ∀ g ∈ P.nodes L.flow, ∀ F, D F (L.pos 0 (L.node 0 g)) ≠ 0 →
      F ∈ K.trianglesAt g.1.1 ∧ ¬ L.IsIn 0 F (L.node 0 g) := by
    intro g hg F h
    obtain ⟨hF, v, hv, hvo⟩ := hD.out g hg F h
    exact ⟨hF, fun hin => (isIn_node_iff hg hF (by_contra fun h0 => h (hturn g hg F h0)) hv).1 hin
      hvo⟩
  have hsum : D = ∑ g ∈ P.nodes L.flow, ∑ F ∈ K.trianglesAt g.1.1,
      D F (L.pos 0 (L.node 0 g)) • Q.arcChain F (L.pos 0 (L.node 0 g)) := by
    funext G q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ g ∈ P.nodes L.flow, ∀ F,
        D F (L.pos 0 (L.node 0 g)) * Q.arcChain F (L.pos 0 (L.node 0 g)) G q =
          if G = F ∧ ∃ c, L.pos c (L.node c g) = q then D F (L.pos 0 (L.node 0 g)) else 0 := by
      intro g hg F
      by_cases h : D F (L.pos 0 (L.node 0 g)) = 0
      · simp [h]
      have e : Q.partner F (L.pos 0 (L.node 0 g)) = L.pos 1 (L.node 1 g) :=
        L.foldPartner_node hg (isTurn g hg F h).2
      simp only [arcChain, e, mul_ite, mul_one, mul_zero]
      refine if_congr (and_congr_right fun _ => ⟨?_, ?_⟩) rfl rfl
      · rintro (e | e)
        exacts [⟨0, e.symm⟩, ⟨1, e.symm⟩]
      · rintro ⟨c, rfl⟩
        rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) c with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
    rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun F _ => hterm g hg F]
    by_cases hq : ∃ c, ∃ g ∈ P.nodes L.flow, L.pos c (L.node c g) = q
    · obtain ⟨c, g, hg, rfl⟩ := hq
      rw [Finset.sum_eq_single_of_mem g hg fun k hk hne => Finset.sum_eq_zero fun F _ =>
        if_neg fun ⟨_, d, e⟩ => hne (pos_node_inj hk hg e).2, hD.symm g hg G c]
      by_cases hG : G ∈ K.trianglesAt g.1.1
      · rw [Finset.sum_eq_single_of_mem G hG fun F _ hne => if_neg fun h => hne h.1.symm,
          if_pos ⟨rfl, c, rfl⟩]
      · rw [Finset.sum_eq_zero fun F hF => if_neg fun (h : G = F ∧ _) => hG (h.1 ▸ hF)]
        exact by_contra fun h => hG (hD.out g hg G h).1
    · rw [hD.eq_zero G q fun c g hg e => hq ⟨c, g, hg, e⟩]
      exact (Finset.sum_eq_zero fun g hg => Finset.sum_eq_zero fun F _ =>
        if_neg fun ⟨_, c, e⟩ => hq ⟨c, g, hg, e⟩).symm
  rw [hsum]
  refine Submodule.sum_mem _ fun g hg => ?_
  by_cases h : ∀ F ∈ K.trianglesAt g.1.1, D F (L.pos 0 (L.node 0 g)) = 0
  · rw [Finset.sum_eq_zero fun F hF => by rw [h F hF, zero_smul]]
    exact zero_mem _
  simp only [not_forall, exists_prop] at h
  obtain ⟨F₀, hF₀, hne₀⟩ := h
  have hz := IsBand.sum_eq_zero hcyc hg
  have : ∑ F ∈ K.trianglesAt g.1.1,
      D F (L.pos 0 (L.node 0 g)) • Q.arcChain F (L.pos 0 (L.node 0 g)) =
      ∑ F ∈ K.trianglesAt g.1.1, D F (L.pos 0 (L.node 0 g)) •
        (Q.arcChain F (L.pos 0 (L.node 0 g)) + Q.arcChain F₀ (L.pos 0 (L.node 0 g))) := by
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hz, zero_smul, add_zero]
  rw [this]
  refine Submodule.sum_mem _ fun F _ => ?_
  by_cases h : D F (L.pos 0 (L.node 0 g)) = 0
  · rw [h, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (arcChain_add_arcChain_mem hnode hg hF₀ (isTurn g hg F₀ hne₀).2
      (isTurn g hg F h).1 (isTurn g hg F h).2)

/-- Every cycle on the band bounds. -/
theorem IsBand.mem_boundaries (hnode : L.HasSimpleEnds) (hD : L.IsBand D)
    (hcyc : D ∈ (L.fold hS).cycles) : D ∈ (L.fold hS).boundaries := by
  classical
  set Q := L.fold hS
  -- the gaps whose strips in a tetrahedron carry the cycle
  let σ : Finset V → Finset ((Finset V × ℤ) × (Finset V × ℤ)) := fun s =>
    {g ∈ P.nodes L.flow | g.1.1 ⊆ s ∧ L.region 0 s (L.node 0 g) = 0 ∧
      ∃ F, F ⊆ s ∧ L.flow F g ≠ 0 ∧ D F (L.pos 0 (L.node 0 g)) ≠ 0}
  have hspec : ∀ s ∈ K.tets, L.bandPiece s (σ s) ∈ Q.cyclesIn s ∧
      L.IsBand (L.bandPiece s (σ s)) := by
    intro s hs
    refine bandPiece_spec hs (Finset.filter_subset _ _)
      (fun g hg => ⟨(Finset.mem_filter.1 hg).2.1, (Finset.mem_filter.1 hg).2.2.1⟩)
      fun g hg G hGs hG => ?_
    obtain ⟨hgn, hes, hout, F, hFs, hF, hne⟩ := Finset.mem_filter.1 hg
    have hGe := mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hG
    obtain ⟨hG', -⟩ := L.flow_mate hG
    refine Finset.mem_filter.2 ⟨(mem_nodes L.isMinimalFlow.1).2 ⟨G, hG'⟩,
      (Finset.mem_filter.1 (mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hG')).2.trans hGs,
      ?_, G, hGs, hG', ?_⟩
    · rw [← L.partner_node hG, L.region_mem.2 s G _ hs (L.incidence_node hgn hGe) hGs]
      exact hout
    · rwa [fold_chain_mate hcyc.1 hG, hD.eq_of_two_strips hnode hcyc hgn
        (Finset.mem_filter.2 ⟨hs, hes⟩) hout hG hGs hF hFs]
  set T := ∑ s ∈ K.tets, L.bandPiece s (σ s)
  have hTb : T ∈ Q.boundaries := Submodule.sum_mem _ fun s hs =>
    Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs (hspec s hs).1)
  have hT : L.IsBand T :=
    Finset.sum_induction _ L.IsBand (fun _ _ h h' => h.add h')
      ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ h => absurd rfl h⟩
      fun s hs => (hspec s hs).2
  suffices h : D + T ∈ Q.boundaries by
    have : D = D + T + T := funext fun F => funext fun q =>
      (by decide : ∀ a b : ZMod 2, a = a + b + b) _ _
    rw [this]
    exact add_mem h hTb
  have hle : Q.boundaries ≤ Q.cycles := iSup₂_le fun s _ _ h => h.1
  refine (hD.add hT).mem_boundaries_of_turns hnode (add_mem hcyc (hle hTb)) fun g hg F hF => ?_
  obtain ⟨hst, hb⟩ := isStrip_of_ne_zero L.isMinimalFlow.1 hF
  have hFe := mem_trianglesAt_of_ne_zero L.isMinimalFlow.1 hF
  obtain ⟨u, w, huw, hp, hu0⟩ : ∃ u w, u ≠ w ∧ K.tetsAt F = {u, w} ∧
      L.region 0 u (L.node 0 g) = 0 := by
    obtain ⟨u, w, huw, hp⟩ := Finset.card_eq_two.1
      (L.isPseudoManifold.card_tetsAt_eq hst.2.1.1 hb)
    by_cases h : L.region 0 u (L.node 0 g) = 0
    · exact ⟨u, w, huw, hp, h⟩
    · refine ⟨w, u, huw.symm, by rw [hp, Finset.pair_comm], ?_⟩
      exact (by decide : ∀ a b c : ZMod 2, a + b = c → c ≠ 0 → a ≠ 0 → b = 0) _ _ _
        (region_add_of_ne hg hFe (by simp [hp]) (by simp [hp]) huw) hF h
  have hu : u ∈ K.tetsAt F := by simp [hp]
  obtain ⟨hut, hFu⟩ := Finset.mem_filter.1 hu
  have hue : g.1.1 ⊆ u := (Finset.mem_filter.1 hFe).2.trans hFu
  have hval : T F (L.pos 0 (L.node 0 g)) = D F (L.pos 0 (L.node 0 g)) := by
    simp only [T, Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem u hut fun s _ hsu => ?_,
      bandPiece_node (Finset.filter_subset _ _) hg]
    · by_cases h : D F (L.pos 0 (L.node 0 g)) = 0
      · rw [if_neg, h]
        rintro ⟨hσ, -⟩
        obtain ⟨-, -, -, G, hGu, hG, hne⟩ := Finset.mem_filter.1 hσ
        exact hne ((hD.eq_of_two_strips hnode hcyc hg (Finset.mem_filter.2 ⟨hut, hue⟩) hu0 hG hGu
          hF hFu).trans h)
      · rw [if_pos ⟨Finset.mem_filter.2 ⟨hg, hue, hu0, F, hFu, hF, h⟩, hFe, hFu⟩]
        exact ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ h).symm
    · rw [bandPiece_node (Finset.filter_subset _ _) hg, if_neg]
      rintro ⟨hσ, -, hFs⟩
      obtain ⟨-, -, hs0, -⟩ := Finset.mem_filter.1 hσ
      have hsm : s ∈ K.tetsAt F := Finset.mem_filter.2 ⟨‹s ∈ K.tets›, hFs⟩
      exact hF (by rw [← region_add_of_ne (c := 0) hg hFe hu hsm (Ne.symm hsu), hu0, hs0, add_zero])
  simp [hval, CharTwo.add_self_eq_zero]

end Canon.TetraComplex.Pattern.Layering
