import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Layers

/-!
# Gluing two layers straight across

When at every gap of the flow exactly one layer passes on each side, the copy of the other lift is
put onto the copy of the chosen one. The two layers then form a pattern, whose points on an edge
are counted by the two regions.

## Main definitions

* `Canon.TetraComplex.Pattern.Layering.IsStraight`: when this gluing applies.
* `Canon.TetraComplex.Pattern.Layering.straight`: the glued pattern.
-/

namespace Canon.TetraComplex.Pattern.Layering

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} (L : P.Layering)
  {F : Finset V} {x y q : Finset V × ℤ} {g : (Finset V × ℤ) × (Finset V × ℤ)} {c d : ZMod 2}

/-- Exactly one of the two lifts of each gap is in its region, seen from each tetrahedron. -/
def IsStraight : Prop :=
  ∀ g ∈ P.nodes L.flow, ∀ s ∈ K.tetsAt g.1.1,
    L.region 0 s (L.node 0 g) + L.region 1 s (L.node 1 g) = 1

open Classical in
/-- The copy in the second layer, moved onto the first layer at the gaps. -/
noncomputable def glue (y : Finset V × ℤ) : Finset V × ℤ :=
  if h : ∃ g ∈ P.nodes L.flow, L.node 1 g = y then L.pos 0 (L.node 0 h.choose) else L.pos 1 y

/-- The image of a copy after gluing. -/
noncomputable def glued (c : ZMod 2) (x : Finset V × ℤ) : Finset V × ℤ :=
  if c = 0 then L.pos 0 x else L.glue x

open Classical in
/-- The point across the gap from a lift point. -/
noncomputable def twin (c : ZMod 2) (x : Finset V × ℤ) : Finset V × ℤ :=
  if h : ∃ g ∈ P.nodes L.flow, L.node c g = x then L.node (c + 1) h.choose else x

open Classical in
/-- The other end of an arc after gluing. -/
noncomputable def straightPartner (F : Finset V) (q : Finset V × ℤ) : Finset V × ℤ :=
  if q = L.pos 0 (base q) then
    if L.IsIn 0 F (base q) then L.pos 0 (P.partner F (base q))
    else L.glue (P.partner F (L.twin 0 (base q)))
  else L.glue (P.partner F (base q))

open Classical in
/-- The points after gluing. -/
noncomputable def straightPts : Finset (Finset V × ℤ) :=
  (L.supp 0).image (L.pos 0) ∪
    {x ∈ L.supp 1 | ∀ g ∈ P.nodes L.flow, L.node 1 g ≠ x}.image (L.pos 1)

/-- The point across from a lift point is the other lift point. -/
theorem twin_node (hg : g ∈ P.nodes L.flow) : L.twin c (L.node c g) = L.node (c + 1) g := by
  have h : ∃ h ∈ P.nodes L.flow, L.node c h = L.node c g := ⟨g, hg, rfl⟩
  simp only [twin, dif_pos h]
  rw [L.node_inj h.choose_spec.1 hg h.choose_spec.2]

/-- A lift point of the second layer is glued onto the first. -/
theorem glue_node (hg : g ∈ P.nodes L.flow) : L.glue (L.node 1 g) = L.pos 0 (L.node 0 g) := by
  have h : ∃ h ∈ P.nodes L.flow, L.node 1 h = L.node 1 g := ⟨g, hg, rfl⟩
  simp only [glue, dif_pos h]
  rw [L.node_inj h.choose_spec.1 hg h.choose_spec.2]

/-- Off the second lift the copy stays. -/
theorem glue_of_not_node (h : ∀ g ∈ P.nodes L.flow, L.node 1 g ≠ y) : L.glue y = L.pos 1 y :=
  dif_neg fun ⟨g, hg, e⟩ => h g hg e

/-- Gluing keeps the edge. -/
theorem glued_fst (c : ZMod 2) (x : Finset V × ℤ) : (L.glued c x).1 = x.1 := by
  classical
  unfold glued glue
  split_ifs with h₀ h
  · rfl
  · have hgp := (Finset.mem_filter.1 h.choose_spec.1).1
    rw [pos_fst, (liftPoint_spec hgp 0).2, ← (liftPoint_spec (u := L.lift) hgp 1).2]
    exact congrArg Prod.fst h.choose_spec.2
  · rfl

/-- Gluing is injective on each layer. -/
theorem glued_inj (h : L.glued c x = L.glued c y) : x = y := by
  classical
  unfold glued at h
  split_ifs at h
  · exact (L.pos_inj h).2
  by_cases hx : ∃ g ∈ P.nodes L.flow, L.node 1 g = x
  · obtain ⟨g, hg, rfl⟩ := hx
    rw [L.glue_node hg] at h
    by_cases hy : ∃ g ∈ P.nodes L.flow, L.node 1 g = y
    · obtain ⟨k, hk, rfl⟩ := hy
      rw [L.glue_node hk] at h
      rw [L.node_inj hg hk (L.pos_inj h).2]
    · rw [L.glue_of_not_node fun k hk e => hy ⟨k, hk, e⟩] at h
      exact absurd (L.pos_inj h).1 (by decide)
  · rw [L.glue_of_not_node fun k hk e => hx ⟨k, hk, e⟩] at h
    by_cases hy : ∃ g ∈ P.nodes L.flow, L.node 1 g = y
    · obtain ⟨k, hk, rfl⟩ := hy
      rw [L.glue_node hk] at h
      exact absurd (L.pos_inj h).1 (by decide)
    · rw [L.glue_of_not_node fun k hk e => hy ⟨k, hk, e⟩] at h
      exact (L.pos_inj h).2

/-- A glued copy is the copy of a point of some layer, and lies among the glued points. -/
theorem glued_eq_pos (hx : x ∈ L.supp c) :
    (∃ d z, z ∈ L.supp d ∧ z.1 = x.1 ∧ L.glued c x = L.pos d z) ∧
      L.glued c x ∈ L.straightPts := by
  classical
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 c with rfl | rfl
  · exact ⟨⟨0, x, hx, rfl, if_pos rfl⟩,
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, hx, (if_pos rfl).symm⟩)⟩
  · have e : L.glued 1 x = L.glue x := if_neg one_ne_zero
    by_cases hn : ∃ g ∈ P.nodes L.flow, L.node 1 g = x
    · obtain ⟨g, hg, rfl⟩ := hn
      rw [e, L.glue_node hg]
      have hgp := (Finset.mem_filter.1 hg).1
      exact ⟨⟨0, _, L.node_mem_supp hg, by
        rw [(liftPoint_spec hgp 0).2, (liftPoint_spec hgp 1).2], rfl⟩,
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, L.node_mem_supp hg, rfl⟩)⟩
    · have hn' : ∀ g ∈ P.nodes L.flow, L.node 1 g ≠ x := fun g hg e => hn ⟨g, hg, e⟩
      rw [e, L.glue_of_not_node hn']
      exact ⟨⟨1, x, hx, rfl, rfl⟩, Finset.mem_union_right _
        (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hn'⟩, rfl⟩)⟩

/-- At a gap, away from its strips, exactly one layer passes. -/
theorem IsStraight.isIn_iff {L : P.Layering} (hS : L.IsStraight) (hg : g ∈ P.nodes L.flow)
    (hF : F ∈ K.trianglesAt g.1.1) (h0 : L.flow F g = 0) :
    L.IsIn 0 F (L.node 0 g) ↔ ¬ L.IsIn 1 F (L.node 1 g) := by
  obtain ⟨s, hs⟩ := tetsAt_nonempty (Finset.mem_filter.1 hF).1
  have hs' : s ∈ K.tetsAt g.1.1 := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1,
    (Finset.mem_filter.1 hF).2.trans (Finset.mem_filter.1 hs).2⟩
  have e : ∀ c, L.IsIn c F (L.node c g) ↔ L.region c s (L.node c g) ≠ 0 := fun c => by
    have hp : P.pushFlow L.lift c L.flow F (L.node c g) = 0 :=
      (pushFlow_apply L.isMinimalFlow L.isReduced L.isCoorientation L.isLift (fun _ _ h => h) hg
        F).trans h0
    exact ⟨fun ⟨v, hv, hne⟩ => by rwa [L.region_eq_of_tetsAt (L.incidence_node hg hF) hp hs hv],
      fun hne => ⟨s, hs, hne⟩⟩
  rw [e 0, e 1]
  have h := hS g hg s hs'
  revert h
  generalize L.region 0 s (L.node 0 g) = a, L.region 1 s (L.node 1 g) = b
  revert a b
  decide

/-- A glued arc of a layer leads to the glued other end. -/
theorem IsStraight.straightPartner_glued {L : P.Layering} (hS : L.IsStraight)
    (hi : P.IsIncidence F x) (hin : L.IsIn c F x) :
    L.straightPartner F (L.glued c x) = L.glued c (P.partner F x) := by
  classical
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 c with rfl | rfl
  · simp only [glued, if_true, straightPartner, L.base_pos, if_pos hin]
  simp only [glued, one_ne_zero, if_false]
  by_cases hn : ∃ g ∈ P.nodes L.flow, L.node 1 g = x
  · obtain ⟨g, hg, rfl⟩ := hn
    rw [L.glue_node hg]
    simp only [straightPartner, L.base_pos, if_true]
    have hF : F ∈ K.trianglesAt g.1.1 :=
      Finset.mem_filter.2 ⟨hi.1, (liftPoint_spec (Finset.mem_filter.1 hg).1 1).2 ▸ hi.2.2⟩
    by_cases h0 : L.flow F g = 0
    · rw [if_neg fun h => (hS.isIn_iff hg hF h0).1 h hin, L.twin_node hg, zero_add]
    · rw [if_pos (L.isIn_node h0), L.partner_node h0, L.partner_node h0,
        L.glue_node ((mem_nodes L.isMinimalFlow.1).2 ⟨F, (L.flow_mate h0).1⟩)]
  · have hn' : ∀ g ∈ P.nodes L.flow, L.node 1 g ≠ x := fun g hg e => hn ⟨g, hg, e⟩
    rw [L.glue_of_not_node hn']
    have hne : L.pos 1 x ≠ L.pos 0 x := fun h => absurd (L.pos_inj h).1 (by decide)
    simp only [straightPartner, L.base_pos, if_neg hne]

/-- Every glued point has at each triangle a glued arc of one layer. -/
theorem IsStraight.exists_glued {L : P.Layering} (hS : L.IsStraight) (hq : q ∈ L.straightPts)
    (hF : F ∈ K.triangles) (hqF : q.1 ⊆ F) :
    ∃ c x, P.IsIncidence F x ∧ L.IsIn c F x ∧ q = L.glued c x := by
  classical
  rcases Finset.mem_union.1 hq with h | h
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    have hi : P.IsIncidence F x := ⟨hF, (Finset.mem_filter.1 hx).1, hqF⟩
    by_cases hin : L.IsIn 0 F x
    · exact ⟨0, x, hi, hin, (if_pos rfl).symm⟩
    obtain ⟨g, hg, rfl⟩ : ∃ g ∈ P.nodes L.flow, L.node 0 g = x := by
      by_contra hn
      exact hin (L.isIn_of_mem_supp hx (fun g hg e => hn ⟨g, hg, e⟩) hi)
    have hFg : F ∈ K.trianglesAt g.1.1 :=
      Finset.mem_filter.2 ⟨hF, (liftPoint_spec (Finset.mem_filter.1 hg).1 0).2 ▸ hi.2.2⟩
    have h0 : L.flow F g = 0 := by_contra fun h0 => hin (L.isIn_node h0)
    exact ⟨1, _, L.incidence_node hg hFg, not_not.1 fun h1 => hin ((hS.isIn_iff hg hFg h0).2 h1),
      ((if_neg one_ne_zero).trans (L.glue_node hg)).symm⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hx, hn⟩ := Finset.mem_filter.1 hx
    have hi : P.IsIncidence F x := ⟨hF, (Finset.mem_filter.1 hx).1, hqF⟩
    exact ⟨1, x, hi, L.isIn_of_mem_supp hx hn hi,
      ((if_neg one_ne_zero).trans (L.glue_of_not_node hn)).symm⟩

/-- Gluing keeps the order along a rim as long as it does not identify. -/
theorem before_glued (hix : P.IsIncidence F x) (hiy : P.IsIncidence F y) (hx : x ∈ L.supp c)
    (hy : y ∈ L.supp d) (hne : L.glued c x ≠ L.glued d y) :
    before F (L.glued c x) (L.glued d y) = before F (L.pos c x) (L.pos d y) := by
  classical
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hcard := card_of_mem_triangles hix.1
  -- moving one glued copy back does not change the order against another copy
  have move : ∀ {c d : ZMod 2} {x y : Finset V × ℤ}, P.IsIncidence F x → x ∈ L.supp c →
      y ∈ L.supp d → y.1 ⊆ F → L.glued c x ≠ L.pos d y → L.pos c x ≠ L.pos d y →
      before F (L.glued c x) (L.pos d y) = before F (L.pos c x) (L.pos d y) := by
    intro c d x y hix hx hy hyF h₁ h₂
    rcases h01 c with rfl | rfl
    · simp [glued]
    by_cases hn : ∃ g ∈ P.nodes L.flow, L.node 1 g = x
    · obtain ⟨g, hg, rfl⟩ := hn
      simp only [glued, one_ne_zero, if_false, L.glue_node hg] at h₁ ⊢
      exact L.before_node hg (Finset.mem_filter.2
        ⟨hix.1, (liftPoint_spec (Finset.mem_filter.1 hg).1 1).2 ▸ hix.2.2⟩) hy hyF h₁.symm h₂.symm
    · simp [glued, L.glue_of_not_node fun g hg e => hn ⟨g, hg, e⟩]
  -- a copy that is moved is no glued copy
  have moved : ∀ {c d : ZMod 2} {x y : Finset V × ℤ}, L.glued c x ≠ L.glued d y →
      L.pos c x ≠ L.glued d y := by
    intro c d x y hne h
    rcases h01 c with rfl | rfl
    · exact hne (by rw [← h]; simp [glued])
    by_cases hn : ∃ g ∈ P.nodes L.flow, L.node 1 g = x
    · obtain ⟨g, hg, rfl⟩ := hn
      rcases h01 d with rfl | rfl
      · exact absurd (L.pos_inj (h.trans (if_pos rfl))).1 (by decide)
      · simp only [glued, one_ne_zero, if_false] at h
        by_cases hm : ∃ k ∈ P.nodes L.flow, L.node 1 k = y
        · obtain ⟨k, hk, rfl⟩ := hm
          rw [L.glue_node hk] at h
          exact absurd (L.pos_inj h).1 (by decide)
        · rw [L.glue_of_not_node fun k hk e => hm ⟨k, hk, e⟩] at h
          exact hm ⟨g, hg, (L.pos_inj h).2⟩
    · exact hne (by simpa [glued, L.glue_of_not_node fun g hg e => hn ⟨g, hg, e⟩] using h)
  obtain ⟨⟨d', y', hy', hye, he⟩, -⟩ := L.glued_eq_pos hy
  have s₁ : before F (L.glued c x) (L.glued d y) = before F (L.pos c x) (L.glued d y) := by
    rw [he]
    exact move hix hx hy' (hye ▸ hiy.2.2) (he ▸ hne) (he ▸ moved hne)
  have hsub : ∀ {d y}, y ∈ L.supp d → P.IsIncidence F y →
      (L.glued d y).1 ⊆ F ∧ (L.glued d y).1.card = 2 := fun _ hi => by
    rw [L.glued_fst]; exact ⟨hi.2.2, P.card_fst hi.2.1⟩
  have hxy : L.pos c x ≠ L.pos d y := fun e => hne (by
    obtain ⟨rfl, rfl⟩ := L.pos_inj e
    rfl)
  have s₂ : before F (L.glued d y) (L.pos c x) = before F (L.pos d y) (L.pos c x) :=
    move hiy hy hx hix.2.2 (moved hne).symm hxy.symm
  have f₁ := before_add_before hcard (L.pos_subset (c := c) hix).1 (L.pos_subset (c := c) hix).2
    (hsub hy hiy).1 (hsub hy hiy).2 (moved hne)
  have f₂ := before_add_before hcard (L.pos_subset (c := c) hix).1 (L.pos_subset (c := c) hix).2
    (L.pos_subset (c := d) hiy).1 (L.pos_subset (c := d) hiy).2 hxy
  rw [s₁]
  rw [s₂] at f₁
  exact (by decide : ∀ a b e : ZMod 2, a + e = 1 → b + e = 1 → a = b) _ _ _ f₁ f₂

/-- The pattern of two layers glued straight across. -/
noncomputable def straight (hS : L.IsStraight) : K.Pattern where
  pts := L.straightPts
  partner := L.straightPartner
  mem_edges q hq := by
    classical
    simp only [straightPts, Finset.mem_union, Finset.mem_image] at hq
    rcases hq with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact P.mem_edges x (Finset.mem_filter.1 hx).1
    · exact P.mem_edges x (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
  partner_mem F hF q hq hqF := by
    obtain ⟨c, x, hi, hin, rfl⟩ := hS.exists_glued hq hF hqF
    rw [hS.straightPartner_glued hi hin]
    exact (L.glued_eq_pos (L.mem_supp_of_isIn hi.partner ((L.isIn_partner hi).2 hin))).2
  partner_subset F hF q hq hqF := by
    obtain ⟨c, x, hi, hin, rfl⟩ := hS.exists_glued hq hF hqF
    rw [hS.straightPartner_glued hi hin, L.glued_fst]
    exact hi.partner.2.2
  partner_partner F hF q hq hqF := by
    obtain ⟨c, x, hi, hin, rfl⟩ := hS.exists_glued hq hF hqF
    rw [hS.straightPartner_glued hi hin,
      hS.straightPartner_glued hi.partner ((L.isIn_partner hi).2 hin), hi.partner_partner]
  partner_ne F hF q hq hqF := by
    obtain ⟨c, x, hi, hin, rfl⟩ := hS.exists_glued hq hF hqF
    rw [hS.straightPartner_glued hi hin]
    exact fun h => hi.partner_ne (L.glued_inj h)
  noncrossing F hF q hq hqF w hw hwF hwq hwq' := by
    obtain ⟨c, x, hi, hin, rfl⟩ := hS.exists_glued hq hF hqF
    obtain ⟨d, y, hj, hjn, rfl⟩ := hS.exists_glued hw hF hwF
    have hi' := (L.isIn_partner hi).2 hin
    have hj' := (L.isIn_partner hj).2 hjn
    rw [hS.straightPartner_glued hi hin] at hwq' ⊢
    rw [hS.straightPartner_glued hj hjn]
    have n₁ : L.glued c x ≠ L.glued d (P.partner F y) := fun h => hwq' (by
      rw [← hS.straightPartner_glued hi hin, h, hS.straightPartner_glued hj.partner hj',
        hj.partner_partner])
    have n₂ : L.glued c (P.partner F x) ≠ L.glued d (P.partner F y) := fun h => hwq (by
      have := congrArg (L.straightPartner F) h
      rw [hS.straightPartner_glued hi.partner hi', hS.straightPartner_glued hj.partner hj',
        hi.partner_partner, hj.partner_partner] at this
      exact this.symm)
    rw [L.before_glued hi hj (L.mem_supp_of_isIn hi hin) (L.mem_supp_of_isIn hj hjn) hwq.symm,
      L.before_glued hi.partner hj (L.mem_supp_of_isIn hi.partner hi')
        (L.mem_supp_of_isIn hj hjn) hwq'.symm,
      L.before_glued hi hj.partner (L.mem_supp_of_isIn hi hin)
        (L.mem_supp_of_isIn hj.partner hj') n₁,
      L.before_glued hi.partner hj.partner (L.mem_supp_of_isIn hi.partner hi')
        (L.mem_supp_of_isIn hj.partner hj') n₂]
    exact L.noncrossing_pos hi hj (fun h e => hwq (by rw [h, e]))
      fun h e => hwq' (by rw [h, e])

open Classical in
/-- The points of the glued pattern on an edge are those of the two regions, counted from any
tetrahedron at it. -/
theorem count_straight (hS : L.IsStraight) {e s : Finset V} (hs : s ∈ K.tetsAt e) :
    (L.straight hS).count e = {x ∈ P.pts | x.1 = e ∧ L.region 0 s x ≠ 0}.card +
      {x ∈ P.pts | x.1 = e ∧ L.region 1 s x ≠ 0}.card := by
  let free := {x ∈ L.supp 1 | ∀ g ∈ P.nodes L.flow, L.node 1 g ≠ x}
  have hcount : (L.straight hS).count e =
      {x ∈ L.supp 0 | x.1 = e}.card + {x ∈ free | x.1 = e}.card := by
    show {q ∈ L.straightPts | q.1 = e}.card = _
    rw [straightPts, Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_image,
      Finset.filter_image, Finset.card_image_of_injective _ fun _ _ h => (L.pos_inj h).2,
      Finset.card_image_of_injective _ fun _ _ h => (L.pos_inj h).2]
    · rfl
    · rw [Finset.disjoint_left]
      rintro q hq hq'
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hq).1
      obtain ⟨y, -, h⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hq').1
      exact absurd (L.pos_inj h).1 (by decide)
  have hsplit : {x ∈ L.supp 1 | x.1 = e}.card =
      {x ∈ free | x.1 = e}.card + {g ∈ P.nodes L.flow | g.1.1 = e}.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := {x ∈ L.supp 1 | x.1 = e})
      (fun x => ∀ g ∈ P.nodes L.flow, L.node 1 g ≠ x)]
    congr 1
    · refine congrArg Finset.card ?_
      simp only [free, Finset.filter_filter]
      exact Finset.filter_congr fun x _ => and_comm
    · symm
      refine Finset.card_bij (fun g _ => L.node 1 g) ?_
        (fun g hg h hh he => L.node_inj (Finset.mem_filter.1 hg).1 (Finset.mem_filter.1 hh).1 he) ?_
      · intro g hg
        obtain ⟨hg, hge⟩ := Finset.mem_filter.1 hg
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨L.node_mem_supp hg,
          (liftPoint_spec (Finset.mem_filter.1 hg).1 1).2.trans hge⟩, fun h => h g hg rfl⟩
      · intro x hx
        obtain ⟨hx, hn⟩ := Finset.mem_filter.1 hx
        push Not at hn
        obtain ⟨g, hg, rfl⟩ := hn
        exact ⟨g, Finset.mem_filter.2 ⟨hg, (liftPoint_spec
          (Finset.mem_filter.1 hg).1 1).2.symm.trans
          (Finset.mem_filter.1 hx).2⟩, rfl⟩
  have hone : {g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region 0 s (L.node 0 g) = 0}.card +
      {g ∈ P.nodes L.flow | g.1.1 = e ∧ L.region 1 s (L.node 1 g) = 0}.card =
        {g ∈ P.nodes L.flow | g.1.1 = e}.card := by
    rw [← Finset.card_union_of_disjoint]
    · refine congrArg Finset.card (Finset.ext fun g => ?_)
      simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h => h.elim (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩, fun ⟨hg, hge⟩ => ?_⟩
      have h := hS g hg s (hge.symm ▸ hs)
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (L.region 0 s (L.node 0 g)) with e0 | e0
      · exact Or.inl ⟨hg, hge, e0⟩
      · rw [e0] at h
        exact Or.inr ⟨hg, hge, (by decide : ∀ b : ZMod 2, 1 + b = 1 → b = 0) _ h⟩
    · rw [Finset.disjoint_filter]
      intro g hg h0 h1
      have h := hS g hg s (h0.1.symm ▸ hs)
      rw [h0.2, h1.2] at h
      exact absurd h (by decide)
  rw [L.card_supp 0 hs] at hcount
  rw [L.card_supp 1 hs] at hsplit
  omega

end Canon.TetraComplex.Pattern.Layering
