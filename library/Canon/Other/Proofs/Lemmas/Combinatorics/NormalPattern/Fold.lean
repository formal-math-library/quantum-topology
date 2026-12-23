import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Straight

/-!
# Folding two layers along their lifts

When at every gap of the flow the two layers pass on the same sides, their copies are kept apart.
In a triangle at a gap where neither layer passes, the two neighbouring copies are joined by a
short arc, a turn. Along the gaps and strips these arcs make a band between the two layers.

## Main definitions

* `Canon.TetraComplex.Pattern.Layering.IsFold`: when this joining applies.
* `Canon.TetraComplex.Pattern.Layering.fold`: the joined pattern.
-/

namespace Canon.TetraComplex.Pattern.Layering

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {L : P.Layering}
  {F : Finset V} {x q : Finset V × ℤ} {g : (Finset V × ℤ) × (Finset V × ℤ)} {c : ZMod 2}

variable (L) in
/-- Seen from each tetrahedron at a gap of the flow, both lifts or none are in their regions. -/
def IsFold : Prop :=
  ∀ g ∈ P.nodes L.flow, ∀ s ∈ K.tetsAt g.1.1,
    L.region 0 s (L.node 0 g) + L.region 1 s (L.node 1 g) = 0

/-- In a fold the two lifts have one value. -/
theorem IsFold.region_eq (hS : L.IsFold) (hg : g ∈ P.nodes L.flow) {s : Finset V}
    (hs : s ∈ K.tetsAt g.1.1) (c : ZMod 2) :
    L.region c s (L.node c g) = L.region 0 s (L.node 0 g) := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl
  · rfl
  · exact (CharTwo.add_eq_zero.1 (hS g hg s hs)).symm

/-- Off the strips a lift is in its layer when its region holds it in a tetrahedron there. -/
theorem isIn_node_iff (hg : g ∈ P.nodes L.flow) (hF : F ∈ K.trianglesAt g.1.1)
    (h0 : L.flow F g = 0) {s : Finset V} (hs : s ∈ K.tetsAt F) :
    L.IsIn c F (L.node c g) ↔ L.region c s (L.node c g) ≠ 0 := by
  have hp : P.pushFlow L.lift c L.flow F (L.node c g) = 0 :=
    (pushFlow_apply L.isMinimalFlow L.isReduced L.isCoorientation L.isLift (fun _ _ h => h) hg
      F).trans h0
  exact ⟨fun ⟨v, hv, hne⟩ => by rwa [L.region_eq_of_tetsAt (L.incidence_node hg hF) hp hs hv],
    fun hne => ⟨s, hs, hne⟩⟩

/-- In a fold, off the strips both layers pass a gap or none. -/
theorem IsFold.isIn_iff (hS : L.IsFold) (hg : g ∈ P.nodes L.flow)
    (hF : F ∈ K.trianglesAt g.1.1) (h0 : L.flow F g = 0) (c : ZMod 2) :
    L.IsIn c F (L.node c g) ↔ L.IsIn 0 F (L.node 0 g) := by
  obtain ⟨s, hs⟩ := tetsAt_nonempty (Finset.mem_filter.1 hF).1
  have hs' : s ∈ K.tetsAt g.1.1 := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1,
    (Finset.mem_filter.1 hF).2.trans (Finset.mem_filter.1 hs).2⟩
  rw [isIn_node_iff hg hF h0 hs, isIn_node_iff hg hF h0 hs, hS.region_eq hg hs' c]

/-- A point of a layer outside it in some triangle is a lift at which a turn is to be made. -/
theorem exists_node_of_not_isIn (hi : P.IsIncidence F x) (hx : x ∈ L.supp c)
    (hin : ¬ L.IsIn c F x) :
    ∃ g ∈ P.nodes L.flow, L.node c g = x ∧ F ∈ K.trianglesAt g.1.1 ∧ L.flow F g = 0 := by
  classical
  by_contra hno
  refine hin (L.isIn_of_mem_supp hx (fun g hg e => hno ⟨g, hg, e, ?_, ?_⟩) hi)
  · exact Finset.mem_filter.2
      ⟨hi.1, (liftPoint_spec (Finset.mem_filter.1 hg).1 c).2 ▸ e.symm ▸ hi.2.2⟩
  · exact by_contra fun h => hin (e ▸ L.isIn_node h)

/-- Copies of lifts are told apart by layer and gap. -/
theorem pos_node_inj {k : (Finset V × ℤ) × (Finset V × ℤ)} {d : ZMod 2} (hg : g ∈ P.nodes L.flow)
    (hk : k ∈ P.nodes L.flow) (h : L.pos c (L.node c g) = L.pos d (L.node d k)) :
    c = d ∧ g = k := by
  obtain ⟨rfl, he⟩ := L.pos_inj h
  exact ⟨rfl, L.node_inj hg hk he⟩

variable (L)

/-- The layer of a copy. -/
def layer (q : Finset V × ℤ) : ZMod 2 := if q = L.pos 0 (base q) then 0 else 1

open Classical in
/-- The other end of an arc after folding. -/
noncomputable def foldPartner (F : Finset V) (q : Finset V × ℤ) : Finset V × ℤ :=
  if L.IsIn (L.layer q) F (base q) then L.pos (L.layer q) (P.partner F (base q))
  else L.pos (L.layer q + 1) (L.twin (L.layer q) (base q))

/-- The points after folding: the copies in both layers. -/
noncomputable def foldPts : Finset (Finset V × ℤ) :=
  (L.supp 0).image (L.pos 0) ∪ (L.supp 1).image (L.pos 1)

/-- The layer of a copy is the layer in which it was made. -/
theorem layer_pos : L.layer (L.pos c x) = c := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl
  · simp [layer, L.base_pos]
  · refine if_neg fun h => ?_
    rw [L.base_pos] at h
    exact absurd (L.pos_inj h).1 (by decide)

/-- Membership in the points after folding. -/
theorem mem_foldPts : q ∈ L.foldPts ↔ ∃ c x, x ∈ L.supp c ∧ L.pos c x = q := by
  simp only [foldPts, Finset.mem_union, Finset.mem_image]
  refine ⟨fun h => ?_, fun ⟨c, x, hx, e⟩ => ?_⟩
  · rcases h with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
    exacts [⟨0, x, hx, e⟩, ⟨1, x, hx, e⟩]
  · rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl
    exacts [Or.inl ⟨x, hx, e⟩, Or.inr ⟨x, hx, e⟩]

/-- An arc inside a layer is copied. -/
theorem foldPartner_of_isIn (hin : L.IsIn c F x) :
    L.foldPartner F (L.pos c x) = L.pos c (P.partner F x) := by
  simp [foldPartner, L.layer_pos, L.base_pos, hin]

/-- Outside the layers the two copies at a gap are joined. -/
theorem foldPartner_node (hg : g ∈ P.nodes L.flow) (hin : ¬ L.IsIn c F (L.node c g)) :
    L.foldPartner F (L.pos c (L.node c g)) = L.pos (c + 1) (L.node (c + 1) g) := by
  simp [foldPartner, L.layer_pos, L.base_pos, hin, L.twin_node hg]

variable {L}

/-- A folded point has at each triangle of its edge an arc of a layer or a turn. -/
theorem IsFold.exists_arc (hS : L.IsFold) (hq : q ∈ L.foldPts) (hF : F ∈ K.triangles)
    (hqF : q.1 ⊆ F) :
    ∃ c x, P.IsIncidence F x ∧ x ∈ L.supp c ∧ q = L.pos c x ∧
      (L.IsIn c F x ∧ L.foldPartner F q = L.pos c (P.partner F x) ∨
        ∃ g ∈ P.nodes L.flow, L.node c g = x ∧ F ∈ K.trianglesAt g.1.1 ∧
          ¬ L.IsIn c F x ∧ ¬ L.IsIn (c + 1) F (L.node (c + 1) g) ∧
          L.foldPartner F q = L.pos (c + 1) (L.node (c + 1) g)) := by
  obtain ⟨c, x, hx, rfl⟩ := L.mem_foldPts.1 hq
  have hi : P.IsIncidence F x := ⟨hF, (Finset.mem_filter.1 hx).1, hqF⟩
  refine ⟨c, x, hi, hx, rfl, ?_⟩
  by_cases hin : L.IsIn c F x
  · exact Or.inl ⟨hin, L.foldPartner_of_isIn hin⟩
  obtain ⟨g, hg, rfl, hFg, h0⟩ := exists_node_of_not_isIn hi hx hin
  exact Or.inr ⟨g, hg, rfl, hFg, hin,
    fun h => hin ((hS.isIn_iff hg hFg h0 c).2 ((hS.isIn_iff hg hFg h0 _).1 h)),
    L.foldPartner_node hg hin⟩

/-- The two copies at a gap are on one side of every other copy along a rim. -/
theorem before_turn (hg : g ∈ P.nodes L.flow) (hF : F ∈ K.trianglesAt g.1.1)
    (hq : q ∈ L.foldPts) (hqF : q.1 ⊆ F) (h₁ : q ≠ L.pos c (L.node c g))
    (h₂ : q ≠ L.pos (c + 1) (L.node (c + 1) g)) :
    before F (L.pos c (L.node c g)) q = before F (L.pos (c + 1) (L.node (c + 1) g)) q ∧
      before F q (L.pos c (L.node c g)) = before F q (L.pos (c + 1) (L.node (c + 1) g)) := by
  obtain ⟨d, y, hy, rfl⟩ := L.mem_foldPts.1 hq
  have e : before F (L.pos c (L.node c g)) (L.pos d y) =
      before F (L.pos (c + 1) (L.node (c + 1) g)) (L.pos d y) := by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl
    · rw [zero_add] at h₂ ⊢
      exact L.before_node hg hF hy hqF h₁ h₂
    · rw [show (1 : ZMod 2) + 1 = 0 from rfl] at h₂ ⊢
      exact (L.before_node hg hF hy hqF h₂ h₁).symm
  refine ⟨e, ?_⟩
  have hi : ∀ d, P.IsIncidence F (L.node d g) := fun d => L.incidence_node hg hF
  have hcard := card_of_mem_triangles (hi c).1
  have hqc : (L.pos d y).1.card = 2 := (P.card_fst (Finset.mem_filter.1 hy).1 :)
  have f₁ := before_add_before hcard hqF hqc (L.pos_subset (hi c)).1 (L.pos_subset (hi c)).2 h₁
  have f₂ := before_add_before hcard hqF hqc (L.pos_subset (hi (c + 1))).1
    (L.pos_subset (hi (c + 1))).2 h₂
  exact (by decide : ∀ a b a' b' : ZMod 2, b + a = 1 → b' + a' = 1 → a = a' → b = b')
    _ _ _ _ f₁ f₂ e

/-- The other end of an arc after folding is a point again, from which the arc leads back. -/
theorem IsFold.foldPartner_spec (hS : L.IsFold) (hq : q ∈ L.foldPts) (hF : F ∈ K.triangles)
    (hqF : q.1 ⊆ F) :
    L.foldPartner F q ∈ L.foldPts ∧ (L.foldPartner F q).1 ⊆ F ∧
      L.foldPartner F (L.foldPartner F q) = q ∧ L.foldPartner F q ≠ q := by
  classical
  obtain ⟨c, x, hi, hx, rfl, ⟨hin, e⟩ | ⟨g, hg, rfl, hFg, -, hin', e⟩⟩ := hS.exists_arc hq hF hqF
  · have hin' := (L.isIn_partner hi).2 hin
    rw [e, L.foldPartner_of_isIn hin', hi.partner_partner]
    exact ⟨L.mem_foldPts.2 ⟨_, _, L.mem_supp_of_isIn hi.partner hin', rfl⟩, hi.partner.2.2, rfl,
      fun h => hi.partner_ne (L.pos_inj h).2⟩
  · rw [e, L.foldPartner_node hg hin', add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
    exact ⟨L.mem_foldPts.2 ⟨_, _, L.node_mem_supp hg, rfl⟩, (L.incidence_node hg hFg).2.2, rfl,
      fun h => absurd (L.pos_inj h).1 ((by decide : ∀ a : ZMod 2, a + 1 ≠ a) c)⟩

variable (L) in
/-- The pattern of two layers folded along their lifts. -/
noncomputable def fold (hS : L.IsFold) : K.Pattern where
  pts := L.foldPts
  partner := L.foldPartner
  mem_edges q hq := by
    obtain ⟨c, x, hx, rfl⟩ := L.mem_foldPts.1 hq
    exact P.mem_edges x (Finset.mem_filter.1 hx).1
  partner_mem F hF q hq hqF := (hS.foldPartner_spec hq hF hqF).1
  partner_subset F hF q hq hqF := (hS.foldPartner_spec hq hF hqF).2.1
  partner_partner F hF q hq hqF := (hS.foldPartner_spec hq hF hqF).2.2.1
  partner_ne F hF q hq hqF := (hS.foldPartner_spec hq hF hqF).2.2.2
  noncrossing F hF q hq hqF w hw hwF hwq hwq' := by
    obtain ⟨hq', hq'F, hqq, -⟩ := hS.foldPartner_spec hq hF hqF
    obtain ⟨hw', hw'F, hww, -⟩ := hS.foldPartner_spec hw hF hwF
    have n₁ : L.foldPartner F w ≠ q := fun h => hwq' (by rw [← h, hww])
    have n₂ : L.foldPartner F w ≠ L.foldPartner F q := fun h =>
      hwq (by rw [← hww, h, hqq])
    obtain ⟨c, x, hi, -, rfl, ⟨hin, eq⟩ | ⟨g, hg, rfl, hFg, -, -, eq⟩⟩ := hS.exists_arc hq hF hqF
    · obtain ⟨d, y, hj, -, rfl, ⟨-, ew⟩ | ⟨k, hk, rfl, hFk, -, -, ew⟩⟩ :=
        hS.exists_arc hw hF hwF
      · rw [eq] at hwq' ⊢
        rw [ew]
        exact L.noncrossing_pos hi hj (fun h e => hwq (by rw [h, e]))
          fun h e => hwq' (by rw [h, e])
      · rw [ew] at n₁ n₂ ⊢
        rw [(before_turn hk hFk hq hqF hwq.symm n₁.symm).2,
          (before_turn hk hFk hq' hq'F hwq'.symm n₂.symm).2]
        exact (by decide : ∀ a b : ZMod 2, a + b + a + b = 0) _ _
    · rw [eq] at hwq' n₂ ⊢
      rw [(before_turn hg hFg hw hwF hwq hwq').1, (before_turn hg hFg hw' hw'F n₁ n₂).1]
      exact (by decide : ∀ a b : ZMod 2, a + a + b + b = 0) _ _

/-- The points of the fold on an edge are those of the two layers. -/
theorem IsFold.count_fold (hS : L.IsFold) (e : Finset V) :
    (L.fold hS).count e = {x ∈ L.supp 0 | x.1 = e}.card + {x ∈ L.supp 1 | x.1 = e}.card := by
  classical
  show {q ∈ L.foldPts | q.1 = e}.card = _
  rw [foldPts, Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_image,
    Finset.filter_image, Finset.card_image_of_injective _ fun _ _ h => (L.pos_inj h).2,
    Finset.card_image_of_injective _ fun _ _ h => (L.pos_inj h).2]
  · rfl
  · rw [Finset.disjoint_left]
    rintro q hq hq'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hq).1
    obtain ⟨y, -, h⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hq').1
    exact absurd (L.pos_inj h).1 (by decide)

end Canon.TetraComplex.Pattern.Layering
