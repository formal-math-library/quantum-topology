import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Position

/-!
# The excess of the state of a surface in position

The state that a surface in position gives has chords that follow the paths of the surface's
graph. Each curve of either sphere then has one region of the surface beside it, and these are
all the regions, so the excess bound applies.

## Main results

* `Canon.Flyping.State.eulerChar_add_le_excess_of_position`
* `Canon.Flyping.State.numComponents_eq_one_of_position`: the state hangs on the link.
-/

namespace Canon.Flyping.Marks.Position

open TriangleSurface Finset

variable {C : Type*} {F : Frame C} {α : Type*} [DecidableEq α] {M : Marks F} (P : Position M α)

/-- Two triangles are joined off the part of the graph that hangs on the link. -/
abbrev Joined : Finset α → Finset α → Prop :=
  Relation.ReflTransGen (Adj P.triangles (· ∉ P.part))

include P in
/-- The part lies in the graph. -/
theorem part_subset : P.part ⊆ P.graph := fun e he => by
  rcases (P.mem_part e).1 he with h | ⟨k, h⟩ | ⟨k, h⟩
  · exact P.sided.boundary_subset h
  · exact (mem_sdiff.1 (P.white_subset k h)).1
  · exact (mem_sdiff.1 (P.black_subset k h)).1

include P in
/-- Joined off the graph is joined off the part. -/
theorem joined_of_joined {s t : Finset α}
    (h : Relation.ReflTransGen (Adj P.triangles (· ∉ P.graph)) s t) : P.Joined s t :=
  Relation.ReflTransGen.mono
    (fun _ _ ⟨ha, hb, e, he, hP, hea, heb⟩ =>
      ⟨ha, hb, e, he, fun hc => hP (P.part_subset hc), hea, heb⟩) _ _ h

include P in
/-- Symmetry. -/
theorem joined_symm {s t : Finset α} (h : P.Joined s t) : P.Joined t s :=
  reflTransGen_adj_symm h

include P in
/-- At a point of the link the triangles of one side are joined. -/
theorem joined_at_node {a : M.TopPoint} (ha : ∀ v, a ≠ .inl (.inr v)) {e s t : Finset α}
    (he : e ∈ P.graph) (hae : P.node a ∈ e) (hs : s ∈ P.triangles) (ht : t ∈ P.triangles)
    (has : P.node a ∈ s) (hat : P.node a ∈ t) (hst : P.side s = P.side t) : P.Joined s t := by
  refine P.joined_of_joined (Relation.ReflTransGen.mono
    (fun _ _ ⟨hp, hq, d, hd, hP, hdp, hdq⟩ => ⟨hp, hq, d, hd, hP.2, hdp, hdq⟩) _ _
    (P.sided.joined_at ?_ ⟨e, he, hae⟩ hs ht has hat rfl hst.symm))
  have h3 : (P.graph.filter (P.node a ∈ ·)).card = 3 := by
    rcases a with (p | v) | l
    · exact P.card_at_endpoint p
    · exact absurd rfl (ha v)
    · exact P.card_at_letter l
  refine lt_of_le_of_lt (card_le_card fun d hd => ?_)
    (show (P.graph.filter (P.node a ∈ ·)).card < 4 by omega)
  exact mem_filter.2 ⟨(mem_filter.1 hd).1, (mem_filter.1 hd).2.1⟩

/-- In a part of the graph with two-valent interior the edges reached from an edge follow it in a
run. -/
private theorem linked_run_subset {K G : Finset (Finset α)} (hK : K ⊆ G)
    (hle : ∀ x, (K.filter (x ∈ ·)).card ≤ 2)
    (h2 : ∀ x, (K.filter (x ∈ ·)).card = 2 → (G.filter (x ∈ ·)).card ≤ 2) {x y : α}
    {e f : Finset α} (he : e ∈ K) (hxe : x ∈ e) (hxy : Relation.ReflTransGen (EdgeLinked K) x y)
    (hf : f ∈ K) (hyf : y ∈ f) : Run G e f := by
  have step : ∀ {z : α} {a b : Finset α}, a ∈ K → z ∈ a → b ∈ K → z ∈ b → Run G a b := by
    intro z a b ha hza hb hzb
    rcases eq_or_ne a b with rfl | hne
    · exact .refl
    refine .single ⟨z, hza, hzb, h2 z (le_antisymm (hle z) ?_), hK hb⟩
    rw [← card_pair hne]
    exact card_le_card (by simp [insert_subset_iff, ha, hb, hza, hzb])
  induction hxy generalizing f with
  | refl => exact step he hxe hf hyf
  | @tail u w _ huw ih =>
    obtain ⟨d, hd, hud, hwd⟩ := huw
    exact (ih hd hud).trans (step hd hwd hf hyf)

/-- The part in the face of a point: the white face of a face item. -/
private theorem exists_leg_white (p : M.FaceItem) (σ : Bool) :
    ∃ e ∈ P.white (M.faceCorner p), P.node (.inl p) ∈ e ∧
      ∃ t ∈ P.triangles, e ⊆ t ∧ P.side t = σ := by
  obtain ⟨e, he⟩ := card_eq_one.1 ((P.white_ends _ _).2 ⟨p, .refl _, rfl⟩ :
    ((P.white (M.faceCorner p)).filter (P.node (.inl p) ∈ ·)).card = 1)
  obtain ⟨hew, hpe⟩ := mem_filter.1 (he ▸ mem_singleton_self e :
    e ∈ (P.white (M.faceCorner p)).filter (P.node (.inl p) ∈ ·))
  obtain ⟨h1, h2⟩ := mem_sdiff.1 (P.white_subset _ hew)
  exact ⟨e, hew, hpe, P.sided.exists_of_side h1 h2 σ⟩

/-- The part in the black face of a letter. -/
private theorem exists_leg_black (l : M.Letter) (σ : Bool) :
    ∃ e ∈ P.black l.1, P.node (.inr l) ∈ e ∧
      ∃ t ∈ P.triangles, e ⊆ t ∧ P.side t = σ := by
  obtain ⟨e, he⟩ := card_eq_one.1 ((P.black_ends l.1 _).2 ⟨.inl l, .refl _, rfl⟩ :
    ((P.black l.1).filter (P.node (.inr l) ∈ ·)).card = 1)
  obtain ⟨hew, hpe⟩ := mem_filter.1 (he ▸ mem_singleton_self e :
    e ∈ (P.black l.1).filter (P.node (.inr l) ∈ ·))
  obtain ⟨h1, h2⟩ := mem_sdiff.1 (P.black_subset _ hew)
  exact ⟨e, hew, hpe, P.sided.exists_of_side h1 h2 σ⟩

/-- A point of a given side: a triangle there at the leg of the point in its face. -/
noncomputable def tri (σ : Bool) : M.TopPoint → Finset α
  | .inl p => (exists_leg_white P p σ).choose_spec.2.2.choose
  | .inr l => (exists_leg_black P l σ).choose_spec.2.2.choose

/-- The triangle of a face item is at its leg in the white face. -/
theorem tri_white (σ : Bool) (p : M.FaceItem) : ∃ e ∈ P.white (M.faceCorner p),
    P.node (.inl p) ∈ e ∧ P.tri σ (.inl p) ∈ P.triangles ∧ e ⊆ P.tri σ (.inl p) ∧
      P.side (P.tri σ (.inl p)) = σ := by
  have h := (exists_leg_white P p σ).choose_spec
  exact ⟨_, h.1, h.2.1, h.2.2.choose_spec⟩

/-- The triangle of a letter is at its leg in the black face. -/
theorem tri_black (σ : Bool) (l : M.Letter) : ∃ e ∈ P.black l.1,
    P.node (.inr l) ∈ e ∧ P.tri σ (.inr l) ∈ P.triangles ∧ e ⊆ P.tri σ (.inr l) ∧
      P.side (P.tri σ (.inr l)) = σ := by
  have h := (exists_leg_black P l σ).choose_spec
  exact ⟨_, h.1, h.2.1, h.2.2.choose_spec⟩

include P in
/-- The triangle of a point contains its vertex and is on the given side. -/
theorem tri_spec (σ : Bool) (a : M.TopPoint) :
    P.tri σ a ∈ P.triangles ∧ P.node a ∈ P.tri σ a ∧ P.side (P.tri σ a) = σ := by
  rcases a with p | l
  · obtain ⟨e, -, hpe, ht, het, hσ⟩ := P.tri_white σ p
    exact ⟨ht, het hpe, hσ⟩
  · obtain ⟨e, -, hpe, ht, het, hσ⟩ := P.tri_black σ l
    exact ⟨ht, het hpe, hσ⟩

include P in
/-- Along the path of a white face the triangle of a point reaches those on its side. -/
theorem joined_white (σ : Bool) (p : M.FaceItem) {k : C × Bool}
    (hk : Relation.EqvGen (fun a b => F.whiteNext a = b) (M.faceCorner p) k) {y : α}
    (hy : Relation.ReflTransGen (EdgeLinked (P.white k)) (P.node (.inl p)) y) {f t : Finset α}
    (hf : f ∈ P.white k) (hyf : y ∈ f) (ht : t ∈ P.triangles) (hft : f ⊆ t)
    (htσ : P.side t = σ) : P.Joined (P.tri σ (.inl p)) t := by
  obtain ⟨e, he, hpe, hs, hes, hsσ⟩ := P.tri_white σ p
  rw [P.white_eq hk] at he
  refine P.joined_of_joined (P.sided.joined_along
    (linked_run_subset (fun d hd => (mem_sdiff.1 (P.white_subset k hd)).1) (P.white_le k)
      (fun x hx => P.two_valent k x (.inl hx)) he hpe hy hf hyf)
    (mem_sdiff.1 (P.white_subset k he)).1 hs hes ht hft (hsσ.trans htσ.symm))

include P in
/-- The leg of a point of a black face reaches it: from above the hole item itself, from below
its other side. -/
theorem joined_hole_leg (σ : Bool) (p : M.HoleItem) : ∃ e ∈ P.black (M.holeCorner p),
    P.node (M.holeTop p) ∈ e ∧ ∃ t ∈ P.triangles, e ⊆ t ∧ P.side t = σ ∧
      P.Joined (P.tri σ (if σ then M.holeTop p else M.holeBottom p)) t := by
  rcases p with l | v
  · obtain ⟨e, he, hle, ht, het, hσ⟩ := P.tri_black σ l
    refine ⟨e, he, hle, _, ht, het, hσ, ?_⟩
    cases σ <;> exact .refl
  · cases σ
    · obtain ⟨e, he, f, hf, hve, hvf, s, hs, t, ht, hes, hft, hsσ, htσ, hst⟩ :=
        P.fan_bottom (M.eventFlip v)
      have hf' : f ∈ P.black v.1 := by simpa [eventFlip] using hf
      refine ⟨f, hf', by simpa [holeTop, P.node_flip] using hvf, t, ht, hft, htσ, ?_⟩
      exact (P.joined_white false (.inr (M.eventFlip v)) (.refl _) .refl he hve hs hes hsσ).trans
        (P.joined_of_joined hst)
    · obtain ⟨e, he, f, hf, hve, hvf, s, hs, t, ht, hes, hft, hsσ, htσ, hst⟩ := P.fan_top v
      refine ⟨f, hf, hvf, t, ht, hft, htσ, ?_⟩
      exact (P.joined_white true (.inr v) (.refl _) .refl he hve hs hes hsσ).trans
        (P.joined_of_joined hst)

include P in
/-- Along the path of a black face the triangle of a point reaches those on its side. -/
theorem joined_black (σ : Bool) (p : M.HoleItem) {k : C × Bool}
    (hk : Relation.EqvGen (fun a b => F.under a = b) (M.holeCorner p) k) {y : α}
    (hy : Relation.ReflTransGen (EdgeLinked (P.black k)) (P.node (M.holeTop p)) y) {f t : Finset α}
    (hf : f ∈ P.black k) (hyf : y ∈ f) (ht : t ∈ P.triangles) (hft : f ⊆ t)
    (htσ : P.side t = σ) :
    P.Joined (P.tri σ (if σ then M.holeTop p else M.holeBottom p)) t := by
  obtain ⟨e, he, hpe, s, hs, hes, hsσ, hjs⟩ := P.joined_hole_leg σ p
  rw [P.black_eq hk] at he
  refine hjs.trans (P.joined_of_joined (P.sided.joined_along
    (linked_run_subset (fun d hd => (mem_sdiff.1 (P.black_subset k hd)).1) (P.black_le k)
      (fun x hx => P.two_valent k x (.inr hx)) he hpe hy hf hyf)
    (mem_sdiff.1 (P.black_subset k he)).1 hs hes ht hft (hsσ.trans htσ.symm)))

/-- Without bands the links of the upper sphere run between points of the link. -/
theorem notEvent_of_topLink (hband : ∀ c, ¬ M.band c = true) {a b : M.TopPoint}
    (h : M.TopLink (.inl a) (.inl b)) :
    (∀ v, a ≠ .inl (.inr v)) ∧ ∀ v, b ≠ .inl (.inr v) := by
  constructor <;> intro v hv <;> subst hv <;>
    generalize hA : (Sum.inl _ : M.Point) = A at h <;>
    generalize hB : (Sum.inl _ : M.Point) = B at h <;>
    cases h <;> revert hA hB <;>
    simp [listPoint, firstPoint, hband] <;> split_ifs <;> simp

/-- Without bands the links of the lower sphere run between points of the link. -/
theorem notEvent_of_bottomLink (hband : ∀ c, ¬ M.band c = true) {a b : M.TopPoint}
    (h : M.BottomLink (.inl a) (.inl b)) :
    (∀ v, a ≠ .inl (.inr v)) ∧ ∀ v, b ≠ .inl (.inr v) := by
  constructor <;> intro v hv <;> subst hv <;>
    generalize hA : (Sum.inl _ : M.Point) = A at h <;>
    generalize hB : (Sum.inl _ : M.Point) = B at h <;>
    cases h <;> revert hA hB <;>
    simp [listPoint, lastPoint, hband] <;> split_ifs <;> simp

include P in
/-- A run between two points of the link joins their triangles of the side it carries. -/
theorem joined_run (σ : Bool) {a b : M.TopPoint} (ha : ∀ v, a ≠ .inl (.inr v))
    (hb : ∀ v, b ≠ .inl (.inr v)) {e f : Finset α} (hae : P.node a ∈ e) (hbf : P.node b ∈ f)
    (hef : Run P.graph e f) (he : e ∈ P.graph) {s : Finset α} (hs : s ∈ P.triangles)
    (hes : e ⊆ s) (hsσ : P.side s = σ) : P.Joined (P.tri σ a) (P.tri σ b) := by
  have hf : f ∈ P.graph := by
    rcases hef.cases_tail with rfl | ⟨c, -, x, -, -, -, hc⟩
    · exact he
    · exact hc
  obtain ⟨t, ht, hft, hts⟩ := P.sided.exists_of_run (hef.symm he) hf hs hes
  obtain ⟨hA, haA, hAσ⟩ := P.tri_spec σ a
  obtain ⟨hB, hbB, hBσ⟩ := P.tri_spec σ b
  exact ((P.joined_at_node ha he hae hA hs haA (hes hae) (hAσ.trans hsσ.symm)).trans
    (P.joined_of_joined (P.sided.joined_along hef he hs hes ht hft hts.symm))).trans
    (P.joined_at_node hb hf hbf ht hB (hft hbf) hbB
      (hts.trans (hsσ.trans hBσ.symm)))

include P in
/-- From each vertex of a part in a face the end of a path is reached in it. -/
theorem exists_end_linked {K : Finset (Finset α)} (hK : K ⊆ P.part \ boundary P.triangles)
    (hle : ∀ x, (K.filter (x ∈ ·)).card ≤ 2)
    (h2 : ∀ x, (K.filter (x ∈ ·)).card = 2 → (P.graph.filter (x ∈ ·)).card ≤ 2)
    {d : Finset α} (hd : d ∈ K) {y : α} (hy : y ∈ d) :
    ∃ z, (K.filter (z ∈ ·)).card = 1 ∧ Relation.ReflTransGen (EdgeLinked K) y z := by
  obtain ⟨b, hb, hyb⟩ := P.hangs y (mem_vertices.2 ⟨d, (mem_sdiff.1 (hK hd)).1, hy⟩)
  induction hyb using Relation.ReflTransGen.head_induction_on generalizing d with
  | refl =>
    refine ⟨b, ?_, .refl⟩
    have h1 : 1 ≤ (K.filter (b ∈ ·)).card := card_pos.2 ⟨d, mem_filter.2 ⟨hd, hy⟩⟩
    by_contra hne
    have hK2 : (K.filter (b ∈ ·)).card = 2 := by have := hle b; omega
    have hG := h2 b hK2
    have hB := two_le_card_boundary_at P.sided.card_eq P.sided.degree_le hb
    have hsub : (K.filter (b ∈ ·)) ∪ (boundary P.triangles).filter (b ∈ ·) ⊆
        P.graph.filter (b ∈ ·) := union_subset
      (fun x hx => mem_filter.2 ⟨P.part_subset (mem_sdiff.1 (hK (mem_filter.1 hx).1)).1,
        (mem_filter.1 hx).2⟩)
      (fun x hx => mem_filter.2 ⟨P.sided.boundary_subset (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩)
    have hdis : Disjoint (K.filter (b ∈ ·)) ((boundary P.triangles).filter (b ∈ ·)) :=
      disjoint_left.2 fun x hx hx' =>
        (mem_sdiff.1 (hK (mem_filter.1 hx).1)).2 (mem_filter.1 hx').1
    have := card_le_card hsub
    rw [card_union_of_disjoint hdis] at this
    omega
  | @head u w huw hwb ih =>
    have h1 : 1 ≤ (K.filter (u ∈ ·)).card := card_pos.2 ⟨d, mem_filter.2 ⟨hd, hy⟩⟩
    by_cases hne : (K.filter (u ∈ ·)).card = 1
    · exact ⟨u, hne, .refl⟩
    have hK2 : (K.filter (u ∈ ·)).card = 2 := by have := hle u; omega
    obtain ⟨d', hd', hud', hwd'⟩ := huw
    have heq : K.filter (u ∈ ·) = P.graph.filter (u ∈ ·) := eq_of_subset_of_card_le
      (fun x hx => mem_filter.2 ⟨P.part_subset (mem_sdiff.1 (hK (mem_filter.1 hx).1)).1,
        (mem_filter.1 hx).2⟩) (by rw [hK2]; exact h2 u hK2)
    have hd'K : d' ∈ K :=
      (mem_filter.1 (heq.symm ▸ mem_filter.2 ⟨P.part_subset hd', hud'⟩ :
        d' ∈ K.filter (u ∈ ·))).1
    obtain ⟨z, hz, hwz⟩ := ih hd'K hwd'
    exact ⟨z, hz, .head ⟨d', hd'K, hud', hwd'⟩ hwz⟩

include P in
/-- Every triangle at an edge of the part is joined to the triangle of a point on its side. -/
theorem exists_point_joined {d t : Finset α} (hd : d ∈ P.part) (ht : t ∈ P.triangles)
    (hdt : d ⊆ t) : ∃ a, P.Joined (P.tri (P.side t) a) t := by
  have hdG := P.part_subset hd
  rcases (P.mem_part d).1 hd with hb | ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨a, e, hae, hna, heb, hed⟩ := P.boundary_run d hb
    have heG := P.sided.boundary_subset heb
    obtain ⟨s, hs, hes, hst⟩ := P.sided.exists_of_run hed heG ht hdt
    obtain ⟨hA, haA, hAσ⟩ := P.tri_spec (P.side t) a
    exact ⟨a, (P.joined_at_node hna heG hae hA hs haA (hes hae) (hAσ.trans hst.symm)).trans
      (P.joined_of_joined (P.sided.joined_along hed heG hs hes ht hdt hst))⟩
  · obtain ⟨y, hy⟩ : d.Nonempty := card_pos.1 (by rw [P.card_eq_two hdG]; norm_num)
    obtain ⟨z, hz, hyz⟩ := P.exists_end_linked (K := P.white k) (fun x hx => mem_sdiff.2
      ⟨(P.mem_part x).2 (.inr (.inl ⟨k, hx⟩)), (mem_sdiff.1 (P.white_subset k hx)).2⟩)
      (P.white_le k) (fun x hx => P.two_valent k x (.inl hx)) hk hy
    obtain ⟨p, hp, rfl⟩ := (P.white_ends k z).1 hz
    exact ⟨.inl p, P.joined_white _ p hp (reflTransGen_edgeLinked_symm hyz) hk hy ht hdt rfl⟩
  · obtain ⟨y, hy⟩ : d.Nonempty := card_pos.1 (by rw [P.card_eq_two hdG]; norm_num)
    obtain ⟨z, hz, hyz⟩ := P.exists_end_linked (K := P.black k) (fun x hx => mem_sdiff.2
      ⟨(P.mem_part x).2 (.inr (.inr ⟨k, hx⟩)), (mem_sdiff.1 (P.black_subset k hx)).2⟩)
      (P.black_le k) (fun x hx => P.two_valent k x (.inr hx)) hk hy
    obtain ⟨p, hp, rfl⟩ := (P.black_ends k z).1 hz
    exact ⟨_, P.joined_black _ p hp (reflTransGen_edgeLinked_symm hyz) hk hy ht hdt rfl⟩

include P in
/-- Twice the Euler characteristic of the part is less the number of its points in the upper
sphere. -/
theorem two_mul_card_sub [Finite C] :
    2 * (((vertices P.part).card : ℤ) - P.part.card) = -(Nat.card M.TopPoint : ℤ) := by
  classical
  have := Fintype.ofFinite M.TopPoint
  rw [two_mul_card_vertices_sub_card fun e he => P.card_eq_two (P.part_subset he),
    Nat.card_eq_fintype_card, ← card_univ]
  have hnode : ∀ a, P.node a ∈ vertices P.part := by
    rintro (p | l)
    · obtain ⟨e, he, hpe, -⟩ := P.tri_white true p
      exact mem_vertices.2 ⟨e, (P.mem_part e).2 (.inr (.inl ⟨_, he⟩)), hpe⟩
    · obtain ⟨e, he, hpe, -⟩ := P.tri_black true l
      exact mem_vertices.2 ⟨e, (P.mem_part e).2 (.inr (.inr ⟨_, he⟩)), hpe⟩
  rw [card_eq_sum_card_fiberwise (f := P.node) (t := vertices P.part) fun a _ => hnode a,
    Nat.cast_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun v hv => ?_
  have hdeg : P.part.filter (v ∈ ·) = P.graph.filter (v ∈ ·) := by
    ext e
    simp only [mem_filter]
    exact ⟨fun h => ⟨P.part_subset h.1, h.2⟩, fun h => ⟨P.closed v hv e h.1 h.2, h.2⟩⟩
  rw [hdeg]
  by_cases hv' : ∃ a, P.node a = v
  · obtain ⟨a, rfl⟩ := hv'
    rcases a with (p | x) | l
    · rw [P.card_at_endpoint, show (univ.filter fun b => P.node b = P.node (.inl (.inl p))) =
        {.inl (.inl p)} from ?_]
      · simp
      · ext b
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
        rcases P.eq_or_flip_of_node_eq _ _ h with h | ⟨w, -, h⟩
        · exact h
        · simp at h
    · rw [P.card_at_event, show (univ.filter fun b => P.node b = P.node (.inl (.inr x))) =
        {.inl (.inr x), .inl (.inr (M.eventFlip x))} from ?_,
        card_pair (by simp [eventFlip, Sigma.ext_iff, Prod.ext_iff])]
      · norm_num
      · ext b
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        refine ⟨fun h => ?_, ?_⟩
        · rcases P.eq_or_flip_of_node_eq _ _ h with h | ⟨w, hb, hx⟩
          · exact .inl h
          · obtain rfl : x = M.eventFlip w := by simpa using hx
            exact .inr (hb.trans (congrArg (fun z => Sum.inl (Sum.inr z))
              (Sigma.ext (by simp [eventFlip]) (by simp [eventFlip]))))
        · rintro (rfl | rfl)
          · rfl
          · exact P.node_flip x
    · rw [P.card_at_letter, show (univ.filter fun b => P.node b = P.node (.inr l)) =
        {.inr l} from ?_]
      · simp
      · ext b
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
        rcases P.eq_or_flip_of_node_eq _ _ h with h | ⟨w, -, h⟩
        · exact h
        · simp at h
  · push Not at hv'
    rw [P.card_at_other v hv hv', filter_false_of_mem fun a _ => hv' a]
    simp

end Canon.Flyping.Marks.Position

namespace Canon.Flyping.State

open TriangleSurface Finset

variable {C : Type*} {F : Frame C} {α : Type*} [DecidableEq α]

/-- **The excess of the state of a surface in position.** If the chords of a state follow the
paths of a surface in position with its marks, then the Euler characteristic of the surface plus
`k`, for `2k` at most the number of endpoints, is at most the excess plus the number of
components. -/
theorem eulerChar_add_le_excess_of_position [Finite C] (S : State F)
    (P : S.toMarks.Position α)
    (hface : ∀ p, Relation.ReflTransGen (EdgeLinked (P.white (S.faceCorner p)))
      (P.node (.inl p)) (P.node (.inl (S.faceMate p))))
    (hhole : ∀ p, Relation.ReflTransGen (EdgeLinked (P.black (S.holeCorner p)))
      (P.node (S.holeTop p)) (P.node (S.holeTop (S.holeMate p))))
    {k : ℕ} (hk : 2 * k ≤ Nat.card S.Endpoint) :
    eulerChar P.triangles + k ≤ S.excess + S.numComponents := by
  classical
  have band : ∀ c, ¬ S.band c = true := fun c => by simp [P.band_eq c]
  let botTri : S.Point → Finset α := Sum.elim (P.tri false) fun b => absurd b.2 (band b.1.1)
  have chord : ∀ σ p, P.Joined (P.tri σ (.inl p)) (P.tri σ (.inl (S.faceMate p))) := by
    intro σ p
    obtain ⟨e, he, hqe, ht, het, hσ⟩ := P.tri_white σ (S.faceMate p)
    rw [← P.white_eq (S.faceMate_same p)] at he
    exact P.joined_white σ p (.refl _) (hface p) he hqe ht het hσ
  have hole : ∀ σ p, P.Joined (P.tri σ (if σ then S.holeTop p else S.holeBottom p))
      (P.tri σ (if σ then S.holeTop (S.holeMate p) else S.holeBottom (S.holeMate p))) := by
    intro σ p
    obtain ⟨e, he, hqe, t, ht, het, hσ, hjt⟩ := P.joined_hole_leg σ (S.holeMate p)
    rw [← P.black_eq (S.holeMate_same p)] at he
    exact (P.joined_black σ p (.refl _) (hhole p) he hqe ht het hσ).trans (P.joined_symm hjt)
  refine S.eulerChar_add_le_excess P.sided.card_eq P.sided.degree_le P.connected
    (fun e he => P.sided.subset_edges (P.part_subset he))
    (let ⟨e, he⟩ := P.boundary_nonempty; ⟨e, (P.mem_part e).2 (.inl he)⟩)
    (P.tri true) botTri ?_ ?_ ?_ ?_
  · intro a b hab
    rcases hab with ⟨p, ha, hb⟩ | hab | ⟨p, ha, hb⟩
    · cases Sum.inl_injective ha
      cases Sum.inl_injective hb
      exact chord true p
    · obtain ⟨e, f, hae, hbf, hef, he, s, hs, hes, hsσ⟩ := P.top_run a b hab
      obtain ⟨hna, hnb⟩ := Marks.Position.notEvent_of_topLink band hab
      exact P.joined_run true hna hnb hae hbf hef he hs hes hsσ
    · cases Sum.inl_injective ha
      cases Sum.inl_injective hb
      exact hole true p
  · rintro (a | a) (b | b) hab
    · rcases hab with ⟨p, ha, hb⟩ | hab | ⟨p, ha, hb⟩
      · cases Sum.inl_injective ha
        cases Sum.inl_injective hb
        exact chord false p
      · obtain ⟨e, f, hae, hbf, hef, he, s, hs, hes, hsσ⟩ := P.bottom_run a b hab
        obtain ⟨hna, hnb⟩ := Marks.Position.notEvent_of_bottomLink band hab
        exact P.joined_run false hna hnb hae hbf hef he hs hes hsσ
      · cases Sum.inl_injective ha
        cases Sum.inl_injective hb
        exact hole false p
    · exact absurd b.2 (band b.1.1)
    all_goals exact absurd a.2 (band a.1.1)
  · intro t ht
    obtain ⟨d, hd, u, hu, hdu, hut⟩ : ∃ d ∈ P.part, ∃ u ∈ P.triangles, d ⊆ u ∧ P.Joined u t := by
      obtain ⟨d, hd⟩ := P.boundary_nonempty
      obtain ⟨u, hu, hdu⟩ := (mem_edges.1 (boundary_subset_edges hd)).2
      have hconn := P.connected.2 u hu t ht
      clear ht
      induction hconn with
      | refl => exact ⟨d, (P.mem_part d).2 (.inl hd), u, hu, hdu, .refl⟩
      | @tail x y _ hxy ih =>
        obtain ⟨hx, hy, e, he, -, hex, hey⟩ := hxy
        by_cases heP : e ∈ P.part
        · exact ⟨e, heP, y, hy, hey, .refl⟩
        · obtain ⟨d, hd, w, hw, hdw, hwx⟩ := ih
          exact ⟨d, hd, w, hw, hdw, hwx.tail ⟨hx, hy, e, he, heP, hex, hey⟩⟩
    obtain ⟨a, ha⟩ := P.exists_point_joined hd hu hdu
    cases hσ : P.side u
    · rw [hσ] at ha
      exact .inr ⟨.inl a, ha.trans hut⟩
    · rw [hσ] at ha
      exact .inl ⟨a, ha.trans hut⟩
  · have h := P.two_mul_card_sub
    simp only [Nat.card_sum] at h ⊢
    push_cast at h ⊢
    omega

/-- **The state of a surface in position hangs on the link**, so it has one component. -/
theorem numComponents_eq_one_of_position (hF : F.IsReduced) (S : State F)
    (P : S.toMarks.Position α)
    (hface : ∀ p, Relation.ReflTransGen (EdgeLinked (P.white (S.faceCorner p)))
      (P.node (.inl p)) (P.node (.inl (S.faceMate p))))
    (hhole : ∀ p, Relation.ReflTransGen (EdgeLinked (P.black (S.holeCorner p)))
      (P.node (S.holeTop p)) (P.node (S.holeTop (S.holeMate p)))) :
    S.numComponents = 1 := by
  classical
  let R : S.TopPoint → Prop := fun a => S.ReachesLink (.inl a)
  have hstep : ∀ {a b : S.TopPoint}, S.AnyStep (.inl a) (.inl b) → R a → R b :=
    fun h ⟨c, hc, hac⟩ => ⟨c, hc, .trans _ _ _ (.symm _ _ (.rel _ _ h)) hac⟩
  have hnode : ∀ {a b}, P.node a = P.node b → R a → R b := fun {a b} h ha => by
    rcases P.eq_or_flip_of_node_eq a b h with rfl | ⟨v, rfl, rfl⟩
    · exact ha
    · exact hstep (.inr (.inr ⟨v, rfl, rfl⟩)) ha
  -- a point at the boundary hangs on the link
  have hbd : ∀ {a}, P.node a ∈ vertices (boundary P.triangles) → R a := fun {a} ha => by
    refine ⟨.inl a, ?_, .refl _⟩
    rcases a with (p | v) | l
    · trivial
    · exact absurd ha (P.event_notMem_boundary v)
    · trivial
  let IsFace : Finset (Finset α) → Prop := fun K =>
    (∃ k, K = P.white k) ∨ ∃ k, K = P.black k
  have hsub : ∀ {K}, IsFace K → K ⊆ P.part \ boundary P.triangles := by
    rintro K (⟨k, rfl⟩ | ⟨k, rfl⟩) x hx
    · exact mem_sdiff.2 ⟨(P.mem_part x).2 (.inr (.inl ⟨k, hx⟩)),
        (mem_sdiff.1 (P.white_subset k hx)).2⟩
    · exact mem_sdiff.2 ⟨(P.mem_part x).2 (.inr (.inr ⟨k, hx⟩)),
        (mem_sdiff.1 (P.black_subset k hx)).2⟩
  have hle : ∀ {K}, IsFace K → ∀ x, (K.filter (x ∈ ·)).card ≤ 2 := by
    rintro K (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [P.white_le k, P.black_le k]
  have h2v : ∀ {K}, IsFace K → ∀ x, (K.filter (x ∈ ·)).card = 2 →
      (P.graph.filter (x ∈ ·)).card ≤ 2 := by
    rintro K (⟨k, rfl⟩ | ⟨k, rfl⟩) x hx
    exacts [P.two_valent k x (.inl hx), P.two_valent k x (.inr hx)]
  have hends : ∀ {K}, IsFace K → ∀ {z}, (K.filter (z ∈ ·)).card = 1 → ∃ a, P.node a = z := by
    rintro K (⟨k, rfl⟩ | ⟨k, rfl⟩) z hz
    · obtain ⟨p, -, hp⟩ := (P.white_ends k z).1 hz
      exact ⟨_, hp⟩
    · obtain ⟨p, -, hp⟩ := (P.black_ends k z).1 hz
      exact ⟨_, hp⟩
  -- the two ends of a path in a face hang together
  have hmove : ∀ {K}, IsFace K → ∀ {a c : S.TopPoint}, (K.filter (P.node a ∈ ·)).card = 1 →
      (K.filter (P.node c ∈ ·)).card = 1 →
      Relation.ReflTransGen (EdgeLinked K) (P.node a) (P.node c) → R a → R c := by
    intro K hK a c ha hc hac hR
    have h2 : ∀ e ∈ K, e.card = 2 := fun e he =>
      P.card_eq_two (P.part_subset (mem_sdiff.1 (hsub hK he)).1)
    by_cases hca : P.node c = P.node a
    · exact hnode hca.symm hR
    have huniq := existsUnique_other_end h2 (hle hK) ha
    rcases hK with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨p, hp, hpa⟩ := (P.white_ends k _).1 ha
      refine hnode (huniq.unique ⟨fun h => ?_, (P.white_ends k _).2
          ⟨S.faceMate p, .trans _ _ _ (.symm _ _ (S.faceMate_same p)) hp, rfl⟩, ?_⟩
          ⟨hca, hc, hac⟩) (hstep (.inl (.inl ⟨p, rfl, rfl⟩)) (hnode hpa.symm hR))
      · rw [← hpa] at h
        rcases P.eq_or_flip_of_node_eq _ _ h with h | ⟨v, h, h'⟩
        · exact S.faceMate_ne p (Sum.inl_injective h)
        · have hsame := S.faceMate_same p
          rw [Sum.inl_injective h, Sum.inl_injective h'] at hsame
          exact (hF v.1).2 (.symm _ _ hsame)
      · rw [← hpa, ← P.white_eq hp]
        exact hface p
    · obtain ⟨p, hp, hpa⟩ := (P.black_ends k _).1 ha
      refine hnode (huniq.unique ⟨fun h => ?_, (P.black_ends k _).2
          ⟨S.holeMate p, .trans _ _ _ (.symm _ _ (S.holeMate_same p)) hp, rfl⟩, ?_⟩
          ⟨hca, hc, hac⟩) (hstep (.inl (.inr (.inr ⟨p, rfl, rfl⟩))) (hnode hpa.symm hR))
      · rw [← hpa] at h
        have hsame := S.holeMate_same p
        have hne := S.holeMate_ne p
        rcases P.eq_or_flip_of_node_eq _ _ h with h | ⟨v, h, h'⟩
        · exact hne (S.holeTop_injective h)
        · rw [Marks.eq_of_holeTop_eq h, Marks.eq_of_holeTop_eq h'] at hsame
          exact (hF v.1).1 (.symm _ _ hsame)
      · rw [← hpa, ← P.black_eq hp]
        exact hhole p
  -- along the way to the boundary
  let Good : α → Prop := fun y => ∀ K, IsFace K → (∃ d ∈ K, y ∈ d) →
    ∀ z, Relation.ReflTransGen (EdgeLinked K) y z → (K.filter (z ∈ ·)).card = 1 →
      ∀ c, P.node c = z → R c
  have good : ∀ y b, b ∈ vertices (boundary P.triangles) →
      Relation.ReflTransGen (EdgeLinked P.part) y b → Good y := by
    intro y b hb hyb
    induction hyb using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro K hK ⟨d, hd, hbd'⟩ z hbz hz c hc
      subst hc
      have h1 : 1 ≤ (K.filter (b ∈ ·)).card := card_pos.2 ⟨d, mem_filter.2 ⟨hd, hbd'⟩⟩
      have hK1 : (K.filter (b ∈ ·)).card = 1 := by
        by_contra hne
        have hK2 : (K.filter (b ∈ ·)).card = 2 := by have := hle hK b; omega
        have hG := h2v hK b hK2
        have hB := two_le_card_boundary_at P.sided.card_eq P.sided.degree_le hb
        have hdis : Disjoint (K.filter (b ∈ ·)) ((boundary P.triangles).filter (b ∈ ·)) :=
          disjoint_left.2 fun x hx hx' =>
            (mem_sdiff.1 (hsub hK (mem_filter.1 hx).1)).2 (mem_filter.1 hx').1
        have := card_le_card (union_subset
          (fun x hx => mem_filter.2 ⟨P.part_subset (mem_sdiff.1 (hsub hK (mem_filter.1 hx).1)).1,
            (mem_filter.1 hx).2⟩ : K.filter (b ∈ ·) ⊆ P.graph.filter (b ∈ ·))
          (fun x hx => mem_filter.2 ⟨P.sided.boundary_subset (mem_filter.1 hx).1,
            (mem_filter.1 hx).2⟩ :
            (boundary P.triangles).filter (b ∈ ·) ⊆ P.graph.filter (b ∈ ·)))
        rw [card_union_of_disjoint hdis] at this
        omega
      obtain ⟨a, rfl⟩ := hends hK hK1
      exact hmove hK hK1 hz hbz (hbd hb)
    | @head u w huw hwb ih =>
      intro K hK ⟨d, hd, hud⟩ z huz hz c hc
      subst hc
      have h1 : 1 ≤ (K.filter (u ∈ ·)).card := card_pos.2 ⟨d, mem_filter.2 ⟨hd, hud⟩⟩
      obtain ⟨d', hd', hud', hwd'⟩ := huw
      by_cases hK1 : (K.filter (u ∈ ·)).card = 1
      · obtain ⟨a, rfl⟩ := hends hK hK1
        refine hmove hK hK1 hz huz ?_
        rcases (P.mem_part d').1 hd' with hb' | hd''
        · exact hbd (mem_vertices.2 ⟨d', hb', hud'⟩)
        obtain ⟨K', hK', hd'K⟩ : ∃ K', IsFace K' ∧ d' ∈ K' := by
          rcases hd'' with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨_, .inl ⟨k, rfl⟩, hk⟩
          · exact ⟨_, .inr ⟨k, rfl⟩, hk⟩
        have h3 : 3 ≤ (P.graph.filter (P.node a ∈ ·)).card := by
          rcases a with (p | v) | l
          · exact (P.card_at_endpoint p).ge
          · rw [P.card_at_event v]; omega
          · exact (P.card_at_letter l).ge
        have h1' : 1 ≤ (K'.filter (P.node a ∈ ·)).card :=
          card_pos.2 ⟨d', mem_filter.2 ⟨hd'K, hud'⟩⟩
        have hK'1 : (K'.filter (P.node a ∈ ·)).card = 1 := by
          have := hle hK' (P.node a)
          by_contra hne
          have := h2v hK' (P.node a) (by omega)
          omega
        exact ih K' hK' ⟨d', hd'K, hwd'⟩ _ (.single ⟨d', hd'K, hwd', hud'⟩) hK'1 a rfl
      · have hK2 : (K.filter (u ∈ ·)).card = 2 := by have := hle hK u; omega
        have heq : K.filter (u ∈ ·) = P.graph.filter (u ∈ ·) := eq_of_subset_of_card_le
          (fun x hx => mem_filter.2 ⟨P.part_subset (mem_sdiff.1 (hsub hK (mem_filter.1 hx).1)).1,
            (mem_filter.1 hx).2⟩) (by rw [hK2]; exact h2v hK u hK2)
        have hd'K : d' ∈ K :=
          (mem_filter.1 (heq.symm ▸ mem_filter.2 ⟨P.part_subset hd', hud'⟩ :
            d' ∈ K.filter (u ∈ ·))).1
        exact ih K hK ⟨d', hd'K, hwd'⟩ _ (.head ⟨d', hd'K, hwd', hud'⟩ huz) hz c rfl
  have hall : ∀ a, S.ReachesLink a := by
    rintro (a | b)
    · obtain ⟨K, hK, e, he, hae, h1⟩ : ∃ K, IsFace K ∧
          ∃ e ∈ K, P.node a ∈ e ∧ (K.filter (P.node a ∈ ·)).card = 1 := by
        rcases a with p | l
        · obtain ⟨e, he, hpe, -⟩ := P.tri_white true p
          exact ⟨_, .inl ⟨_, rfl⟩, e, he, hpe, (P.white_ends _ _).2 ⟨p, .refl _, rfl⟩⟩
        · obtain ⟨e, he, hpe, -⟩ := P.tri_black true l
          exact ⟨_, .inr ⟨_, rfl⟩, e, he, hpe, (P.black_ends _ _).2 ⟨.inl l, .refl _, rfl⟩⟩
      obtain ⟨b, hb, hab⟩ := P.hangs _
        (mem_vertices.2 ⟨e, (mem_sdiff.1 (hsub hK he)).1, hae⟩)
      exact good _ b hb hab K hK ⟨e, he, hae⟩ _ .refl h1 a rfl
    · exact ⟨.inr b, trivial, .refl _⟩
  have hne : Nonempty S.Point := by
    obtain ⟨d, hd⟩ := P.boundary_nonempty
    obtain ⟨a, -⟩ := P.boundary_run d hd
    exact ⟨.inl a⟩
  have h1 : classCount (fun a b => S.AnyStep a b ∨ (S.ReachesLink a ∧ S.ReachesLink b)) = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, hne.map (Quotient.mk _)⟩
    induction x using Quotient.ind with
    | _ x =>
      induction y using Quotient.ind with
      | _ y => exact Quotient.sound (Relation.EqvGen.rel _ _ (.inr ⟨hall x, hall y⟩))
  rw [numComponents, h1]

end Canon.Flyping.State
