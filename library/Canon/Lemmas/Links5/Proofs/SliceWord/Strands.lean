import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingWord

/-!
# The strands of a polygonal ribbon graph

A polygonal ribbon graph without horizontal segments is cut at its lowest and highest points and at
its coupons into strands that run upwards. They are the strands of a chart.

## Main definitions

* `Links5.SliceWord.IsStrandChart`: the strands of a chart are those of a layout.

## Main statements

* `Links5.SliceWord.exists_isStrandChart`: a layout without horizontal segments has such a chart.
-/

noncomputable section

open Set Relation

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon} {L : Layout S}

variable (L) in
/-- The second segment goes on upwards from the vertex where the first one ends. -/
def Next (k k' : Fin S.numSegments) : Prop :=
  ∃ v, L.highNode k = .inl v ∧ L.lowNode k' = .inl v

/-- Two ends of segments at one vertex are one, or the two different ones. -/
theorem eq_of_node {k k' : Fin S.numSegments} {b b' : Bool} {v : Fin S.numVertices}
    (h : S.node k b = .inl v) (h' : S.node k' b' = .inl v) (hb : b = b') : k = k' := by
  subst hb
  exact ((S.node_eq_inl_iff).1 h).symm.trans ((S.node_eq_inl_iff).1 h')

variable (hs : L.HasSlopes)
include hs

/-- The two nodes of a segment are at its two ends. -/
theorem low_ne_high (k : Fin S.numSegments) :
    decide (L.dir k 1 < 0) = !decide (0 < L.dir k 1) := by
  rcases (hs k).lt_or_gt with h | h <;> simp [h, h.not_gt]

/-- A segment goes on in at most one segment. -/
theorem Next.right_unique : Relator.RightUnique (Next L) := by
  rintro k k' k'' ⟨v, h, h'⟩ ⟨w, h₁, h''⟩
  obtain rfl : v = w := Sum.inl_injective (h.symm.trans h₁)
  refine eq_of_node h' h'' ?_
  by_contra hne
  have e : ∀ {k' : Fin S.numSegments}, L.lowNode k' = .inl v →
      decide (L.dir k' 1 < 0) = decide (0 < L.dir k 1) → False := fun {k'} h' e => by
    obtain rfl := eq_of_node h' h e
    have := L.pos_lowNode_lt_highNode (hs k')
    rw [h, h'] at this
    exact this.false
  cases h0 : decide (0 < L.dir k 1) <;> rw [h0] at e <;>
    exact hne ((Bool.eq_not_of_ne fun h => e h' h).trans (Bool.eq_not_of_ne fun h => e h'' h).symm)

/-- At most one segment goes on in a given one. -/
theorem Next.left_unique : Relator.LeftUnique (Next L) := by
  rintro k k'' k' ⟨v, h, h'⟩ ⟨w, h'', h₁⟩
  obtain rfl : v = w := Sum.inl_injective (h'.symm.trans h₁)
  refine eq_of_node h h'' ?_
  by_contra hne
  have e : ∀ {k : Fin S.numSegments}, L.highNode k = .inl v →
      decide (0 < L.dir k 1) = decide (L.dir k' 1 < 0) → False := fun {k} h e => by
    obtain rfl := eq_of_node h h' e
    have := L.pos_lowNode_lt_highNode (hs k)
    rw [h, h'] at this
    exact this.false
  cases h0 : decide (L.dir k' 1 < 0) <;> rw [h0] at e <;>
    exact hne ((Bool.eq_not_of_ne fun h' => e h h').trans
      (Bool.eq_not_of_ne fun h' => e h'' h').symm)

/-- Of two segments of one strand, the second ends higher up, and it begins above the first one
unless it is the next one. -/
theorem cases_of_reflTransGen {k k' : Fin S.numSegments} (h : ReflTransGen (Next L) k k') :
    k = k' ∨ Next L k k' ∨ L.pos (L.highNode k) 1 < L.pos (L.lowNode k') 1 := by
  induction h with
  | refl => exact .inl rfl
  | @tail b c _ hbc ih =>
    have e : L.pos (L.highNode b) 1 = L.pos (L.lowNode c) 1 := by
      obtain ⟨v, h, h'⟩ := hbc
      rw [h, h']
    have hb := L.pos_lowNode_lt_highNode (hs b)
    rcases ih with rfl | ⟨v, h, h'⟩ | h
    · exact .inr (.inl hbc)
    · exact .inr (.inr (by rw [h, ← h', ← e]; exact hb))
    · exact .inr (.inr (by linarith))

/-- Every segment is followed upwards by a last one. -/
theorem exists_last (k : Fin S.numSegments) :
    ∃ i, ReflTransGen (Next L) k i ∧ ∀ j, ¬ Next L i j := by
  obtain ⟨i, hi, hmax⟩ := Set.exists_max_image {j | ReflTransGen (Next L) k j}
    (fun j => L.pos (L.highNode j) 1) (toFinite _) ⟨k, .refl⟩
  refine ⟨i, hi, fun j hij => (hmax j (hi.tail hij)).not_gt ?_⟩
  have := L.pos_lowNode_lt_highNode (hs j)
  obtain ⟨v, h, h'⟩ := hij
  dsimp only
  rwa [h, ← h']

/-- Every segment is preceded by a first one. -/
theorem exists_first (i : Fin S.numSegments) :
    ∃ k, ReflTransGen (Next L) k i ∧ ∀ j, ¬ Next L j k := by
  obtain ⟨k, hk, hmin⟩ := Set.exists_min_image {j | ReflTransGen (Next L) j i}
    (fun j => L.pos (L.lowNode j) 1) (toFinite _) ⟨i, .refl⟩
  refine ⟨k, hk, fun j hjk => (hmin j (hk.head hjk)).not_gt ?_⟩
  have := L.pos_lowNode_lt_highNode (hs j)
  obtain ⟨v, h, h'⟩ := hjk
  dsimp only
  rwa [h', ← h]

/-- The segments up to the last one reach all heights between. -/
theorem exists_reaches {k i : Fin S.numSegments} (h : ReflTransGen (Next L) k i) {y : ℝ}
    (hy : y ∈ Icc (L.pos (L.lowNode k) 1) (L.pos (L.highNode i) 1)) :
    ∃ j, ReflTransGen (Next L) j i ∧ L.Reaches j y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨i, .refl, (L.reaches_iff (hs i)).2 hy⟩
  | @head k b hkb hbi ih =>
    rcases le_total y (L.pos (L.highNode k) 1) with h | h
    · exact ⟨k, hbi.head hkb, (L.reaches_iff (hs k)).2 ⟨hy.1, h⟩⟩
    · obtain ⟨v, h₁, h₂⟩ := hkb
      exact ih ⟨by rwa [h₂, ← h₁], hy.2⟩

/-- At the height of its end a segment is at this end. -/
theorem point_node (k : Fin S.numSegments) (b : Bool) :
    L.point k (L.paramAt k (L.pos (S.node k b) 1)) = L.pos (S.node k b) := by
  rw [L.paramAt_node (hs k)]
  cases b <;> simp

/-- Segments of one strand are at one point over a height. -/
theorem point_eq {k k' : Fin S.numSegments} (h : ReflTransGen (Next L) k k') {y : ℝ}
    (hy : L.Reaches k y) (hy' : L.Reaches k' y) :
    L.point k (L.paramAt k y) = L.point k' (L.paramAt k' y) := by
  rw [L.reaches_iff (hs _)] at hy hy'
  rcases cases_of_reflTransGen hs h with rfl | ⟨v, h₁, h₂⟩ | h
  · rfl
  · obtain rfl : y = L.pos (L.highNode k) 1 := le_antisymm hy.2 (by rw [h₁, ← h₂]; exact hy'.1)
    rw [Layout.highNode, point_node hs, ← Layout.highNode, h₁, ← h₂, Layout.lowNode,
      point_node hs]
  · linarith [hy.2, hy'.1]

/-- A segment that goes on has the colour and the direction of the next one. -/
theorem Next.segmentEnd_eq {k k' : Fin S.numSegments} (h : Next L k k') :
    L.segmentEnd k = L.segmentEnd k' := by
  obtain ⟨v, h, h'⟩ := h
  have hk := (S.node_eq_inl_iff).1 h
  have hk' := (S.node_eq_inl_iff).1 h'
  have hne : decide (0 < L.dir k 1) ≠ decide (L.dir k' 1 < 0) := fun e => by
    obtain rfl := eq_of_node h h' e
    exact (L.pos_lowNode_lt_highNode (hs k)).ne (by rw [h, h'])
  refine Prod.ext ?_ ?_
  · show S.colour k = S.colour k'
    have := S.colour_vertex v
    change S.colour (S.segmentAt v false) = S.colour (S.segmentAt v true) at this
    rw [← hk, ← hk']
    cases h0 : decide (0 < L.dir k 1) <;> cases h1 : decide (L.dir k' 1 < 0) <;> simp_all
  · show decide (0 < L.dir k 1) = decide (0 < L.dir k' 1)
    rw [low_ne_high hs k'] at hne
    exact Bool.ne_not.1 hne

/-- Two segments with one last segment are on one strand. -/
theorem total {k k' i : Fin S.numSegments} (h : ReflTransGen (Next L) k i)
    (h' : ReflTransGen (Next L) k' i) :
    ReflTransGen (Next L) k k' ∨ ReflTransGen (Next L) k' k := by
  have := ReflTransGen.total_of_right_unique
    (r := Function.swap (Next L)) (fun _ _ _ h h' => Next.left_unique hs h h')
    (reflTransGen_swap.2 h) (reflTransGen_swap.2 h')
  rw [reflTransGen_swap, reflTransGen_swap] at this
  exact this.symm.imp reflTransGen_swap.1 reflTransGen_swap.1

/-- Two segments that end upwards at one vertex do not go on. -/
theorem not_next {k k' : Fin S.numSegments} {v : Fin S.numVertices} (h : L.highNode k = .inl v)
    (h' : L.highNode k' = .inl v) (hne : k ≠ k') (j : Fin S.numSegments) : ¬ Next L k j := by
  rintro ⟨w, h₁, h₂⟩
  obtain rfl : v = w := Sum.inl_injective (h.symm.trans h₁)
  have key : ∀ {i}, L.highNode i = .inl v → decide (L.dir j 1 < 0) ≠ decide (0 < L.dir i 1) :=
    fun {i} hi e => by
      obtain rfl := eq_of_node h₂ hi e
      exact (L.pos_lowNode_lt_highNode (hs j)).ne (by rw [h₂, hi])
  exact hne (eq_of_node h h' ((Bool.eq_not_of_ne (key h).symm).trans
    (Bool.eq_not_of_ne (key h').symm).symm))

/-- Two segments that end downwards at one vertex do not go on. -/
theorem not_prev {k k' : Fin S.numSegments} {v : Fin S.numVertices} (h : L.lowNode k = .inl v)
    (h' : L.lowNode k' = .inl v) (hne : k ≠ k') (j : Fin S.numSegments) : ¬ Next L j k := by
  rintro ⟨w, h₂, h₁⟩
  obtain rfl : v = w := Sum.inl_injective (h.symm.trans h₁)
  have key : ∀ {i}, L.lowNode i = .inl v → decide (0 < L.dir j 1) ≠ decide (L.dir i 1 < 0) :=
    fun {i} hi e => by
      obtain rfl := eq_of_node h₂ hi e
      exact (L.pos_lowNode_lt_highNode (hs j)).ne (by rw [h₂, hi])
  exact hne (eq_of_node h h' ((Bool.eq_not_of_ne (key h).symm).trans
    (Bool.eq_not_of_ne (key h').symm).symm))

omit hs in
variable (L) in
/-- The strands of the chart are those of the layout, from one lowest or highest point or coupon to
the next one: every height of a strand is reached by a segment on it, and different strands meet
only at common ends. -/
structure IsStrandChart (C : Chart κ) (strand : Fin S.numSegments → Fin C.size) : Prop
    extends L.IsRead C strand where
  isGraphs : C.IsGraphs
  lo_lt_hi : ∀ i, C.lo i < C.hi i
  exists_segment : ∀ i, ∀ y ∈ Icc (C.lo i) (C.hi i), ∃ k, strand k = i ∧ L.Reaches k y
  apart : ∀ {i j y}, y ∈ Icc (C.lo i) (C.hi i) → y ∈ Icc (C.lo j) (C.hi j) →
    C.place i y = C.place j y → i = j ∨ y = C.lo i ∧ y = C.lo j ∨ y = C.hi i ∧ y = C.hi j ∨
      ∃ c, C.place i y = L.coupon c
  lo_coupon : ∀ {k c}, L.lowNode k = .inr (.inl c) → C.lo (strand k) = L.coupon c 1
  hi_coupon : ∀ {k c}, L.highNode k = .inr (.inl c) → C.hi (strand k) = L.coupon c 1

/-- A polygonal ribbon graph without horizontal segments has a chart of its strands. -/
theorem exists_isStrandChart (hL : L.IsAdmissible) :
    ∃ (C : Chart κ) (strand : Fin S.numSegments → Fin C.size), IsStrandChart L C strand := by
  classical
  let e := Finite.equivFin {i : Fin S.numSegments // ∀ j, ¬ Next L i j}
  choose last hlast hnext using exists_last hs
  choose first hfirst hprev using exists_first hs
  have last_eq : ∀ {k i : Fin S.numSegments}, ReflTransGen (Next L) k i → (∀ j, ¬ Next L i j) →
      last k = i := fun {k i} h hi => by
    rcases ReflTransGen.total_of_right_unique (Next.right_unique hs) (hlast k) h with h | h
    · exact h.cases_head.resolve_right fun ⟨j, hj, _⟩ => hnext k j hj
    · exact (h.cases_head.resolve_right fun ⟨j, hj, _⟩ => hi j hj).symm
  let C : Chart κ :=
    { size := Nat.card {i : Fin S.numSegments // ∀ j, ¬ Next L i j}
      lo := fun n => L.pos (L.lowNode (first (e.symm n).1)) 1
      hi := fun n => L.pos (L.highNode (e.symm n).1) 1
      place := fun n y => if h : ∃ k, last k = (e.symm n).1 ∧ L.Reaches k y then
        L.point h.choose (L.paramAt h.choose y) else 0
      strandEnd := fun n => L.segmentEnd (e.symm n).1 }
  have hplace : ∀ {n k y}, last k = (e.symm n).1 → L.Reaches k y →
      C.place n y = L.point k (L.paramAt k y) := fun {n k y} hk hy => by
    have h : ∃ k, last k = (e.symm n).1 ∧ L.Reaches k y := ⟨k, hk, hy⟩
    obtain ⟨h₁, h₂⟩ := h.choose_spec
    refine (dif_pos h).trans ?_
    rcases total hs (h₁ ▸ hlast h.choose) (hk ▸ hlast k) with ht | ht
    exacts [point_eq hs ht h₂ hy, (point_eq hs ht hy h₂).symm]
  have hlo : ∀ {k i}, last k = i → L.pos (L.lowNode (first i)) 1 ≤ L.pos (L.lowNode k) 1 :=
    fun {k i} hk => by
      rcases total hs (hfirst i) (hk ▸ hlast k) with ht | ht
      · have := L.pos_lowNode_lt_highNode (hs (first i))
        rcases cases_of_reflTransGen hs ht with h | ⟨v, h, h'⟩ | h
        · rw [← h]
        · rw [h', ← h]; exact this.le
        · linarith
      · exact (ht.cases_tail.resolve_right fun ⟨j, _, hj⟩ => hprev i j hj) ▸ le_rfl
  have hhi : ∀ k, L.pos (L.highNode k) 1 ≤ L.pos (L.highNode (last k)) 1 := fun k => by
    have := L.pos_lowNode_lt_highNode (hs (last k))
    rcases cases_of_reflTransGen hs (hlast k) with h | ⟨v, h, h'⟩ | h
    · rw [← h]
    · rw [h, ← h']; exact this.le
    · linarith
  have hcov : ∀ n, ∀ y ∈ Icc (C.lo n) (C.hi n), ∃ k, last k = (e.symm n).1 ∧ L.Reaches k y :=
    fun n y hy => by
      obtain ⟨k, hk, hky⟩ := exists_reaches hs (hfirst (e.symm n).1) hy
      exact ⟨k, last_eq hk (e.symm n).2, hky⟩
  have hfl : ∀ i : {i : Fin S.numSegments // ∀ j, ¬ Next L i j}, last (first i.1) = i.1 :=
    fun i => last_eq (hfirst i.1) i.2
  have hlt : ∀ n, C.lo n < C.hi n := fun n => by
    have h₁ := L.pos_lowNode_lt_highNode (hs (first (e.symm n).1))
    have h₂ := hhi (first (e.symm n).1)
    rw [hfl] at h₂
    exact h₁.trans_le h₂
  have hf : ∀ {k}, (∀ j, ¬ Next L j k) → first (last k) = k := fun {k} hk => by
    rcases total hs (hfirst (last k)) (hlast k) with ht | ht
    exacts [(ht.cases_tail.resolve_right fun ⟨j, _, hj⟩ => hk j hj).symm,
      ht.cases_tail.resolve_right fun ⟨j, _, hj⟩ => hprev _ j hj]
  refine ⟨C, fun k => e ⟨last k, hnext k⟩, ⟨⟨fun k => ?_, fun k => ?_, fun k y hy => ?_,
    fun k => ?_, fun n y hy => ?_⟩, fun n => ⟨(hlt n).le, ?_, fun y hy => ?_⟩, hlt,
    fun n y hy => ?_, fun {n m y} hn hm hnm => ?_, fun {k c} h => ?_, fun {k c} h => ?_⟩⟩
  · simpa [C] using hlo rfl
  · simpa [C] using hhi k
  · exact (hplace (by simp) hy).symm
  · have : ∀ {k i}, ReflTransGen (Next L) k i → L.segmentEnd k = L.segmentEnd i := fun h => by
      induction h with
      | refl => rfl
      | tail _ h ih => exact ih.trans (h.segmentEnd_eq hs)
    simpa [C] using (this (hlast k)).symm
  · obtain ⟨k, hk, hky⟩ := hcov n y (Ioo_subset_Icc_self hy)
    exact ⟨k, hky, (e.eq_symm_apply.1 (Subtype.ext hk))⟩
  · have hU : Icc (C.lo n) (C.hi n) ⊆
        ⋃ k : {k // last k = (e.symm n).1}, {y | L.Reaches k.1 y} := fun y hy => by
      obtain ⟨k, hk, hky⟩ := hcov n y hy
      exact mem_iUnion.2 ⟨⟨k, hk⟩, hky⟩
    refine ((locallyFinite_of_finite _).continuousOn_iUnion (fun k => ?_) fun k => ?_).mono hU
    · have : {y | L.Reaches k.1 y} = Icc (L.pos (L.lowNode k.1) 1) (L.pos (L.highNode k.1) 1) :=
        Set.ext fun y => L.reaches_iff (hs k.1)
      rw [this]
      exact isClosed_Icc
    · refine ContinuousOn.congr (f := fun y => L.point k.1 (L.paramAt k.1 y)) ?_
        fun y hy => hplace k.2 hy
      unfold Layout.point Layout.paramAt
      fun_prop
  · obtain ⟨k, hk, hky⟩ := hcov n y hy
    rw [hplace hk hky, L.point_paramAt_one (hs k)]
  · obtain ⟨k, hk, hky⟩ := hcov n y hy
    exact ⟨k, (e.eq_symm_apply.1 (Subtype.ext hk)), hky⟩
  · obtain ⟨k, hk, hky⟩ := hcov n y hn
    obtain ⟨k', hk', hky'⟩ := hcov m y hm
    have hp := hplace hk hky
    rw [hp, hplace hk' hky'] at hnm
    have hnm' : last k = last k' → n = m := fun h =>
      e.symm.injective (Subtype.ext (hk.symm.trans (h.trans hk')))
    obtain ⟨rfl, -⟩ | ⟨b, b', hb, hb', hn₀⟩ :=
      hL.embedded k k' _ (L.paramAt_mem hky) _ (L.paramAt_mem hky') hnm
    · exact .inl (hnm' rfl)
    have hpb : C.place n y = L.pos (S.node k b) := by
      rw [hp, hb]
      cases b <;> simp
    have hyb : y = L.pos (S.node k b) 1 := by
      rw [← hpb, hp, L.point_paramAt_one (hs k)]
    rcases hnode : S.node k b with v | c | i
    · by_cases hkk : k = k'
      · exact .inl (hnm' (congrArg last hkk))
      have hcase : ∀ (k : Fin S.numSegments) (b : Bool),
          S.node k b = L.highNode k ∨ S.node k b = L.lowNode k := fun k b => by
        rcases L.nodes_cases k (hs k) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> cases b <;> simp [h, h']
      rw [hnode] at hyb
      rcases hcase k b with h | h <;> rcases hcase k' b' with h' | h' <;>
        rw [hnode] at h <;> rw [← hn₀, hnode] at h'
      · have el := last_eq .refl (not_next hs h.symm h'.symm hkk)
        have el' := last_eq .refl (not_next hs h'.symm h.symm (Ne.symm hkk))
        exact .inr (.inr (.inl ⟨by simp only [C]; rw [← hk, el, ← h, hyb],
          by simp only [C]; rw [← hk', el', ← h', hyb]⟩))
      · exact .inl (hnm' (last_eq (.head ⟨v, h.symm, h'.symm⟩ (hlast k')) (hnext k')))
      · exact .inl (hnm' (last_eq (.head ⟨v, h'.symm, h.symm⟩ (hlast k)) (hnext k)).symm)
      · have e := hf (not_prev hs h.symm h'.symm hkk)
        have e' := hf (not_prev hs h'.symm h.symm (Ne.symm hkk))
        exact .inr (.inl ⟨by simp only [C]; rw [← hk, e, ← h, hyb],
          by simp only [C]; rw [← hk', e', ← h', hyb]⟩)
    · exact .inr (.inr (.inr ⟨c, hpb.trans (by rw [hnode]; rfl)⟩))
    · exact .inl (hnm' (congrArg last (S.node_eq_end hnode (hn₀ ▸ hnode)).1))
  · have e := hf (k := k) fun j ⟨v, _, h'⟩ => by simp [h] at h'
    simp only [C, Equiv.symm_apply_apply, e, h]
    rfl
  · have e := last_eq (k := k) .refl fun j ⟨v, h', _⟩ => by simp [h] at h'
    simp only [C, Equiv.symm_apply_apply, e, h]
    rfl

end Links5.SliceWord
