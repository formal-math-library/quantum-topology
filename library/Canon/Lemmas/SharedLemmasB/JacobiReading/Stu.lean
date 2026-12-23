/-
Readings and the relation STU.
-/
import Canon.Lemmas.SharedLemmasB.JacobiReading.Iso
import Canon.Lemmas.Jacobi.SupportConnSum

/-!
# Readings and the relation STU

Two neighbouring legs of a diagram on a component of the skeleton give an instance of the relation
STU between diagrams with lists of legs, and one between the readings.
-/

noncomputable section

namespace SharedLemmasB.JacobiReading

open Jacobi

variable {X : TangleSkeleton} {Y : Type}

/-- A diagram is determined by its edges. -/
theorem eq_of_pair_eq {D D' : JacobiDiagram X Y} (h : ∀ e, D.pair e = D'.pair e) : D = D' :=
  JacobiDiagram.ext (Finset.ext fun e => by
    rw [← not_iff_not, ← D.pair_eq_self, ← D'.pair_eq_self, h]) (funext h)

open Classical in
/-- The edges of the diagram `T` of a relation STU, in terms of those of `S`. -/
def stuPair (S : JacobiDiagram X Y) (v : ℕ) (a b e : JacobiDiagram.HalfEdge X Y) :
    JacobiDiagram.HalfEdge X Y :=
  if e = a then (if S.pair (.inner v 1) = .inner v 2 then b else S.pair (.inner v 2))
  else if e = b then (if S.pair (.inner v 1) = .inner v 2 then a else S.pair (.inner v 1))
  else if ∃ k, e = .inner v k then e else if e = S.pair (.inner v 1) then b else
  if e = S.pair (.inner v 2) then a else S.pair e

/-- In a relation STU the diagram `S` is determined by `T`. -/
theorem eq_of_stuPair_eq {S S' : JacobiDiagram X Y} {v : ℕ} {a b : JacobiDiagram.HalfEdge X Y}
    (hab : a ≠ b) (hb : ∀ k, b ≠ .inner v k)
    (h₀ : S.pair (.inner v 0) = a) (h₀' : S'.pair (.inner v 0) = a) (h₁ : S.pair b = b)
    (h₁' : S'.pair b = b) (h : ∀ e, stuPair S v a b e = stuPair S' v a b e) : S = S' := by
  have hSa : S.pair a = .inner v 0 := by rw [← h₀, S.pair_pair]
  have hSa' : S'.pair a = .inner v 0 := by rw [← h₀', S'.pair_pair]
  have ea := h a
  have eb := h b
  simp only [stuPair, if_pos, if_neg hab.symm] at ea eb
  have key : S.pair (.inner v 1) = S'.pair (.inner v 1) ∧
      S.pair (.inner v 2) = S'.pair (.inner v 2) := by
    by_cases h1 : S.pair (.inner v 1) = .inner v 2 <;>
      by_cases h2 : S'.pair (.inner v 1) = .inner v 2
    · exact ⟨h1.trans h2.symm, by rw [← h1, S.pair_pair, h1, ← h2, S'.pair_pair]⟩
    · rw [if_pos h1, if_neg h2] at ea
      exact absurd (by rw [← h₁', ea, S'.pair_pair]) (hb 2)
    · rw [if_neg h1, if_pos h2] at ea
      exact absurd (by rw [← h₁, ← ea, S.pair_pair]) (hb 2)
    · rw [if_neg h1, if_neg h2] at ea eb
      exact ⟨eb, ea⟩
  refine eq_of_pair_eq fun e => ?_
  by_cases hea : e = a
  · rw [hea, hSa, hSa']
  by_cases heb : e = b
  · rw [heb, h₁, h₁']
  by_cases hev : ∃ k, e = .inner v k
  · obtain ⟨k, rfl⟩ := hev
    match k with
    | 0 => rw [h₀, h₀']
    | 1 => exact key.1
    | 2 => exact key.2
  by_cases he₁ : e = S.pair (.inner v 1)
  · rw [he₁, S.pair_pair, key.1, S'.pair_pair]
  by_cases he₂ : e = S.pair (.inner v 2)
  · rw [he₂, S.pair_pair, key.2, S'.pair_pair]
  have ee := h e
  rwa [stuPair, stuPair, if_neg hea, if_neg heb, if_neg hev, if_neg he₁, if_neg he₂, if_neg hea,
    if_neg heb, if_neg hev, ← key.1, ← key.2, if_neg he₁, if_neg he₂] at ee

variable {E : ListedDiagram (Site X Y)}
  {f : Jacobi.HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y} {S T U : JacobiDiagram X Y} {n : ℕ}
  {p q : E.L} {hpq : p ≠ q}

/-- The placement of the half-edges after the leg `q` has been merged with another leg at a new
vertex, which gets the number `n`. -/
def fusePlace (f : Jacobi.HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y) (n : ℕ) (q : E.L) :
    Jacobi.HalfEdge (Option E.V) {l // l ≠ q} → JacobiDiagram.HalfEdge X Y
  | .inl (some v, i) => f (.inl (v, i))
  | .inl (none, i) => .inner n i
  | .inr l => f (.inr l.1)

/-- The merging of two legs leaves the places of the other half-edges unchanged. -/
theorem fusePlace_of_ne (f : Jacobi.HalfEdge E.V E.L → JacobiDiagram.HalfEdge X Y) (n : ℕ)
    (hpq : p ≠ q) {x : Jacobi.HalfEdge E.V E.L} (hp : x ≠ .inr p) (hq : x ≠ .inr q) :
    fusePlace f n q (Diagram.fuseEquiv p q hpq (.inl x)) = f x := by
  rcases x with ⟨v, i⟩ | l
  · rfl
  · rw [Diagram.fuseEquiv_inl_inr_of_ne p q hpq (fun h => hq (congrArg _ h))
      fun h => hp (congrArg _ h)]
    rfl

open Classical in
/-- The edges of the reading of a diagram, in terms of those of the reading of the diagram with two
legs merged. -/
theorem pair_eq_stuPair (hT : IsReading T E f)
    (hn : ∀ k, .inner n k ∉ T.ends) (hS : IsReading S (E.fuse p q hpq) (fusePlace f n q)) (e) :
    T.pair e = stuPair S n (f (.inr p)) (f (.inr q)) e := by
  have hF (x) : S.pair (fusePlace f n q (Diagram.fuseEquiv p q hpq (.inl x))) =
      fusePlace f n q (Diagram.fuseEquiv p q hpq (.inl (E.graph.pair x))) :=
    (hS.pair _).trans (congrArg _ (ListedDiagram.fuse_pair_emb E hpq x))
  have hp : fusePlace f n q (Diagram.fuseEquiv p q hpq (.inl (.inr p))) = .inner n 2 :=
    congrArg _ (Diagram.fuseEquiv_inl_inr_left p q hpq)
  have hq : fusePlace f n q (Diagram.fuseEquiv p q hpq (.inl (.inr q))) = .inner n 1 :=
    congrArg _ (Diagram.fuseEquiv_inl_inr_right p q hpq)
  have hne (x k) : f x ≠ .inner n k := fun h => hn k ((hT.mem_ends _).2 ⟨x, h⟩)
  have h1 := hF (.inr q)
  have h2 := hF (.inr p)
  rw [hq] at h1
  rw [hp] at h2
  have hpp : E.graph.pair (.inr p) ≠ .inr p := E.graph.pair_ne _
  have hqq : E.graph.pair (.inr q) ≠ .inr q := E.graph.pair_ne _
  have hpair : S.pair (.inner n 1) = .inner n 2 ↔ E.graph.pair (.inr q) = .inr p := by
    refine ⟨fun h => by_contra fun h' => hne (E.graph.pair (.inr q)) 2 ?_, fun h => by
      rw [h1, h, hp]⟩
    rw [← fusePlace_of_ne f n hpq h' hqq, ← h1, h]
  have hflip : E.graph.pair (.inr q) = .inr p ↔ E.graph.pair (.inr p) = .inr q :=
    ⟨fun h => by rw [← h, E.graph.pair_pair], fun h => by rw [← h, E.graph.pair_pair]⟩
  by_cases hea : e = f (.inr p)
  · rw [stuPair, if_pos hea, hea, hT.pair]
    by_cases h : E.graph.pair (.inr q) = .inr p
    · rw [if_pos (hpair.2 h), hflip.1 h]
    · rw [if_neg (mt hpair.1 h), h2, fusePlace_of_ne f n hpq hpp (mt hflip.2 h)]
  by_cases heb : e = f (.inr q)
  · rw [stuPair, if_neg hea, if_pos heb, heb, hT.pair]
    by_cases h : E.graph.pair (.inr q) = .inr p
    · rw [if_pos (hpair.2 h), h]
    · rw [if_neg (mt hpair.1 h), h1, fusePlace_of_ne f n hpq h hqq]
  by_cases hev : ∃ k, e = .inner n k
  · rw [stuPair, if_neg hea, if_neg heb, if_pos hev, T.pair_eq_self]
    obtain ⟨k, rfl⟩ := hev
    exact hn k
  by_cases he₁ : e = S.pair (.inner n 1)
  · rw [stuPair, if_neg hea, if_neg heb, if_neg hev, if_pos he₁]
    have h : E.graph.pair (.inr q) ≠ .inr p := fun h => hev ⟨2, he₁.trans (hpair.2 h)⟩
    rw [he₁, h1, fusePlace_of_ne f n hpq h hqq, hT.pair, E.graph.pair_pair]
  by_cases he₂ : e = S.pair (.inner n 2)
  · rw [stuPair, if_neg hea, if_neg heb, if_neg hev, if_neg he₁, if_pos he₂]
    have h : E.graph.pair (.inr p) ≠ .inr q := fun h => hev ⟨1, by rw [he₂, h2, h, hq]⟩
    rw [he₂, h2, fusePlace_of_ne f n hpq hpp h, hT.pair, E.graph.pair_pair]
  rw [stuPair, if_neg hea, if_neg heb, if_neg hev, if_neg he₁, if_neg he₂]
  by_cases hex : ∃ x, f x = e
  · obtain ⟨x, rfl⟩ := hex
    have hxp : x ≠ .inr p := fun h => hea (congrArg f h)
    have hxq : x ≠ .inr q := fun h => heb (congrArg f h)
    have e₀ := fusePlace_of_ne f n hpq hxp hxq
    have h := hF x
    rw [e₀] at h
    rw [hT.pair, h, fusePlace_of_ne]
    · rintro h'
      exact he₂ (by rw [← hp, ← h', ← h, S.pair_pair])
    · rintro h'
      exact he₁ (by rw [← hq, ← h', ← h, S.pair_pair])
  · rw [(T.pair_eq_self e).2 (by rwa [hT.mem_ends]), eq_comm, S.pair_eq_self, hS.mem_ends]
    rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ | rfl | rfl := ListedDiagram.fuse_cases E hpq y
    · by_cases hxp : x = .inr p
      · exact hev ⟨2, hxp ▸ hp⟩
      by_cases hxq : x = .inr q
      · exact hev ⟨1, hxq ▸ hq⟩
      exact hex ⟨x, (fusePlace_of_ne f n hpq hxp hxq).symm⟩
    · exact hev ⟨0, rfl⟩
    · exact hea rfl

/-- After two legs have been merged at a new vertex a straight placement is still straight. -/
theorem IsStraight.fuse (hf : IsStraight E f) (hn : ∀ x k, f x ≠ .inner n k) :
    IsStraight (E.fuse p q hpq) (fusePlace f n q) := by
  refine ⟨?_, fun v => ?_, fun s => ?_⟩
  · rintro (⟨_ | v, i⟩ | a) (⟨_ | w, j⟩ | b) h
    · exact congrArg (fun i => (Sum.inl (none, i) : Jacobi.HalfEdge (Option E.V) {l // l ≠ q}))
        (JacobiDiagram.HalfEdge.inner.inj h).2
    · exact absurd h.symm (hn _ _)
    · exact absurd h.symm (hn _ _)
    · exact absurd h (hn _ _)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl_injective (hf.injective h))
      rfl
    · exact absurd (hf.injective h) Sum.inl_ne_inr
    · exact absurd h (hn _ _)
    · exact absurd (hf.injective h) Sum.inr_ne_inl
    · exact congrArg _ (Subtype.ext (Sum.inr_injective (hf.injective h)))
  · rcases v with _ | v
    exacts [⟨n, fun _ => rfl⟩, hf.vertex v]
  · obtain ⟨t, ht, hlt⟩ := hf.leg s
    have hval {b a} (h : (if h : b ≠ q then some (⟨b, h⟩ : {l // l ≠ q}) else none) = some a) :
        a.1 = b := by
      split_ifs at h
      exact (congrArg Subtype.val (Option.some_injective _ h)).symm
    refine ⟨fun a => t a.1, fun a ha => ?_, ?_⟩
    · obtain ⟨b, hb, hba⟩ := List.mem_filterMap.1 ha
      exact ht _ (hval hba ▸ hb)
    · rw [List.pairwise_map] at hlt ⊢
      refine List.Pairwise.filterMap _ (fun b b' hbb a ha a' ha' => ?_) hlt
      rwa [hval ha, hval ha']

/-- The exchange of two legs in the diagram and in the placement keeps the placement straight. -/
theorem IsStraight.permLegs (hf : IsStraight E f) :
    IsStraight (E.permLegs (Equiv.swap p q)) (f ∘ Equiv.swap (.inr p) (.inr q)) := by
  have h (a : E.L) : (f ∘ Equiv.swap (.inr p) (.inr q)) (.inr a) = f (.inr (Equiv.swap p q a)) :=
    congrArg f (Sum.inr_injective.swap_apply p q a)
  refine ⟨hf.injective.comp (Equiv.injective _), fun v => ?_, fun s => ?_⟩
  · obtain ⟨m, hm⟩ := hf.vertex v
    exact ⟨m, fun i => (congrArg f (Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr
      Sum.inl_ne_inr)).trans (hm i)⟩
  · obtain ⟨t, ht, hlt⟩ := hf.leg s
    refine ⟨t ∘ Equiv.swap p q, fun a ha => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      refine (h _).trans ?_
      change f (.inr (Equiv.swap p q (Equiv.swap p q b))) =
        point s (t (Equiv.swap p q (Equiv.swap p q b)))
      rw [Equiv.swap_apply_self, ht b hb]
    · change (((E.legs s).map (Equiv.swap p q)).map fun a : E.L => t (Equiv.swap p q a)).Pairwise _
      rw [List.map_map]
      simpa [Function.comp_def] using hlt

open Classical in
/-- Two neighbouring legs on a component of the skeleton give an instance of the relation STU
between the readings. -/
theorem isSTU_of_isReading (hf : IsStraight E f) (hT : IsReading T E f)
    (hn : ∀ k, .inner n k ∉ T.ends) (hS : IsReading S (E.fuse p q hpq) (fusePlace f n q))
    (hU : IsReading U (E.permLegs (Equiv.swap p q)) (f ∘ Equiv.swap (.inr p) (.inr q)))
    {j : Fin X.circles ⊕ Fin X.arcs} {l₁ l₂ : List E.L} (hl : E.legs (.inl j) = l₁ ++ p :: q :: l₂)
    {t t' : ℕ} (hp : f (.inr p) = .foot j t) (hq : f (.inr q) = .foot j t') :
    t < t' ∧ S.pair (.inner n 0) = .foot j t ∧ (∀ s, t < s → s ≤ t' → .foot j s ∉ S.ends) ∧
      JacobiDiagram.IsRelabel (Equiv.swap (.foot j t) (.foot j t')) T U := by
  obtain ⟨u, hu, hlt⟩ := hf.leg (.inl j)
  have hup : u p = t :=
    (JacobiDiagram.HalfEdge.foot.inj ((hu p (by simp [hl])).symm.trans hp)).2
  have huq : u q = t' :=
    (JacobiDiagram.HalfEdge.foot.inj ((hu q (by simp [hl])).symm.trans hq)).2
  rw [List.pairwise_map, hl, List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hlt
  refine ⟨?_, ?_, fun s hs hs' hsS => ?_, ?_⟩
  · rw [← hup, ← huq]
    exact hlt.2.1.1 q (by simp)
  · exact (hS.pair (.inl (none, 0))).trans
      ((congrArg (fusePlace f n q) (ListedDiagram.fuse_pair_none_zero E hpq)).trans hp)
  · obtain ⟨⟨a, haq⟩, -, ha⟩ := hS.exists_leg (s := .inl j) (hf.fuse fun x k h =>
      hn k ((hT.mem_ends _).2 ⟨x, h⟩)).isPlacement hsS
    obtain ⟨b, hb, hba⟩ := hT.exists_leg hf.isPlacement ((hT.mem_ends _).2 ⟨_, ha⟩)
    obtain rfl : b = a := Sum.inr_injective (hf.injective (hba.trans ha.symm))
    have hbs : u b = s := (JacobiDiagram.HalfEdge.foot.inj ((hu b hb).symm.trans hba)).2
    rw [hl, List.mem_append, List.mem_cons, List.mem_cons] at hb
    rcases hb with hb | rfl | rfl | hb
    · have := hlt.2.2 b hb p (by simp)
      omega
    · omega
    · exact haq rfl
    · have := hlt.2.1.2.1 b hb
      omega
  · refine hT.isRelabel (E' := E.permLegs (Equiv.swap p q))
      (σ := (Equiv.refl _ : Jacobi.HalfEdge E.V E.L ≃ Jacobi.HalfEdge E.V E.L)) hU (fun x => ?_)
      fun x => rfl
    rw [← hp, ← hq]
    exact (hf.injective.swap_apply _ _ x).symm

/-- Every relation STU between diagrams with lists of legs is one between readings. -/
theorem exists_isSTU (E : ListedDiagram (Site X Y)) {p q : E.L} (hpq : p ≠ q)
    {j : Fin X.circles ⊕ Fin X.arcs} {l₁ l₂ : List E.L}
    (hl : E.legs (.inl j) = l₁ ++ p :: q :: l₂) : ∃ S T U, JacobiDiagram.IsSTU S T U ∧
      Reads S (E.fuse p q hpq) ∧ Reads T E ∧ Reads U (E.permLegs (Equiv.swap p q)) := by
  obtain ⟨f, hf⟩ := exists_isStraight E
  obtain ⟨T, hT, -⟩ := hf.isPlacement.existsUnique_isReading
  obtain ⟨n, hn⟩ : ∃ n, JacobiDiagram.HalfEdge.inner n 0 ∉ T.ends :=
    (T.ends.finite_toSet.preimage (f := fun n => JacobiDiagram.HalfEdge.inner n 0)
      fun _ _ _ _ h => (JacobiDiagram.HalfEdge.inner.inj h).1).exists_notMem
  replace hn : ∀ k, .inner n k ∉ T.ends := fun k h => hn (T.inner_mem _ _ _ h)
  have hfS := (hf.fuse (hpq := hpq) fun x k h => hn k ((hT.mem_ends _).2 ⟨x, h⟩)).isPlacement
  obtain ⟨S, hS, -⟩ := hfS.existsUnique_isReading
  have hfU := (hf.permLegs (p := p) (q := q)).isPlacement
  obtain ⟨U, hU, -⟩ := hfU.existsUnique_isReading
  obtain ⟨t, ht⟩ := hf.isPlacement.exists_leg (s := .inl j) (a := p) (by simp [hl])
  obtain ⟨t', ht'⟩ := hf.isPlacement.exists_leg (s := .inl j) (a := q) (by simp [hl])
  obtain ⟨h1, h2, h3, h4⟩ := isSTU_of_isReading hf hT hn hS hU hl ht ht'
  refine ⟨S, T, U, ⟨n, j, t, t', h1, h2, h3, h4, fun e => ?_⟩, ⟨_, hfS, hS⟩,
    ⟨f, hf.isPlacement, hT⟩, ⟨_, hfU, hU⟩⟩
  rw [pair_eq_stuPair hT hn hS, ht, ht']
  rfl

open Classical in
/-- Every relation STU between diagrams with numbered half-edges comes from one between diagrams
with lists of legs. -/
theorem exists_of_isSTU (h : JacobiDiagram.IsSTU S T U) :
    ∃ (E : ListedDiagram (Site X Y)) (j : Fin X.circles ⊕ Fin X.arcs) (l₁ l₂ : List E.L)
      (p q : E.L) (hpq : p ≠ q), E.legs (.inl j) = l₁ ++ p :: q :: l₂ ∧
        Reads S (E.fuse p q hpq) ∧ Reads T E ∧ Reads U (E.permLegs (Equiv.swap p q)) := by
  obtain ⟨n, j, t, t', htt, hS₀, hfree, hTU, hT⟩ := h
  replace hT : ∀ e, T.pair e = stuPair S n (.foot j t) (.foot j t') e := hT
  have hSa : S.pair (.foot j t) = .inner n 0 := by rw [← hS₀, S.pair_pair]
  have hSb := (S.pair_eq_self _).2 (hfree t' htt le_rfl)
  obtain ⟨E, f, hf, hR⟩ := exists_isReading T
  have hn : ∀ k, .inner n k ∉ T.ends := fun k => by
    rw [← T.pair_eq_self, hT, stuPair, if_neg (by simp), if_neg (by simp), if_pos ⟨k, rfl⟩]
  have ha : .foot j t ∈ T.ends := by
    by_contra h
    rw [← T.pair_eq_self, hT, stuPair, if_pos rfl] at h
    split_ifs at h
    · exact htt.ne' (JacobiDiagram.HalfEdge.foot.inj h).2
    · rw [← h, S.pair_pair] at hSa
      simp at hSa
  have hb : .foot j t' ∈ T.ends := by
    by_contra h
    rw [← T.pair_eq_self, hT, stuPair, if_neg (by simp [htt.ne']), if_pos rfl] at h
    split_ifs at h
    · exact htt.ne (JacobiDiagram.HalfEdge.foot.inj h).2
    · rw [← h, S.pair_pair] at hSb
      simp [h] at hSb
  obtain ⟨p, hpl, hp⟩ := hR.exists_leg hf.isPlacement (s := .inl j) ha
  obtain ⟨q, hql, hq⟩ := hR.exists_leg hf.isPlacement (s := .inl j) hb
  obtain ⟨u, hu, hlt⟩ := hf.leg (.inl j)
  obtain rfl : u p = t := (point_inj.1 ((hu p hpl).symm.trans hp)).2
  obtain rfl : u q = t' := (point_inj.1 ((hu q hql).symm.trans hq)).2
  have hpq : p ≠ q := fun h => htt.ne (congrArg u h)
  obtain ⟨l₁, l₂, hl⟩ := exists_eq_append_cons_cons hlt hpl hql htt fun x hx hpx => by
    by_contra hxq
    have hx' := (S.pair_eq_self _).2 (hfree _ hpx (not_le.1 hxq).le)
    refine (T.pair_eq_self _).1 ?_ ((hR.mem_ends _).2 ⟨_, hu x hx⟩)
    change T.pair (.foot j (u x)) = .foot j (u x)
    have hS (k) : .foot j (u x) ≠ S.pair (.inner n k) := fun h => by
      rw [h, S.pair_pair, ← h] at hx'
      simp at hx'
    rw [hT, stuPair, if_neg (by simp [hpx.ne']), if_neg (by simp [(not_le.1 hxq).ne]),
      if_neg (by simp), if_neg (hS 1), if_neg (hS 2), hx']
  have hfS := (hf.fuse (hpq := hpq) fun x k h => hn k ((hR.mem_ends _).2 ⟨x, h⟩)).isPlacement
  obtain ⟨S', hS', -⟩ := hfS.existsUnique_isReading
  have hfU := (hf.permLegs (p := p) (q := q)).isPlacement
  obtain ⟨U', hU', -⟩ := hfU.existsUnique_isReading
  obtain ⟨-, h₂, h₃, h₄⟩ := isSTU_of_isReading hf hR hn hS' hU' hl hp hq
  obtain rfl : S = S' := by
    refine eq_of_stuPair_eq (by simp [htt.ne]) (by simp) hS₀ h₂ hSb
      ((S'.pair_eq_self _).2 (h₃ _ htt le_rfl)) fun e => ?_
    rw [← hT, pair_eq_stuPair hR hn hS' e, hp, hq]
    rfl
  obtain rfl : U = U' := eq_of_pair_eq fun e => by
    obtain ⟨e, rfl⟩ := (Equiv.swap (.foot j (u p)) (.foot j (u q)) :
      Equiv.Perm (JacobiDiagram.HalfEdge X Y)).surjective e
    exact (hTU e).trans (h₄ e).symm
  exact ⟨E, j, l₁, l₂, p, q, hpq, hl, ⟨_, hfS, hS'⟩, ⟨f, hf.isPlacement, hR⟩, ⟨_, hfU, hU'⟩⟩

end SharedLemmasB.JacobiReading
