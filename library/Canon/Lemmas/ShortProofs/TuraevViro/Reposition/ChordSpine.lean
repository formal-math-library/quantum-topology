/-
The spines of a closed surface cut into two discs by a chord.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.ChordDisc
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PairEdges
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineDetour
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SideRun

/-!
# Spines of a chorded disc

The triangles of a surface are the images of those of a disc which a chord cuts in two discs
without edges between their rim vertices but their sides.  The images of the rim and of the chord
are then a full spine, the two rims turn in one sense, and without a path beside the chord with
inner points of valency two it is a full spine of the sphere when the rim alone is one.

## Main definitions

* `IsChordedDisc`: the setting.
* `chordEdges`: the edges of the rim and the chord.

## Main results

* `IsChordedDisc.isFullSpine`: the rim and the chord are a full spine.
* `IsChordedDisc.exists_sense`: one sense along both rims.
* `IsChordedDisc.isSphereSpine_star`: the spine without the path beside the chord.
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex DiscMoves CombinatorialMapB

variable {U : Type*} [DecidableEq U] {n : ℕ}

/-- The triangles of `K` are the images under `π` of a disc with rim `W`, which the chord from
`I` to `J` through `zs` cuts into two discs without edges between their rim vertices but their
sides, and the image of the rim does not turn back. -/
structure IsChordedDisc (K : PreAbstractSimplicialComplex (Fin n)) (π : U → Fin n) (W : List U)
    (I J : U) (u u' zs : List U) (D₁ D₂ : Finset (Finset U)) : Prop where
  rim : W ~r I :: u ++ J :: u'
  disc : Disc W (D₁ ∪ D₂)
  disc₁ : Disc (I :: u ++ J :: zs.reverse) D₁
  disc₂ : Disc (J :: u' ++ I :: zs) D₂
  meet : ∀ t ∈ D₁, ∀ s ∈ D₂, ∀ x ∈ t, x ∈ s → x = I ∨ x = J ∨ x ∈ zs
  immersed : IsImmersed π W (D₁ ∪ D₂)
  immersed₁ : IsImmersed id (I :: u ++ J :: zs.reverse) D₁
  immersed₂ : IsImmersed id (J :: u' ++ I :: zs) D₂
  faces : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ D₁ ∪ D₂, s ⊆ t.image π
  chord_ne : zs ≠ []
  turn : ∀ a b c, (a, b) ∈ sides W → (b, c) ∈ sides W → π a ≠ π c
  ends_ne : π I ≠ π J

/-- The edges of the rim and of the chord. -/
def chordEdges (K : PreAbstractSimplicialComplex (Fin n)) (π : U → Fin n) (W : List U) (I J : U)
    (zs : List U) : Set K.OrdEdge :=
  pairEdges K (sides (W.map π) ++ pairs ((I :: zs ++ [J]).map π))

namespace IsChordedDisc

variable {K : PreAbstractSimplicialComplex (Fin n)} {π : U → Fin n} {W : List U} {I J : U}
  {u u' zs : List U} {D₁ D₂ : Finset (Finset U)}
  (h : IsChordedDisc K π W I J u u' zs D₁ D₂)

include h

/-- The members of the rim, read from `I`. -/
theorem mem_rim {x : U} : x ∈ W ↔ x ∈ I :: u ++ J :: u' :=
  h.rim.perm.mem_iff

/-- The inner points of the chord are new. -/
theorem notMem_rim {x : U} (hx : x ∈ zs) : x ∉ W := fun hW => by
  have h₁ := h.disc₁.nodup
  have h₂ := h.disc₂.nodup
  rw [h.mem_rim] at hW
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_cons,
    List.mem_append, List.mem_reverse, not_or] at h₁ h₂
  simp only [List.cons_append, List.mem_cons, List.mem_append] at hW
  rcases hW with rfl | hW | rfl | hW
  exacts [h₁.1.2.2 hx, h₁.2.2.2 x hW x (Or.inr hx) rfl, h₂.1.2.2 hx,
    h₂.2.2.2 x hW x (Or.inr hx) rfl]

/-- The members of the rim and of the chord are different. -/
theorem nodup : (I :: u ++ J :: u' ++ zs).Nodup :=
  List.nodup_append.2 ⟨h.rim.perm.nodup_iff.1 h.disc.nodup,
    ((List.nodup_append.1 h.disc₂.nodup).2.1.of_cons),
    fun _ ha _ hb e => h.notMem_rim hb (h.mem_rim.2 (e ▸ ha))⟩

/-- A member of one of the two rims is on the rim or inside the chord. -/
theorem mem_rims {x : U} :
    x ∈ I :: u ++ J :: zs.reverse ∨ x ∈ J :: u' ++ I :: zs ↔ x ∈ W ∨ x ∈ zs := by
  rw [h.mem_rim]
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse]
  tauto

/-- The sides of the two rims are those of the rim and the steps of the chord. -/
theorem mem_sides {p : U × U} :
    p ∈ sides (I :: u ++ J :: zs.reverse) ∨ p ∈ sides (J :: u' ++ I :: zs) ↔
      p ∈ sides W ∨ p ∈ pairs (I :: zs ++ [J]) ∨ p.swap ∈ pairs (I :: zs ++ [J]) := by
  rw [← mem_sides_iff_of_isRotated h.rim, sides_glue, sides_glue, sides_glue,
    show J :: zs.reverse ++ [I] = (I :: zs ++ [J]).reverse by simp]
  simp only [List.mem_append, mem_pairs_reverse]
  tauto

/-- A triangle with a member of a rim. -/
theorem exists_mem {x : U} (hx : x ∈ W ∨ x ∈ zs) : ∃ t ∈ D₁ ∪ D₂, x ∈ t := by
  rcases hx with hx | hx
  · exact h.disc.exists_mem hx
  · obtain ⟨t, ht, hxt⟩ := h.disc₂.exists_mem (y := x) (by simp [hx])
    exact ⟨t, Finset.mem_union_right _ ht, hxt⟩

/-- A vertex of one half off its rim is off the other rim. -/
theorem notMem_other {t : Finset U} {y : U} (hy : y ∈ t) :
    (t ∈ D₁ → y ∉ I :: u ++ J :: zs.reverse → y ∉ J :: u' ++ I :: zs) ∧
      (t ∈ D₂ → y ∉ J :: u' ++ I :: zs → y ∉ I :: u ++ J :: zs.reverse) := by
  refine ⟨fun ht hn hm => ?_, fun ht hn hm => ?_⟩
  · obtain ⟨s, hs, hys⟩ := h.disc₂.exists_mem hm
    rcases h.meet t ht s hs y hy hys with rfl | rfl | e <;> simp_all
  · obtain ⟨s, hs, hys⟩ := h.disc₁.exists_mem hm
    rcases h.meet s hs t ht y hys hy with rfl | rfl | e <;> simp_all

/-- The two halves have no triangle in common. -/
theorem disjoint {t : Finset U} (ht : t ∈ D₁) : t ∉ D₂ := fun hs => by
  obtain ⟨y, hy, hyw⟩ := h.immersed₁.exists_inner t ht
  rcases h.meet t ht t hs y hy hy with rfl | rfl | e <;> simp_all

/-- The chord and the rim steps span faces. -/
theorem step {p : U × U}
    (hp : p ∈ sides (I :: u ++ J :: zs.reverse) ∨ p ∈ sides (J :: u' ++ I :: zs)) :
    π p.1 ≠ π p.2 ∧ ({π p.1, π p.2} : Finset (Fin n)) ∈ K.faces := by
  obtain ⟨t, ht, h₁, h₂, hne⟩ : ∃ t ∈ D₁ ∪ D₂, p.1 ∈ t ∧ p.2 ∈ t ∧ p.1 ≠ p.2 := by
    rcases hp with hp | hp
    · obtain ⟨t, ht, h₁, h₂⟩ := h.disc₁.exists_mem_side hp
      exact ⟨t, Finset.mem_union_left _ ht, h₁, h₂, ne_of_mem_sides h.disc₁.nodup
        (by simp; omega) hp⟩
    · obtain ⟨t, ht, h₁, h₂⟩ := h.disc₂.exists_mem_side hp
      exact ⟨t, Finset.mem_union_right _ ht, h₁, h₂, ne_of_mem_sides h.disc₂.nodup
        (by simp; omega) hp⟩
  refine ⟨fun e => hne (h.immersed.injOn_triangle ht h₁ h₂ e),
    (h.faces _).2 ⟨Finset.insert_nonempty _ _, t, ht, ?_⟩⟩
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨Finset.mem_image_of_mem π h₁, Finset.mem_image_of_mem π h₂⟩

/-- The pairs of the spine span faces. -/
theorem step_map {p : Fin n × Fin n}
    (hp : p ∈ sides (W.map π) ++ pairs ((I :: zs ++ [J]).map π)) :
    p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin n)) ∈ K.faces := by
  rw [List.mem_append, sides_map, pairs_map, List.mem_map, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  exacts [h.step (h.mem_sides.2 (Or.inl hq)), h.step (h.mem_sides.2 (Or.inr (Or.inl hq)))]

section Closure

variable {ι : Type} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  (S : _root_.TuraevViro.DiscClosure K P v)

omit S in
/-- A side of one of the rims gives an edge of the spine. -/
theorem edge_mem {d : K.Dart} {a b : U}
    (hab : IsSide (I :: u ++ J :: zs.reverse) a b ∨ IsSide (J :: u' ++ I :: zs) a b)
    (hd : d.1 = (π a, π b)) : d.edge ∈ chordEdges K π W I J zs := by
  have key : IsSide W a b ∨ (a, b) ∈ pairs (I :: zs ++ [J]) ∨ (b, a) ∈ pairs (I :: zs ++ [J]) := by
    rcases hab with (e | e) | (e | e)
    · exact (h.mem_sides.1 (Or.inl e)).imp Or.inl id
    · exact (h.mem_sides.1 (Or.inl e)).imp Or.inr Or.symm
    · exact (h.mem_sides.1 (Or.inr e)).imp Or.inl id
    · exact (h.mem_sides.1 (Or.inr e)).imp Or.inr Or.symm
  rw [chordEdges, edge_mem_pairEdges, hd, List.mem_append, List.mem_append, sides_map,
    pairs_map]
  rcases key with (e | e) | e | e
  exacts [Or.inl (Or.inl (List.mem_map.2 ⟨_, e, rfl⟩)),
    Or.inr (Or.inl (List.mem_map.2 ⟨_, e, rfl⟩)), Or.inl (Or.inr (List.mem_map.2 ⟨_, e, rfl⟩)),
    Or.inr (Or.inr (List.mem_map.2 ⟨_, e, rfl⟩))]

omit S in
/-- An edge of the spine is the image of a side of one of the rims. -/
theorem exists_side {d : K.Dart} (hd : d.edge ∈ chordEdges K π W I J zs) :
    ∃ a b, (IsSide (I :: u ++ J :: zs.reverse) a b ∨ IsSide (J :: u' ++ I :: zs) a b) ∧
      d.1 = (π a, π b) := by
  rw [chordEdges, edge_mem_pairEdges, List.mem_append, List.mem_append, sides_map, pairs_map,
    List.mem_map, List.mem_map, List.mem_map, List.mem_map] at hd
  rcases hd with (⟨p, hp, e⟩ | ⟨p, hp, e⟩) | ⟨p, hp, e⟩ | ⟨p, hp, e⟩
  · exact ⟨p.1, p.2, (h.mem_sides.2 (Or.inl hp)).imp Or.inl Or.inl, e.symm⟩
  · exact ⟨p.1, p.2, (h.mem_sides.2 (Or.inr (Or.inl hp))).imp Or.inl Or.inl, e.symm⟩
  · exact ⟨p.2, p.1, (h.mem_sides.2 (Or.inl hp)).imp Or.inr Or.inr,
      (congrArg Prod.swap e).symm⟩
  · exact ⟨p.2, p.1, (h.mem_sides.2 (Or.inr (Or.inl hp))).imp Or.inr Or.inr,
      (congrArg Prod.swap e).symm⟩

/-- The vertices on the spine. -/
theorem onSpine {x : Fin n} (hx : OnSpine S.toMap (chordEdges K π W I J zs) x) :
    ∃ a, (a ∈ W ∨ a ∈ zs) ∧ π a = x := by
  obtain ⟨d, rfl, hd⟩ := hx
  obtain ⟨a, b, hab, e⟩ := h.exists_side hd
  refine ⟨a, h.mem_rims.1 ?_, (congrArg Prod.fst e).symm⟩
  rcases hab with (e | e) | (e | e)
  exacts [Or.inl (mem_of_mem_sides e).1, Or.inl (mem_of_mem_sides e).2,
    Or.inr (mem_of_mem_sides e).1, Or.inr (mem_of_mem_sides e).2]

/-- A vertex off both rims is off the spine. -/
theorem not_onSpine {t : Finset U} (ht : t ∈ D₁ ∪ D₂) {y : U} (hy : y ∈ t)
    (h₁ : y ∉ I :: u ++ J :: zs.reverse) (h₂ : y ∉ J :: u' ++ I :: zs) :
    ¬OnSpine S.toMap (chordEdges K π W I J zs) (π y) := fun hs => by
  have hy' : ¬(y ∈ W ∨ y ∈ zs) := mt h.mem_rims.2 (not_or.2 ⟨h₁, h₂⟩)
  obtain ⟨a, ha, e⟩ := h.onSpine S hs
  obtain ⟨s, hs, has⟩ := h.exists_mem ha
  obtain rfl := h.immersed.injOn_inner t ht y hy s hs a has (fun e => hy' (Or.inl e)) e.symm
  exact hy' ha

omit S in
/-- An edge lifts to two vertices of one triangle. -/
theorem exists_lift (d : K.Dart) : ∃ t ∈ D₁ ∪ D₂, ∃ a ∈ t, ∃ b ∈ t, π a = d.1.1 ∧ π b = d.1.2 := by
  obtain ⟨-, t, ht, hsub⟩ := (h.faces _).1 d.2.2
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_image] at hsub
  obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := hsub
  exact ⟨t, ht, a, ha, b, hb, ea, eb⟩

omit S in
/-- Consecutive sides of the two rims do not turn back. -/
theorem turn_rims {a b c : U}
    (hh : ((a, b) ∈ sides (I :: u ++ J :: zs.reverse) ∧
        (b, c) ∈ sides (I :: u ++ J :: zs.reverse)) ∨
      ((a, b) ∈ sides (J :: u' ++ I :: zs) ∧ (b, c) ∈ sides (J :: u' ++ I :: zs))) :
    π a ≠ π c := by
  intro e
  have hac : a ≠ c := fun e' => by
    rcases hh with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    exacts [side_swap_notMem h.disc₁.nodup h.disc₁.three_le_length h₁ (e' ▸ h₂),
      side_swap_notMem h.disc₂.nodup h.disc₂.three_le_length h₁ (e' ▸ h₂)]
  have hs : ((a, b) ∈ sides (I :: u ++ J :: zs.reverse) ∨ (a, b) ∈ sides (J :: u' ++ I :: zs)) ∧
      ((b, c) ∈ sides (I :: u ++ J :: zs.reverse) ∨ (b, c) ∈ sides (J :: u' ++ I :: zs)) :=
    hh.elim (fun p => ⟨Or.inl p.1, Or.inl p.2⟩) fun p => ⟨Or.inr p.1, Or.inr p.2⟩
  have hmem : ∀ {x y : U}, ((x, y) ∈ sides (I :: u ++ J :: zs.reverse) ∨
      (x, y) ∈ sides (J :: u' ++ I :: zs)) → (x ∈ W ∨ x ∈ zs) ∧ (y ∈ W ∨ y ∈ zs) := fun hp =>
    ⟨h.mem_rims.1 (hp.imp (fun e => (mem_of_mem_sides e).1) fun e => (mem_of_mem_sides e).1),
      h.mem_rims.1 (hp.imp (fun e => (mem_of_mem_sides e).2) fun e => (mem_of_mem_sides e).2)⟩
  obtain ⟨ha, hb⟩ := hmem hs.1
  obtain ⟨-, hc⟩ := hmem hs.2
  have hinner : ∀ {x y : U}, x ∈ zs → y ∈ W ∨ y ∈ zs → π x = π y → x = y := fun hx hy e => by
    obtain ⟨t, ht, hxt⟩ := h.exists_mem (Or.inr hx)
    obtain ⟨s, hs, hys⟩ := h.exists_mem hy
    exact h.immersed.injOn_inner t ht _ hxt s hs _ hys (h.notMem_rim hx) e
  rcases ha with ha | ha
  swap
  · exact hac (hinner ha hc e)
  rcases hc with hc | hc
  swap
  · exact hac (hinner hc (Or.inl ha) e.symm).symm
  have key : ∀ {p : U × U}, (p ∈ sides (I :: u ++ J :: zs.reverse) ∨
      p ∈ sides (J :: u' ++ I :: zs)) → p ∈ sides W ∨ (p.1 ∈ zs ∨ p.2 ∈ zs) ∧
        ∀ x, x = p.1 ∨ x = p.2 → x ∈ I :: u ++ J :: u' → x = I ∨ x = J := fun {p} hp =>
    (sides_rims h.chord_ne h.nodup (hp.imp_right fun e => (mem_sides_append_comm _ _).1 e)).imp_left
      (mem_sides_iff_of_isRotated h.rim).1
  rcases hb with hb | hb
  · have hno : ∀ {x}, x ∈ W → x ∉ zs := fun hx hz => h.notMem_rim hz hx
    exact h.turn a b c ((key hs.1).resolve_right fun h' => h'.1.elim (hno ha) (hno hb))
      ((key hs.2).resolve_right fun h' => h'.1.elim (hno hb) (hno hc)) e
  · have ha' := ((key hs.1).resolve_left fun e' =>
      h.notMem_rim hb (mem_of_mem_sides e').2).2 a (Or.inl rfl) (h.mem_rim.1 ha)
    have hc' := ((key hs.2).resolve_left fun e' =>
      h.notMem_rim hb (mem_of_mem_sides e').1).2 c (Or.inr rfl) (h.mem_rim.1 hc)
    rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl
    exacts [hac rfl, h.ends_ne e, h.ends_ne e.symm, hac rfl]

/-- **The rim and the chord are a full spine.** -/
theorem isFullSpine :
    IsFullSpine S.toMap (Set.range Sum.inl) (chordEdges K π W I J zs) := by
  refine isFullSpine_discClosure S (fun d hd hd' => ?_) (fun t ht => ?_) fun d hd => ?_
  · obtain ⟨t, ht, a, ha, b, hb, ea, eb⟩ := h.exists_lift d
    have hne : a ≠ b := fun e => d.2.1 (by rw [← ea, ← eb, e])
    have hon : ∀ y ∈ t, OnSpine S.toMap (chordEdges K π W I J zs) (π y) →
        (t ∈ D₁ → y ∈ I :: u ++ J :: zs.reverse) ∧ (t ∈ D₂ → y ∈ J :: u' ++ I :: zs) :=
      fun y hy hs => ⟨fun h₁ => by_contra fun hn =>
          h.not_onSpine S ht hy hn ((h.notMem_other hy).1 h₁ hn) hs,
        fun h₂ => by_contra fun hn => h.not_onSpine S ht hy ((h.notMem_other hy).2 h₂ hn) hn hs⟩
    have ha' := hon a ha (ea ▸ hd)
    have hb' := hon b hb (eb ▸ hd')
    refine h.edge_mem ?_ (show d.1 = (π a, π b) by rw [ea, eb])
    rcases Finset.mem_union.1 ht with h' | h'
    · exact Or.inl (h.immersed₁.isSide t h' a ha b hb (ha'.1 h') (hb'.1 h') hne)
    · exact Or.inr (h.immersed₂.isSide t h' a ha b hb (ha'.2 h') (hb'.2 h') hne)
  · obtain ⟨-, s, hs, hsub⟩ := (h.faces _).1 t.2.2.2
    obtain ⟨y, hy, h₁, h₂⟩ : ∃ y ∈ s, y ∉ I :: u ++ J :: zs.reverse ∧
        y ∉ J :: u' ++ I :: zs := by
      rcases Finset.mem_union.1 hs with h' | h'
      · obtain ⟨y, hy, hyw⟩ := h.immersed₁.exists_inner s h'
        exact ⟨y, hy, hyw, (h.notMem_other hy).1 h' hyw⟩
      · obtain ⟨y, hy, hyw⟩ := h.immersed₂.exists_inner s h'
        exact ⟨y, hy, (h.notMem_other hy).2 h' hyw, hyw⟩
    have hcard : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, t.2.1.ne, (t.2.1.trans t.2.2.1).ne, t.2.2.1.ne, rfl⟩
    have heq := Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_le.trans (by rw [hcard, h.disc.card_eq hs]))
    have hmem : π y ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) :=
      heq ▸ Finset.mem_image_of_mem π hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hoff := h.not_onSpine S hs hy h₁ h₂
    rcases hmem with e | e | e <;> rw [e] at hoff
    exacts [hoff ht.1, hoff ht.2.1, hoff ht.2.2]
  · obtain ⟨a, b, hab, hd'⟩ := h.exists_side hd
    have nbr : ∀ {w : List U}, (∀ {a b}, IsSide w a b →
          IsSide (I :: u ++ J :: zs.reverse) a b ∨ IsSide (J :: u' ++ I :: zs) a b) →
        (∀ {a b c}, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) → IsSide w a b →
        ∃ d' : K.Dart, d' ≠ d ∧ d'.1.1 = d.1.1 ∧ d'.edge ∈ chordEdges K π W I J zs := by
      intro w hw hturn hw'
      obtain ⟨c, hc, hne⟩ : ∃ c, IsSide w a c ∧ π c ≠ π b := by
        rcases hw' with e | e
        · obtain ⟨-, c, hc⟩ := exists_mem_sides (mem_of_mem_sides e).1
          exact ⟨c, Or.inr hc, hturn hc e⟩
        · obtain ⟨⟨c, hc⟩, -⟩ := exists_mem_sides (mem_of_mem_sides e).2
          exact ⟨c, Or.inl hc, (hturn e hc).symm⟩
      have hst : π a ≠ π c ∧ ({π a, π c} : Finset (Fin n)) ∈ K.faces := by
        rcases hw hc with (e | e) | (e | e)
        exacts [h.step (Or.inl e),
          ⟨(h.step (Or.inl e)).1.symm, Finset.pair_comm (π c) (π a) ▸ (h.step (Or.inl e)).2⟩,
          h.step (Or.inr e),
          ⟨(h.step (Or.inr e)).1.symm, Finset.pair_comm (π c) (π a) ▸ (h.step (Or.inr e)).2⟩]
      refine ⟨⟨(π a, π c), hst⟩, fun e => hne ?_, (congrArg Prod.fst hd').symm,
        h.edge_mem (hw hc) rfl⟩
      exact (congrArg (fun d : K.Dart => d.1.2) e).trans (congrArg Prod.snd hd')
    rcases hab with hab | hab
    exacts [nbr Or.inl (fun h₁ h₂ => h.turn_rims (Or.inl ⟨h₁, h₂⟩)) hab,
      nbr Or.inr (fun h₁ h₂ => h.turn_rims (Or.inr ⟨h₁, h₂⟩)) hab]

/-- A triangle through two lifts of the ends of a dart is on one side of it. -/
theorem exists_cell {d : K.Dart} {t : Finset U} (ht : t ∈ D₁ ∪ D₂) {a b : U} (ha : a ∈ t)
    (hb : b ∈ t) (ea : π a = d.1.1) (eb : π b = d.1.2) :
    ∃ T : K.OrdTriangle, ({T.1.1, T.1.2.1, T.1.2.2} : Finset (Fin n)) = t.image π ∧
      (S.toMap.face d = Sum.inl T ∨ S.toMap.face (S.toMap.flip d) = Sum.inl T) := by
  have hne : a ≠ b := fun e => d.2.1 (by rw [← ea, ← eb, e])
  obtain ⟨z, hz, hzab⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({a, b} : Finset U))
    (t := t) (lt_of_le_of_lt Finset.card_le_two (by rw [h.disc.card_eq ht]; omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzab
  have hinj := h.immersed.injOn_triangle ht
  have e : t = {a, b, z} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, ha, hb, hz])
    (by rw [h.disc.card_eq ht, Finset.card_eq_three.2
      ⟨a, b, z, hne, fun e => hzab.1 e.symm, fun e => hzab.2 e.symm, rfl⟩])).symm
  have himg : t.image π = {π a, π b, π z} := by simp [e, Finset.image_insert]
  have hf : ({π a, π b, π z} : Finset (Fin n)) ∈ K.faces :=
    (h.faces _).2 ⟨Finset.insert_nonempty _ _, t, ht, himg ▸ Finset.Subset.refl _⟩
  rcases isRead_or (S := S) hf (fun e => hne (hinj ha hb e)) (fun e => hzab.1 (hinj hz ha e.symm))
    (fun e => hzab.2 (hinj hz hb e.symm)) with hr | hr
  · obtain ⟨d', T, hd', hface, hT⟩ := hr
    obtain rfl : d' = d := Subtype.ext (hd'.trans (Prod.ext ea eb))
    exact ⟨T, hT.trans himg.symm, Or.inl hface⟩
  · obtain ⟨d', T, hd', hface, hT⟩ := hr.rotate
    obtain rfl : d' = S.toMap.flip d := Subtype.ext (by
      show d'.1 = (d.1.2, d.1.1)
      rw [hd', ea, eb])
    refine ⟨T, hT.trans (himg.trans ?_).symm, Or.inr hface⟩
    exact Finset.insert_comm (π a) (π b) {π z}

/-- An edge in two triangles is between two triangles. -/
theorem face_mem_of_two {d : K.Dart} {t s : Finset U} (ht : t ∈ D₁ ∪ D₂) (hs : s ∈ D₁ ∪ D₂)
    (hne : t ≠ s) {a b a' b' : U} (ha : a ∈ t) (hb : b ∈ t) (ha' : a' ∈ s) (hb' : b' ∈ s)
    (ea : π a = d.1.1) (eb : π b = d.1.2) (ea' : π a' = d.1.1) (eb' : π b' = d.1.2) :
    S.toMap.face d ∈ Set.range Sum.inl := by
  obtain ⟨T, hT, hface | hface⟩ := h.exists_cell S ht ha hb ea eb
  · exact ⟨T, hface.symm⟩
  obtain ⟨T', hT', hface' | hface'⟩ := h.exists_cell S hs ha' hb' ea' eb'
  · exact ⟨T', hface'.symm⟩
  obtain rfl : T = T' := Sum.inl.inj (hface.symm.trans hface')
  exact absurd (h.immersed.eq_of_image_eq h.disc ht hs (hT.symm.trans hT')) hne

/-- The discs lie along the rim. -/
theorem face_mem {d : K.Dart} (hd : d.edge ∉ pairEdges K (sides (W.map π))) :
    S.toMap.face d ∈ Set.range Sum.inl := by
  obtain ⟨t, ht, a, ha, b, hb, ea, eb⟩ := h.exists_lift d
  have hside : ¬IsSide W a b := fun e => hd (edge_mem_pairEdges.2 (by
    rw [sides_map, List.mem_map, List.mem_map]
    refine e.imp (fun e => ⟨_, e, Prod.ext ea eb⟩) fun e => ⟨_, e, Prod.ext eb ea⟩))
  obtain ⟨s, hs, hne, ha', hb'⟩ := h.disc.exists_other ht ha hb
    (fun e => d.2.1 (by rw [← ea, ← eb, e])) hside
  exact h.face_mem_of_two S ht hs hne.symm ha hb ha' hb' ea eb ea eb

/-- An edge under two sides of the rim is between two triangles. -/
theorem face_mem_of_sides {d : K.Dart} {p q : U × U} (hp : p ∈ sides W) (hq : q ∈ sides W)
    (hpq : p ≠ q) (ep : d.1 = (π p.1, π p.2) ∨ d.1 = (π p.2, π p.1))
    (eq : d.1 = (π q.1, π q.2) ∨ d.1 = (π q.2, π q.1)) :
    S.toMap.face d ∈ Set.range Sum.inl := by
  obtain ⟨t, ht, hp₁, hp₂⟩ := h.disc.exists_mem_side hp
  obtain ⟨s, hs, hq₁, hq₂⟩ := h.disc.exists_mem_side hq
  have lift : ∀ {r : U × U} {t : Finset U}, r.1 ∈ t → r.2 ∈ t →
      (d.1 = (π r.1, π r.2) ∨ d.1 = (π r.2, π r.1)) →
      ∃ a ∈ t, ∃ b ∈ t, π a = d.1.1 ∧ π b = d.1.2 ∧ (r = (a, b) ∨ r = (b, a)) :=
    fun {r t} h₁ h₂ er => er.elim
      (fun e => ⟨r.1, h₁, r.2, h₂, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm,
        Or.inl rfl⟩)
      fun e => ⟨r.2, h₂, r.1, h₁, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm,
        Or.inr rfl⟩
  obtain ⟨a, ha, b, hb, ea, eb, hpab⟩ := lift hp₁ hp₂ ep
  obtain ⟨a', ha', b', hb', ea', eb', hqab⟩ := lift hq₁ hq₂ eq
  refine h.face_mem_of_two S ht hs (fun e => ?_) ha hb ha' hb' ea eb ea' eb'
  subst e
  have hinj := h.immersed.injOn_triangle ht
  obtain rfl : a = a' := hinj ha ha' (ea.trans ea'.symm)
  obtain rfl : b = b' := hinj hb hb' (eb.trans eb'.symm)
  have hsw := side_swap_notMem h.disc.nodup h.disc.three_le_length hp
  rcases hpab with rfl | rfl <;> rcases hqab with rfl | rfl
  exacts [hpq rfl, hsw hq, hsw hq, hpq rfl]

/-- The spine is connected. -/
theorem joined (Γ : Set K.OrdEdge) (hΓ : chordEdges K π W I J zs ⊆ Γ) {x y : Fin n}
    (hx : OnSpine S.toMap (chordEdges K π W I J zs) x)
    (hy : OnSpine S.toMap (chordEdges K π W I J zs) y) :
    Relation.ReflTransGen (fun a b => ∃ d, S.toMap.edge d ∈ Γ ∧ S.toMap.vert d = a ∧
      S.toMap.vert (S.toMap.flip d) = b) x y := by
  have hps := fun p => h.step_map (p := p)
  have hW : ∀ p ∈ pairs (W.map π ++ (W.map π).take 1),
      p ∈ sides (W.map π) ++ pairs ((I :: zs ++ [J]).map π) := fun p hp =>
    List.mem_append_left _ hp
  have hL : ∀ p ∈ pairs ((I :: zs ++ [J]).map π),
      p ∈ sides (W.map π) ++ pairs ((I :: zs ++ [J]).map π) := fun p hp =>
    List.mem_append_right _ hp
  have hI : π I ∈ W.map π ++ (W.map π).take 1 :=
    List.mem_append_left _ (List.mem_map_of_mem (h.mem_rim.2 (by simp)))
  have key : ∀ {z}, OnSpine S.toMap (chordEdges K π W I J zs) z →
      Relation.ReflTransGen (fun a b => ∃ d, S.toMap.edge d ∈ Γ ∧ S.toMap.vert d = a ∧
        S.toMap.vert (S.toMap.flip d) = b) z (π I) ∧
      Relation.ReflTransGen (fun a b => ∃ d, S.toMap.edge d ∈ Γ ∧ S.toMap.vert d = a ∧
        S.toMap.vert (S.toMap.flip d) = b) (π I) z := by
    intro z hz
    obtain ⟨a, ha | ha, rfl⟩ := h.onSpine S hz
    · have ha' : π a ∈ W.map π ++ (W.map π).take 1 :=
        List.mem_append_left _ (List.mem_map_of_mem ha)
      exact ⟨reflTransGen_pairs S hps hW hΓ ha' hI, reflTransGen_pairs S hps hW hΓ hI ha'⟩
    · have ha' : π a ∈ (I :: zs ++ [J]).map π := List.mem_map_of_mem (by simp [ha])
      have hI' : π I ∈ (I :: zs ++ [J]).map π := List.mem_map_of_mem (by simp)
      exact ⟨reflTransGen_pairs S hps hL hΓ ha' hI', reflTransGen_pairs S hps hL hΓ hI' ha'⟩
  exact (key hx).1.trans (key hy).2

/-- **One sense along both rims.**  At every corner the darts of the rims follow each other among
the edges of the rim and the chord, in one order for all corners. -/
theorem exists_sense : ∃ σ : Bool, ∀ w, w = I :: u ++ J :: zs.reverse ∨ w = J :: u' ++ I :: zs →
    ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → ∀ x y : K.Dart, x.1 = (π a, π b) →
      y.1 = (π b, π c) →
        cond σ (IsNextIn S.toMap (chordEdges K π W I J zs) y (S.toMap.flip x))
          (IsNextIn S.toMap (chordEdges K π W I J zs) (S.toMap.flip x) y) := by
  have hK : ∀ t ∈ D₁ ∪ D₂, t.image π ∈ K.faces := fun t ht =>
    (h.faces _).2 ⟨(Finset.card_pos.1 (by rw [h.disc.card_eq ht]; omega)).image π, t, ht,
      Finset.Subset.refl _⟩
  obtain ⟨σ₁, hall₁, hturn₁⟩ := exists_rim_sense (S := S) h.disc h.immersed hK h.disc₁ h.immersed₁
    Finset.subset_union_left (Γ := chordEdges K π W I J zs) fun t ht y hy hyw =>
      h.not_onSpine S (Finset.mem_union_left _ ht) hy hyw ((h.notMem_other hy).1 ht hyw)
  obtain ⟨σ₂, hall₂, hturn₂⟩ := exists_rim_sense (S := S) h.disc h.immersed hK h.disc₂ h.immersed₂
    Finset.subset_union_right (Γ := chordEdges K π W I J zs) fun t ht y hy hyw =>
      h.not_onSpine S (Finset.mem_union_right _ ht) hy ((h.notMem_other hy).2 ht hyw) hyw
  obtain ⟨z, zs', hz⟩ := List.exists_cons_of_ne_nil h.chord_ne
  have hσ : σ₁ = σ₂ := by
    refine eq_of_readsSide_swap h.disc h.immersed Finset.subset_union_left
      Finset.subset_union_right (fun t ht => h.disjoint ht) (hall₁ (z, I) ?_) (hall₂ (I, z) ?_)
    · rw [sides_glue, List.mem_append,
        show J :: zs.reverse ++ [I] = (I :: zs ++ [J]).reverse by simp,
        mem_pairs_reverse, hz]
      exact Or.inr (by simp [pairs_cons_cons])
    · rw [sides_glue, List.mem_append, hz]
      exact Or.inr (by simp [pairs_cons_cons])
  refine ⟨σ₁, fun w hw => ?_⟩
  rcases hw with rfl | rfl
  exacts [hturn₁, hσ ▸ hturn₂]

/-- The steps of the chord are off the rim. -/
theorem chord_notMem {p : Fin n × Fin n} (hp : p ∈ pairs ((I :: zs ++ [J]).map π)) :
    p.1 ∉ W.map π ∨ p.2 ∉ W.map π := by
  rw [pairs_map, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have key : ∀ {x}, x ∈ zs → π x ∉ W.map π := fun hx e => by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 e
    obtain ⟨t, ht, hxt⟩ := h.exists_mem (Or.inr hx)
    obtain ⟨s, hs, hys⟩ := h.exists_mem (Or.inl hy)
    exact h.notMem_rim hx
      (h.immersed.injOn_inner t ht _ hxt s hs _ hys (h.notMem_rim hx) e.symm ▸ hy)
  exact (exists_mem_of_mem_pairs h.chord_ne hq).imp key key

/-- The image of the chord is a simple path. -/
theorem nodup_chord : ((I :: zs ++ [J]).map π).Nodup := by
  have hz : zs.Nodup := ((List.nodup_append.1 h.disc₂.nodup).2.1.of_cons)
  have hL : (I :: zs ++ [J]).Nodup := by
    have := h.disc₂.nodup
    simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_cons,
      List.mem_append, not_or] at this
    simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
      List.mem_singleton, not_or]
    exact ⟨⟨this.2.2.1.1, fun e => this.1.2.1 e.symm⟩, hz, ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun a ha b hb e => this.1.2.2 (hb ▸ e ▸ ha)⟩
  refine (List.nodup_map_iff_inj_on hL).2 fun x hx y hy e => ?_
  have hmem : ∀ {x}, x ∈ I :: zs ++ [J] → x ∈ W ∨ x ∈ zs := fun {x} hx => by
    rw [h.mem_rim]
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hx ⊢
    tauto
  rcases hmem hx with hxW | hxz
  · rcases hmem hy with hyW | hyz
    · have hx' : x = I ∨ x = J := by
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hx
        exact hx.imp_right fun e => e.resolve_left fun e => h.notMem_rim e hxW
      have hy' : y = I ∨ y = J := by
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hy
        exact hy.imp_right fun e => e.resolve_left fun e => h.notMem_rim e hyW
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      exacts [rfl, absurd e h.ends_ne, absurd e.symm h.ends_ne, rfl]
    · obtain ⟨t, ht, hyt⟩ := h.exists_mem (Or.inr hyz)
      obtain ⟨s, hs, hxs⟩ := h.exists_mem (Or.inl hxW)
      exact (h.immersed.injOn_inner t ht _ hyt s hs _ hxs (h.notMem_rim hyz) e.symm).symm
  · obtain ⟨t, ht, hxt⟩ := h.exists_mem (Or.inr hxz)
    obtain ⟨s, hs, hys⟩ := h.exists_mem (hmem hy)
    exact h.immersed.injOn_inner t ht _ hxt s hs _ hys (h.notMem_rim hxz) e

omit S in
/-- The run beside the chord, read towards the end of a path that ends it, is simple and lies on
the rim, and starts and ends at the ends of the chord. -/
theorem exists_run (hrun : ((I :: u ++ [J]).map π).Nodup) {x y : Fin n} {r : List (Fin n)}
    (hsuf : x :: r ++ [y] <:+ (I :: u ++ [J]).map π ∨
      x :: r ++ [y] <:+ ((I :: u ++ [J]).map π).reverse) :
    ∃ pre c s, pre ++ [x] = c :: s ∧ (pre ++ (x :: r ++ [y])).Nodup ∧
      (∀ p ∈ pairs (pre ++ (x :: r ++ [y])), p ∈ sides (W.map π) ∨ p.swap ∈ sides (W.map π)) ∧
      (∀ z ∈ pre ++ (x :: r ++ [y]), z ∈ W.map π) ∧
      (c = π I ∧ y = π J ∨ c = π J ∧ y = π I) := by
  obtain ⟨pre, hpre⟩ : ∃ pre, ((I :: u ++ [J]).map π = pre ++ (x :: r ++ [y]) ∨
      ((I :: u ++ [J]).map π).reverse = pre ++ (x :: r ++ [y])) :=
    hsuf.elim (fun ⟨pre, e⟩ => ⟨pre, Or.inl e.symm⟩) fun ⟨pre, e⟩ => ⟨pre, Or.inr e.symm⟩
  obtain ⟨c, s, es⟩ : ∃ c s, pre ++ [x] = c :: s := List.exists_cons_of_ne_nil (by simp)
  have e₁ : pre ++ (x :: r ++ [y]) = (c :: s) ++ (r ++ [y]) := by rw [← es]; simp
  refine ⟨pre, c, s, es, ?_, fun p hp => ?_, fun z hz => ?_, ?_⟩
  · rcases hpre with e | e <;> rw [← e]
    exacts [hrun, List.nodup_reverse.2 hrun]
  · have : p ∈ pairs ((I :: u ++ [J]).map π) ∨ p.swap ∈ pairs ((I :: u ++ [J]).map π) := by
      rcases hpre with e | e <;> rw [← e] at hp
      exacts [Or.inl hp, Or.inr ((mem_pairs_reverse _).1 hp)]
    simp only [pairs_map, sides_map, List.mem_map] at this ⊢
    have hsub : ∀ q ∈ pairs (I :: u ++ [J]), q ∈ sides W := fun q hq =>
      (mem_sides_iff_of_isRotated h.rim).1
        (by rw [sides_glue]; exact List.mem_append_left _ hq)
    exact this.imp (fun ⟨q, hq, e⟩ => ⟨q, hsub q hq, e⟩) fun ⟨q, hq, e⟩ => ⟨q, hsub q hq, e⟩
  · have : z ∈ (I :: u ++ [J]).map π := by
      rcases hpre with e | e <;> rw [← e] at hz
      exacts [hz, List.mem_reverse.1 hz]
    obtain ⟨b, hb, e⟩ := List.mem_map.1 this
    exact List.mem_map.2 ⟨b, h.mem_rim.2 (by
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hb ⊢
      tauto), e⟩
  · rcases hpre with e | e
    · have hh := congrArg List.head? (e.trans e₁)
      have hl := congrArg List.getLast? (e.trans (List.append_assoc pre (x :: r) [y]).symm)
      rw [List.getLast?_map, List.getLast?_concat, List.getLast?_concat] at hl
      simp at hh hl
      exact Or.inl ⟨hh.symm, hl.symm⟩
    · have hh := congrArg List.head? (e.trans e₁)
      have hl := congrArg List.getLast? (e.trans (List.append_assoc pre (x :: r) [y]).symm)
      rw [List.head?_reverse, List.getLast?_map, List.getLast?_concat] at hh
      rw [List.getLast?_reverse, List.getLast?_concat] at hl
      simp at hh hl
      exact Or.inr ⟨hh.symm, hl.symm⟩

/-- The chord, with the rest of the run, joins the ends of the path. -/
theorem exists_detour {x y c : Fin n} {r pre s : List (Fin n)} (hs : pre ++ [x] = c :: s)
    (hnd : (pre ++ (x :: r ++ [y])).Nodup)
    (hold : ∀ p ∈ pairs (pre ++ (x :: r ++ [y])),
      p ∈ sides (W.map π) ∨ p.swap ∈ sides (W.map π))
    (hW : ∀ z ∈ pre ++ (x :: r ++ [y]), z ∈ W.map π)
    (hc : c = π I ∧ y = π J ∨ c = π J ∧ y = π I) :
    Relation.ReflTransGen (fun a b => ∃ d, S.toMap.edge d ∈ chordEdges K π W I J zs \
        pairEdges K (pairs (x :: r ++ [y])) ∧
      S.toMap.vert d = a ∧ S.toMap.vert (S.toMap.flip d) = b) x y ∧
    Relation.ReflTransGen (fun a b => ∃ d, S.toMap.edge d ∈ chordEdges K π W I J zs \
        pairEdges K (pairs (x :: r ++ [y])) ∧
      S.toMap.vert d = a ∧ S.toMap.vert (S.toMap.flip d) = b) y x := by
  have hpre : ∀ {p}, p ∈ pairs (pre ++ [x]) → p ∈ pairs (pre ++ (x :: r ++ [y])) := fun hp => by
    rw [List.cons_append, pairs_append_cons]
    exact List.mem_append_left _ hp
  have hpsW : ∀ p ∈ sides (W.map π), p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K.faces := fun p hp =>
    h.step_map (List.mem_append_left _ hp)
  have hp₁ : ∀ p ∈ pairs (pre ++ [x]) ++ pairs ((I :: zs ++ [J]).map π),
      p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K.faces := fun p hp => (List.mem_append.1 hp).elim
    (fun hp => (hold p (hpre hp)).elim (hpsW p) fun e =>
      ⟨(hpsW _ e).1.symm, Finset.pair_comm p.2 p.1 ▸ (hpsW _ e).2⟩)
    fun hp => h.step_map (List.mem_append_right _ hp)
  have hsub : pairEdges K (pairs (pre ++ [x]) ++ pairs ((I :: zs ++ [J]).map π)) ⊆
      chordEdges K π W I J zs \ pairEdges K (pairs (x :: r ++ [y])) := by
    intro e he
    obtain ⟨d, rfl⟩ := Dart.edge_surjective e
    rw [pairEdges_append] at he
    have hends : d.edge ∈ pairEdges K (pairs (x :: r ++ [y])) →
        d.1.1 ∈ x :: r ++ [y] ∧ d.1.2 ∈ x :: r ++ [y] := fun hΔ =>
      (edge_mem_pairEdges.1 hΔ).elim mem_of_mem_pairs fun e => (mem_of_mem_pairs e).symm
    rcases he with he | he <;> rw [edge_mem_pairEdges] at he
    · refine ⟨?_, fun hΔ => ?_⟩
      · rw [chordEdges, pairEdges_append]
        refine Or.inl (edge_mem_pairEdges.2 ?_)
        rcases he with he | he
        · exact hold _ (hpre he)
        · exact (hold _ (hpre he)).symm.imp (fun e => by rwa [Prod.swap_swap] at e) id
      · obtain ⟨hd₁, hd₂⟩ := hends hΔ
        have hx : ∀ {z}, z ∈ pre ++ [x] → z ∈ x :: r ++ [y] → z = x := fun {z} hz hz' =>
          (List.mem_append.1 hz).elim
            (fun e => absurd rfl ((List.nodup_append.1 hnd).2.2 z e z hz'))
            List.mem_singleton.1
        rcases he with he | he <;> obtain ⟨m₁, m₂⟩ := mem_of_mem_pairs he
        exacts [d.2.1 ((hx m₁ hd₁).trans (hx m₂ hd₂).symm),
          d.2.1 ((hx m₂ hd₁).trans (hx m₁ hd₂).symm)]
    · refine ⟨?_, fun hΔ => ?_⟩
      · rw [chordEdges, pairEdges_append]
        exact Or.inr (edge_mem_pairEdges.2 he)
      · obtain ⟨hd₁, hd₂⟩ := hends hΔ
        have m₁ := hW _ (List.mem_append_right _ hd₁)
        have m₂ := hW _ (List.mem_append_right _ hd₂)
        rcases he with he | he
        exacts [(h.chord_notMem he).elim (fun hn => hn m₁) fun hn => hn m₂,
          (h.chord_notMem he).elim (fun hn => hn m₂) fun hn => hn m₁]
  have hx : x ∈ pre ++ [x] := by simp
  have hc' : c ∈ pre ++ [x] := hs ▸ List.mem_cons_self
  have hA : ∀ p ∈ pairs (pre ++ [x]), p ∈ pairs (pre ++ [x]) ++
      pairs ((I :: zs ++ [J]).map π) := fun p hp => List.mem_append_left _ hp
  have hB : ∀ p ∈ pairs ((I :: zs ++ [J]).map π), p ∈ pairs (pre ++ [x]) ++
      pairs ((I :: zs ++ [J]).map π) := fun p hp => List.mem_append_right _ hp
  obtain ⟨hcI, hyI⟩ : c ∈ (I :: zs ++ [J]).map π ∧ y ∈ (I :: zs ++ [J]).map π := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  exact ⟨(reflTransGen_pairs S hp₁ hA hsub hx hc').trans
      (reflTransGen_pairs S hp₁ hB hsub hcI hyI),
    (reflTransGen_pairs S hp₁ hB hsub hyI hcI).trans (reflTransGen_pairs S hp₁ hA hsub hc' hx)⟩

omit S in
/-- The inner points of the chord are off the image of the rim. -/
theorem notMem_image_rim {a : U} (ha : a ∈ zs) : π a ∉ W.map π := fun e => by
  obtain ⟨b, hb, eb⟩ := List.mem_map.1 e
  obtain ⟨t, ht, hat⟩ := h.exists_mem (Or.inr ha)
  obtain ⟨s, hs, hbs⟩ := h.exists_mem (Or.inl hb)
  exact h.notMem_rim ha
    (h.immersed.injOn_inner t ht _ hat s hs _ hbs (h.notMem_rim ha) eb.symm ▸ hb)

/-- The chord adds one edge more than vertices. -/
theorem natCard_chordEdges (hcard : {z | z ∈ W.map π}.ncard + Nat.card ι =
      (pairEdges K (sides (W.map π))).ncard + 1) :
    {z | OnSpine S.toMap (chordEdges K π W I J zs) z}.ncard + Nat.card ι =
      (chordEdges K π W I J zs).ncard := by
  have hL := h.nodup_chord
  have hLz : (zs.map π).Nodup :=
    (List.nodup_append.1 (by simpa using (List.nodup_cons.1 hL).2)).1
  have hV : {z | OnSpine S.toMap (chordEdges K π W I J zs) z} =
      {z | z ∈ W.map π} ∪ {z | z ∈ zs.map π} := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := h.onSpine S hz
      exact ha.imp List.mem_map_of_mem List.mem_map_of_mem
    · rintro (hz | hz) <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz <;>
        refine (onSpine_pairEdges S fun p => h.step_map (p := p)).2 ?_
      · obtain ⟨⟨b, hb⟩, -⟩ := exists_mem_sides ha
        exact ⟨(π a, π b), List.mem_append_left _ (by
          rw [sides_map]; exact List.mem_map.2 ⟨_, hb, rfl⟩), Or.inl rfl⟩
      · have : a ∈ (pairs (I :: zs ++ [J])).map Prod.fst := by
          rw [List.cons_append, map_fst_pairs, ← List.cons_append, List.dropLast_concat]
          exact List.mem_cons_of_mem _ ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 this
        exact ⟨(π p.1, π p.2), List.mem_append_right _ (by
          rw [pairs_map]; exact List.mem_map.2 ⟨_, hp, rfl⟩), Or.inl rfl⟩
  have hdV : Disjoint {z | z ∈ W.map π} {z | z ∈ zs.map π} := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz'
    exact h.notMem_image_rim ha hz
  have hdE : Disjoint (pairEdges K (sides (W.map π)))
      (pairEdges K (pairs ((I :: zs ++ [J]).map π))) := by
    refine Set.disjoint_left.2 fun e he he' => ?_
    rcases he with e₁ | e₁ <;> rcases he' with e₂ | e₂ <;>
      have m := mem_of_mem_sides e₁ <;>
      exact (h.chord_notMem e₂).elim (fun hn => hn (by first | exact m.1 | exact m.2))
        fun hn => hn (by first | exact m.2 | exact m.1)
  have : Finite K.OrdEdge := Subtype.finite
  have hzcard : {z | z ∈ zs.map π}.ncard = zs.length := by
    rw [← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hLz,
      List.length_map]
  rw [hV, Set.ncard_union_eq hdV, hzcard, chordEdges, pairEdges_append,
    Set.ncard_union_eq hdE,
    ncard_pairEdges_pairs hL fun p hp => h.step_map (List.mem_append_right _ hp)]
  simp only [List.cons_append, List.map_cons, List.length_cons, List.length_map,
    List.length_append, List.map_append, List.map_nil, List.length_nil]
  omega

/-- **The spine without a path beside the chord.**  The path ends the run beside the chord, its
inner points have no other edge of the rim, its ends keep two other edges of the rim and it has a
triangle on both sides; the rim alone has one edge less than its vertices and the discs. -/
theorem isSphereSpine_star (hrun : ((I :: u ++ [J]).map π).Nodup) {x y : Fin n}
    {r : List (Fin n)} (hr : r ≠ [])
    (hsuf : x :: r ++ [y] <:+ (I :: u ++ [J]).map π ∨
      x :: r ++ [y] <:+ ((I :: u ++ [J]).map π).reverse)
    (hval : ∀ d : K.Dart, d.1.1 ∈ r → d.edge ∈ pairEdges K (sides (W.map π)) →
      d.edge ∈ pairEdges K (pairs (x :: r ++ [y])))
    (hends : ∀ z, z = x ∨ z = y → ∃ d₁ d₂ : K.Dart, d₁ ≠ d₂ ∧ d₁.1.1 = z ∧ d₂.1.1 = z ∧
      (d₁.edge ∈ pairEdges K (sides (W.map π)) ∧
        d₁.edge ∉ pairEdges K (pairs (x :: r ++ [y]))) ∧
      (d₂.edge ∈ pairEdges K (sides (W.map π)) ∧
        d₂.edge ∉ pairEdges K (pairs (x :: r ++ [y]))))
    (htwo : ∀ d : K.Dart, d.edge ∈ pairEdges K (pairs (x :: r ++ [y])) →
      S.toMap.face d ∈ Set.range Sum.inl)
    (hconn : ∀ d d', S.toMap.component d = S.toMap.component d')
    (hχ : ∀ d, S.toMap.componentEulerChar (S.toMap.component d) = 2)
    (hcard : {z | z ∈ W.map π}.ncard + Nat.card ι =
      (pairEdges K (sides (W.map π))).ncard + 1) :
    IsFullSpine S.toMap (Set.range Sum.inl)
        (chordEdges K π W I J zs \ pairEdges K (pairs (x :: r ++ [y]))) ∧
      IsSphereSpine S.toMap (Set.range Sum.inl)
        (chordEdges K π W I J zs \ pairEdges K (pairs (x :: r ++ [y]))) := by
  obtain ⟨pre, c, s, hs, hnd, hold, hW, hc⟩ := h.exists_run hrun hsuf
  set Δ := pairEdges K (pairs (x :: r ++ [y])) with hΔdef
  have hxy : (x :: r ++ [y]).Nodup := (List.nodup_append.1 hnd).2.1
  have hsubp : ∀ p ∈ pairs (x :: r ++ [y]), p ∈ pairs (pre ++ (x :: r ++ [y])) := fun p hp => by
    rw [List.cons_append, pairs_append_cons]
    exact List.mem_append_right _ hp
  have hpsW : ∀ p ∈ sides (W.map π), p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K.faces := fun p hp =>
    h.step_map (List.mem_append_left _ hp)
  have hstep : ∀ p ∈ pairs (x :: r ++ [y]), p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K.faces :=
    fun p hp => (hold p (hsubp p hp)).elim (hpsW p) fun e =>
      ⟨(hpsW _ e).1.symm, Finset.pair_comm p.2 p.1 ▸ (hpsW _ e).2⟩
  have hsubΓ : ∀ {d : K.Dart}, d.edge ∈ pairEdges K (sides (W.map π)) →
      d.edge ∈ chordEdges K π W I J zs := fun hd => by
    rw [chordEdges, pairEdges_append]
    exact Or.inl hd
  have hsub : Δ ⊆ chordEdges K π W I J zs := fun e he => by
    obtain ⟨d, rfl⟩ := Dart.edge_surjective e
    refine hsubΓ (edge_mem_pairEdges.2 ?_)
    rcases edge_mem_pairEdges.1 he with hd | hd
    · exact hold _ (hsubp _ hd)
    · exact (hold _ (hsubp _ hd)).symm.imp (fun e => by rwa [Prod.swap_swap] at e) id
  -- inner points and ends of the path
  have hmem : ∀ d : K.Dart, d.edge ∈ Δ → d.1.1 ∈ x :: r ++ [y] := fun d hd =>
    (edge_mem_pairEdges.1 hd).elim (fun e => (mem_of_mem_pairs e).1) fun e =>
      (mem_of_mem_pairs e).2
  have hcases : ∀ {z}, z ∈ x :: r ++ [y] → z ∉ r → z = x ∨ z = y := fun {z} hz hzr => by
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    exact hz.imp_right fun e => e.resolve_left hzr
  have hpath_step : ∀ d : K.Dart, S.toMap.edge d ∈ Δ →
      S.toMap.vert d ∈ {z | z ∈ r} ∨ S.toMap.vert (S.toMap.flip d) ∈ {z | z ∈ r} := by
    intro d hd
    rcases edge_mem_pairEdges.1 hd with e | e
    · exact exists_mem_of_mem_pairs hr e
    · exact (exists_mem_of_mem_pairs hr e).symm
  have hin : ∀ d : K.Dart, S.toMap.vert d ∈ {z | z ∈ r} →
      S.toMap.edge d ∈ chordEdges K π W I J zs → S.toMap.edge d ∈ Δ := by
    intro d hdr hd
    have hzr : d.1.1 ∈ r := hdr
    have hd' : d.edge ∈ chordEdges K π W I J zs := hd
    rw [chordEdges, pairEdges_append] at hd'
    refine hval d hzr (hd'.resolve_right fun hd'' => ?_)
    have hm : d.1.1 ∈ (I :: zs ++ [J]).map π :=
      (edge_mem_pairEdges.1 hd'').elim (fun e => (mem_of_mem_pairs e).1) fun e =>
        (mem_of_mem_pairs e).2
    obtain ⟨a, ha, e⟩ := List.mem_map.1 hm
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at ha
    have hzc : d.1.1 ≠ c := fun e => (List.nodup_append.1 (show ((c :: s) ++ (r ++ [y])).Nodup by
      rw [← hs]; simpa using hnd)).2.2 c List.mem_cons_self d.1.1
        (List.mem_append_left _ hzr) e.symm
    have hzy : d.1.1 ≠ y := fun e =>
      (List.nodup_append.1 (List.nodup_cons.1 hxy).2).2.2 d.1.1 hzr y List.mem_cons_self e
    rcases ha with rfl | ha | rfl
    · rcases hc with ⟨hc₁, -⟩ | ⟨-, hc₂⟩
      exacts [hzc (e.symm.trans hc₁.symm), hzy (e.symm.trans hc₂.symm)]
    · exact h.notMem_image_rim ha (e.symm ▸ hW _ (by simp [hzr]))
    · rcases hc with ⟨-, hc₂⟩ | ⟨hc₁, -⟩
      exacts [hzy (e.symm.trans hc₂.symm), hzc (e.symm.trans hc₁.symm)]
  have hends' : ∀ d : K.Dart, S.toMap.edge d ∈ Δ → S.toMap.vert d ∉ {z | z ∈ r} →
      ∃ d₁ d₂, d₁ ≠ d₂ ∧ S.toMap.vert d₁ = S.toMap.vert d ∧ S.toMap.vert d₂ = S.toMap.vert d ∧
        S.toMap.edge d₁ ∈ chordEdges K π W I J zs \ Δ ∧
        S.toMap.edge d₂ ∈ chordEdges K π W I J zs \ Δ := by
    intro d hd hdr
    obtain ⟨d₁, d₂, hne, e₁, e₂, ⟨m₁, n₁⟩, m₂, n₂⟩ := hends _ (hcases (hmem d hd) hdr)
    exact ⟨d₁, d₂, hne, e₁, e₂, ⟨hsubΓ m₁, n₁⟩, hsubΓ m₂, n₂⟩
  refine ⟨(h.isFullSpine S).sdiff hpath_step hin hends', ?_⟩
  have hjoin := h.exists_detour S hs hnd hold hW hc
  refine isSphereSpine_sdiff (R := {z | z ∈ r}) hconn hχ (fun d hd => h.face_mem S fun e =>
    hd (hsubΓ e)) htwo (fun v w hv hw => h.joined S _ (fun _ e => e) hv hw) hin hends' ?_ hsub
    (fun z hz => ?_) ?_ ?_ ?_
  · intro d d' hd hd' hdr hdr'
    show Relation.ReflTransGen _ d.1.1 d'.1.1
    rcases hcases (hmem d hd) hdr with e | e <;> rcases hcases (hmem d' hd') hdr' with e' | e' <;>
      rw [e, e']
    exacts [hjoin.1, hjoin.2]
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ pairs (x :: r ++ [y]), z = p.1 := by
      have : z ∈ (pairs (x :: r ++ [y])).map Prod.fst := by
        rw [List.cons_append, map_fst_pairs, ← List.cons_append, List.dropLast_concat]
        exact List.mem_cons_of_mem _ hz
      exact (List.mem_map.1 this).imp fun p hp => ⟨hp.1, hp.2.symm⟩
    exact ⟨⟨p, hstep _ hp⟩, rfl, hsub (edge_mem_pairEdges.2 (Or.inl hp))⟩
  · obtain ⟨z, r', rfl⟩ := List.exists_cons_of_ne_nil hr
    have hp : (x, z) ∈ pairs (x :: (z :: r') ++ [y]) := by simp [pairs_cons_cons]
    exact ⟨⟨(x, z), hstep _ hp⟩, edge_mem_pairEdges.2 (Or.inl hp),
      fun e => (List.nodup_cons.1 hxy).1 (List.mem_append_left _ e)⟩
  · rw [natCard_notMem_range_inl]
    exact h.natCard_chordEdges S hcard
  · rw [hΔdef, ncard_pairEdges_pairs hxy hstep, ← List.coe_toFinset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup (List.nodup_append.1 (List.nodup_cons.1 hxy).2).1]
    simp

end Closure

end IsChordedDisc

end ShortProofs.TuraevViroExtended
