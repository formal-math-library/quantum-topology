/-
The fat map which inserts a collapsed edge again.
-/
import Canon.Lemmas.Surface.FatGraph.Composition
import Canon.Lemmas.Surface.FatGraph.Contract.Collapse

/-!
# The insertion of a collapsed edge

The collapsed graph maps to the given one: a dart which left the tail of the edge is preceded by
the reverse of the edge, and a dart which arrived there is followed by the edge, so that the new
vertex goes to the head.

## Main definitions

* `Surface.FatGraph.insertWord`: the images of the darts.
* `Surface.FatGraph.collapseInsert`: the fat map.

## Main results

* `Surface.FatGraph.cycBtw_iff_cyclic`: the cyclic order of strands at the two ends of an edge is
  that of a position on the line of the two ends.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G K : FatGraph} {e : G.Dart}

/-- Where the cyclic order of the darts is that of a key, the cyclic order of strands is that of
a position which is monotone in the key and agrees with the order over each dart. -/
theorem cycBtw_iff_cyclic_of_key {H : FatGraph} {key : H.Dart → ℕ} {P : Set H.Dart}
    (hinj : Set.InjOn key P) {word : K.Dart → List H.Dart}
    {lt : Strand word → Strand word → Prop} (pos : Strand word → ℕ)
    (hkey : ∀ s t : Strand word, s.over ∈ P → t.over ∈ P →
      key s.over < key t.over → pos s < pos t)
    (hlt : ∀ s t : Strand word, s.over ∈ P → s.over = t.over → (lt s t ↔ pos s < pos t))
    {x y z : Strand word} (hx : x.over ∈ P) (hy : y.over ∈ P) (hz : z.over ∈ P)
    (hxy : H.SameVertex x.over y.over) (hxz : H.SameVertex x.over z.over)
    (hbtw : H.Btw x.over y.over z.over ↔ H.SameVertex x.over y.over ∧
      H.SameVertex x.over z.over ∧ Cyclic key x.over y.over z.over) :
    CycBtw lt x y z ↔ Cyclic pos x y z := by
  have rise : ∀ {s t : Strand word}, s.over ∈ P → t.over ∈ P → s.over ≠ t.over →
      ((key s.over < key t.over ∧ pos s < pos t) ∨
        (key t.over < key s.over ∧ pos t < pos s)) := fun hs ht hne =>
    (lt_or_gt_of_ne fun h => hne (hinj hs ht h)).imp
      (fun h => ⟨h, hkey _ _ hs ht h⟩) fun h => ⟨h, hkey _ _ ht hs h⟩
  have hyz := hxy.symm.trans hxz
  have hzy := hyz.symm
  unfold CycBtw
  rw [hbtw]
  by_cases exy : x.over = y.over <;> by_cases exz : x.over = z.over
  · have eyz := exy.symm.trans exz
    simp only [exy, eyz, hlt x y hx exy, hlt y z hy eyz, hlt z x hz exz.symm, Cyclic, ne_eq,
      not_true_eq_false, lt_irrefl, and_false, false_and, or_false, false_or, true_and]
  · have eyz : y.over ≠ z.over := fun h => exz (exy.trans h)
    have k₁ := rise hx hz exz
    have k₂ := rise hy hz eyz
    have hk : key x.over = key y.over := by rw [exy]
    simp only [exy, eyz, hlt x y hx exy, hyz, Cyclic, ne_eq, not_true_eq_false,
      false_and, and_false, or_false, true_and, not_false_eq_true]
    omega
  · have eyz : y.over ≠ z.over := fun h => exy (exz.trans h.symm)
    have k₁ := rise hx hy exy
    have k₂ := rise hy hz eyz
    have hk : key x.over = key z.over := by rw [exz]
    simp only [eyz, exz, hlt z x hz exz.symm, hzy, Cyclic, ne_eq, not_true_eq_false,
      Ne.symm eyz, false_and, and_false, or_false, false_or, true_and,
      not_false_eq_true]
    omega
  · have k₁ := rise hx hy exy
    have k₂ := rise hx hz exz
    by_cases eyz : y.over = z.over
    · have hk : key y.over = key z.over := by rw [eyz]
      simp only [eyz, exz, Ne.symm exz, hlt y z hy eyz, hxz, Cyclic, ne_eq,
        false_and, or_false, false_or, true_and, not_false_eq_true]
      omega
    · have k₃ := rise hy hz eyz
      simp only [exy, eyz, Ne.symm exz, hxy, hxz, Cyclic, false_and, or_false, true_and]
      omega

/-- Over the two ends of an edge the cyclic order of strands is that of a position which is
monotone in the key and agrees with the order over each dart. -/
theorem cycBtw_iff_cyclic (he : G.IsCollapsibleEdge e) {word : K.Dart → List G.Dart}
    {lt : Strand word → Strand word → Prop} (pos : Strand word → ℕ)
    (hkey : ∀ s t : Strand word, G.AtEnds e s.over → G.AtEnds e t.over →
      G.endKey e s.over < G.endKey e t.over → pos s < pos t)
    (hlt : ∀ s t : Strand word, G.AtEnds e s.over → s.over = t.over → (lt s t ↔ pos s < pos t))
    {x y z : Strand word} (hx : G.AtEnds e x.over) (hxy : G.SameVertex x.over y.over)
    (hxz : G.SameVertex x.over z.over) :
    CycBtw lt x y z ↔ Cyclic pos x y z :=
  cycBtw_iff_cyclic_of_key (P := {d | G.AtEnds e d}) he.endKey_injOn pos hkey hlt hx
    ((atEnds_congr hxy).1 hx) ((atEnds_congr hxz).1 hx) hxy hxz (he.btw_iff_endKey hx)

/-- The image of a dart of the collapsed graph before the dart itself. -/
def insertPre (G : FatGraph) (e d : G.Dart) : List G.Dart :=
  if G.SameVertex e d then [G.τ e] else []

/-- The image of a dart of the collapsed graph. -/
def insertWord (G : FatGraph) (e d : G.Dart) : List G.Dart :=
  G.insertPre e d ++ d :: G.revWalk (G.insertPre e (G.τ d))

/-- The image of the tail of a dart of the collapsed graph. -/
def insertBase (G : FatGraph) (e d : G.Dart) : G.Dart :=
  if G.SameVertex e d then G.τ e else d

theorem head_insertWord (d : G.Dart) (h : G.insertWord e d ≠ []) :
    (G.insertWord e d).head h = G.insertBase e d := by
  by_cases hd : G.SameVertex e d <;> simp [insertWord, insertPre, insertBase, hd]

/-- Darts with bases at one vertex are at one vertex of the collapsed graph. -/
theorem sameVertex_of_insertBase {c d : G.Dart}
    (h : G.SameVertex (G.insertBase e c) (G.insertBase e d)) :
    G.SameVertex c d ∨ (G.AtEnds e c ∧ G.AtEnds e d) := by
  unfold insertBase at h
  by_cases k : G.SameVertex e c <;> by_cases k' : G.SameVertex e d <;>
    simp only [k, k', if_true, if_false] at h
  · exact Or.inr ⟨Or.inl k, Or.inl k'⟩
  · exact Or.inr ⟨Or.inl k, Or.inr h⟩
  · exact Or.inr ⟨Or.inr h.symm, Or.inl k'⟩
  · exact Or.inl h

theorem insertWord_τ (d : G.Dart) :
    G.insertWord e (G.τ d) = G.revWalk (G.insertWord e d) := by
  simp [insertWord, G.τ_τ]

variable (he : G.IsCollapsibleEdge e)

/-- The word of the insertion. -/
abbrev insertWord' (x : (G.collapseEdge he).Dart) : List G.Dart :=
  G.insertWord e x.1

/-- The position of a strand of the insertion on the line of the two ends. -/
def insertPos (s : Strand (insertWord' he)) : ℕ :=
  if s.over = e then 2 * G.steps e e - G.steps e (G.τ s.1.1)
  else if s.over = G.τ e then 2 * G.steps e e + G.steps e s.1.1
  else if G.SameVertex e s.over then G.steps e s.over
  else 4 * G.steps e e + G.steps (G.τ e) s.over

/-- The three kinds of strands of the insertion. -/
theorem insert_strand_cases (s : Strand (insertWord' he)) :
    (s.over = G.τ e ∧ (s.2 : ℕ) = 0 ∧ G.SameVertex e s.1.1) ∨
    (s.over = s.1.1 ∧ (s.2 : ℕ) = if G.SameVertex e s.1.1 then 1 else 0) ∨
    (s.over = e ∧ (s.2 : ℕ) = (if G.SameVertex e s.1.1 then 2 else 1) ∧
      G.SameVertex e (G.τ s.1.1)) := by
  obtain ⟨⟨d, hd⟩, ⟨i, hi⟩⟩ := s
  simp only [Strand.over, Fin.getElem_fin, insertWord', insertWord, insertPre] at hi ⊢
  by_cases h₁ : G.SameVertex e d <;> by_cases h₂ : G.SameVertex e (G.τ d) <;>
    simp [h₁, h₂, G.τ_τ] at hi ⊢ <;> rcases i with _ | _ | _ | i <;> simp at hi ⊢
  all_goals omega

theorem sameVertex_over_of_insert_interior {s : Strand (insertWord' he)} (h : (s.2 : ℕ) ≠ 0) :
    G.SameVertex e s.over ∧
      ((s.over = e ∧ G.SameVertex e (G.τ s.1.1)) ∨ (s.over = s.1.1 ∧ G.SameVertex e s.1.1)) := by
  rcases insert_strand_cases he s with ⟨-, h0, -⟩ | ⟨ho, hi⟩ | ⟨ho, -, hv⟩
  · exact absurd h0 h
  · by_cases hv : G.SameVertex e s.1.1
    · exact ⟨by rw [ho]; exact hv, Or.inr ⟨ho, hv⟩⟩
    · exact absurd (by rw [hi, if_neg hv]) h
  · exact ⟨by rw [ho], Or.inl ⟨ho, hv⟩⟩

theorem over_eq_base_of_insert_first {s : Strand (insertWord' he)} (h : (s.2 : ℕ) = 0) :
    s.over = G.insertBase e s.1.1 := by
  rcases insert_strand_cases he s with ⟨ho, -, hv⟩ | ⟨ho, hi⟩ | ⟨-, hi, -⟩
  · rw [ho, insertBase, if_pos hv]
  · have hv : ¬ G.SameVertex e s.1.1 := fun hv => by rw [if_pos hv] at hi; omega
    rw [ho, insertBase, if_neg hv]
  · exfalso
    split_ifs at hi <;> omega

/-- The position rises with the key and tells the strands over one dart apart. -/
theorem insertPos_spec (s : Strand (insertWord' he)) (hs : G.AtEnds e s.over) :
    (s.over = e ∧ G.steps e e < insertPos he s ∧ insertPos he s < 2 * G.steps e e ∧
      G.endKey e s.over = G.steps e e ∧
      insertPos he s + G.steps e (G.τ s.1.1) = 2 * G.steps e e) ∨
    (s.over = G.τ e ∧ 2 * G.steps e e < insertPos he s ∧ insertPos he s < 3 * G.steps e e ∧
      G.endKey e s.over = G.steps e e + 1 ∧
      insertPos he s = 2 * G.steps e e + G.steps e s.1.1) ∨
    (s.over = s.1.1 ∧ insertPos he s = G.endKey e s.over ∧ G.endKey e s.over < G.steps e e) ∨
    (s.over = s.1.1 ∧ G.steps e e + 1 < G.endKey e s.over ∧
      insertPos he s + 1 = 3 * G.steps e e + G.endKey e s.over) := by
  have hlt : ∀ d : G.Dart, G.SameVertex e d → ¬ G.OnEdge e d →
      0 < G.steps e d ∧ G.steps e d < G.steps e e := fun d h hn =>
    ⟨steps_pos h, steps_lt_self h fun k => hn (Or.inl k.symm)⟩
  rcases insert_strand_cases he s with ⟨ho, -, hv⟩ | ⟨ho, -⟩ | ⟨ho, -, hv⟩
  · refine Or.inr (Or.inl ?_)
    have := hlt _ hv s.1.2
    rw [insertPos, if_neg (by rw [ho]; exact G.τ_ne e), if_pos ho, ho, IsCollapsibleEdge.endKey_τ]
    exact ⟨rfl, by omega, by omega, rfl, rfl⟩
  · have h₁ : s.over ≠ e := fun k => s.1.2 (Or.inl (ho.symm.trans k))
    have h₂ : s.over ≠ G.τ e := fun k => s.1.2 (Or.inr (ho.symm.trans k))
    rw [insertPos, if_neg h₁, if_neg h₂]
    rcases hs with hs | hs
    · rw [if_pos hs, he.endKey_of_left hs]
      exact Or.inr (Or.inr (Or.inl ⟨ho, rfl, steps_lt_self hs (Ne.symm h₁)⟩))
    · rw [if_neg fun k => he.not_loop (k.trans hs.symm), he.endKey_of_right hs,
        Nat.mod_eq_of_lt (steps_lt_self hs (Ne.symm h₂))]
      have := steps_pos hs
      exact Or.inr (Or.inr (Or.inr ⟨ho, by omega, by omega⟩))
  · refine Or.inl ?_
    have := hlt _ hv fun k => s.1.2 (onEdge_τ_iff.1 k)
    rw [insertPos, if_pos ho, ho, IsCollapsibleEdge.endKey_self]
    exact ⟨rfl, by omega, by omega, rfl, by omega⟩

theorem insert_endKey_lt (s t : Strand (insertWord' he)) (hs : G.AtEnds e s.over)
    (ht : G.AtEnds e t.over) (h : G.endKey e s.over < G.endKey e t.over) :
    insertPos he s < insertPos he t := by
  have := insertPos_spec he s hs
  have := insertPos_spec he t ht
  omega

/-- The order of the strands of the insertion. -/
def insertLt (s t : Strand (insertWord' he)) : Prop :=
  s.over = t.over ∧ insertPos he s < insertPos he t

theorem insert_ext {s t : Strand (insertWord' he)} (h : s.over = t.over)
    (hp : insertPos he s = insertPos he t) : s = t := by
  have hext : s.1.1 = t.1.1 → (s.2 : ℕ) = t.2 → s = t := fun h₁ h₂ =>
    FatMap.strand_ext (Subtype.ext h₁) h₂
  have hne := G.τ_ne e
  rcases insert_strand_cases he s with ⟨ho, hi, hv⟩ | ⟨ho, hi⟩ | ⟨ho, hi, hv⟩ <;>
    rcases insert_strand_cases he t with ⟨ho', hi', hv'⟩ | ⟨ho', hi'⟩ | ⟨ho', hi', hv'⟩
  · refine hext ?_ (hi.trans hi'.symm)
    rw [insertPos, if_neg (by rw [ho]; exact hne), if_pos ho, insertPos,
      if_neg (by rw [ho']; exact hne), if_pos ho'] at hp
    exact eq_of_steps_eq hv hv' (by omega)
  · exact absurd (Or.inr (ho'.symm.trans (h.symm.trans ho))) t.1.2
  · exact absurd (ho.symm.trans (h.trans ho')) hne
  · exact absurd (Or.inr (ho.symm.trans (h.trans ho'))) s.1.2
  · have hd : s.1.1 = t.1.1 := by rw [← ho, h, ho']
    exact hext hd (by rw [hi, hi', hd])
  · exact absurd (Or.inl (ho.symm.trans (h.trans ho'))) s.1.2
  · exact absurd (ho'.symm.trans (h.symm.trans ho)) hne
  · exact absurd (Or.inl (ho'.symm.trans (h.symm.trans ho))) t.1.2
  · rw [insertPos, if_pos ho, insertPos, if_pos ho'] at hp
    have := steps_le_self hv
    have := steps_le_self hv'
    have hd : s.1.1 = t.1.1 := by
      simpa [G.τ_τ] using congrArg G.τ (eq_of_steps_eq hv hv' (by omega))
    exact hext hd (by rw [hi, hi', hd])

/-- The collapsed graph maps to the graph. -/
def collapseInsert : FatMap (G.collapseEdge he) G where
  base x := G.insertBase e x.1
  word := insertWord' he
  base_σ x := by
    have h : (G.collapseEdge he).SameVertex x ((G.collapseEdge he).σ x) := sameVertex_σ x
    rw [he.sameVertex_iff] at h
    generalize ((G.collapseEdge he).σ x) = y at h
    have hr : ∀ {d}, G.AtEnds e d → G.SameVertex (G.τ e) (G.insertBase e d) := fun {d} hd => by
      unfold insertBase
      split_ifs with hd'
      · exact SameVertex.refl _ _
      · exact hd.resolve_left hd'
    rcases h with h | ⟨hx, hy⟩
    · by_cases hx : G.AtEnds e x.1
      · exact (hr hx).symm.trans (hr ((atEnds_congr h).1 hx))
      · rw [insertBase, insertBase, if_neg fun k => hx (Or.inl k),
          if_neg fun k => hx (Or.inl (k.trans h.symm))]
        exact h
    · exact (hr hx).symm.trans (hr hy)
  word_τ x := insertWord_τ x.1
  isWalk x := by
    show G.IsWalk (G.insertBase e x.1) (G.insertWord e x.1) (G.insertBase e (G.τ x.1))
    by_cases h₁ : G.SameVertex e x.1 <;> by_cases h₂ : G.SameVertex e (G.τ x.1) <;>
      simp [insertWord, insertPre, insertBase, h₁, h₂, G.τ_τ, SameVertex.refl] <;>
      exact h₂.symm
  word_ne_nil x := by simp [insertWord', insertWord]
  base_eq x := (head_insertWord x.1 _).symm
  lt := insertLt he
  lt_over s t h := h.1
  lt_irrefl s h := lt_irrefl _ h.2
  lt_trans s t u h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  lt_total s t h hne :=
    (lt_or_gt_of_ne fun k => hne (insert_ext he h k)).imp (fun k => ⟨h, k⟩) fun k => ⟨h.symm, k⟩
  lt_rev := by
    have hrev : ∀ s s' : Strand (insertWord' he), s.IsRev s' → s'.over = G.τ s.over ∧
        s'.1.1 = G.τ s.1.1 := by
      rintro ⟨d, i⟩ ⟨d', i'⟩ ⟨h₁, h₂⟩
      simp only at h₁ h₂
      subst h₁
      refine ⟨?_, rfl⟩
      simp only [Strand.over, Fin.getElem_fin]
      rw [List.getElem_of_eq (insertWord_τ d.1) i'.2]
      simp only [revWalk, List.getElem_map, List.getElem_reverse]
      refine congrArg G.τ (getElem_congr rfl ?_ _)
      simp only [insertWord'] at h₂
      omega
    rintro s t s' t' hs ht ⟨ho, hp⟩
    obtain ⟨hso, hsd⟩ := hrev s s' hs
    obtain ⟨hto, htd⟩ := hrev t t' ht
    refine ⟨by rw [hso, hto, ho], ?_⟩
    have hne := G.τ_ne e
    by_cases hs₁ : s.over = e
    · rw [insertPos, if_pos hs₁, insertPos, if_pos (ho ▸ hs₁)] at hp
      rw [insertPos, if_neg (by rw [hto, ← ho, hs₁]; exact hne),
        if_pos (by rw [hto, ← ho, hs₁]), insertPos, if_neg (by rw [hso, hs₁]; exact hne),
        if_pos (by rw [hso, hs₁]), hsd, htd]
      omega
    by_cases hs₂ : s.over = G.τ e
    · rw [insertPos, if_neg hs₁, if_pos hs₂, insertPos, if_neg (ho ▸ hs₁),
        if_pos (ho ▸ hs₂)] at hp
      rw [insertPos, if_pos (by rw [hto, ← ho, hs₂, G.τ_τ]), insertPos,
        if_pos (by rw [hso, hs₂, G.τ_τ]), hsd, htd, G.τ_τ, G.τ_τ]
      rcases insert_strand_cases he t with ⟨-, -, hv⟩ | ⟨ho', -⟩ | ⟨ho', -, -⟩
      · have := steps_le_self hv
        omega
      · exact absurd (Or.inr (ho'.symm.trans (ho.symm.trans hs₂))) t.1.2
      · exact absurd (ho.trans ho') hs₁
    · simp only [insertPos, if_neg hs₁, if_neg hs₂, ← ho] at hp
      exact absurd hp (lt_irrefl _)
  ordered a b c ha hb hc h := by
    rw [he.btw_iff] at h
    have ea := over_eq_base_of_insert_first he ha
    have eb := over_eq_base_of_insert_first he hb
    have ec := over_eq_base_of_insert_first he hc
    rcases h with ⟨hA, h⟩ | ⟨hA, hB, hC, h⟩
    · refine Or.inl ?_
      rw [ea, eb, ec, insertBase, insertBase, insertBase, if_neg fun k => hA (Or.inl k),
        if_neg fun k => hA (Or.inl (k.trans h.1.symm)),
        if_neg fun k => hA (Or.inl (k.trans h.2.1.symm))]
      exact h
    · have hr : ∀ {d}, G.AtEnds e d → G.SameVertex (G.τ e) (G.insertBase e d) := fun {d} hd => by
        unfold insertBase
        split_ifs with hd'
        · exact SameVertex.refl _ _
        · exact hd.resolve_left hd'
      have hA' : G.SameVertex (G.τ e) a.over := ea ▸ hr hA
      have hB' : G.SameVertex (G.τ e) b.over := eb ▸ hr hB
      have hC' : G.SameVertex (G.τ e) c.over := ec ▸ hr hC
      refine (cycBtw_iff_cyclic he (insertPos he) (insert_endKey_lt he)
        (fun s t _ ho => and_iff_right ho) (Or.inr hA') (hA'.symm.trans hB')
        (hA'.symm.trans hC')).2 ?_
      have key : ∀ s : Strand (insertWord' he), G.SameVertex (G.τ e) s.over → (s.2 : ℕ) = 0 →
          (insertPos he s = 2 * G.steps e e + G.endKey e s.1.1 ∧
              G.endKey e s.1.1 < G.steps e e) ∨
            (insertPos he s + 1 = 3 * G.steps e e + G.endKey e s.1.1 ∧
              G.steps e e + 1 < G.endKey e s.1.1) := by
        intro s hs h0
        have hk := insertPos_spec he s (Or.inr hs)
        rcases insert_strand_cases he s with ⟨ho, -, hv⟩ | ⟨ho, hi⟩ | ⟨ho, -, -⟩
        · have := steps_lt_self hv fun k => s.1.2 (Or.inl k.symm)
          rw [insertPos, if_neg (by rw [ho]; exact G.τ_ne e), if_pos ho,
            he.endKey_of_left hv]
          exact Or.inl ⟨rfl, this⟩
        · rw [ho] at hs
          have h1 := he.endKey_of_right hs
          have h2 := steps_lt_self hs fun k => s.1.2 (Or.inr k.symm)
          rw [Nat.mod_eq_of_lt h2] at h1
          have h3 := steps_pos hs
          rw [insertPos, if_neg (fun k => s.1.2 (Or.inl (ho.symm.trans k))),
            if_neg (fun k => s.1.2 (Or.inr (ho.symm.trans k))), ho,
            if_neg fun k => he.not_loop (k.trans hs.symm)]
          exact Or.inr ⟨by omega, by omega⟩
        · rw [ho] at hs
          exact absurd hs.symm he.not_loop
      have := key a hA' ha
      have := key b hB' hb
      have := key c hC' hc
      simp only [Cyclic] at h ⊢
      omega
  noncrossing a b c d hac hbd hab h₁ h₂ := by
    have hne : a ≠ c := by
      rintro rfl
      rcases h₁ with h | ⟨h, h', -⟩ | ⟨h, h', -⟩ | ⟨-, h', -, h⟩ | ⟨-, -, h⟩
      · exact h.ne.2.2 rfl
      · exact h' rfl
      · exact h' h.symm
      · exact lt_irrefl _ h.2
      · rcases h with ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩
        · exact lt_irrefl _ (k.2.trans k'.2)
        · exact lt_irrefl _ k'.2
        · exact lt_irrefl _ k.2
    have hov : G.SameVertex a.over b.over ∧ G.SameVertex a.over c.over := by
      rcases h₁ with h | ⟨ho, -, h, -⟩ | ⟨ho, -, h, -⟩ | ⟨ho, -, h, -⟩ | ⟨ho, ho', -⟩
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨ho ▸ SameVertex.refl _ _, h⟩
      · exact ⟨h, ho ▸ h⟩
      · exact ⟨h, ho ▸ SameVertex.refl _ _⟩
      · exact ⟨ho ▸ SameVertex.refl _ _, by rw [ho, ho']⟩
    have hr : ∀ x : Strand (insertWord' he), (x.2 : ℕ) = 0 →
        ¬ G.SameVertex e x.over := fun x hx hx' => by
      rw [over_eq_base_of_insert_first he hx, insertBase] at hx'
      split_ifs at hx' with k
      · exact he.not_loop hx'
      · exact k hx'
    rcases hac with ⟨ha, -, -⟩ | ⟨ha, hac⟩ <;> rcases hbd with ⟨hb, -, -⟩ | ⟨hb, hbd⟩
    · refine hab (Or.inl ⟨ha, hb, he.sameVertex_iff.2 ?_⟩)
      have h := hov.1
      rw [over_eq_base_of_insert_first he ha, over_eq_base_of_insert_first he hb] at h
      exact sameVertex_of_insertBase h
    · exact hr a ha ((sameVertex_over_of_insert_interior he hb).1.trans hov.1.symm)
    · exact hr b hb ((sameVertex_over_of_insert_interior he ha).1.trans hov.1)
    · -- the pairs are nested
      have hpair : ∀ x y : Strand (insertWord' he), (x.2 : ℕ) ≠ 0 → x ≠ y →
          (x = y ∨ (y.1 = (G.collapseEdge he).τ x.1 ∧
            (x.2 : ℕ) + y.2 = (insertWord' he x.1).length)) →
          G.SameVertex e x.over ∧ G.SameVertex e y.over ∧
            insertPos he x + insertPos he y = 2 * G.steps e e := by
        intro x y hx hxy h
        obtain ⟨hy₁, hy₂⟩ := h.resolve_left hxy
        have hy : (y.2 : ℕ) ≠ 0 := by have := x.2.2; omega
        have hyd : y.1.1 = G.τ x.1.1 := congrArg Subtype.val hy₁
        obtain ⟨hx₁, hx'⟩ := sameVertex_over_of_insert_interior he hx
        obtain ⟨hy₁', hy'⟩ := sameVertex_over_of_insert_interior he hy
        refine ⟨hx₁, hy₁', ?_⟩
        have hlen : (insertWord' he x.1).length =
            (if G.SameVertex e x.1.1 then 1 else 0) + 1 +
              (if G.SameVertex e (G.τ x.1.1) then 1 else 0) := by
          simp only [insertWord', insertWord, insertPre, List.length_append, List.length_cons,
            length_revWalk]
          split_ifs <;> simp
        rcases hx' with ⟨hox, hvx⟩ | ⟨hox, hvx⟩ <;> rcases hy' with ⟨hoy, hvy⟩ | ⟨hoy, hvy⟩
        · exfalso
          rcases insert_strand_cases he x with ⟨k, -, -⟩ | ⟨k, -⟩ | ⟨-, kx, -⟩
          · exact G.τ_ne e (k.symm.trans hox)
          · exact x.1.2 (Or.inl (k.symm.trans hox))
          rcases insert_strand_cases he y with ⟨k, -, -⟩ | ⟨k, -⟩ | ⟨-, ky, -⟩
          · exact G.τ_ne e (k.symm.trans hoy)
          · exact y.1.2 (Or.inl (k.symm.trans hoy))
          rw [hyd] at ky
          rw [if_pos hvx] at ky hlen
          split_ifs at kx hlen <;> omega
        · rw [insertPos, if_pos hox, insertPos, if_neg (fun k => y.1.2 (Or.inl (hoy.symm.trans k))),
            if_neg (fun k => y.1.2 (Or.inr (hoy.symm.trans k))), if_pos hy₁', hoy, hyd]
          have := steps_le_self hvx
          omega
        · rw [insertPos, if_neg (fun k => x.1.2 (Or.inl (hox.symm.trans k))),
            if_neg (fun k => x.1.2 (Or.inr (hox.symm.trans k))), if_pos hx₁, hox,
            insertPos, if_pos hoy, hyd, G.τ_τ]
          have := steps_le_self hvx
          omega
        · exfalso
          rcases insert_strand_cases he x with ⟨k, -, -⟩ | ⟨-, kx⟩ | ⟨k, -, -⟩
          · exact x.1.2 (Or.inr (hox.symm.trans k))
          swap
          · exact x.1.2 (Or.inl (hox.symm.trans k))
          rcases insert_strand_cases he y with ⟨k, -, -⟩ | ⟨-, ky⟩ | ⟨k, -, -⟩
          · exact y.1.2 (Or.inr (hoy.symm.trans k))
          swap
          · exact y.1.2 (Or.inl (hoy.symm.trans k))
          rw [if_pos hvy] at ky
          rw [if_pos hvx] at kx hlen
          rw [← hyd, if_pos hvy] at hlen
          omega
      obtain ⟨hxa, hxc, hsa⟩ := hpair a c ha hne hac
      have hxb := (sameVertex_over_of_insert_interior he hb).1
      by_cases hbd' : b = d
      · subst hbd'
        have k₁ := (cycBtw_iff_cyclic he (insertPos he) (insert_endKey_lt he)
          (fun s t _ ho => and_iff_right ho) (Or.inl hxa) (hxa.symm.trans hxb)
          (hxa.symm.trans hxc)).1 h₁
        have k₂ := (cycBtw_iff_cyclic he (insertPos he) (insert_endKey_lt he)
          (fun s t _ ho => and_iff_right ho) (Or.inl hxc) (hxc.symm.trans hxb)
          (hxc.symm.trans hxa)).1 h₂
        simp only [Cyclic] at k₁ k₂
        omega
      obtain ⟨-, hxd, hsb⟩ := hpair b d hb hbd' hbd
      have k₁ := (cycBtw_iff_cyclic he (insertPos he) (insert_endKey_lt he)
        (fun s t _ ho => and_iff_right ho) (Or.inl hxa) (hxa.symm.trans hxb)
        (hxa.symm.trans hxc)).1 h₁
      have k₂ := (cycBtw_iff_cyclic he (insertPos he) (insert_endKey_lt he)
        (fun s t _ ho => and_iff_right ho) (Or.inl hxc) (hxc.symm.trans hxd)
        (hxc.symm.trans hxa)).1 h₂
      simp only [Cyclic] at k₁ k₂
      omega
  base_mem_marked x hx := by
    rw [insertBase]
    rcases hx with hx | ⟨hx, hm⟩
    · rw [if_neg fun k => he.notMem (k.mem_marked.2 hx)]
      exact hx
    · rwa [if_pos hx]
  exists_marked_over h hh := by
    by_cases hr : G.SameVertex (G.τ e) h
    · have hm : G.τ e ∈ G.marked := hr.mem_marked.2 hh
      by_cases hfix : G.σ e = e
      · have h' : G.σ (G.τ e) ≠ G.τ e := he.exists_other.resolve_left (not_not.2 hfix)
        have hno : ¬ G.OnEdge e (G.σ (G.τ e)) := fun k => k.elim
          (fun k => he.not_loop (SameVertex.symm (by simpa [k] using sameVertex_σ (G.τ e)))) h'
        refine ⟨⟨_, hno⟩, Or.inl ((sameVertex_σ (G.τ e)).mem_marked.1 hm), ?_⟩
        rw [insertBase, if_neg fun k => he.not_loop (k.trans (sameVertex_σ _).symm)]
        exact (sameVertex_σ _).symm.trans hr
      · have hno : ¬ G.OnEdge e (G.σ e) := fun k => k.elim hfix
          fun k => he.not_loop (by simpa [k] using sameVertex_σ e)
        refine ⟨⟨_, hno⟩, Or.inr ⟨sameVertex_σ e, hm⟩, ?_⟩
        rw [insertBase, if_pos (sameVertex_σ e)]
        exact hr
    · have hl : ¬ G.SameVertex e h := fun k => he.notMem (k.mem_marked.2 hh)
      refine ⟨⟨h, fun k => (atEnds_of_onEdge k).elim hl hr⟩, Or.inl hh, ?_⟩
      rw [insertBase, if_neg hl]
  marked_injective x _ y _ h := by
    rw [he.sameVertex_iff]
    exact sameVertex_of_insertBase h

end FatGraph

end Surface

end
