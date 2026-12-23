import Canon.Other.Proofs.Knot.Diagram.PlaneMoves
import Canon.Other.Proofs.Lemmas.Knot.PlaneIsotopy

/-!
# Crossings through a local move

A local change keeps the crossings outside its disc, so each Reidemeister move changes the number
of crossings by the number that its arcs gain or lose.
-/

noncomputable section

open Set

namespace Canon

namespace DiagramArc

variable {n m : ℕ} {α : DiagramArc n} {p : Fin n × ℝ}

lemma ContainsInterior.contains (h : α.ContainsInterior p) : α.Contains p := by
  obtain ⟨h₁, k, hk⟩ := h
  exact ⟨h₁, k, Ioo_subset_Icc_self hk⟩

lemma containsInterior_map (e : Fin n ≃ Fin m) :
    (α.map e).ContainsInterior (e p.1, p.2) ↔ α.ContainsInterior p := by
  simp [ContainsInterior, map]

lemma eq_of_mem_Ioo {s t : ℝ} (hs : s ∈ Ioo α.start α.finish) (ht : t ∈ Ioo α.start α.finish)
    (h : SameParam (α.component, s) (α.component, t)) : s = t := by
  obtain ⟨-, k, hk⟩ := h
  have h1 := α.finish_lt
  have hl : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
  have hg : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith [hs.2, ht.1]
  rw [Int.cast_lt] at hl hg
  have hk0 : k = 0 := by omega
  simp only [hk0, Int.cast_zero, add_zero] at hk
  exact hk.symm

end DiagramArc

namespace PlaneDiagram

variable {D D' : PlaneDiagram} {k : ℕ} {c : ℝ × ℝ} {r : ℝ}
  {e : Fin D.numComponents ≃ Fin D'.numComponents} {arc : Fin k → DiagramArc D.numComponents}

lemma openRoundDisc_subset (c : ℝ × ℝ) (r : ℝ) : openRoundDisc c r ⊆ roundDisc c r := fun _ hx =>
  le_of_lt (a := _) (b := r ^ 2) hx

/-- A point of a diagram is in the open disc exactly on the open arcs. -/
lemma MeetsDiscIn.mem_open_iff (hD : D.MeetsDiscIn c r arc) (p : Fin D.numComponents × ℝ) :
    D.curve p.1 p.2 ∈ openRoundDisc c r ↔ ∃ a, (arc a).ContainsInterior p := by
  obtain ⟨-, hiff, -, hends⟩ := hD
  constructor
  · intro hp
    obtain ⟨a, h₁, l, hl⟩ := (hiff p).1 (openRoundDisc_subset c r hp)
    have hcur : D.curve (arc a).component (p.2 + l) = D.curve p.1 p.2 := by
      rw [← h₁, D.curve_add_int]
    refine ⟨a, h₁, l, lt_of_le_of_ne hl.1 fun h => ?_, lt_of_le_of_ne hl.2 fun h => ?_⟩
    · exact ((hends a).2 _ (Or.inl rfl)).1 (by rw [h, hcur]; exact hp)
    · exact ((hends a).2 _ (Or.inr rfl)).1 (by rw [← h, hcur]; exact hp)
  · rintro ⟨a, h₁, l, hl⟩
    have := (hends a).1 _ hl
    rwa [← h₁, D.curve_add_int] at this

/-- The crossings of two arcs, as points. -/
lemma MeetsDiscIn.crossing_iff (hD : D.MeetsDiscIn c r arc) (x : ℝ × ℝ) :
    x ∈ D.crossings ∩ openRoundDisc c r ↔
      (∃ a, ∃ st ∈ D.selfCrossings (arc a), D.curve (arc a).component st.1 = x) ∨
        ∃ a b, a ≠ b ∧ ∃ st ∈ D.mutualCrossings (arc a) (arc b),
          D.curve (arc a).component st.1 = x := by
  constructor
  · rintro ⟨⟨p, q, rfl, hq, hne⟩, hx⟩
    obtain ⟨a, ha₁, l, hl⟩ := (hD.mem_open_iff p).1 hx
    obtain ⟨b, hb₁, m, hm⟩ := (hD.mem_open_iff q).1 (hq ▸ hx)
    have hp' : D.curve (arc a).component (p.2 + l) = D.curve p.1 p.2 := by
      rw [← ha₁, D.curve_add_int]
    have hq' : D.curve (arc b).component (q.2 + m) = D.curve p.1 p.2 := by
      rw [← hb₁, D.curve_add_int, hq]
    by_cases hab : a = b
    · subst hab
      have hst : p.2 + l ≠ q.2 + m := fun h => hne ⟨ha₁.trans hb₁.symm, l - m, by
        push_cast; linarith⟩
      rcases hst.lt_or_gt with h | h
      · exact Or.inl ⟨a, (_, _), ⟨hl.1, h, hm.2, hp'.trans hq'.symm⟩, hp'⟩
      · exact Or.inl ⟨a, (_, _), ⟨hm.1, h, hl.2, hq'.trans hp'.symm⟩, hq'⟩
    · exact Or.inr ⟨a, b, hab, (_, _), ⟨hl, hm, hp'.trans hq'.symm⟩, hp'⟩
  · rintro (⟨a, st, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩ | ⟨a, b, hab, st, ⟨h₁, h₂, h₄⟩, rfl⟩)
    · refine ⟨⟨((arc a).component, st.1), ((arc a).component, st.2), rfl, h₄.symm, fun h => ?_⟩,
        (hD.2.2.2 a).1 _ ⟨h₁, h₂.trans h₃⟩⟩
      exact h₂.ne (DiagramArc.eq_of_mem_Ioo ⟨h₁, h₂.trans h₃⟩ ⟨h₁.trans h₂, h₃⟩ h)
    · refine ⟨⟨((arc a).component, st.1), ((arc b).component, st.2), rfl, h₄.symm, fun h => ?_⟩,
        (hD.2.2.2 a).1 _ h₁⟩
      obtain ⟨hc, l, hl⟩ := h
      refine hab (hD.2.2.1 a b ((arc a).component, st.1) ⟨rfl, 0, ?_⟩ ⟨hc, l, ?_⟩)
      · simpa using Ioo_subset_Icc_self h₁
      · dsimp only at hl ⊢
        rw [← hl]
        exact Ioo_subset_Icc_self h₂

/-- The crossings of a diagram split into those in an open disc and the others. -/
lemma numCrossings_split (D : PlaneDiagram) (U : Set (ℝ × ℝ)) :
    D.numCrossings = (D.crossings ∩ U).ncard + (D.crossings \ U).ncard :=
  (Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ D.finite_crossings).symm

lemma mem_crossings_of_agree {D E : PlaneDiagram} (f : Fin D.numComponents ≃ Fin E.numComponents)
    {x : ℝ × ℝ} (hx : x ∈ D.crossings)
    (h : ∀ p : Fin D.numComponents × ℝ, D.curve p.1 p.2 = x → E.curve (f p.1) p.2 = x) :
    x ∈ E.crossings := by
  obtain ⟨p, q, hp, hq, hne⟩ := hx
  exact ⟨(f p.1, p.2), (f q.1, q.2), h p hp, h q hq,
    fun ⟨h₁, h₂⟩ => hne ⟨f.injective h₁, h₂⟩⟩

/-- Outside the disc a local change keeps the crossings. -/
lemma crossings_diff_eq (hD : D.MeetsDiscIn c r arc)
    (hD' : D'.MeetsDiscIn c r fun a => (arc a).map e)
    (hag : ∀ p : Fin D.numComponents × ℝ, (∀ a, ¬ (arc a).ContainsInterior p) →
      D'.curve (e p.1) p.2 = D.curve p.1 p.2 ∧ (D'.IsOver (e p.1) p.2 ↔ D.IsOver p.1 p.2)) :
    D'.crossings \ openRoundDisc c r = D.crossings \ openRoundDisc c r := by
  ext x
  refine and_congr_left fun hx => ⟨fun h => mem_crossings_of_agree e.symm h fun p hp => ?_,
    fun h => mem_crossings_of_agree e h fun p hp => ?_⟩
  · have hout : ∀ a, ¬ (arc a).ContainsInterior (e.symm p.1, p.2) := fun a ha => by
      refine hx (hp ▸ (hD'.mem_open_iff p).2 ⟨a, ?_⟩)
      simpa using (DiagramArc.containsInterior_map e).2 ha
    rw [← (hag (e.symm p.1, p.2) hout).1]
    simpa using hp
  · have hout : ∀ a, ¬ (arc a).ContainsInterior p := fun a ha =>
      hx (hp ▸ (hD.mem_open_iff p).2 ⟨a, ha⟩)
    rw [(hag p hout).1, hp]

/-- A local change alters the crossing number by what happens in the disc. -/
theorem IsLocalChange.numCrossings (h : IsLocalChange D D' e arc) :
    ∃ c r, D.MeetsDiscIn c r arc ∧ D'.MeetsDiscIn c r (fun a => (arc a).map e) ∧
      D'.numCrossings + (D.crossings ∩ openRoundDisc c r).ncard =
        D.numCrossings + (D'.crossings ∩ openRoundDisc c r).ncard := by
  obtain ⟨c, r, hD, hD', hag⟩ := h
  refine ⟨c, r, hD, hD', ?_⟩
  rw [D.numCrossings_split (openRoundDisc c r), D'.numCrossings_split (openRoundDisc c r),
    crossings_diff_eq hD hD' hag]
  ring

lemma inter_eq_image_self {arc : Fin 1 → DiagramArc D.numComponents}
    (hD : D.MeetsDiscIn c r arc) :
    D.crossings ∩ openRoundDisc c r =
      (fun st : ℝ × ℝ => D.curve (arc 0).component st.1) '' D.selfCrossings (arc 0) := by
  ext x
  rw [hD.crossing_iff, mem_image]
  constructor
  · rintro (⟨a, st, hst, hx⟩ | ⟨a, b, hab, -⟩)
    · rw [Subsingleton.elim a 0] at hst hx; exact ⟨st, hst, hx⟩
    · exact (hab (Subsingleton.elim a b)).elim
  · rintro ⟨st, hst, hx⟩; exact Or.inl ⟨0, st, hst, hx⟩

lemma mutualCrossings_swap (α β : DiagramArc D.numComponents) (st : ℝ × ℝ) :
    st ∈ D.mutualCrossings α β ↔ (st.2, st.1) ∈ D.mutualCrossings β α := by
  simp only [mutualCrossings, mem_setOf_eq]
  tauto

lemma inter_eq_image_pair {arc : Fin 2 → DiagramArc D.numComponents}
    (hD : D.MeetsDiscIn c r arc) (hself : ∀ a, D.selfCrossings (arc a) = ∅) :
    D.crossings ∩ openRoundDisc c r =
      (fun st : ℝ × ℝ => D.curve (arc 0).component st.1) '' D.mutualCrossings (arc 0) (arc 1) := by
  ext x
  rw [hD.crossing_iff, mem_image]
  constructor
  · rintro (⟨a, st, hst, -⟩ | ⟨a, b, hab, st, hst, hx⟩)
    · rw [hself] at hst; exact hst.elim
    · fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact ⟨st, hst, hx⟩
      · exact ⟨(st.2, st.1), (mutualCrossings_swap _ _ _).1 hst, hst.2.2.symm.trans hx⟩
      · exact absurd rfl hab
  · rintro ⟨st, hst, hx⟩; exact Or.inr ⟨0, 1, by simp, st, hst, hx⟩

/-- Distinct crossings of two arcs are distinct points. -/
lemma MeetsDiscIn.injOn_mutual (hD : D.MeetsDiscIn c r arc) {a b : Fin k} (hab : a ≠ b) :
    InjOn (fun st : ℝ × ℝ => D.curve (arc a).component st.1)
      (D.mutualCrossings (arc a) (arc b)) := by
  rintro ⟨s, t⟩ ⟨hs, ht, hst⟩ ⟨s', t'⟩ ⟨hs', ht', hst'⟩ heq
  dsimp only at hs ht hst hs' ht' hst' heq
  have hne : ∀ {u v : ℝ}, u ∈ Ioo (arc a).start (arc a).finish →
      v ∈ Ioo (arc b).start (arc b).finish →
      ¬ SameParam ((arc a).component, u) ((arc b).component, v) := by
    rintro u v hu hv ⟨hc, l, hl⟩
    dsimp only at hc hl
    exact hab (hD.2.2.1 a b ((arc a).component, u)
      ⟨rfl, 0, by simpa using Ioo_subset_Icc_self hu⟩
      ⟨hc, l, by dsimp only; rw [← hl]; exact Ioo_subset_Icc_self hv⟩)
  have hs'' : s = s' := by
    rcases D.no_triple ((arc a).component, s) ((arc a).component, s') ((arc b).component, t)
      heq hst with h | h | h
    · exact DiagramArc.eq_of_mem_Ioo hs hs' h
    · exact (hne hs ht h).elim
    · exact (hne hs' ht h).elim
  have ht'' : t = t' := by
    rcases D.no_triple ((arc b).component, t) ((arc b).component, t') ((arc a).component, s)
      (hst.symm.trans (heq.trans hst')) hst.symm with h | h | h
    · exact DiagramArc.eq_of_mem_Ioo ht ht' h
    · exact (hne hs ht h.symm).elim
    · exact (hne hs ht' h.symm).elim
  rw [hs'', ht'']

/-- Distinct self-crossings of an arc are distinct points. -/
lemma injOn_self (D : PlaneDiagram) (α : DiagramArc D.numComponents) :
    InjOn (fun st : ℝ × ℝ => D.curve α.component st.1) (D.selfCrossings α) := by
  rintro ⟨s, t⟩ ⟨h₁, h₂, h₃, hst⟩ ⟨s', t'⟩ ⟨h₁', h₂', h₃', hst'⟩ heq
  dsimp only at h₁ h₂ h₃ hst h₁' h₂' h₃' hst' heq
  have hS : ∀ {u v : ℝ}, u ∈ Ioo α.start α.finish → v ∈ Ioo α.start α.finish →
      SameParam (α.component, u) (α.component, v) → u = v := DiagramArc.eq_of_mem_Ioo
  have ms : s ∈ Ioo α.start α.finish := ⟨h₁, h₂.trans h₃⟩
  have mt : t ∈ Ioo α.start α.finish := ⟨h₁.trans h₂, h₃⟩
  have ms' : s' ∈ Ioo α.start α.finish := ⟨h₁', h₂'.trans h₃'⟩
  have mt' : t' ∈ Ioo α.start α.finish := ⟨h₁'.trans h₂', h₃'⟩
  have e1 : s = s' ∨ t = s' := by
    rcases D.no_triple (α.component, s) (α.component, t) (α.component, s') hst heq with h | h | h
    · exact absurd (hS ms mt h) h₂.ne
    · exact Or.inl (hS ms ms' h)
    · exact Or.inr (hS mt ms' h)
  have e2 : s = t' ∨ t = t' := by
    rcases D.no_triple (α.component, s) (α.component, t) (α.component, t') hst
      (heq.trans hst') with h | h | h
    · exact absurd (hS ms mt h) h₂.ne
    · exact Or.inl (hS ms mt' h)
    · exact Or.inr (hS mt mt' h)
  rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> first | rfl | (exfalso; linarith)

lemma AddsCurl.numCrossings (h : AddsCurl D D') :
    D'.numCrossings = D.numCrossings + 1 ∧ D'.numComponents = D.numComponents := by
  obtain ⟨e, arc, hloc, h₀, h₁⟩ := h
  obtain ⟨c, r, hD, hD', hn⟩ := hloc.numCrossings
  have hD0 : (D.crossings ∩ openRoundDisc c r).ncard = 0 := by
    rw [inter_eq_image_self hD, h₀, image_empty, ncard_empty]
  have hD1 : (D'.crossings ∩ openRoundDisc c r).ncard = 1 := by
    rw [inter_eq_image_self hD', (D'.injOn_self _).ncard_image, ncard_def, h₁]
    rfl
  exact ⟨by omega, by simpa using (Fintype.card_congr e).symm⟩

/-- A first move changes the number of crossings by one. -/
theorem IsOmega1.numCrossings (h : IsOmega1 D D') :
    D'.numCrossings = D.numCrossings + 1 ∨ D.numCrossings = D'.numCrossings + 1 :=
  h.imp (fun h => (AddsCurl.numCrossings h).1) fun h => (AddsCurl.numCrossings h).1

lemma AddsBigon.numCrossings (h : AddsBigon D D') :
    D'.numCrossings = D.numCrossings + 2 ∧ D'.numComponents = D.numComponents := by
  obtain ⟨e, arc, hloc, hself, h₀, h₁, -⟩ := h
  obtain ⟨c, r, hD, hD', hn⟩ := hloc.numCrossings
  have hD0 : (D.crossings ∩ openRoundDisc c r).ncard = 0 := by
    rw [inter_eq_image_pair hD fun a => (hself a).1, h₀, image_empty, ncard_empty]
  have hD1 : (D'.crossings ∩ openRoundDisc c r).ncard = 2 := by
    rw [inter_eq_image_pair hD' fun a => (hself a).2,
      (hD'.injOn_mutual (show (0 : Fin 2) ≠ 1 by simp)).ncard_image, ncard_def, h₁]
    rfl
  exact ⟨by omega, by simpa using (Fintype.card_congr e).symm⟩

/-- A second move changes the number of crossings by two. -/
theorem IsOmega2.numCrossings (h : IsOmega2 D D') :
    D'.numCrossings = D.numCrossings + 2 ∨ D.numCrossings = D'.numCrossings + 2 :=
  h.imp (fun h => (AddsBigon.numCrossings h).1) fun h => (AddsBigon.numCrossings h).1

/-- Three arcs crossing each other once make three crossings. -/
lemma ncard_triangle {arc : Fin 3 → DiagramArc D.numComponents} (hD : D.MeetsDiscIn c r arc)
    (hself : ∀ a, D.selfCrossings (arc a) = ∅)
    (hone : ∀ a b, a ≠ b → (D.mutualCrossings (arc a) (arc b)).encard = 1) :
    (D.crossings ∩ openRoundDisc c r).ncard = 3 := by
  choose p hp using fun a b (h : a ≠ b) => Set.encard_eq_one.1 (hone a b h)
  have hmem : ∀ a b (h : a ≠ b), p a b h ∈ D.mutualCrossings (arc a) (arc b) := fun a b h => by
    rw [hp a b h]; exact mem_singleton _
  have hval : ∀ a b (h : a ≠ b),
      D.curve (arc a).component (p a b h).1 = D.curve (arc b).component (p b a h.symm).1 := by
    intro a b h
    have h2 := (mutualCrossings_swap _ _ _).1 (hmem a b h)
    rw [hp b a h.symm, mem_singleton_iff] at h2
    rw [← h2]
    exact (hmem a b h).2.2
  set X : Fin 3 → Fin 3 → ℝ × ℝ := fun a b =>
    if h : a = b then (0, 0) else D.curve (arc a).component (p a b h).1 with hX
  have himg : D.crossings ∩ openRoundDisc c r = {X 0 1, X 0 2, X 1 2} := by
    ext x
    rw [hD.crossing_iff, mem_insert_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨a, st, hst, -⟩ | ⟨a, b, hab, st, hst, rfl⟩)
      · rw [hself] at hst; exact hst.elim
      · rw [hp a b hab, mem_singleton_iff] at hst
        subst hst
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd rfl hab
          | (refine Or.inl ?_; simp [hX]; done)
          | (refine Or.inl ?_; simpa [hX] using hval _ _ hab)
          | (refine Or.inr (Or.inl ?_); simp [hX]; done)
          | (refine Or.inr (Or.inl ?_); simpa [hX] using hval _ _ hab)
          | (refine Or.inr (Or.inr ?_); simp [hX]; done)
          | (refine Or.inr (Or.inr ?_); simpa [hX] using hval _ _ hab)
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨0, 1, by simp, p 0 1 (by simp), hmem _ _ _, by simp [hX]⟩
      · exact Or.inr ⟨0, 2, by simp, p 0 2 (by simp), hmem _ _ _, by simp [hX]⟩
      · exact Or.inr ⟨1, 2, by simp, p 1 2 (by simp), hmem _ _ _, by simp [hX]⟩
  have hnot : ∀ {a b : Fin 3}, a ≠ b → ∀ {u v : ℝ}, u ∈ Ioo (arc a).start (arc a).finish →
      v ∈ Ioo (arc b).start (arc b).finish →
      ¬ SameParam ((arc a).component, u) ((arc b).component, v) := by
    rintro a b hab u v hu hv ⟨hc, l, hl⟩
    dsimp only at hc hl
    exact hab (hD.2.2.1 a b ((arc a).component, u)
      ⟨rfl, 0, by simpa using Ioo_subset_Icc_self hu⟩
      ⟨hc, l, by dsimp only; rw [← hl]; exact Ioo_subset_Icc_self hv⟩)
  have hne : ∀ a b b' : Fin 3, (ab : a ≠ b) → (ab' : a ≠ b') → b ≠ b' →
      D.curve (arc a).component (p a b ab).1 ≠ D.curve (arc a).component (p a b' ab').1 := by
    intro a b b' ab ab' bb' he
    rcases D.no_triple ((arc a).component, (p a b ab).1) ((arc b).component, (p a b ab).2)
      ((arc b').component, (p a b' ab').2) (hmem a b ab).2.2
      (he.trans (hmem a b' ab').2.2) with h | h | h
    · exact hnot ab (hmem a b ab).1 (hmem a b ab).2.1 h
    · exact hnot ab' (hmem a b ab).1 (hmem a b' ab').2.1 h
    · exact hnot bb' (hmem a b ab).2.1 (hmem a b' ab').2.1 h
  rw [himg]
  refine Set.ncard_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · simpa [hX] using hne 0 1 2 (by simp) (by simp) (by simp)
  · simp only [hX, show (0 : Fin 3) ≠ 1 by simp, show (1 : Fin 3) ≠ 2 by simp, dite_false]
    rw [hval 0 1 (by simp)]
    exact hne 1 0 2 (by simp) (by simp) (by simp)
  · simp only [hX, show (0 : Fin 3) ≠ 2 by simp, show (1 : Fin 3) ≠ 2 by simp, dite_false]
    rw [hval 0 2 (by simp), hval 1 2 (by simp)]
    exact hne 2 0 1 (by simp) (by simp) (by simp)

/-- A third move keeps the number of crossings, of which there are at least three. -/
theorem IsOmega3.numCrossings (h : IsOmega3 D D') :
    D'.numCrossings = D.numCrossings ∧ 3 ≤ D.numCrossings ∧
      D'.numComponents = D.numComponents := by
  obtain ⟨e, arc, hloc, hself, hone, -, -⟩ := h
  obtain ⟨c, r, hD, hD', hn⟩ := hloc.numCrossings
  have h3 := ncard_triangle hD (fun a => (hself a).1) fun a b hab => (hone a b hab).1
  have h3' := ncard_triangle hD' (fun a => (hself a).2) fun a b hab => (hone a b hab).2
  have := D.numCrossings_split (openRoundDisc c r)
  exact ⟨by omega, by omega, by simpa using (Fintype.card_congr e).symm⟩

lemma AddsCurlPair.numCrossings (h : AddsCurlPair D D') :
    D'.numCrossings = D.numCrossings + 2 ∧ D'.numComponents = D.numComponents := by
  obtain ⟨e, arc, hloc, h₀, s₁, t₁, s₂, t₂, hlt, h₁, -⟩ := h
  obtain ⟨c, r, hD, hD', hn⟩ := hloc.numCrossings
  have hD0 : (D.crossings ∩ openRoundDisc c r).ncard = 0 := by
    rw [inter_eq_image_self hD, h₀, image_empty, ncard_empty]
  have hD1 : (D'.crossings ∩ openRoundDisc c r).ncard = 2 := by
    rw [inter_eq_image_self hD', (D'.injOn_self _).ncard_image, h₁, ncard_pair]
    intro he
    have hmem : (s₁, t₁) ∈ D'.selfCrossings ((arc 0).map e) := by rw [h₁]; exact mem_insert _ _
    have := hmem.2.1
    rw [Prod.mk.injEq] at he
    dsimp only at this
    linarith [he.1]
  exact ⟨by omega, by simpa using (Fintype.card_congr e).symm⟩

/-- A framed first move changes the number of crossings by two. -/
theorem IsFramedOmega1.numCrossings (h : IsFramedOmega1 D D') :
    D'.numCrossings = D.numCrossings + 2 ∨ D.numCrossings = D'.numCrossings + 2 :=
  h.imp (fun h => (AddsCurlPair.numCrossings h).1) fun h => (AddsCurlPair.numCrossings h).1

/-- A Reidemeister move keeps the number of components. -/
theorem IsReidemeisterMove.numComponents (h : IsReidemeisterMove D D') :
    D'.numComponents = D.numComponents := by
  rcases h with (h | h) | (h | h) | h
  · exact (AddsCurl.numCrossings h).2
  · exact (AddsCurl.numCrossings h).2.symm
  · exact (AddsBigon.numCrossings h).2
  · exact (AddsBigon.numCrossings h).2.symm
  · exact h.numCrossings.2.2

/-- Diagrams joined by isotopies and moves have equally many components. -/
theorem ReidemeisterEquiv.numComponents (h : ReidemeisterEquiv D D') :
    D'.numComponents = D.numComponents := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    exact (hs.elim (fun h => h.numComponents_eq.symm) fun h => h.numComponents).trans ih

end PlaneDiagram

end Canon
