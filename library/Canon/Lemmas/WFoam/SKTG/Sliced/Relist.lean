import Canon.Lemmas.WFoam.SKTG.Isotopy.Within
import Canon.Lemmas.WFoam.SKTG.Sliced.Erases

/-!
# A sliced diagram draws a Gauss diagram however it is written
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3

theorem loopLinks_perm {w w' : List Mark} (h : w ~r w') : (loopLinks w).Perm (loopLinks w') := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing w with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    rcases w with - | ⟨x, - | ⟨y, w⟩⟩
    · rw [List.rotate_nil]
    · simp
    · rw [List.rotate_cons_succ]
      refine List.Perm.trans ?_ ih
      rw [List.cons_append, loopLinks, loopLinks, wordLinks_append]
      exact (List.perm_append_singleton _ _).symm

variable {D D' : Diagram Bool}

/-- Two diagrams are the same diagram written differently when their edges are the same in any order
and their closed components are rotated. -/
theorem relisted_iff_forall₂ : Relisted D D' ↔ D'.ends = D.ends ∧ D'.vertices = D.vertices ∧
    D'.caps = D.caps ∧ D'.chords = D.chords ∧ D'.strands.Perm D.strands ∧
      List.Forall₂ List.IsRotated D'.loops D.loops := by
  rw [ChordRel.relisted_iff, ← List.forall₂_eq_eq_eq (α := Cycle Mark), List.forall₂_map_left_iff,
    List.forall₂_map_right_iff]
  simp only [Cycle.coe_eq_coe]

theorem links_perm_of_relisted (h : Relisted D D') : (SKTG.links D').Perm (SKTG.links D) := by
  rw [links_eq, links_eq]
  obtain ⟨-, -, -, -, h, h₁⟩ := relisted_iff_forall₂.1 h
  refine (h.flatMap_right _).append ?_
  generalize D'.loops = L, D.loops = L' at h₁
  induction h₁ with
  | nil => exact .refl _
  | cons h _ ih => exact (loopLinks_perm h).append ih

/-- A diagram written differently after a change of its words comes from the diagram written
differently. -/
theorem exists_relisted {φ : List Mark → List Mark} {l : List Bool} {d' : Diagram Bool}
    (hφ : ∀ {w u}, u ~r φ w → ∃ w', w' ~r w ∧ φ w' = u) (h : Relisted (D.reword φ l) d') :
    ∃ D', Relisted D D' ∧ D'.reword φ l = d' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := relisted_iff_forall₂.1 h
  obtain ⟨S, hS, hS'⟩ := (congrFun (congrFun (List.eq_map_comp_perm
    fun s : End × List Mark × End => (s.1, φ s.2.1, s.2.2)) d'.strands) D.strands).mpr h₅
  obtain ⟨L, hL, hL'⟩ : ∃ L : List (List Mark),
      List.Forall₂ List.IsRotated L D.loops ∧ L.map φ = d'.loops := by
    have h₇ : List.Forall₂ List.IsRotated d'.loops (D.loops.map φ) := h₆
    generalize d'.loops = M, D.loops = N at h₇
    rw [List.forall₂_map_right_iff] at h₇
    induction h₇ with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons h _ ih =>
      obtain ⟨L, hL, rfl⟩ := ih
      obtain ⟨w, hw, rfl⟩ := hφ h
      exact ⟨w :: L, .cons hw hL, rfl⟩
  refine ⟨mk D.ends D.vertices D.caps S L D.chords,
    relisted_iff_forall₂.2 ⟨rfl, rfl, rfl, rfl, hS', hL⟩, ?_⟩
  rw [Diagram.reword, strands_mk, ← hS, loops_mk, hL']
  conv_rhs => rw [← mk_eta d', h₁, h₂, h₃, h₄]
  rfl

theorem exists_isRotated_filter_map {α β : Type*} (p : α → Bool) (g : α → β) {w : List α}
    {u : List β} (h : u ~r (w.filter p).map g) : ∃ w', w' ~r w ∧ (w'.filter p).map g = u := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.1 h.symm
  rw [List.rotate_eq_drop_append_take hn]
  generalize hx : List.take n _ = x, hy : List.drop n _ = y
  have h₁ : (w.filter p).map g = x ++ y := by rw [← hx, ← hy, List.take_append_drop]
  obtain ⟨a, b, h₂, rfl, rfl⟩ := List.map_eq_append_iff.1 h₁
  obtain ⟨a, b, rfl, rfl, rfl⟩ := List.filter_eq_append_iff.1 h₂
  exact ⟨b ++ a, List.isRotated_append, by simp⟩

theorem forall₂_of_isRotated {α β : Type*} {R : List α → β → Prop} {L L' : List (List α)}
    {c : List β} (hR : ∀ {w w' i}, w ~r w' → R w' i → R w i) (h : List.Forall₂ List.IsRotated L L')
    (h' : List.Forall₂ R L' c) : List.Forall₂ R L c := by
  induction h generalizing c with
  | nil => exact h'
  | cons h _ ih =>
    obtain - | ⟨h₁, h₂⟩ := h'
    exact .cons (hR h h₁) (ih h₂)

variable {I : Type*} {bot top : ℕ → List (TangleEnd I)} {s t : List (TangleEnd I)}
  {T : SlicedTangle bot top s t} {vs : List Bool} {c : List I} {d d' : Diagram Bool}

theorem Draws.relisted (h : Draws vs c T d) (hr : Relisted d d') (hd : d'.Valid) :
    Draws vs c T d' := by
  obtain ⟨W, σ, D, f, hW, hD, hf⟩ := h
  have h₁ : ∀ D : Diagram Bool, (without (minima W) D).relabel f d.chords =
      D.reword (fun w => (w.filter fun x => decide (∀ c ∈ minima W, x.chord ≠ some c)).map
        (Mark.map f)) d.chords := fun D => by
    rw [without, Diagram.relabel, reword_reword]
  obtain ⟨D', hD', h₂⟩ := exists_relisted (exists_isRotated_filter_map _ _)
    (((h₁ D).symm.trans hf.relabel_eq).symm ▸ hr)
  obtain ⟨h₃, h₄, h₅, -, -, h₆⟩ := relisted_iff_forall₂.1 hD'
  have h₇ := marks_perm_of_relisted (relisted_without hD' (minima W))
  have h₈ : names (without (minima W) D') = names (without (minima W) D) := by
    simp only [names, h₇.mem_iff]
  refine ⟨W, σ, D', f, hW, ⟨h₃.trans hD.ends, h₄.trans hD.vertices, h₅.trans hD.caps,
    (links_perm_of_relisted hD').trans hD.links, ?_, hD.nodup, hD.sign⟩,
      ⟨hd, ?_, h₈ ▸ hf.injOn, h₈ ▸ fun c hc => ?_⟩⟩
  · exact forall₂_of_isRotated (fun h ⟨x, hx, hi⟩ => ⟨x, h.mem_iff.2 hx, hi⟩) h₆ hD.loops
  · rw [hr.2.2.2.1, h₁, h₂]
  · rw [← hf.sgn_eq c hc, sgn, sgn, hr.2.2.2.1]

theorem Draws.renumber (h : Draws vs c T d) (hr : Renumber d d') (hd' : d'.Valid) :
    Draws vs c T d' := by
  obtain ⟨W, σ, D, f, hW, hD, hf⟩ := h
  obtain ⟨g, hg⟩ := numbers_renumber hf.valid hd' hr (s := sgn d) fun _ _ => rfl
  have h₁ : ∀ c ∈ names (without (minima W) D), f c ∈ names d := fun c hc =>
    .inl (hf.valid.mem_marks (hf.lt hc)).1
  have h₂ : (without (minima W) D).relabel (g ∘ f) d'.chords =
      ((without (minima W) D).relabel f d.chords).relabel g d'.chords := by
    rw [Diagram.relabel, Diagram.relabel, Diagram.relabel, reword_reword]
    refine reword_congr (fun w hw => ?_) _
    rw [List.map_map]
    exact List.map_congr_left fun x _ => (Mark.map_map g f x).symm
  exact ⟨W, σ, D, g ∘ f, hW, hD, hd', by rw [h₂, hf.relabel_eq, hg.relabel_eq], fun a ha b hb e =>
    hf.injOn ha hb (hg.injOn (h₁ a ha) (h₁ b hb) e),
      fun c hc => (hg.sgn_eq _ (h₁ c hc)).trans (hf.sgn_eq c hc)⟩

end WFoamB.SKTG.Sliced
