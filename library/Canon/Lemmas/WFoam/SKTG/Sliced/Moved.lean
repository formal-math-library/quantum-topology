import Canon.Lemmas.Links3.Tangle.BundleCrossing
import Canon.Lemmas.WFoam.SKTG.Sliced.Drawing
import Canon.Lemmas.WFoam.SKTG.Sliced.Erases
import Canon.Lemmas.WFoam.SKTG.Sliced.Merge

/-!
# Diagrams drawn by isotopic sliced diagrams

A Reidemeister move of Gauss diagrams comes from an isotopy of sliced diagrams: some crossings and
vertices are drawn together, as consecutive slices, and these are exchanged for others.

## Main definitions

* `WFoamB.SKTG.Sliced.Moved`: two Gauss diagrams are drawn by isotopic sliced diagrams.

## Main results

* `WFoamB.SKTG.Sliced.exists_contains`: some crossings and vertices are drawn together.
* `WFoamB.SKTG.Sliced.moved_of_changes`: an exchange of slices that renames some marks.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot : ℕ → List (TangleEnd I)} {e : Port → TangleEnd I} {s : ℕ → Bool}

variable {vs : List Bool} {c : List I} {d d' : Diagram Bool} {t : List (TangleEnd I)}

/-- The diagrams `d` and `d'` are drawn by isotopic sliced diagrams. -/
def Moved (bot : ℕ → List (TangleEnd I)) (t : List (TangleEnd I)) (c : List I)
    (d d' : Diagram Bool) : Prop :=
  ∃ T T' : SlicedTangle bot (fun _ => []) [] t,
    Draws d.vertices c T d ∧ Draws d'.vertices c T' d' ∧ T.Isotopic T'

/-- Some crossings and vertices are listed first. -/
theorem exists_around {cs ws : List ℕ} (hcs : cs.Nodup) (hws : ws.Nodup)
    (hc : ∀ c ∈ cs, c < d.chords.length) (hw : ∀ v ∈ ws, v < d.vertices.length) :
    ∃ C, (around d).Perm
      (cs.map (fun c => aroundCrossing (sgn d c) c) ++ ws.map aroundVertex ++ C) := by
  have key : ∀ {l : List ℕ} {n : ℕ}, l.Nodup → (∀ c ∈ l, c < n) →
      ∃ r, (List.range n).Perm (l ++ r) := fun h h' =>
    ⟨_, (List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.1
      (List.subperm_of_subset h fun c hc => List.mem_range.2 (h' c hc)))).symm⟩
  obtain ⟨r, hr⟩ := key hcs hc
  obtain ⟨r', hr'⟩ := key hws hw
  refine ⟨r.map (fun c => aroundCrossing (sgn d c) c) ++ r'.map aroundVertex,
    ((hr.map _).append (hr'.map _)).trans ?_⟩
  rw [List.map_append, List.map_append, List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc ..)

theorem Labels.inl (he : Labels e d) (hp : IsPlain d) {i : ℕ} (hi : i < d.chords.length)
    (o b : Bool) : e (.inl (pieceMark o i, b)) = ((e (.inl (pieceMark o i, true))).1, !b) := by
  have hx : pieceMark o i ∈ d.marks := by
    cases o
    exacts [(hp.valid.mem_marks hi).2, (hp.valid.mem_marks hi).1]
  have hx' : .inl (pieceMark o i, false) ∈ ports d := by
    refine (mem_ports_iff_exists hp.caps).2 (.inl ⟨i, hi, false, ?_⟩)
    cases o
    exacts [.inr rfl, .inl rfl]
  have h₁ := he.mark _ hx
  obtain ⟨l, hl, e' | e'⟩ := exists_mem_links hp.valid hp.wen hx'
  · rcases exists_of_mem_links hl with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;>
      cases e'.trans h
  · have h₂ := (he.link l hl).1
    rw [← e'] at h₂
    cases b
    · rw [h₁]
      exact Prod.ext rfl h₂
    · refine Prod.ext rfl ?_
      rw [h₁]
      simp [TangleEnd.flip, h₂]

theorem Labels.joined (he : Labels e d) (hp : IsPlain d) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) {o o' a b : Bool}
    (h : Joined d (pieceMark o i, a) (pieceMark o' j, b)) :
    (e (.inl (pieceMark o i, true))).1 = (e (.inl (pieceMark o' j, true))).1 := by
  have h₁ : (e (.inl (pieceMark o i, a))).1 = _ := congrArg Prod.fst (he.inl hp hi o a)
  have h₂ : (e (.inl (pieceMark o' j, b))).1 = _ := congrArg Prod.fst (he.inl hp hj o' b)
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  rcases h with h | h
  · simpa [TangleEnd.flip] using congrArg Prod.fst (he.link _ h).2
  · simpa [TangleEnd.flip] using (congrArg Prod.fst (he.link _ h).2).symm

/-- The ends at some simple tangles in a word. -/
theorem isPath_context {bot top : ℕ → List (TangleEnd I)} {B M C : List (SimpleTangle I ℕ × ℕ)}
    {p q s t u v : List (TangleEnd I)}
    (h : IsPath TangleEnd.flip bot top s ((B ++ whisk p q M ++ C).map Prod.fst) t) (hM : M ≠ [])
    (hu : IsPath TangleEnd.flip bot top u (M.map Prod.fst) v) :
    IsPath TangleEnd.flip bot top s (B.map Prod.fst) (p ++ u ++ q) ∧
      IsPath TangleEnd.flip bot top (p ++ v ++ q) (C.map Prod.fst) t := by
  rw [List.append_assoc, List.map_append, List.map_append, SlicedWord.isPath_append_iff] at h
  obtain ⟨r, h₁, h₂⟩ := h
  obtain ⟨r', h₂, h₃⟩ := SlicedWord.isPath_append_iff.1 h₂
  rw [map_fst_whisk] at h₂
  have hr : r = p ++ u ++ q := by
    rcases M with - | ⟨l, M⟩
    · exact absurd rfl hM
    · rw [h₂.1, hu.1]
      simp [Layer.dom, Layer.whisker]
  subst hr
  exact ⟨h₁, SlicedWord.isPath_unique h₂ (SlicedTangle.isPath_whisker p q hu) ▸ h₃⟩

theorem moved_of_changes {ρ : Mark → Mark} {B M M' C : List (SimpleTangle I ℕ × ℕ)}
    {p q u v : List (TangleEnd I)} {D : Diagram Bool} (hbot : ∀ v, (bot v).length = 3)
    (hW : IsPath TangleEnd.flip bot (fun _ => []) [] ((B ++ whisk p q M ++ C).map Prod.fst) t)
    (h₁ : Marked d.ends d.vertices c [] (sgn d) (B ++ whisk p q M ++ C) D)
    (h₂ : without (minima (B ++ whisk p q M ++ C)) D = d) (hM : M ≠ []) (hρ : Changes ρ u M M')
    (hE : WordEquivalent (IsotopyMove bot fun _ => []) bot (fun _ => []) u (M.map Prod.fst)
      (M'.map Prod.fst) v)
    (hc : ∀ x, (∀ j ∈ crossings M, x.chord ≠ some j) ∧ ρ x = x ∨
      ∃ i ∈ crossings M, ∃ j ∈ crossings M, x.chord = some i ∧ (ρ x).chord = some j)
    (hd : d.Valid) (hd' : (d.mapMarks ρ).Valid) (ht : t.length = d.ends) :
    Moved bot t c d (d.mapMarks ρ) := by
  obtain ⟨hB, hC⟩ := isPath_context hW hM hE.1
  obtain ⟨hW₁, hW₂, hi⟩ := hE.context (B.map Prod.fst) (C.map Prod.fst) p q rfl rfl hB hC
  have hF := fits_of_isPath hbot (fun _ => rfl) hW (L := []) rfl
  have hB' := fits_of_isPath hbot (fun _ => rfl) hB (L := []) rfl
  rw [List.append_assoc] at h₁ hF h₂
  have h₃ := h₁.change hF.1 (by simpa [start] using hB'.2) hρ
  refine ⟨⟨_, hW₁⟩, ⟨_, hW₂⟩,
    ⟨B ++ (whisk p q M ++ C), sgn d, D, id, ?_, by simpa [ht] using h₁, ?_⟩,
    ⟨B ++ (whisk p q M' ++ C), sgn d, D.mapMarks ρ, id, ?_, ?_, ?_⟩, hi⟩
  · simp [map_fst_whisk]
  · rw [h₂]
    exact numbers_self hd
  · simp [map_fst_whisk]
  · have h₄ : Marked d.ends (d.mapMarks ρ).vertices c [] (sgn d) _ _ := h₃
    simpa [ht] using h₄
  · have h₄ : ∀ i ∈ crossings M, i ∉ minima (B ++ (whisk p q M ++ C)) :=
      List.forall_mem_map.2 fun a ha => notMem_minima h₁.nodup (by
        simp only [signs_append, signs_whisk, List.mem_append]
        exact .inr (.inl ha))
    have h₅ : ∀ j, j ∈ minima (B ++ (whisk p q M' ++ C)) ↔ j ∈ minima (B ++ (whisk p q M ++ C)) :=
      fun j => by
        simp only [minima_append, minima_whisk, List.mem_append, hρ.minima.mem_iff]
    have h₆ : without (minima (B ++ (whisk p q M' ++ C))) (D.mapMarks ρ) = d.mapMarks ρ := by
      conv_rhs => rw [← h₂]
      rw [without, without, mapMarks_eq_reword, mapMarks_eq_reword, reword_reword, reword_reword]
      refine reword_congr (fun w hw => ?_) _
      rw [List.filter_map]
      refine congrArg (List.map ρ) (List.filter_congr fun x _ => ?_)
      simp only [Function.comp_apply, decide_eq_decide, h₅]
      rcases hc x with ⟨-, h⟩ | ⟨i, hi, j, hj, h, h'⟩
      · rw [h]
      · rw [h, h']
        exact iff_of_true (fun k hk e => h₄ j hj (Option.some.inj e ▸ hk))
          fun k hk e => h₄ i hi (Option.some.inj e ▸ hk)
    rw [h₆]
    exact numbers_self hd'

/-- The piece between two marks, read from below. -/
theorem piece_mem_links {x y : Mark} {b : Bool} (h : Joined d (x, b) (y, !b)) :
    piece (.inl (x, b), b) (.inl (y, !b)) ∈ links d := by
  cases b
  · exact h.resolve_left fun h => (ne_of_mem_links h x).1 rfl
  · exact h.resolve_right fun h => (ne_of_mem_links h y).1 rfl

theorem own_aroundCrossing (o : Bool) (i : ℕ) : own (aroundCrossing o i) = [i] := by
  cases o <;> rfl

/-- **Some crossings and vertices are drawn together**, each beginning with any of its places. -/
theorem exists_contains (h : IsDiagram d) (he : Labels e d)
    (hbot : ∀ v, bot v = (aroundVertex v).map e)
    (hc : List.Forall₂ (fun w i => ∀ x ∈ w, (e (.inl (x, true))).1 = i) d.loops c) {cs ws : List ℕ}
    (hcs : cs.Nodup) (hws : ws.Nodup) (hcs' : ∀ c ∈ cs, c < d.chords.length)
    (hws' : ∀ v ∈ ws, v < d.vertices.length) {A : List (List Port)} {u : List Port}
    {inner : List (Port × Port)} {Q : List (SimpleTangle I ℕ × ℕ) → Prop}
    (hA : List.Forall₂ List.IsRotated
      (cs.map (fun c => aroundCrossing (sgn d c) c) ++ ws.map aroundVertex) A)
    (hu : A.flatten.Perm (u ++ places inner)) (hi : inner ⊆ links d)
    (hf : ∀ C, Drawn (across d) (A ++ C) → Drawn (across d) (u :: C))
    (hd : Drawable bot e (sgn d) cs inner Q u)
    (hQ : ∀ N, Q N → ∀ j ∈ cs, ∀ x ∈ [Mark.over j, Mark.under j],
      (x, (e (.inl (x, true))).1) ∈ N.flatMap coloured) :
    ∃ W D, IsPath TangleEnd.flip bot (fun _ => []) [] (W.map Prod.fst) ((tangleEnds d).map e) ∧
      Marked d.ends d.vertices c [] (sgn d) W D ∧ without (minima W) D = d ∧ Contains Q W := by
  obtain ⟨C, hC⟩ := exists_around hcs hws hcs' hws'
  generalize hB : cs.map (fun c => aroundCrossing (sgn d c) c) ++ ws.map aroundVertex = B at hA hC
  have hB' : B.flatMap own = cs := by
    have h₁ : ∀ v, own (aroundVertex v) = [] := fun v => rfl
    simp [← hB, List.flatMap_map, own_aroundCrossing, h₁]
  rw [← hB'] at hd hQ
  have key : ∀ {B A C : List (List Port)}, List.Forall₂ List.IsRotated B A →
      B.flatten.Perm A.flatten ∧ (Drawn (across d) (B ++ C) → Drawn (across d) (A ++ C)) :=
    fun {B A C} h => by
      induction h generalizing C with
      | nil => exact ⟨.refl _, id⟩
      | @cons b a B A h _ ih =>
        refine ⟨h.perm.append (ih (C := C)).1, fun h' => ?_⟩
        exact ((ih (C := a :: C)).2
          ((h'.rotate h).perm List.perm_middle.symm)).perm List.perm_middle
  refine exists_marked_contains h he hbot hc hC ((key (C := C) hA).1.trans hu) hi ?_ hd hQ
  refine ((hf _ ((key hA).2 (h.drawn.perm ((hC.cons _).trans List.perm_middle.symm)))).perm
    (List.Perm.swap ..)).flat

theorem eq_pieceMark_or {i : ℕ} {x : Mark} (h : x ∈ [Mark.over i, Mark.under i]) (o : Bool) :
    x = pieceMark o i ∨ x = pieceMark (!o) i := by
  cases o
  exacts [(List.mem_pair.1 h).symm, List.mem_pair.1 h]

theorem chord_eq_some_iff (o : Bool) {z : Mark} {i : ℕ} :
    z.chord = some i ↔ z = pieceMark o i ∨ z = pieceMark (!o) i := by
  refine ⟨fun h => eq_pieceMark_or ?_ o, ?_⟩
  · rcases z with (k | k) | ⟨⟩ <;> cases h
    exacts [List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self]
  · rintro (rfl | rfl) <;> exact chord_pieceMark _ _

end WFoamB.SKTG.Sliced
