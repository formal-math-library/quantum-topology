import Canon.Lemmas.WFoam.SKTG.OpenedRelators
import Canon.Lemmas.WFoam.Eval.ValuePart

/-!
# The starting points of the closed components that are cut open do not matter

Modulo the slides of arrow ends across the pairs of new ends an arrow diagram with its closed
components cut open depends only on the cyclic words of the components, kept in their order.
Hence so does the value of a foam diagram cut open.

## Main results

* `WFoamB.ArrowSpace.toOpened_of_openLoops_relisted`.
* `WFoamB.ArrowSpace.toOpened_value_openLoops_relisted`.
-/

namespace WFoamB

open Diagram SKTG ArrowFlow

namespace Diagram

variable {σ τ : Type}

/-- The cyclic words of a list of words, as a mapped list. -/
theorem cycles_eq_map (L : List (List Mark)) :
    (L.map fun w => (w : Cycle Mark)) = L.map (fun w : List Mark => Cycle.ofList w) := by
  induction L with
  | nil => rfl
  | cons w L ih => exact congrArg (List.cons (Cycle.ofList w)) ih

/-- Two lists of words have the same cyclic words when they are rotations word by word. -/
theorem cycles_eq_iff_forall₂ {L L' : List (List Mark)} :
    (L'.map fun w => (w : Cycle Mark)) = L.map (fun w => (w : Cycle Mark)) ↔
      List.Forall₂ (· ~r ·) L L' := by
  rw [cycles_eq_map, cycles_eq_map]
  induction L generalizing L' with
  | nil => cases L' <;> simp
  | cons w L ih =>
    cases L' with
    | nil => simp
    | cons w' L' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq, ih, List.forall₂_cons]
      exact and_congr (Cycle.coe_eq_coe.trans List.isRotated_comm) Iff.rfl

/-- Replacing the marks by words keeps relisting. -/
theorem relisted_reword_flatMap {d d' : Diagram σ} (h : Relisted d d') (φ : Mark → List Mark)
    (cs : List τ) :
    Relisted (d.reword (fun w => w.flatMap φ) cs) (d'.reword (fun w => w.flatMap φ) cs) := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := h
  refine ⟨h1, h2, h3, rfl, h5.map _, cycles_eq_iff_forall₂.2 ?_⟩
  show List.Forall₂ _ (d.loops.map fun w => w.flatMap φ) (d'.loops.map fun w => w.flatMap φ)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (cycles_eq_iff_forall₂.1 h6).imp fun _ _ e => isRotated_flatMap φ e

/-- Cutting open commutes with rewording. -/
theorem openLoops_reword (f : List Mark → List Mark) (cs : List τ) (d : Diagram σ) :
    openLoops (d.reword f cs) = (openLoops d).reword f cs := by
  simp only [openLoops, Diagram.reword, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
    chords_mk, List.length_map, List.map_append, List.map_map, ← List.map_reverse,
    List.zipIdx_map, List.map_nil]
  rfl

/-- Cutting open commutes with filling in slots, when tangle ends carry none. -/
theorem openLoops_frameWith {n : ℕ} {ψ : Site → List (Fin n)}
    (hψ : ∀ i, ψ (Sum.inr (End.tangle i)) = []) (d : Diagram σ) :
    openLoops (d.frameWith ψ) = (openLoops d).frameWith ψ := by
  simp only [openLoops, Diagram.frameWith, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
    chords_mk, List.length_map, List.map_append, List.map_map, ← List.map_reverse,
    List.zipIdx_map, List.map_nil]
  congr 2
  refine List.map_congr_left fun a _ => ?_
  simp [strandSites, siteWord, hψ, Prod.map]

/-- The frame of a relisted diagram is relisted. -/
theorem relisted_frameWith {n : ℕ} {d d' : Diagram σ} (h : Relisted d d')
    (ψ : Site → List (Fin n)) : Relisted (d.frameWith ψ) (d'.frameWith ψ) := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := h
  refine ⟨h1, h2, h3, rfl, h5.map _, cycles_eq_iff_forall₂.2 ?_⟩
  simp only [Diagram.frameWith, loops_mk]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (cycles_eq_iff_forall₂.1 h6).imp fun _ _ e => isRotated_flatMap _ (e.map Sum.inl)

/-- A frame cut open is a frame. -/
theorem IsFrame.openLoops {n : ℕ} {F : Diagram Unit} (hF : F.IsFrame n) :
    (openLoops F).IsFrame n :=
  ⟨(valid_openLoops (StrandDiagram.valid_fillIn hF (StrandDiagram.empty n))).1 |> fun h => by
    rwa [StrandDiagram.fillIn, openLoops_reword, strandEnds_reword] at h,
    hF.2.1, ((marks_openLoops_perm F).filter _).trans hF.2.2⟩

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- **The starting points of the components do not matter.** -/
theorem toOpened_of_openLoops_relisted {X Y : Diagram Unit} (hX : X.Valid) (hw : X.WenFree)
    (hn : 0 < X.ends) (h : Relisted X Y) :
    toOpened K (of K true (openLoops X)) = toOpened K (of K true (openLoops Y)) := by
  obtain ⟨n, vs, c, S, L, ch⟩ := X
  obtain ⟨n', vs', c', S', L', ch'⟩ := Y
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [ends, vertices, caps, chords] at h1 h2 h3 h4
  subst h1 h2 h3 h4
  replace hn : 0 < n' := hn
  replace h5 : S'.Perm S := h5
  have hr : Relisted (Diagram.mk n' vs' c' S L ch') (Diagram.mk n' vs' c' S L' ch') :=
    ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, h6⟩
  have hv := valid_of_relisted hr hX
  have e := toOpened_of_rotated K (L' := L') hn hX hw
    ((cycles_eq_map L').symm.trans (h6.trans (cycles_eq_map L)))
  have hs : Same (Diagram.mk n' vs' c' S L' ch') (Diagram.mk n' vs' c' S' L' ch') :=
    ⟨rfl, rfl, rfl, rfl, h5, List.Perm.refl _⟩
  refine e.trans (congrArg (toOpened K) (of_eq_of_same K true (valid_openLoops hv)
    (valid_openLoops (hs.valid hv)) ?_))
  exact ⟨rfl, rfl, rfl, rfl, h5.append_right _, List.Perm.refl _⟩

/-- The values of relisted diagrams agree after the components are cut open. -/
theorem toOpened_value_openLoops_relisted (X : BoxValues K) {d d' : Diagram Bool} (hd : d.Valid)
    (hw : d.WenFree) (hn : 0 < d.ends) (h : Relisted d d') (m : ℕ) :
    toOpened K (value K true X (openLoops d) m) =
      toOpened K (value K true X (openLoops d') m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨n, vs, k, ss, ls, cs⟩ := d
  obtain ⟨n', vs', k', ss', ls', cs'⟩ := d'
  simp only [ends, vertices, caps, chords] at h1 h2 h3 h4
  subst h1 h2 h3 h4
  have hr : Relisted ((n', vs', k', ss, ls, cs') : Diagram Bool) (n', vs', k', ss', ls', cs') :=
    ⟨rfl, rfl, rfl, rfl, h5, h6⟩
  have hout : ∀ ε, (∀ i, ε ≠ End.tangle i) →
      (openLoops ((n', vs', k', ss', ls', cs') : Diagram Bool)).isOut ε =
      (openLoops ((n', vs', k', ss, ls, cs') : Diagram Bool)).isOut ε := fun ε hε => by
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
    simp only [stops, openLoops, strands_mk, List.map_append, List.mem_append]
    refine or_congr (h5.map _).mem_iff (iff_of_false ?_ ?_) <;>
    · simp only [List.mem_map]
      rintro ⟨s, ⟨a, -, rfl⟩, e⟩
      exact hε _ e.symm
  have h₂ : BoxValues.two X (openLoops ((n', vs', k', ss', ls', cs') : Diagram Bool)) =
      BoxValues.two X (openLoops (n', vs', k', ss, ls, cs')) := by
    funext i
    rcases i with c | v
    · rfl
    · change X.vertex _ _ (!Diagram.isOut _ _) (!Diagram.isOut _ _) = _
      rw [hout _ fun i h => (by cases h), hout _ fun i h => (by cases h)]
      rfl
  have h₁ : BoxValues.one X (openLoops ((n', vs', k', ss', ls', cs') : Diagram Bool)) =
      BoxValues.one X (openLoops (n', vs', k', ss, ls, cs')) :=
    funext fun i => congrArg X.cap (hout _ fun j h => by cases h)
  unfold value boxEval fillSeries
  rw [h₂, h₁]
  set Ψ := fun x : Site =>
    ((openLoops ((n', vs', k', ss, ls, cs') : Diagram Bool)).slotAt x).map
      (Fintype.equivFin (BoxSlot (Fin cs'.length ⊕ Fin vs'.length) (Fin k'))) with hΨ
  have hψ : ∀ i, Ψ (Sum.inr (End.tangle i)) = [] := fun i => rfl
  have hd' : (openLoops ((n', vs', k', ss, ls, cs') : Diagram Bool)).Valid := valid_openLoops hd
  change toOpened K (fill K true ((openLoops _).frameWith Ψ) _) =
    toOpened K (fill K true ((openLoops _).frameWith Ψ) _)
  erw [← openLoops_frameWith hψ, ← openLoops_frameWith hψ]
  have hF : (Diagram.frameWith Ψ ((n', vs', k', ss, ls, cs') : Diagram Bool)).IsFrame
      (Fintype.card (BoxSlot (Fin cs'.length ⊕ Fin vs'.length) (Fin k'))) :=
    (hd.isLabelling_slotAt.map _).isFrame
  have hr' := relisted_frameWith hr Ψ
  have hF' : (Diagram.frameWith Ψ ((n', vs', k', ss', ls', cs') : Diagram Bool)).IsFrame
      (Fintype.card (BoxSlot (Fin cs'.length ⊕ Fin vs'.length) (Fin k'))) :=
    ((valid_of_relisted hr hd).isLabelling_slotAt.map _).isFrame
  refine LinearMap.congr_fun (f := (toOpened K).comp (fill K true _))
    (g := (toOpened K).comp (fill K true _)) ?_ _
  refine ArrowAlgebra.hom_ext fun D => ?_
  refine (congrArg (toOpened K) ((fill_of K true hF.openLoops D).trans ?_)).trans
    ((toOpened_of_openLoops_relisted K (StrandDiagram.valid_fillIn hF D)
      (StrandDiagram.wenFree_fillIn (wenFree_frameWith hw Ψ) D) hn
      (relisted_reword_flatMap hr' _ _)).trans
      (congrArg (toOpened K) ((fill_of K true hF'.openLoops D).trans ?_)).symm)
  all_goals exact congrArg (of K true) (openLoops_reword _ _ _).symm

end ArrowSpace

end WFoamB
