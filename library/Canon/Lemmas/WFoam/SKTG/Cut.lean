import Canon.Lemmas.WFoam.RelSpan.Stable
import Canon.Lemmas.WFoam.ChordRel.Glue
import Canon.Lemmas.WFoam.SameOps

/-!
# Cutting an edge of an arrow diagram open

The edge at an end of a diagram is cut at its start: two new tangle ends are numbered after the
others, the first one stops the piece from the old start, the second one starts the piece with
the marks. This does not respect the relations of arrow diagrams, as an arrow end put next to
the old start by VI or CP is on the wrong side of the cut. It does after composing with a
linear map that does not see an arrow end slide across the cut, and the linear map so obtained
takes back the gluing of the two new ends.

## Main definitions

* `WFoamB.Diagram.openEdge`: the edge at an end cut open.
* `WFoamB.ArrowSpace.SlidesAt`: a linear map does not see slides across the last two ends.

## Main results

* `WFoamB.ArrowSpace.exists_openEdge_desc`: cutting open, then such a map, respects the
  relations.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace Diagram

/-- The edge at the end `ε` cut at its start, at two new tangle ends numbered last. -/
def openEdge {σ : Type} (ε : End) (d : Diagram σ) : Diagram σ :=
  match d.strandAt ε with
  | none => d.setEnds (d.ends + 2)
  | some s => mk (d.ends + 2) d.vertices d.caps
      ((s.1, [], End.tangle d.ends) :: (End.tangle (d.ends + 1), s.2.1, s.2.2) :: d.strands.erase s)
      d.loops d.chords

/-- For arrow diagrams it is the cut of the operations on chord diagrams. -/
theorem openEdge_eq (ε : End) (d : Diagram Unit) : openEdge ε d =
    (ChordRel.cutEdge (End.tangle d.ends) (End.tangle (d.ends + 1)) ε d).setEnds (d.ends + 2) := by
  unfold openEdge ChordRel.cutEdge
  cases d.strandAt ε <;> rfl

variable {σ : Type} {d : Diagram σ} {ε : End}

/-- Cutting open keeps the vertices. -/
theorem vertices_openEdge (ε : End) (d : Diagram σ) :
    (openEdge ε d).vertices = d.vertices := by
  unfold Diagram.openEdge
  cases d.strandAt ε <;> rfl

/-- Cutting open keeps the caps. -/
theorem caps_openEdge (ε : End) (d : Diagram σ) : (openEdge ε d).caps = d.caps := by
  unfold Diagram.openEdge
  cases d.strandAt ε <;> rfl

/-- Cutting open keeps the chords. -/
theorem chords_openEdge (ε : End) (d : Diagram σ) : (openEdge ε d).chords = d.chords := by
  unfold Diagram.openEdge
  cases d.strandAt ε <;> rfl

/-- The ends of a diagram with its skeleton are not new tangle ends. -/
theorem HasSkeleton.tangle_not_mem (hd : d.HasSkeleton) {k : ℕ} (hk : d.ends ≤ k) :
    End.tangle k ∉ d.starts ∧ End.tangle k ∉ d.stops := by
  have h : End.tangle k ∉ d.strandEnds := fun h =>
    absurd (tangle_lt_of_mem (hd.subset h)) (by omega)
  exact ⟨fun e => h (mem_strandEnds_of_mem_starts e), fun e => h (mem_strandEnds_of_mem_stops e)⟩

/-- The stops of a diagram cut open. -/
theorem stops_openEdge_perm (hε : (d.strandAt ε).isSome) :
    (openEdge ε d).stops.Perm (End.tangle d.ends :: d.stops) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hε
  unfold Diagram.openEdge Diagram.stops
  rw [hs]
  simp only [strands_mk, List.map_cons]
  exact ((List.perm_cons_erase (strandAt_some hs).1).map fun t : Strand => t.2.2).symm.cons _

/-- The marks of a diagram cut open. -/
theorem marks_openEdge_perm (ε : End) (d : Diagram σ) : (openEdge ε d).marks.Perm d.marks := by
  unfold Diagram.openEdge Diagram.marks Diagram.words
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    simp only [strands_mk, loops_mk, List.map_cons, List.flatten_append, List.flatten_cons,
      List.nil_append]
    exact (((List.perm_cons_erase (strandAt_some hs).1).map
      fun t : Strand => t.2.1).flatten.symm).append_right _

/-- The diagram cut open is a valid diagram with the two new ends. -/
theorem Valid.openEdge (hd : d.Valid) (hε : (d.strandAt ε).isSome) :
    (openEdge ε d).Valid ∧ (openEdge ε d).boundary = d.boundary ++ [true, false] := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hε
  have he : (Diagram.openEdge ε d).ends = d.ends + 2 ∧
      (Diagram.openEdge ε d).vertices = d.vertices ∧ (Diagram.openEdge ε d).caps = d.caps ∧
      (Diagram.openEdge ε d).chords = d.chords := by
    unfold Diagram.openEdge
    rw [hs]
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hp : (Diagram.openEdge ε d).strandEnds.Perm
        (End.tangle d.ends :: End.tangle (d.ends + 1) :: d.strandEnds) := by
      unfold Diagram.openEdge Diagram.strandEnds
      rw [hs]
      refine List.Perm.trans ?_
        (((List.perm_cons_erase (strandAt_some hs).1).flatMap_right _).symm.cons _ |>.cons _)
      simp only [strands_mk, List.flatMap_cons, List.cons_append, List.nil_append]
      exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
    refine hp.trans (((hd.1.cons _).cons _).trans ?_)
    simp only [skeletonEnds, he]
    rw [List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    exact (List.perm_middle.trans (List.Perm.cons _ List.perm_middle)).symm
  · refine ((marks_openEdge_perm ε d).filter _).trans (hd.2.trans ?_)
    rw [he.2.2.2]
  · have hin : ∀ e, (Diagram.openEdge ε d).isOut e =
        (decide (e = End.tangle d.ends) || d.isOut e) := fun e => by
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, isOut_iff, isOut_iff,
        (stops_openEdge_perm hε).mem_iff, List.mem_cons]
    have hno : ∀ k, d.ends ≤ k → d.isOut (End.tangle k) = false := fun k hk =>
      Bool.eq_false_iff.2 fun h => (HasSkeleton.tangle_not_mem hd.1 hk).2 (isOut_iff.1 h)
    unfold boundary
    rw [he.1, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.append_assoc]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun k hk => ?_) ?_
    · have hk' : k < d.ends := List.mem_range.1 hk
      rw [hin, decide_eq_false fun h => by have := ChordRel.tangle_inj.1 h; omega, Bool.false_or]
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, hin,
        hno _ le_rfl, hno _ (Nat.le_succ _), Bool.or_false]
      simp [ChordRel.tangle_inj]

/-- Cutting open commutes with changes of the marks. -/
theorem openEdge_bindMarks (ε : End) (d : Diagram Unit) (f : Mark → List Mark) :
    openEdge ε (d.bindMarks f) = (openEdge ε d).bindMarks f := by
  rw [openEdge_eq, openEdge_eq]
  exact congrArg (fun C : Diagram Unit => C.setEnds (d.ends + 2))
    (ChordRel.cutEdge_bindMarks _ _ ε d f)

/-- Changes of the marks keep the boundary and the edges named by the ends. -/
theorem boundary_bindMarks (f : Mark → List Mark) (d : Diagram Unit) (ε : End) :
    (d.bindMarks f).boundary = d.boundary ∧
      (d.bindMarks f).strandAt ε = (d.strandAt ε).map (fun s => (s.1, s.2.1.flatMap f, s.2.2)) := by
  rw [bindMarks_eq_reword]
  exact ⟨boundary_reword _ _ d, strandAt_reword _ _ d ε⟩

/-- A mark put next to an end keeps the boundary and the edges named by the ends. -/
theorem boundary_insertAt (e : End) (m : Mark) (d : Diagram Unit) (ε : End) :
    (d.insertAt e m).boundary = d.boundary ∧
      ((d.insertAt e m).strandAt ε).isSome = (d.strandAt ε).isSome := by
  refine ⟨List.map_congr_left fun i _ => isOut_insertAt e m d _, ?_⟩
  rw [strandAt_insertAt, Option.isSome_map]

/-- A change of the marks that makes no wens and loses none keeps diagrams free of wens. -/
theorem wenFree_bindMarks_iff (f : Mark → List Mark) (d : Diagram Unit)
    (hf : ∀ z, Mark.wen ∈ f z ↔ z = Mark.wen) : (d.bindMarks f).WenFree ↔ d.WenFree := by
  unfold WenFree
  rw [marks_bindMarks, List.mem_flatMap]
  exact not_congr ⟨fun ⟨z, hz, h⟩ => (hf z).1 h ▸ hz, fun h => ⟨_, h, (hf _).2 rfl⟩⟩

/-- An arrow end put next to an end keeps diagrams free of wens. -/
theorem wenFree_insertAt_iff {e : End} {m : Mark} (hm : m ≠ Mark.wen) (d : Diagram Unit) :
    (d.insertAt e m).WenFree ↔ d.WenFree := by
  refine not_congr ?_
  simp only [Diagram.mem_marks, Diagram.insertAt, setStrands, strands_mk, loops_mk, List.mem_map]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨_, ⟨s, hs, rfl⟩, h⟩
    refine ⟨s, hs, ?_⟩
    split_ifs at h <;> simpa [hm.symm] using h
  · rintro ⟨s, hs, h⟩
    refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    split_ifs <;> simp [h]

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

/-- The linear map `ψ` does not see an arrow end slide across the last two of the tangle ends
of a diagram without wens with the boundary `bd` and two further ends, the first of them a
stop. -/
def SlidesAt (ψ : Raw K true →ₗ[K] M) (bd : List Bool) : Prop :=
  ∀ D : Diagram Unit, D.Valid → D.WenFree → D.boundary = bd ++ [true, false] →
    ∀ m ∈ D.marks,
      ψ (of K true (appendAt (End.tangle bd.length) m (D.bindMarks (rmF m)))) =
        ψ (of K true (prependAt (End.tangle (bd.length + 1)) m (D.bindMarks (rmF m))))

variable {ψ : Raw K true →ₗ[K] M} {bd : List Bool} {d : Diagram Unit} {ε : End}

/-- Up to slides, cutting open commutes with putting a mark next to an old end. -/
theorem openEdge_insertAt_slide (hψ : SlidesAt ψ bd) (hd : d.Valid) (hf : d.WenFree)
    (hb : d.boundary = bd) (hε : (d.strandAt ε).isSome) {m : Mark} (hm : m ∈ d.marks) {e : End}
    (he : ∀ k, d.ends ≤ k → e ≠ End.tangle k) :
    ψ (of K true (openEdge ε (insertAt e m (d.bindMarks (rmF m))))) =
      ψ (of K true (insertAt e m ((openEdge ε d).bindMarks (rmF m)))) := by
  have hs : (d.bindMarks (rmF m)).HasSkeleton := by
    show (d.bindMarks (rmF m)).strandEnds.Perm _
    rw [strandEnds_bindMarks]
    exact hd.1
  obtain ⟨hy, -⟩ := HasSkeleton.tangle_not_mem hs (Nat.le_succ (d.bindMarks (rmF m)).ends)
  obtain ⟨-, hx⟩ := HasSkeleton.tangle_not_mem hs (le_refl (d.bindMarks (rmF m)).ends)
  obtain ⟨hD, hDb⟩ := hd.openEdge hε
  have hn : bd.length = d.ends := by rw [← hb, length_boundary]
  have hmD : m ∈ (openEdge ε d).marks := (marks_openEdge_perm ε d).symm.subset hm
  have hfD : (openEdge ε d).WenFree := fun h => hf ((marks_openEdge_perm ε d).subset h)
  have hsl := hψ _ hD hfD (hb ▸ hDb) m hmD
  rw [← openEdge_bindMarks, hn] at hsl
  rw [← openEdge_bindMarks]
  rcases ChordRel.cutEdge_insertAt (ε := ε) hs hy hx
      (he _ le_rfl) (he _ (Nat.le_succ d.ends)) m with h | ⟨h1, h2⟩
  · rw [openEdge_eq, openEdge_eq]
    exact congrArg (fun C : Diagram Unit => ψ (of K true (C.setEnds (d.ends + 2)))) h
  · have e1 : openEdge ε (insertAt e m (d.bindMarks (rmF m))) =
        prependAt (End.tangle (d.ends + 1)) m (openEdge ε (d.bindMarks (rmF m))) := by
      rw [openEdge_eq, openEdge_eq]
      exact congrArg (fun C : Diagram Unit => C.setEnds (d.ends + 2)) h1
    have e2 : insertAt e m (openEdge ε (d.bindMarks (rmF m))) =
        appendAt (End.tangle d.ends) m (openEdge ε (d.bindMarks (rmF m))) := by
      rw [openEdge_eq]
      exact congrArg (fun C : Diagram Unit => C.setEnds (d.ends + 2)) h2
    rw [e1, e2, hsl]

/-- A map given on diagrams, extended linearly, on the formal sum of some terms. -/
theorem linearCombination_formalSum (φ : Diagram Unit → M) (ts : List (ℤ × Diagram Unit)) :
    Finsupp.linearCombination K φ (ArrowRel.formalSum K ts) =
      (ts.map fun t => (t.1 : K) • φ t.2).sum := by
  unfold ArrowRel.formalSum
  rw [map_list_sum, List.map_map]
  simp [Function.comp_def]

open Classical in
/-- **Cutting open respects the relations up to slides.** If `ψ` does not see slides across the
last two ends, then some linear map of arrow diagrams sends every valid diagram without
wens with the boundary `bd` and an edge at `ε` to the value of `ψ` on this diagram cut open at `ε`,
and every other diagram to zero. -/
theorem exists_openEdge_desc (hψ : SlidesAt ψ bd) (ε : End) :
    ∃ Φ : Raw K true →ₗ[K] M, (∀ d : Diagram Unit, d.Valid → d.WenFree → d.boundary = bd →
      (d.strandAt ε).isSome → Φ (of K true d) = ψ (of K true (openEdge ε d))) ∧
      ∀ d : Diagram Unit, ¬(d.WenFree ∧ d.boundary = bd ∧ (d.strandAt ε).isSome) →
        Φ (of K true d) = 0 := by
  let φ : Diagram Unit → M := fun d =>
    if d.Valid ∧ d.WenFree ∧ d.boundary = bd ∧ (d.strandAt ε).isSome then
      ψ (of K true (openEdge ε d)) else 0
  let Φ₀ := Finsupp.linearCombination K φ
  suffices H : ideal K true ≤ LinearMap.ker Φ₀ by
    refine ⟨(ideal K true).liftQ Φ₀ H, fun d hd hf hb hε => ?_, fun d h => ?_⟩ <;>
      (show Φ₀ (Finsupp.single d 1) = _
       simp only [Φ₀, Finsupp.linearCombination_single, one_smul, φ])
    · rw [if_pos ⟨hd, hf, hb, hε⟩]
    · rw [if_neg fun e => h e.2]
  have good : ∀ d : Diagram Unit, d.Valid → d.WenFree → d.boundary = bd → (d.strandAt ε).isSome →
      φ d = ψ (of K true (openEdge ε d)) :=
    fun d hd hf hb hε => if_pos ⟨hd, hf, hb, hε⟩
  have bad : ∀ d : Diagram Unit,
      ¬(d.WenFree ∧ d.boundary = bd ∧ (d.strandAt ε).isSome) → φ d = 0 :=
    fun d h => if_neg fun e => h e.2
  have terms : ∀ (d : Diagram Unit) (ts : List (ℤ × Diagram Unit)),
      (∀ t ∈ ts, t.2.Valid ∧ (t.2.WenFree ↔ d.WenFree) ∧ t.2.boundary = d.boundary ∧
        (t.2.strandAt ε).isSome = (d.strandAt ε).isSome) →
      ((d.WenFree ∧ d.boundary = bd ∧ (d.strandAt ε).isSome) →
        ψ (mk K true (ArrowRel.formalSum K (ts.map fun t => (t.1, openEdge ε t.2)))) = 0) →
      ArrowRel.formalSum K ts ∈ LinearMap.ker Φ₀ := by
    intro d ts hts h
    rw [LinearMap.mem_ker, linearCombination_formalSum]
    by_cases hg : d.WenFree ∧ d.boundary = bd ∧ (d.strandAt ε).isSome
    · refine Eq.trans ?_ (h hg)
      rw [mk_formalSum, map_list_sum, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      obtain ⟨h1, h0, h2, h3⟩ := hts t ht
      simp only [Function.comp_apply, map_smul]
      rw [good _ h1 (h0.2 hg.1) (h2.trans hg.2.1) (h3.trans hg.2.2)]
    · refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      obtain ⟨-, h0, h2, h3⟩ := hts t ht
      rw [bad _ (by rw [h0, h2, h3]; exact hg), smul_zero]
  have zero : ∀ {r : Diagram Unit →₀ K}, r ∈ ArrowRel K true → mk K true r = 0 := fun hr =>
    (Submodule.Quotient.mk_eq_zero _).2 (subset_ideal K true hr)
  have pair : ∀ {d d' : Diagram Unit}, d.Valid → d'.Valid → (d'.WenFree ↔ d.WenFree) →
      d'.boundary = d.boundary →
      (d'.strandAt ε).isSome = (d.strandAt ε).isSome →
      ((d.WenFree ∧ d.boundary = bd ∧ (d.strandAt ε).isSome) →
        of K true (openEdge ε d) = of K true (openEdge ε d')) →
      Finsupp.single d 1 - Finsupp.single d' 1 ∈ LinearMap.ker Φ₀ := by
    intro d d' hd hd' hwf hbd hse h
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [Φ₀, Finsupp.linearCombination_single, one_smul]
    by_cases hg : d.WenFree ∧ d.boundary = bd ∧ (d.strandAt ε).isSome
    · rw [good _ hd hg.1 hg.2.1 hg.2.2,
        good _ hd' (hwf.2 hg.1) (hbd.trans hg.2.1) (hse.trans hg.2.2), h hg]
    · rw [bad _ hg, bad _ (by rw [hwf, hbd, hse]; exact hg)]
  have keep : ∀ (d : Diagram Unit) (f : Mark → List Mark),
      (∀ z, Mark.wen ∈ f z ↔ z = Mark.wen) →
      ((d.bindMarks f).WenFree ↔ d.WenFree) ∧ (d.bindMarks f).boundary = d.boundary ∧
        ((d.bindMarks f).strandAt ε).isSome = (d.strandAt ε).isSome := fun d f hf => by
    obtain ⟨h1, h2⟩ := boundary_bindMarks f d ε
    exact ⟨wenFree_bindMarks_iff f d hf, h1, by rw [h2, Option.isSome_map]⟩
  have keepRe : ∀ (d : Diagram Unit) (m m' : Mark) (b : Bool), m ≠ Mark.wen → m' ≠ Mark.wen →
      ((ArrowRel.reattach d m m' b).WenFree ↔ d.WenFree) ∧
        (ArrowRel.reattach d m m' b).boundary = d.boundary ∧
        ((ArrowRel.reattach d m m' b).strandAt ε).isSome = (d.strandAt ε).isSome :=
    fun d m m' b hm hm' => keep d _ fun z => by
      split_ifs with h1 h2 h3
      · simp [h1, hm]
      · simp [h2, Ne.symm hm, Ne.symm hm', hm']
      · simp [h2, Ne.symm hm, Ne.symm hm', hm']
      · simp [eq_comm]
  have re : ∀ (d : Diagram Unit) (m m' : Mark) (b : Bool),
      openEdge ε (ArrowRel.reattach d m m' b) = ArrowRel.reattach (openEdge ε d) m m' b :=
    fun d m m' b => openEdge_bindMarks ε d _
  have leg : ∀ {d : Diagram Unit}, d.Valid → ∀ {m : Mark}, m ≠ Mark.wen → m ∈ d.marks →
      ∀ {e : End}, (∃ s ∈ d.strands, s.1 = e ∨ s.2.2 = e) →
      (insertAt e m (d.bindMarks (rmF m))).Valid ∧
      ((insertAt e m (d.bindMarks (rmF m))).WenFree ↔ d.WenFree) ∧
      (insertAt e m (d.bindMarks (rmF m))).boundary = d.boundary ∧
        ((insertAt e m (d.bindMarks (rmF m))).strandAt ε).isSome = (d.strandAt ε).isSome := by
    intro d hd m hw hm e he
    obtain ⟨h1, h2⟩ := boundary_insertAt e m (d.bindMarks (rmF m)) ε
    obtain ⟨k1, k2, k3⟩ := keep d (rmF m) fun z => by
      unfold rmF
      split_ifs with h
      · simp [h, hw]
      · simp [eq_comm]
    exact ⟨valid_insertAt_rmF hd hw hm he, (wenFree_insertAt_iff hw _).trans k1, h1.trans k2,
      h2.trans k3⟩
  rw [ideal_eq_span]
  refine Submodule.span_le.2 fun r hr => ?_
  refine forall_mem_arrowRel K true (P := fun r => r ∈ LinearMap.ker Φ₀) ?same ?rename ?tc ?fourT
    ?ri ?vi ?cp (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) hr
  case same =>
    intro d d' hd hd' h
    have hat : d'.strandAt ε = d.strandAt ε := h.strandAt_eq hd' ε
    refine pair hd hd' (not_congr h.marks_perm.mem_iff) h.boundary_eq (by rw [hat]) fun hg => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine of_eq_of_same K true (hd.openEdge hg.2.2).1
      (hd'.openEdge (by rw [hat]; exact hg.2.2)).1 ?_
    unfold openEdge
    rw [hat, h1]
    cases hs : d.strandAt ε with
    | none => exact ⟨rfl, h2, h3, h4, h5, h6⟩
    | some s => exact ⟨rfl, h2, h3, h4, ((h5.erase s).cons _).cons _, h6⟩
  case rename =>
    intro d σ hd hd'
    obtain ⟨k0, k1, k2⟩ := keep d (fun z => [Mark.map σ z]) fun z => by
      rw [List.mem_singleton, eq_comm]
      exact Mark.map_eq_wen _ _
    rw [← ChordRel.mapMarks_eq_bindMarks] at k0 k1 k2
    refine pair hd hd' k0 k1 k2 fun hg => ?_
    refine sub_eq_zero.1 ((map_sub (mk K true) _ _).symm.trans (zero (Or.inl (Or.inl (Or.inl
      (Or.inl (Or.inl (Or.inl ⟨_, _, (hd.openEdge hg.2.2).1, (hd'.openEdge (k2.trans hg.2.2)).1,
        Or.inr ⟨σ, ?_⟩, rfl⟩))))))))
    rw [ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks, openEdge_bindMarks]
  case tc =>
    intro d a b hd ha hb hab
    refine terms d _ (fun t ht => ?_) fun hg => ?_
    · unfold ArrowRel.tcTerms at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        exact ⟨valid_reattach hd (fun h => hab (Sum.inl.inj (Sum.inl.inj h))) (over_ne_wen a)
          (over_ne_wen b) (over_mem_marks hd ha) (over_mem_marks hd hb) _,
          keepRe d _ _ _ (over_ne_wen a) (over_ne_wen b)⟩
    · obtain ⟨hD, -⟩ := hd.openEdge hg.2.2
      have hc := chords_openEdge ε d
      refine (congrArg ψ (zero ?_)).trans (map_zero ψ)
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨openEdge ε d, a, b, hD, ?_, ?_, hab,
        Or.inl ?_⟩)))))
      · rw [Finset.mem_range, hc]; exact ha
      · rw [Finset.mem_range, hc]; exact hb
      · simp only [ArrowRel.tcTerms, List.map_cons, List.map_nil, re]
  case fourT =>
    intro d a b hd ha hb hab
    refine terms d _ (fun t ht => ?_) fun hg => ?_
    · unfold ArrowRel.fourTTerms at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      have hu := under_mem_marks hd ha
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨valid_reattach hd (over_ne_under b a).symm (under_ne_wen a) (over_ne_wen b) hu
          (over_mem_marks hd hb) _, keepRe d _ _ _ (under_ne_wen a) (over_ne_wen b)⟩
      · exact ⟨valid_reattach hd (over_ne_under b a).symm (under_ne_wen a) (over_ne_wen b) hu
          (over_mem_marks hd hb) _, keepRe d _ _ _ (under_ne_wen a) (over_ne_wen b)⟩
      · exact ⟨valid_reattach hd (fun h => hab (Sum.inr.inj (Sum.inl.inj h))) (under_ne_wen a)
          (under_ne_wen b) hu (under_mem_marks hd hb) _,
          keepRe d _ _ _ (under_ne_wen a) (under_ne_wen b)⟩
      · exact ⟨valid_reattach hd (fun h => hab (Sum.inr.inj (Sum.inl.inj h))) (under_ne_wen a)
          (under_ne_wen b) hu (under_mem_marks hd hb) _,
          keepRe d _ _ _ (under_ne_wen a) (under_ne_wen b)⟩
    · obtain ⟨hD, -⟩ := hd.openEdge hg.2.2
      have hc := chords_openEdge ε d
      refine (congrArg ψ (zero ?_)).trans (map_zero ψ)
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨openEdge ε d, a, b, hD, ?_, ?_, hab,
        Or.inr ?_⟩)))))
      · rw [Finset.mem_range, hc]; exact ha
      · rw [Finset.mem_range, hc]; exact hb
      · simp only [ArrowRel.fourTTerms, List.map_cons, List.map_nil, re]
  case ri =>
    intro d a hd ha
    refine terms d _ (fun t ht => ?_) fun hg => ?_
    · unfold ArrowRel.riTerms at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        exact ⟨valid_reattach hd (over_ne_under a a).symm (under_ne_wen a) (over_ne_wen a)
          (under_mem_marks hd ha) (over_mem_marks hd ha) _,
          keepRe d _ _ _ (under_ne_wen a) (over_ne_wen a)⟩
    · obtain ⟨hD, -⟩ := hd.openEdge hg.2.2
      have hc := chords_openEdge ε d
      refine (congrArg ψ (zero ?_)).trans (map_zero ψ)
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, openEdge ε d, a, hD, ?_, ?_⟩))))
      · rw [Finset.mem_range, hc]; exact ha
      · simp only [ArrowRel.riTerms, List.map_cons, List.map_nil, re]
  case vi =>
    intro d v m hd hv hm hw
    refine terms d _ (fun t ht => ?_) fun hg => ?_
    · unfold ArrowRel.viTerms at ht
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
      exact leg hd hw hm (exists_strand_leg hd hv l)
    · obtain ⟨hD, -⟩ := hd.openEdge hg.2.2
      have hcut := ChordRel.isCut_cutEdge hg.2.2 (End.tangle d.ends) (End.tangle (d.ends + 1))
      have h0 : ψ (mk K true (ArrowRel.formalSum K (ArrowRel.viTerms (openEdge ε d) v m))) = 0 :=
        (congrArg ψ (zero (Or.inl (Or.inl (Or.inl (Or.inr ⟨openEdge ε d, v, m, hD,
          by rw [Finset.mem_range, vertices_openEdge]
             exact hv, (marks_openEdge_perm ε d).symm.subset hm, hw, rfl⟩)))))).trans (map_zero ψ)
      refine Eq.trans ?_ h0
      rw [mk_formalSum, mk_formalSum, map_list_sum, map_list_sum, ArrowRel.viTerms,
        ArrowRel.viTerms, List.map_map, List.map_map, List.map_map, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
      simp only [Function.comp_apply, map_smul]
      refine congrArg₂ (fun (c : ℤ) z => (c : K) • z) ?_
        (openEdge_insertAt_slide hψ hd hg.1 hg.2.1 hg.2.2 hm
          fun k _ => Diagram.leg_ne_tangle v l k)
      rw [show (openEdge ε d).isOut (End.leg v l) = d.isOut (End.leg v l) by
        rw [openEdge_eq]
        exact hcut.isOut_leg (Diagram.leg_ne_tangle v l d.ends).symm]
  case cp =>
    intro d k a hd hk ha
    have e : Finsupp.single (ArrowRel.cpTerm d k a) (1 : K) =
        ArrowRel.formalSum K [(1, ArrowRel.cpTerm d k a)] := by simp [ArrowRel.formalSum]
    rw [e]
    have hu := under_mem_marks hd ha
    refine terms d _ (fun t ht => ?_) fun hg => ?_
    · rw [List.mem_singleton] at ht
      subst ht
      exact leg hd (under_ne_wen a) hu (exists_strand_cap hd hk)
    · obtain ⟨hD, -⟩ := hd.openEdge hg.2.2
      have h0 : ψ (of K true (ArrowRel.cpTerm (openEdge ε d) k a)) = 0 :=
        (congrArg ψ (zero (Or.inl (Or.inl (Or.inr ⟨openEdge ε d, k, a, hD,
          by rw [Finset.mem_range, caps_openEdge]; exact hk,
          by rw [Finset.mem_range, chords_openEdge]; exact ha, rfl⟩))))).trans (map_zero ψ)
      simp only [List.map_cons, List.map_nil, mk_formalSum, List.sum_cons, List.sum_nil,
        Int.cast_one, one_smul, add_zero]
      exact (openEdge_insertAt_slide hψ hd hg.1 hg.2.1 hg.2.2 hu
        fun i _ => Diagram.cap_ne_tangle k i).trans h0

/-- The last two ends of a boundary with a stop and a start added can be glued. -/
theorem isGlueLast_append (bd : List Bool) : IsGlueLast [bd ++ [true, false]] bd := by
  refine ⟨by simp, fun k hk => ?_, ?_, ?_⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  · simp [List.getD_eq_getElem?_getD]
  · simp [List.getD_eq_getElem?_getD]

/-- The marks before the cut slide across it: the piece that stops at the cut is emptied, its
marks are put first on the piece that starts there. -/
theorem eq_emptyStub_of_slidesAt (hψ : SlidesAt ψ bd) {a b : End} {A : List Strand}
    {L : List (List Mark)} {ch : List Unit} {vs : List Bool} {c : ℕ} :
    ∀ (w w₂ : List Mark) {D : Diagram Unit}, D = Diagram.mk (bd.length + 2) vs c
        ((a, w, End.tangle bd.length) :: (End.tangle (bd.length + 1), w₂, b) :: A) L ch →
      D.Valid → D.WenFree → D.boundary = bd ++ [true, false] →
      ψ (of K true D) = ψ (of K true (Diagram.mk (bd.length + 2) vs c
        ((a, [], End.tangle bd.length) :: (End.tangle (bd.length + 1), w ++ w₂, b) :: A) L ch)) :=
      by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun w₂ D e _ _ _ => by rw [e, List.nil_append]
  | append_singleton w m ih =>
    intro w₂ D e hD hf hb
    have hmD : m ∈ D.marks := Diagram.mem_marks.2 (Or.inl ⟨_, by
      rw [e]; exact List.mem_cons_self, by simp⟩)
    have hm : m ≠ Mark.wen := fun h => hf (h ▸ hmD)
    have hc := count_marks_of_valid hD hm hmD
    rw [e] at hc
    simp only [marks, words, strands_mk, loops_mk, List.map_cons, List.flatten_append,
      List.flatten_cons, List.count_append, List.count_singleton_self] at hc
    have hw1 : m ∉ w := List.count_eq_zero.1 (by omega)
    have hw2 : m ∉ w₂ := List.count_eq_zero.1 (by omega)
    have hA : ∀ s ∈ A, m ∉ s.2.1 := fun s hs h => by
      have : 0 < (A.map fun t : Strand => t.2.1).flatten.count m :=
        List.count_pos_iff.2 (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, h⟩)
      omega
    have hL : ∀ u ∈ L, m ∉ u := fun u hu h => by
      have : 0 < L.flatten.count m := List.count_pos_iff.2 (List.mem_flatten.2 ⟨u, hu, h⟩)
      omega
    have hnt : (D.strands.map fun t => t.2.2).Nodup := HasSkeleton.nodup_stops hD.1
    have hns : (D.strands.map fun t => t.1).Nodup := HasSkeleton.nodup_starts hD.1
    rw [e, strands_mk, List.map_cons, List.map_cons, List.nodup_cons] at hnt hns
    simp only [List.mem_cons, not_or, List.nodup_cons] at hnt hns
    have hAx : ∀ s ∈ A, s.2.2 ≠ End.tangle bd.length := fun s hs h =>
      hnt.1.2 (List.mem_map.2 ⟨s, hs, h⟩)
    have hAy : ∀ s ∈ A, s.1 ≠ End.tangle (bd.length + 1) := fun s hs h =>
      hns.2.1 (List.mem_map.2 ⟨s, hs, h⟩)
    have hkeep : ∀ {u : List Mark}, m ∉ u → u.flatMap (rmF m) = u := fun {u} h => by
      rw [flatMap_rmF, List.filter_eq_self]
      exact fun z hz => decide_eq_true fun hzm : z = m => h (hzm ▸ hz)
    have hA' : (A.map fun t : Strand => (t.1, t.2.1.flatMap (rmF m), t.2.2)) = A :=
      (List.map_congr_left fun t ht => by rw [hkeep (hA t ht)]).trans
        (List.map_id' _)
    have hL' : (L.map fun u => u.flatMap (rmF m)) = L :=
      (List.map_congr_left fun u hu => hkeep (hL u hu)).trans (List.map_id' _)
    have hrm : D.bindMarks (rmF m) = Diagram.mk (bd.length + 2) vs c
        ((a, w, End.tangle bd.length) :: (End.tangle (bd.length + 1), w₂, b) :: A) L ch := by
      simp only [e, Diagram.bindMarks, setStrands, setLoops, strands_mk, loops_mk, ends_mk,
        vertices_mk, caps_mk, chords_mk, List.map_cons, hA', hL', List.flatMap_append,
        hkeep hw1, hkeep hw2]
      simp [rmF]
    have hx : appendAt (End.tangle bd.length) m (D.bindMarks (rmF m)) = D := by
      rw [hrm, e]
      simp only [appendAt, setStrands, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
        chords_mk, List.map_cons, if_true]
      rw [if_neg fun h : b = _ => hnt.1.1 h.symm,
        (List.map_congr_left fun t ht => if_neg (hAx t ht)).trans (List.map_id' A)]
    have hy : prependAt (End.tangle (bd.length + 1)) m (D.bindMarks (rmF m)) =
        Diagram.mk (bd.length + 2) vs c
          ((a, w, End.tangle bd.length) :: (End.tangle (bd.length + 1), m :: w₂, b) :: A) L ch := by
      rw [hrm]
      simp only [prependAt, setStrands, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
        chords_mk, List.map_cons, if_true]
      rw [if_neg fun h : a = _ => hns.1.1 h,
        (List.map_congr_left fun t ht => if_neg (hAy t ht)).trans (List.map_id' A)]
    have hmove := hψ D hD hf hb m hmD
    rw [hx, hy] at hmove
    rw [hmove, ih (m :: w₂) rfl ?_ ?_ ?_, List.append_cons, List.append_assoc]
    · refine (valid_congr ?_ ?_ ?_ ?_).2 hD
      · simp [e, strandEnds]
      · simp [e, skeletonEnds]
      · simp [e, marks, words]
      · simp [e]
    · refine fun h => hf ?_
      simp [e, marks, words] at h ⊢
      tauto
    · rw [← hb, e]
      exact List.map_congr_left fun i _ => by
        rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
        simp [stops]

/-- **Cutting open undoes the gluing up to slides.** The map of `exists_openEdge_desc` sends
a diagram with the two last ends glued to the value of `ψ` on this diagram. -/
theorem desc_rewire_glueLast (hψ : SlidesAt ψ bd) {Φ : Raw K true →ₗ[K] M} {ε : End}
    (hΦ : ∀ d : Diagram Unit, d.Valid → d.WenFree → d.boundary = bd →
      (d.strandAt ε).isSome → Φ (of K true d) = ψ (of K true (openEdge ε d)))
    {D : Diagram Unit} (hD : D.Valid) (hf : D.WenFree) (hb : D.boundary = bd ++ [true, false])
    {U V : Strand}
    {A : List Strand} (hp : D.strands.Perm (U :: V :: A))
    (hU : U.2.2 = End.tangle bd.length) (hV : V.1 = End.tangle (bd.length + 1))
    (hε : U.1 = ε ∨ V.2.2 = ε) :
    Φ (rewire K true (glueLastWiring _ _ (isGlueLast_append bd)) (of K true D)) =
      ψ (of K true D) := by
  have hR := strandPerm_rewire_glueLastWiring (isGlueLast_append bd) hD (by simpa using hb) hp
    hU hV
  have hn : D.ends = bd.length + 2 := by rw [← length_boundary, hb]; simp
  have hG := hD.rewire (glueLastWiring _ _ (isGlueLast_append bd))
  obtain ⟨a, w, x⟩ := U
  obtain ⟨y, w₂, b⟩ := V
  obtain rfl : x = _ := hU
  obtain rfl : y = _ := hV
  set d := Diagram.mk bd.length D.vertices D.caps ((a, w ++ w₂, b) :: A) D.loops D.chords
    with hd
  have hdV : d.Valid := hR.same.symm.valid hG
  have hdb : d.boundary = bd := by
    have e := congrArg (List.take bd.length) hb
    unfold boundary at e ⊢
    rw [List.take_left, hn, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)] at e
    refine Eq.trans (List.map_congr_left fun i hi => ?_) e
    have hi' : i < bd.length := List.mem_range.1 hi
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff,
      show D.stops = D.strands.map fun t => t.2.2 from rfl,
      (hp.map fun t : Strand => t.2.2).mem_iff]
    simp only [hd, stops, strands_mk, List.map_cons, List.mem_cons]
    exact (or_iff_right fun h => by have := ChordRel.tangle_inj.1 h; omega).symm
  have hat : d.strandAt ε = some (a, w ++ w₂, b) :=
    List.find?_cons_of_pos (decide_eq_true hε)
  rw [rewire_of K true _ hD, ← of_eq_of_same K true hdV hG hR.same,
    hΦ d hdV ?_ hdb (by rw [hat]; rfl)]
  swap
  · exact fun h => hf ((Diagram.mem_marks.1 h).elim (fun ⟨s, hs, hm⟩ => by
      rw [hd, strands_mk, List.mem_cons] at hs
      rcases hs with rfl | hs
      · rcases List.mem_append.1 hm with hm | hm
        · exact Diagram.mem_marks.2 (Or.inl ⟨_, hp.mem_iff.2 List.mem_cons_self, hm⟩)
        · exact Diagram.mem_marks.2
            (Or.inl ⟨_, hp.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self), hm⟩)
      · exact Diagram.mem_marks.2
          (Or.inl ⟨s, hp.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)), hm⟩))
      fun h => Diagram.mem_marks.2 (Or.inr h))
  set D₀ := Diagram.mk (bd.length + 2) D.vertices D.caps
    ((a, w, End.tangle bd.length) :: (End.tangle (bd.length + 1), w₂, b) :: A) D.loops D.chords
    with hD₀
  have hs : Same D D₀ := ⟨hn.symm, rfl, rfl, rfl, hp.symm, List.Perm.refl _⟩
  have hD₀V := hs.valid hD
  rw [of_eq_of_same K true hD hD₀V hs,
    eq_emptyStub_of_slidesAt hψ w w₂ hD₀ hD₀V (fun h => hf (hs.marks_perm.mem_iff.1 h))
      (hs.boundary_eq.trans hb)]
  congr 2
  unfold openEdge
  rw [hat]
  show _ = _
  simp [hd]

end ArrowSpace

end WFoamB
