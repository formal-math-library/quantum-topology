import Canon.WFoam.ChordRelation
import Canon.Lemmas.WFoam.RelSpan.Juxt
import Canon.Lemmas.WFoam.RelSpan.SwitchDeleteWen
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Maps that respect the relations of chord diagrams

The class of a diagram modulo the relations of chord diagrams on trivalent graph skeleta
(`WFoamB.ChordRel.cls`, zero on a diagram that is no chord diagram), the relations between
these classes, and the criterion by which a map of chord diagrams descends to the classes:
it takes equal values on two writings of one chord diagram and vanishes on the 4T and VI
combinations (`WFoamB.ChordRel.Respects`).
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

variable (K) in
/-- The combinations of chord diagrams modulo the relations. -/
abbrev Classes : Type _ :=
  (Diag →₀ K) ⧸ WFoamB.ChordRel K

variable (K) in
/-- The class of a diagram, zero for a diagram that is no chord diagram. -/
noncomputable def cls (d : Diagram Unit) : Classes K :=
  Submodule.Quotient.mk (chordSum K [(1, d)])

/-- A chord diagram, as a listed diagram with coefficient one. -/
theorem chordSum_singleton (d : Diag) : chordSum K [(1, d.1)] = Finsupp.single d 1 := by
  unfold chordSum ArrowRel.formalSum
  ext e
  simp [Finsupp.single_apply, Subtype.ext_iff]

/-- The class of a chord diagram. -/
theorem cls_val (d : Diag) : cls K d.1 = Submodule.Quotient.mk (Finsupp.single d 1) := by
  unfold cls
  rw [chordSum_singleton]

/-- The value of a map of diagrams on a signed list of diagrams. -/
noncomputable def evalTerms (K : Type*) [Field K] [Module K M] (F : Diagram Unit → M)
    (ts : List (ℤ × Diagram Unit)) : M :=
  (ts.map fun t => (t.1 : K) • F t.2).sum

/-- The value on the empty list. -/
@[simp] theorem evalTerms_nil (F : Diagram Unit → M) : evalTerms K F [] = 0 := rfl

/-- The value on a longer list. -/
@[simp] theorem evalTerms_cons (F : Diagram Unit → M) (t : ℤ × Diagram Unit)
    (ts : List (ℤ × Diagram Unit)) :
    evalTerms K F (t :: ts) = (t.1 : K) • F t.2 + evalTerms K F ts := rfl

/-- Lists with the same values term by term have the same value. -/
theorem evalTerms_congr {F G : Diagram Unit → M} {ts : List (ℤ × Diagram Unit)}
    (h : ∀ t ∈ ts, F t.2 = G t.2) : evalTerms K F ts = evalTerms K G ts :=
  congrArg List.sum (List.map_congr_left fun t ht => by rw [h t ht])

/-- The class of a signed list of diagrams. -/
theorem mk_chordSum (ts : List (ℤ × Diagram Unit)) :
    (Submodule.Quotient.mk (chordSum K ts) : Classes K) = evalTerms K (cls K) ts := by
  induction ts with
  | nil => simp [chordSum, ArrowRel.formalSum]
  | cons t ts ih =>
    have e : chordSum K (t :: ts) = (t.1 : K) • chordSum K [(1, t.2)] + chordSum K ts := by
      unfold chordSum ArrowRel.formalSum
      ext d
      simp [Finsupp.single_apply]
    rw [e, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, ih]
    rfl

/-- A map of diagrams that **respects the relations**: it has equal values on two writings of
one chord diagram and vanishes on 4T and on VI. The predicate `P` restricts the condition to
relations whose first diagram satisfies it. -/
structure RespectsOn (K : Type*) [Field K] [Module K M] (P : Diagram Unit → Prop)
    (F : Diagram Unit → M) : Prop where
  /-- Equal values on two writings. -/
  rewrite : ∀ d d', P d → IsChordDiagram d → IsChordDiagram d' → Rewritten d d' → F d = F d'
  /-- Zero on 4T. -/
  fourT : ∀ d a b, P d → IsChordDiagram d → a < d.chords.length → b < d.chords.length → a ≠ b →
    evalTerms K F (ArrowRel.fourTTerms d a b) = 0
  /-- Zero on VI. -/
  vi : ∀ d v m, P d → IsChordDiagram d → v < d.vertices.length → m ∈ d.marks →
    evalTerms K F (ArrowRel.viTerms d v m) = 0

/-- A map that respects all relations. -/
abbrev Respects (K : Type*) [Field K] [Module K M] (F : Diagram Unit → M) : Prop :=
  RespectsOn K (fun _ => True) F

variable (K) in
/-- The classes respect the relations. -/
theorem respects_cls : Respects K (cls K) where
  rewrite d d' _ hd hd' h := by
    rw [show d = (⟨d, hd⟩ : Diag).1 from rfl, show d' = (⟨d', hd'⟩ : Diag).1 from rfl,
      cls_val, cls_val, Submodule.Quotient.eq]
    exact Submodule.subset_span (Or.inl (Or.inl ⟨_, _, h, rfl⟩))
  fourT d a b _ hd ha hb hab := by
    rw [← mk_chordSum, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Or.inl (Or.inr ⟨⟨d, hd⟩, a, b, ha, hb, hab, rfl⟩))
  vi d v m _ hd hv hm := by
    rw [← mk_chordSum, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Or.inr ⟨⟨d, hd⟩, v, m, hv, hm, rfl⟩)

/-- Two diagrams are the same diagram written differently exactly when they agree but for
the order of the edges and the starting points of the closed components. -/
theorem relisted_iff {σ : Type} (d d' : Diagram σ) :
    Relisted d d' ↔ d'.ends = d.ends ∧ d'.vertices = d.vertices ∧ d'.caps = d.caps ∧
      d'.chords = d.chords ∧ d'.strands.Perm d.strands ∧
      d'.loops.map (fun w : List Mark => (w : Cycle Mark)) =
        d.loops.map fun w : List Mark => (w : Cycle Mark) := by
  rw [← Diagram.cycles_eq, ← Diagram.cycles_eq]
  exact Iff.rfl

/-! ### The terms of a relation are chord diagrams of one shape -/

/-- Diagrams with as many ends and vertices, the same signs, the same ends of their edges and
as many closed components. -/
def SameShape {σ : Type} (d d' : Diagram σ) : Prop :=
  d'.ends = d.ends ∧ d'.vertices = d.vertices ∧
    (d'.strands.map fun s => (s.1, s.2.2)).Perm (d.strands.map fun s => (s.1, s.2.2)) ∧
    d'.loops.length = d.loops.length

/-- A diagram has its own shape. -/
theorem SameShape.refl {σ : Type} (d : Diagram σ) : SameShape d d :=
  ⟨rfl, rfl, List.Perm.refl _, rfl⟩

/-- Having the same shape is symmetric. -/
theorem SameShape.symm {σ : Type} {d d' : Diagram σ} (h : SameShape d d') : SameShape d' d :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Having the same shape is transitive. -/
theorem SameShape.trans {σ : Type} {d d' d'' : Diagram σ} (h : SameShape d d')
    (h' : SameShape d' d'') : SameShape d d'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

/-- The ends of the edges are the ends of the shape. -/
theorem SameShape.strandEnds_perm {σ : Type} {d d' : Diagram σ} (h : SameShape d d') :
    d'.strandEnds.Perm d.strandEnds := by
  have e : ∀ x : Diagram σ, x.strandEnds =
      (x.strands.map fun s => (s.1, s.2.2)).flatMap fun p => [p.1, p.2] := fun x => by
    unfold Diagram.strandEnds
    rw [List.flatMap_map]
  rw [e, e]
  exact h.2.2.1.flatMap_right _

/-- Changing the marks keeps the shape. -/
theorem sameShape_bindMarks {σ : Type} (f : Mark → List Mark) (d : Diagram σ) :
    SameShape d (d.bindMarks f) := by
  refine ⟨rfl, rfl, List.Perm.of_eq ?_, ?_⟩
  · simp [Diagram.bindMarks, Function.comp_def]
  · simp [Diagram.bindMarks]

/-- Renaming the marks keeps the shape. -/
theorem sameShape_mapMarks {σ : Type} (f : Mark → Mark) (d : Diagram σ) :
    SameShape d (d.mapMarks f) := by
  refine ⟨rfl, rfl, List.Perm.of_eq ?_, ?_⟩
  · simp [Diagram.mapMarks, Function.comp_def]
  · simp [Diagram.mapMarks]

/-- Putting a mark next to an end keeps the shape. -/
theorem sameShape_insertAt {σ : Type} (ε : End) (m : Mark) (d : Diagram σ) :
    SameShape d (insertAt ε m d) := by
  refine ⟨rfl, rfl, List.Perm.of_eq ?_, rfl⟩
  unfold insertAt
  simp only [setStrands, strands_mk, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- Two writings of one chord diagram have one shape. -/
theorem Rewritten.sameShape {d d' : Diagram Unit} (h : Rewritten d d') : SameShape d d' := by
  rcases h with h | ⟨σ, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨h.1, h.2.1, h.2.2.2.2.1.map _, by simpa using congrArg List.length ((relisted_iff d d').1 h).2.2.2.2.2⟩
  · exact sameShape_mapMarks _ d
  · exact sameShape_mapMarks _ d

/-- A valid diagram of the shape of a chord diagram with as many chords and no wen is a chord
diagram. -/
theorem IsChordDiagram.of_sameShape {d d' : Diagram Unit} (hd : IsChordDiagram d)
    (h : SameShape d d') (hc : d'.caps = d.caps) (hv : d'.Valid) (hw : Mark.wen ∉ d'.marks) :
    IsChordDiagram d' :=
  ⟨hv, hc.trans hd.2.1, hw, by rw [h.1]; exact hd.2.2.2⟩

/-- Every mark of a chord diagram is a chord end. -/
theorem IsChordDiagram.ne_wen {d : Diagram Unit} (hd : IsChordDiagram d) {m : Mark}
    (hm : m ∈ d.marks) : m ≠ Mark.wen :=
  fun h => hd.2.2.1 (h ▸ hm)

/-- The marks of a chord diagram in which a mark is moved are chord ends. -/
theorem wen_not_mem_reattach {d : Diagram Unit} (hd : IsChordDiagram d) {m m' : Mark}
    (hm : m ≠ Mark.wen) (hm' : m' ≠ Mark.wen) (b : Bool) :
    Mark.wen ∉ (ArrowRel.reattach d m m' b).marks := by
  rw [reattach_eq, marks_bindMarks]
  intro h
  obtain ⟨x, hx, hxw⟩ := List.mem_flatMap.1 h
  unfold reF at hxw
  split_ifs at hxw <;> simp at hxw
  all_goals first
    | exact (hd.ne_wen hx) hxw.symm
    | (rcases hxw with h | h <;> first | exact hm h.symm | exact hm' h.symm)

/-- A diagram of a 4T relation is a chord diagram. -/
theorem IsChordDiagram.reattach {d : Diagram Unit} (hd : IsChordDiagram d) {m m' : Mark}
    (hne : m ≠ m') (h1 : m ∈ d.marks) (h2 : m' ∈ d.marks) (b : Bool) :
    IsChordDiagram (ArrowRel.reattach d m m' b) :=
  hd.of_sameShape (sameShape_bindMarks _ d) rfl
    (valid_reattach hd.1 hne (hd.ne_wen h1) (hd.ne_wen h2) h1 h2 b)
    (wen_not_mem_reattach hd (hd.ne_wen h1) (hd.ne_wen h2) b)

/-- A diagram of a VI relation is a chord diagram. -/
theorem IsChordDiagram.insertAt {d : Diagram Unit} (hd : IsChordDiagram d) {v : ℕ}
    (hv : v < d.vertices.length) {m : Mark} (hm : m ∈ d.marks) (l : Leg) :
    IsChordDiagram (Diagram.insertAt (End.leg v l) m (d.bindMarks (rmF m))) := by
  refine hd.of_sameShape ((sameShape_bindMarks _ d).trans (sameShape_insertAt _ m _)) rfl
    (valid_insertAt_rmF hd.1 (hd.ne_wen hm) hm (hd.1.exists_strand_leg hv l)) ?_
  intro h
  rcases Diagram.mem_marks.1 h with ⟨s, hs, hx⟩ | ⟨w, hw, hx⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    have ht' : Mark.wen ∈ t.2.1 → False := fun h' => by
      have : Mark.wen ∈ (d.bindMarks (rmF m)).marks := Diagram.mem_marks.2 (Or.inl ⟨t, ht, h'⟩)
      rw [marks_bindMarks, flatMap_rmF] at this
      exact hd.2.2.1 (List.mem_filter.1 this).1
    split_ifs at hx
    · exact (List.mem_cons.1 hx).elim (fun h => hd.ne_wen hm h.symm) ht'
    · exact (List.mem_append.1 hx).elim ht'
        fun h => hd.ne_wen hm (List.mem_singleton.1 h).symm
    · exact ht' hx
  · have : Mark.wen ∈ (d.bindMarks (rmF m)).marks := Diagram.mem_marks.2 (Or.inr ⟨w, hw, hx⟩)
    rw [marks_bindMarks, flatMap_rmF] at this
    exact hd.2.2.1 (List.mem_filter.1 this).1

/-- The terms of a 4T relation are chord diagrams of the shape of its diagram. -/
theorem of_mem_fourTTerms {d : Diagram Unit} (hd : IsChordDiagram d) {a b : ℕ}
    (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b)
    {t : ℤ × Diagram Unit} (ht : t ∈ ArrowRel.fourTTerms d a b) :
    IsChordDiagram t.2 ∧ SameShape d t.2 := by
  have h1 : Mark.under a ≠ Mark.over b := Ne.symm (over_ne_under b a)
  have h2 : Mark.under a ≠ Mark.under b := fun h => hab (Sum.inr.inj (Sum.inl.inj h))
  have m1 := under_mem_marks hd.1 ha
  have m2 := over_mem_marks hd.1 hb
  have m3 := under_mem_marks hd.1 hb
  simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨hd.reattach h1 m1 m2 true, sameShape_bindMarks _ d⟩
  · exact ⟨hd.reattach h1 m1 m2 false, sameShape_bindMarks _ d⟩
  · exact ⟨hd.reattach h2 m1 m3 true, sameShape_bindMarks _ d⟩
  · exact ⟨hd.reattach h2 m1 m3 false, sameShape_bindMarks _ d⟩

/-- The terms of a VI relation are chord diagrams of the shape of its diagram. -/
theorem of_mem_viTerms {d : Diagram Unit} (hd : IsChordDiagram d) {v : ℕ}
    (hv : v < d.vertices.length) {m : Mark} (hm : m ∈ d.marks) {t : ℤ × Diagram Unit}
    (ht : t ∈ ArrowRel.viTerms d v m) : IsChordDiagram t.2 ∧ SameShape d t.2 := by
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
  exact ⟨hd.insertAt hv hm l, (sameShape_bindMarks _ d).trans (sameShape_insertAt _ m _)⟩

/-- A map respects the relations when, on the diagrams of every shape, it agrees with a map
that respects the relations of this shape. -/
theorem respects_of_shape {F : Diagram Unit → M}
    (h : ∀ d₀, IsChordDiagram d₀ → ∃ G : Diagram Unit → M, RespectsOn K (SameShape d₀) G ∧
      ∀ d, IsChordDiagram d → SameShape d₀ d → F d = G d) : Respects K F where
  rewrite d d' _ hd hd' hr := by
    obtain ⟨G, hG, e⟩ := h d hd
    rw [e d hd (SameShape.refl d), e d' hd' hr.sameShape]
    exact hG.rewrite d d' (SameShape.refl d) hd hd' hr
  fourT d a b _ hd ha hb hab := by
    obtain ⟨G, hG, e⟩ := h d hd
    rw [evalTerms_congr (G := G) fun t ht =>
      e t.2 (of_mem_fourTTerms hd ha hb hab ht).1 (of_mem_fourTTerms hd ha hb hab ht).2]
    exact hG.fourT d a b (SameShape.refl d) hd ha hb hab
  vi d v m _ hd hv hm := by
    obtain ⟨G, hG, e⟩ := h d hd
    rw [evalTerms_congr (G := G) fun t ht =>
      e t.2 (of_mem_viTerms hd hv hm ht).1 (of_mem_viTerms hd hv hm ht).2]
    exact hG.vi d v m (SameShape.refl d) hd hv hm

/-- A constant multiple of a map that respects the relations respects them. -/
theorem RespectsOn.smul {P : Diagram Unit → Prop} {F : Diagram Unit → M}
    (h : RespectsOn K P F) (c : K) : RespectsOn K P fun d => c • F d where
  rewrite d d' hP hd hd' hr := by rw [h.rewrite d d' hP hd hd' hr]
  fourT d a b hP hd ha hb hab := by
    have e : ∀ ts, evalTerms K (fun d => c • F d) ts = c • evalTerms K F ts := fun ts => by
      induction ts with
      | nil => simp
      | cons t ts ih => simp [ih, smul_smul, mul_comm]
    rw [e, h.fourT d a b hP hd ha hb hab, smul_zero]
  vi d v m hP hd hv hm := by
    have e : ∀ ts, evalTerms K (fun d => c • F d) ts = c • evalTerms K F ts := fun ts => by
      induction ts with
      | nil => simp
      | cons t ts ih => simp [ih, smul_smul, mul_comm]
    rw [e, h.vi d v m hP hd hv hm, smul_zero]

/-- The identity of chord diagrams respects the relations of a shape. -/
theorem respectsOn_cls (P : Diagram Unit → Prop) : RespectsOn K P (cls K) :=
  ⟨fun d d' _ => (respects_cls K).rewrite d d' trivial,
    fun d a b _ => (respects_cls K).fourT d a b trivial,
    fun d v m _ => (respects_cls K).vi d v m trivial⟩

/-- The value of a linear map given on chord diagrams, on a signed list of chord diagrams. -/
theorem linearCombination_chordSum (T : Diag → M) (F : Diagram Unit → M)
    (hF : ∀ d : Diag, F d.1 = T d) {ts : List (ℤ × Diagram Unit)}
    (h : ∀ t ∈ ts, IsChordDiagram t.2) :
    Finsupp.linearCombination K T (chordSum K ts) = evalTerms K F ts := by
  induction ts with
  | nil => simp [chordSum, ArrowRel.formalSum]
  | cons t ts ih =>
    have e : chordSum K (t :: ts) =
        Finsupp.single (⟨t.2, h t List.mem_cons_self⟩ : Diag) (t.1 : K) + chordSum K ts := by
      unfold chordSum ArrowRel.formalSum
      ext d
      simp [Finsupp.single_apply, Subtype.ext_iff]
    rw [e, map_add, Finsupp.linearCombination_single,
      ih fun s hs => h s (List.mem_cons_of_mem _ hs), evalTerms_cons,
      ← hF ⟨t.2, h t List.mem_cons_self⟩]

/-- A map of chord diagrams that respects the relations vanishes on the relations. -/
theorem Respects.map_eq_zero {F : Diagram Unit → M} (h : Respects K F) (T : Diag → M)
    (hF : ∀ d : Diag, F d.1 = T d) {r : Diag →₀ K} (hr : r ∈ WFoamB.ChordRel K) :
    Finsupp.linearCombination K T r = 0 := by
  have key : WFoamB.ChordRel K ≤ LinearMap.ker (Finsupp.linearCombination K T) := by
    refine Submodule.span_le.2 fun r hr => LinearMap.mem_ker.2 ?_
    rcases hr with (⟨d, d', hh, rfl⟩ | ⟨d, a, b, ha, hb, hab, rfl⟩) | ⟨d, v, m, hv, hm, rfl⟩
    · rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
        one_smul, ← hF, ← hF, h.rewrite d.1 d'.1 trivial d.2 d'.2 hh, sub_self]
    · rw [linearCombination_chordSum T F hF fun t ht =>
        (of_mem_fourTTerms d.2 ha hb hab ht).1]
      exact h.fourT d.1 a b trivial d.2 ha hb hab
    · rw [linearCombination_chordSum T F hF fun t ht => (of_mem_viTerms d.2 hv hm ht).1]
      exact h.vi d.1 v m trivial d.2 hv hm
  exact LinearMap.mem_ker.1 (key hr)

/-- An operation given by signed lists sends the relations to relations when the classes of
its lists respect the relations. -/
theorem le_comap_of_respects (T : Diagram Unit → List (ℤ × Diagram Unit))
    (h : Respects K fun d => evalTerms K (cls K) (T d)) :
    WFoamB.ChordRel K ≤ (WFoamB.ChordRel K).comap
      (Finsupp.linearCombination K fun d : Diag => chordSum K (T d.1)) := by
  intro r hr
  have e : (WFoamB.ChordRel K).mkQ ∘ₗ
      (Finsupp.linearCombination K fun d : Diag => chordSum K (T d.1)) =
      Finsupp.linearCombination K fun d : Diag => evalTerms K (cls K) (T d.1) := by
    ext d
    simp [mk_chordSum]
  have h0 : Finsupp.linearCombination K (fun d : Diag => evalTerms K (cls K) (T d.1)) r = 0 :=
    h.map_eq_zero _ (fun d => rfl) hr
  rw [← e, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  exact h0

end WFoamB.ChordRel
