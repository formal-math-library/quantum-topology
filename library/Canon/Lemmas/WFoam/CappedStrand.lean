import Canon.Lemmas.WFoam.VertexPushMap
import Canon.Lemmas.WFoam.RelSpan.Stable

/-!
# Arrow diagrams on the capped strand: the map to arrow diagrams on one strand

An arrow diagram on the skeleton of the cap is an arrow diagram on one strand with a cap at its
top, and the relation CP says that it vanishes when an arrow head is next to the cap. Here this
is made into a linear map: for a linear map `L` on the algebra of arrow diagrams on one strand
that vanishes on the classes of the diagrams whose top end is an arrow head, the map
`WFoamB.CappedStrand.capLin` sends a valid diagram on the capped strand to the value of `L` on
the class of the diagram of its word, and every other diagram to zero.

The map vanishes on the relations of arrow diagrams on orientable skeleta, so it is defined on
the space of arrow diagrams (`WFoamB.ArrowSpace.capMap`), where it sends the class of a diagram
on one strand, placed on the capped strand, to the value of `L` on its class
(`WFoamB.ArrowSpace.capMap_of_cappedWord`). This is the half of Lemma 4.5 of Bar-Natan and
Dancso, *Finite type invariants of w-knotted objects II*, that says that the capped strand has
no relations besides those of one strand and CP.

## Main definitions and results

* `WFoamB.CappedStrand.Capped`, `WFoamB.CappedStrand.OnCap`: diagrams on the capped strand.
* `WFoamB.ArrowSpace.cappedWord`: the diagram on the capped strand with a given word.
* `WFoamB.CappedStrand.capLin`, `WFoamB.ArrowSpace.capMap`: the map, on formal combinations of
  diagrams and on the space of arrow diagrams.
* `WFoamB.CappedStrand.capLin_eq_zero_of_mem_arrowRel`: the map kills the relations.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

/-- The arrow diagram on the capped strand with the word `w` of arrow ends, read from the
tangle end to the cap: `Sum.inl a` is the tail and `Sum.inr a` the head of the arrow `a`. -/
def cappedWord (w : List (ℕ ⊕ ℕ)) : Diagram Unit :=
  Diagram.mk 1 [] 1 [(End.tangle 0, w.map (Sum.elim Mark.over Mark.under), End.cap 0)] []
    (List.replicate (w.length / 2) ())

end ArrowSpace

namespace CappedStrand

open ArrowWord StrandDiagram VertexPush

variable {d d' : Diagram Unit} {w : List Mark}

/-! ### Diagrams on the capped strand -/

/-- The diagram `d` is a diagram on the capped strand with the word `w`: it has one tangle end,
no vertex, one cap, no closed component, and its only edge runs from the tangle end to the cap
and carries the word `w`. -/
def OnCap (d : Diagram Unit) (w : List Mark) : Prop :=
  d.ends = 1 ∧ d.vertices = [] ∧ d.caps = 1 ∧ d.loops = [] ∧
    d.strands = [(End.tangle 0, w, End.cap 0)]

/-- The skeleton of the diagram `d` is the capped strand: `d` has one tangle end, no vertex,
one cap, no closed component, and one edge, which runs from the tangle end to the cap. -/
def Capped (d : Diagram Unit) : Prop :=
  d.ends = 1 ∧ d.vertices = [] ∧ d.caps = 1 ∧ d.loops = [] ∧
    (d.strands.map fun s => (s.1, s.2.2)) = [(End.tangle 0, End.cap 0)]

/-- Whether a diagram has the skeleton of the capped strand can be decided. -/
instance (d : Diagram Unit) : Decidable (Capped d) := by
  unfold Capped
  infer_instance

/-- A diagram on the capped strand has the skeleton of the capped strand. -/
theorem OnCap.capped (h : OnCap d w) : Capped d :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2]; rfl⟩

/-- A diagram with the skeleton of the capped strand is a diagram on the capped strand. -/
theorem Capped.exists_onCap (h : Capped d) : ∃ w, OnCap d w := by
  obtain ⟨he, hv, hc, hl, hs⟩ := h
  obtain ⟨s, hs1, hs2⟩ := List.map_eq_singleton_iff.1 hs
  obtain ⟨a, u, b⟩ := s
  simp only [Prod.mk.injEq] at hs2
  obtain ⟨rfl, rfl⟩ := hs2
  exact ⟨u, he, hv, hc, hl, hs1⟩

/-- The word of a diagram on the capped strand. -/
theorem wordFrom_of_onCap (h : OnCap d w) : wordFrom d (End.tangle 0) = w := by
  have k : d.strandFrom (End.tangle 0) = some (End.tangle 0, w, End.cap 0) :=
    strandFrom_eq_of_perm (List.Perm.of_eq h.2.2.2.2) (s := (End.tangle 0, w, End.cap 0))
      List.mem_cons_self (by
        intro t ht
        rw [List.mem_singleton.1 ht]
        exact fun _ => rfl)
  unfold wordFrom
  rw [k]

/-- The arrow ends on the strand of a valid diagram on the capped strand are the ends of its
arrows. -/
theorem OnCap.perm_allEnds (h : OnCap d w) (hd : d.Valid) :
    (arrows w).Perm ((List.range d.chords.length).flatMap fun k => [Sum.inl k, Sum.inr k]) := by
  have h1 : d.marks = w ++ [] := by
    rw [marks_eq, h.2.2.2.1, h.2.2.2.2]
    rfl
  have h2 := hd.2.filterMap toEnd?
  change (arrows _).Perm (arrows _) at h2
  rw [arrows_filter, arrows_passages, h1, List.append_nil] at h2
  exact h2

/-- The word of the arrow ends of a valid diagram on the capped strand is the word of a diagram
on one strand, with the same number of arrows. -/
theorem OnCap.isValid (h : OnCap d w) (hd : d.Valid) :
    degree (fun _ : Fin 1 => arrows w) = d.chords.length ∧
      IsValid (fun _ : Fin 1 => arrows w) :=
  isValid_of_perm (by
    have e : ends (fun _ : Fin 1 => arrows w) = arrows w ++ [] := rfl
    rw [e, List.append_nil]
    exact h.perm_allEnds hd)

/-- Replacing every mark of a diagram on the capped strand by a word. -/
theorem OnCap.bindMarks (h : OnCap d w) (f : Mark → List Mark) :
    OnCap (d.bindMarks f) (w.flatMap f) := by
  obtain ⟨he, hv, hc, hl, hs⟩ := h
  refine ⟨he, hv, hc, ?_, ?_⟩
  · change d.loops.map _ = []
    rw [hl]
    rfl
  · change d.strands.map _ = _
    rw [hs]
    rfl

/-- Applying a function to every mark of a diagram on the capped strand. -/
theorem OnCap.mapMarks (h : OnCap d w) (f : Mark → Mark) :
    OnCap (d.mapMarks f) (w.map f) := by
  obtain ⟨he, hv, hc, hl, hs⟩ := h
  refine ⟨he, hv, hc, ?_, ?_⟩
  · change d.loops.map _ = []
    rw [hl]
    rfl
  · change d.strands.map _ = _
    rw [hs]
    rfl

/-- A mark put on a diagram on the capped strand, next to the cap. -/
theorem OnCap.insertAt_cap (h : OnCap d w) (m : Mark) :
    OnCap (insertAt (End.cap 0) m d) (w ++ [m]) := by
  obtain ⟨he, hv, hc, hl, hs⟩ := h
  refine ⟨he, hv, hc, hl, ?_⟩
  rw [ArrowFlow.strands_insertAt, hs]
  rfl

/-- Having the skeleton of the capped strand depends only on the tangle ends, the vertices, the
caps, the absence of closed components and the ends of the edges. -/
theorem capped_congr (he : d'.ends = d.ends) (hv : d'.vertices = d.vertices)
    (hc : d'.caps = d.caps) (hl : d'.loops = [] ↔ d.loops = [])
    (hs : (d'.strands.map fun s => (s.1, s.2.2)) = d.strands.map fun s => (s.1, s.2.2)) :
    Capped d' ↔ Capped d := by
  unfold Capped
  rw [he, hv, hc, hl, hs]

/-- A diagram whose edges are those of `d` with other words, and which has no closed component
exactly when `d` has none, has the skeleton of the capped strand exactly when `d` has it. -/
theorem capped_of_strands {g : Strand → Strand} (he : d'.ends = d.ends)
    (hv : d'.vertices = d.vertices) (hc : d'.caps = d.caps) (hl : d'.loops = [] ↔ d.loops = [])
    (hs : d'.strands = d.strands.map g) (hg : ∀ s, (g s).1 = s.1 ∧ (g s).2.2 = s.2.2) :
    Capped d' ↔ Capped d := by
  refine capped_congr he hv hc hl ?_
  rw [hs, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  change ((g s).1, (g s).2.2) = _
  rw [(hg s).1, (hg s).2]

/-- Replacing every mark by a word keeps the skeleton. -/
theorem capped_bindMarks (f : Mark → List Mark) (d : Diagram Unit) :
    Capped (d.bindMarks f) ↔ Capped d :=
  capped_of_strands (g := fun s => (s.1, s.2.1.flatMap f, s.2.2)) rfl rfl rfl
    (List.map_eq_nil_iff (f := fun w : List Mark => w.flatMap f)) rfl fun _ => ⟨rfl, rfl⟩

/-- Applying a function to every mark keeps the skeleton. -/
theorem capped_mapMarks (f : Mark → Mark) (d : Diagram Unit) :
    Capped (d.mapMarks f) ↔ Capped d :=
  capped_of_strands (g := fun s => (s.1, s.2.1.map f, s.2.2)) rfl rfl rfl
    (List.map_eq_nil_iff (f := fun w : List Mark => w.map f)) rfl fun _ => ⟨rfl, rfl⟩

/-- Putting a mark next to an end keeps the skeleton. -/
theorem capped_insertAt (ε : End) (m : Mark) (d : Diagram Unit) :
    Capped (insertAt ε m d) ↔ Capped d :=
  capped_of_strands rfl rfl rfl Iff.rfl (ArrowFlow.strands_insertAt ε m d) fun s =>
    ⟨ArrowFlow.insS_fst ε m s, ArrowFlow.insS_snd ε m s⟩

/-- A diagram that is equal, as a diagram on a skeleton, to a diagram on the capped strand is a
diagram on the capped strand with the same word. -/
theorem OnCap.of_same (h : OnCap d w) (hs : Same d d') : OnCap d' w :=
  ⟨hs.1.trans h.1, hs.2.1.trans h.2.1, hs.2.2.1.trans h.2.2.1,
    (loops_eq_nil_iff_of_same hs).2 h.2.2.2.1,
    List.perm_singleton.1 (h.2.2.2.2 ▸ hs.2.2.2.2.1)⟩

/-- Diagrams that are equal as diagrams on a skeleton both have the skeleton of the capped
strand, or neither has. -/
theorem capped_of_same (h : Same d d') : Capped d' ↔ Capped d := by
  have hsym : Same d' d := ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm,
    h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩
  constructor
  · intro h'
    obtain ⟨u, hu⟩ := h'.exists_onCap
    exact (hu.of_same hsym).capped
  · intro h'
    obtain ⟨u, hu⟩ := h'.exists_onCap
    exact (hu.of_same h).capped

/-! ### The map -/

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  (L : ArrowAlgebra K 1 →ₗ[K] V)

/-- The image of a diagram under the map of the capped strand given by a linear map `L` on the
algebra of arrow diagrams on one strand: a valid diagram on the capped strand is sent to the
value of `L` on the class of the diagram of its word, its wens left out. Every other diagram
is sent to zero. -/
noncomputable def capTerm (d : Diagram Unit) : V :=
  if d.Valid ∧ Capped d then
    L (ArrowAlgebra.of K (ofWord fun _ : Fin 1 => arrows (wordFrom d (End.tangle 0))))
  else 0

/-- The linear map from the formal combinations of arrow diagrams given by a linear map `L` on
the algebra of arrow diagrams on one strand: it reads a valid diagram on the capped strand as
a diagram on one strand. -/
noncomputable def capLin : (Diagram Unit →₀ K) →ₗ[K] V :=
  Finsupp.linearCombination K (capTerm K L)

variable {K} {L}

/-- The image of a valid diagram on the capped strand. -/
theorem capTerm_of_onCap (hd : d.Valid) (h : OnCap d w) :
    capTerm K L d = L (ArrowAlgebra.of K (ofWord fun _ : Fin 1 => arrows w)) := by
  unfold capTerm
  rw [if_pos ⟨hd, h.capped⟩, wordFrom_of_onCap h]

/-- A diagram that does not have the skeleton of the capped strand is sent to zero. -/
theorem capTerm_of_not_capped (h : ¬Capped d) : capTerm K L d = 0 :=
  if_neg fun h' => h h'.2

/-- The image of a multiple of a diagram. -/
theorem capLin_single (d : Diagram Unit) (r : K) :
    capLin K L (Finsupp.single d r) = r • capTerm K L d :=
  Finsupp.linearCombination_single K r d

/-- The image of a formal sum of diagrams with integer coefficients. -/
theorem capLin_formalSum (ts : List (ℤ × Diagram Unit)) :
    capLin K L (ArrowRel.formalSum K ts) = (ts.map fun t => (t.1 : K) • capTerm K L t.2).sum := by
  unfold ArrowRel.formalSum
  rw [map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => capLin_single t.2 _

/-- Diagrams that are equal as diagrams on a skeleton have the same image. -/
theorem capTerm_eq_of_same (hd : d.Valid) (hd' : d'.Valid) (h : Same d d') :
    capTerm K L d = capTerm K L d' := by
  by_cases hC : Capped d
  · obtain ⟨u, hu⟩ := hC.exists_onCap
    rw [capTerm_of_onCap hd hu, capTerm_of_onCap hd' (hu.of_same h)]
  · rw [capTerm_of_not_capped hC, capTerm_of_not_capped fun h' => hC ((capped_of_same h).1 h')]

/-- The number of arrows of the diagram of the word of a valid diagram on the capped strand. -/
theorem degree_ofWord_arrows (hd : d.Valid) (h : OnCap d w) :
    (ofWord fun _ : Fin 1 => arrows w).degree = d.chords.length := by
  unfold StrandDiagram.degree
  rw [ofWord_val (h.isValid hd).2]
  exact (h.isValid hd).1

/-- Renumbering the arrows of a diagram does not change its image. -/
theorem capTerm_mapMarks (hd : d.Valid) (σ : ℕ → ℕ) (hd' : (d.mapMarks (Mark.map σ)).Valid) :
    capTerm K L (d.mapMarks (Mark.map σ)) = capTerm K L d := by
  by_cases hC : Capped d
  · obtain ⟨u, hu⟩ := hC.exists_onCap
    have hu' := hu.mapMarks (Mark.map σ)
    rw [capTerm_of_onCap hd hu, capTerm_of_onCap hd' hu']
    refine congrArg L (of_eq_of_rename _ _ σ ?_).symm
    rw [ofWord_val (hu'.isValid hd').2, ofWord_val (hu.isValid hd).2]
    funext i
    exact arrows_map σ u
  · rw [capTerm_of_not_capped hC,
      capTerm_of_not_capped fun h' => hC ((capped_mapMarks _ d).1 h')]

/-- The image of the diagram in which an arrow end of a valid diagram on the capped strand is
moved next to another arrow end: the same move in the diagram of its word. -/
theorem capTerm_reattach (hd : d.Valid) (h : OnCap d w) {x x' : ℕ ⊕ ℕ} (hne : x ≠ x')
    (hx : ofEnd x ∈ d.marks) (hx' : ofEnd x' ∈ d.marks) (β : Bool) :
    capTerm K L (ArrowRel.reattach d (ofEnd x) (ofEnd x') β) =
      L (ArrowAlgebra.of K ((ofWord fun _ : Fin 1 => arrows w).reattach x x' β)) := by
  have hval := ArrowFlow.valid_reattach hd (fun h' => hne (ofEnd_injective h')) (ofEnd_ne_wen x)
    (ofEnd_ne_wen x') hx hx' β
  rw [ArrowFlow.reattach_eq] at hval ⊢
  rw [capTerm_of_onCap hval (h.bindMarks _), arrows_flatMap_reF]
  change _ = L (ArrowAlgebra.of K (ofWord fun i =>
    ((ofWord fun _ : Fin 1 => arrows w).1 i).flatMap (move x x' β)))
  rw [ofWord_val (h.isValid hd).2]

/-- A diagram in which an arrow end is moved next to another one has the skeleton of the
capped strand only if the diagram has it. -/
theorem capTerm_reattach_of_not_capped (hC : ¬Capped d) (m m' : Mark) (β : Bool) :
    capTerm K L (ArrowRel.reattach d m m' β) = 0 := by
  rw [ArrowFlow.reattach_eq]
  exact capTerm_of_not_capped fun h' => hC ((capped_bindMarks _ d).1 h')

/-- The map kills the relation TC. -/
theorem capLin_tc (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    capLin K L (ArrowRel.formalSum K (ArrowRel.tcTerms d i j)) = 0 := by
  rw [capLin_formalSum]
  unfold ArrowRel.tcTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, add_zero]
  by_cases hC : Capped d
  · obtain ⟨u, hu⟩ := hC.exists_onCap
    have hdeg := degree_ofWord_arrows hd hu
    have h1 := capTerm_reattach (K := K) (L := L) hd hu (x := Sum.inl i) (x' := Sum.inl j)
      (fun h' => hij (Sum.inl.inj h')) (ArrowFlow.over_mem_marks hd hi)
      (ArrowFlow.over_mem_marks hd hj)
    have h2 : capTerm K L (ArrowRel.reattach d (Mark.over i) (Mark.over j) true) = _ := h1 true
    have h3 : capTerm K L (ArrowRel.reattach d (Mark.over i) (Mark.over j) false) = _ := h1 false
    rw [h2, h3, ← sub_eq_add_neg, ← map_sub,
      of_reattach_tc _ (by rw [hdeg]; exact hi) (by rw [hdeg]; exact hj) hij, map_zero]
  · rw [capTerm_reattach_of_not_capped hC, capTerm_reattach_of_not_capped hC, neg_zero, add_zero]

/-- The map kills the relation RI. -/
theorem capLin_ri (hd : d.Valid) {i : ℕ} (hi : i < d.chords.length) :
    capLin K L (ArrowRel.formalSum K (ArrowRel.riTerms d i)) = 0 := by
  rw [capLin_formalSum]
  unfold ArrowRel.riTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, add_zero]
  by_cases hC : Capped d
  · obtain ⟨u, hu⟩ := hC.exists_onCap
    have hdeg := degree_ofWord_arrows hd hu
    have h1 := capTerm_reattach (K := K) (L := L) hd hu (x := Sum.inr i) (x' := Sum.inl i)
      Sum.inr_ne_inl (ArrowFlow.under_mem_marks hd hi) (ArrowFlow.over_mem_marks hd hi)
    have h2 : capTerm K L (ArrowRel.reattach d (Mark.under i) (Mark.over i) true) = _ := h1 true
    have h3 : capTerm K L (ArrowRel.reattach d (Mark.under i) (Mark.over i) false) = _ :=
      h1 false
    rw [h2, h3, ← sub_eq_add_neg, ← map_sub, of_reattach_ri _ (by rw [hdeg]; exact hi),
      map_zero]
  · rw [capTerm_reattach_of_not_capped hC, capTerm_reattach_of_not_capped hC, neg_zero, add_zero]

/-- The map kills the relation 4T. -/
theorem capLin_fourT (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    capLin K L (ArrowRel.formalSum K (ArrowRel.fourTTerms d i j)) = 0 := by
  rw [capLin_formalSum]
  unfold ArrowRel.fourTTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, add_zero]
  by_cases hC : Capped d
  · obtain ⟨u, hu⟩ := hC.exists_onCap
    have hdeg := degree_ofWord_arrows hd hu
    have h1 := capTerm_reattach (K := K) (L := L) hd hu (x := Sum.inr i) (x' := Sum.inl j)
      Sum.inr_ne_inl (ArrowFlow.under_mem_marks hd hi) (ArrowFlow.over_mem_marks hd hj)
    have h1' := capTerm_reattach (K := K) (L := L) hd hu (x := Sum.inr i) (x' := Sum.inr j)
      (fun h' => hij (Sum.inr.inj h')) (ArrowFlow.under_mem_marks hd hi)
      (ArrowFlow.under_mem_marks hd hj)
    have h2 : capTerm K L (ArrowRel.reattach d (Mark.under i) (Mark.over j) true) = _ := h1 true
    have h3 : capTerm K L (ArrowRel.reattach d (Mark.under i) (Mark.over j) false) = _ :=
      h1 false
    have h4 : capTerm K L (ArrowRel.reattach d (Mark.under i) (Mark.under j) true) = _ :=
      h1' true
    have h5 : capTerm K L (ArrowRel.reattach d (Mark.under i) (Mark.under j) false) = _ :=
      h1' false
    have e : ∀ p q r s : V, p + (-q + (r + -s)) = p - q + (r - s) := by
      intros
      abel
    rw [h2, h3, h4, h5, e, ← map_sub, ← map_sub, ← map_add,
      of_reattach_fourT _ (by rw [hdeg]; exact hi) (by rw [hdeg]; exact hj) hij, map_zero]
  · rw [capTerm_reattach_of_not_capped hC, capTerm_reattach_of_not_capped hC,
      capTerm_reattach_of_not_capped hC, capTerm_reattach_of_not_capped hC]
    simp

/-- The map kills the relation VI: a diagram with a vertex is not on the capped strand. -/
theorem capLin_vi {v : ℕ} (hv : v < d.vertices.length) (m : Mark) :
    capLin K L (ArrowRel.formalSum K (ArrowRel.viTerms d v m)) = 0 := by
  rw [capLin_formalSum]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
  rw [capTerm_of_not_capped, smul_zero]
  intro hC
  have hd0 : d.vertices = [] := hC.2.1
  rw [hd0] at hv
  exact absurd hv (Nat.not_lt_zero v)

variable (hL : ∀ D : StrandDiagram 1, (∃ (u : List (ℕ ⊕ ℕ)) (a : ℕ), D.1 0 = u ++ [Sum.inr a]) →
  L (ArrowAlgebra.of K D) = 0)

include hL in
/-- The map kills the relation CP, when `L` vanishes on the classes of the diagrams on one
strand whose top end is an arrow head. -/
theorem capLin_cp {k : ℕ} (hk : k < d.caps) (i : ℕ) :
    capLin K L (Finsupp.single (ArrowRel.cpTerm d k i) 1) = 0 := by
  rw [capLin_single, one_smul]
  by_cases hC : (ArrowRel.cpTerm d k i).Valid ∧ Capped (ArrowRel.cpTerm d k i)
  · obtain ⟨hval, hcap⟩ := hC
    have hcd : Capped d := (capped_bindMarks _ d).1 ((capped_insertAt _ _ _).1 hcap)
    obtain ⟨u, hu⟩ := hcd.exists_onCap
    have hk0 : k = 0 := by
      rw [hu.2.2.1] at hk
      exact Nat.lt_one_iff.1 hk
    subst hk0
    have hon : OnCap (ArrowRel.cpTerm d 0 i)
        (u.flatMap (ArrowFlow.rmF (Mark.under i)) ++ [ofEnd (Sum.inr i)]) :=
      (hu.bindMarks (ArrowFlow.rmF (Mark.under i))).insertAt_cap (Mark.under i)
    rw [capTerm_of_onCap hval hon]
    refine hL _ ⟨arrows (u.flatMap (ArrowFlow.rmF (Mark.under i))), i, ?_⟩
    rw [ofWord_val (hon.isValid hval).2, arrows_concat]
  · unfold capTerm
    rw [if_neg hC]

include hL in
/-- The map kills the relations of arrow diagrams on orientable skeleta, when `L` vanishes on
the classes of the diagrams on one strand whose top end is an arrow head. -/
theorem capLin_eq_zero_of_mem_arrowRel {r : Diagram Unit →₀ K} (hr : r ∈ ArrowRel K true) :
    capLin K L r = 0 := by
  refine ArrowSpace.forall_mem_arrowRel K true (P := fun r => capLin K L r = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr
  · intro d d' hd hd' h
    rw [map_sub, capLin_single, capLin_single, capTerm_eq_of_same hd hd' h, sub_self]
  · intro d σ hd hd'
    rw [map_sub, capLin_single, capLin_single, capTerm_mapMarks hd σ hd', sub_self]
  · exact fun d a b hd ha hb hab => capLin_tc hd ha hb hab
  · exact fun d a b hd ha hb hab => capLin_fourT hd ha hb hab
  · exact fun d a hd ha => capLin_ri hd ha
  · exact fun d v m _ hv _ _ => capLin_vi hv m
  · exact fun d k a _ hk _ => capLin_cp hL hk a
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)

omit hL

/-- The diagram on the capped strand with the word of a diagram on one strand is that diagram
placed on the capped strand. -/
theorem cappedWord_eq_place (D : StrandDiagram 1) :
    ArrowSpace.cappedWord (D.1 0) = StrandDiagram.place cap (fun _ : Fin 1 => End.tangle 0) D := by
  have hdeg : (D.1 0).length / 2 = D.degree := by
    have e : ends D.1 = D.1 0 ++ [] := rfl
    unfold StrandDiagram.degree ArrowWord.degree
    rw [e, List.append_nil]
  change _ = Diagram.mk 1 [] 1 [(End.tangle 0, [] ++ ((D.1 0).map ofEnd ++ []), End.cap 0)] []
    (List.replicate D.degree ())
  rw [List.nil_append, List.append_nil, ← hdeg]
  rfl

/-- The diagram on the capped strand with the word of a diagram on one strand is valid. -/
theorem valid_cappedWord (D : StrandDiagram 1) : (ArrowSpace.cappedWord (D.1 0)).Valid := by
  rw [cappedWord_eq_place]
  exact StrandDiagram.valid_place cap _ D (by decide) (by decide)
    fun _ => ⟨(End.tangle 0, [], End.cap 0), List.mem_cons_self, rfl⟩

/-- The diagram on the capped strand with the word `u` is a diagram on the capped strand. -/
theorem onCap_cappedWord (u : List (ℕ ⊕ ℕ)) : OnCap (ArrowSpace.cappedWord u) (u.map ofEnd) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A diagram on one strand placed on the capped strand is sent to the value of `L` on its
class. -/
theorem capTerm_cappedWord (D : StrandDiagram 1) :
    capTerm K L (ArrowSpace.cappedWord (D.1 0)) = L (ArrowAlgebra.of K D) := by
  have hw : (fun _ : Fin 1 => D.1 0) = D.1 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [capTerm_of_onCap (valid_cappedWord D) (onCap_cappedWord (D.1 0)), arrows_map_ofEnd, hw]
  exact congrArg (fun E => L (ArrowAlgebra.of K E)) (dif_pos D.2)

end CappedStrand

namespace ArrowSpace

open CappedStrand

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  (L : ArrowAlgebra K 1 →ₗ[K] V)
  (hL : ∀ D : StrandDiagram 1, (∃ (u : List (ℕ ⊕ ℕ)) (a : ℕ), D.1 0 = u ++ [Sum.inr a]) →
    L (ArrowAlgebra.of K D) = 0)

/-- The linear map on the space of arrow diagrams on orientable skeleta given by a linear map
`L` on the algebra of arrow diagrams on one strand that vanishes on the classes of the
diagrams whose top end is an arrow head: the class of a valid diagram on the capped strand is
sent to the value of `L` on the class of the diagram of its word, and the class of every other
diagram to zero. -/
noncomputable def capMap : Raw K true →ₗ[K] V :=
  (ideal K true).liftQ (capLin K L) (by
    rw [ideal_eq_span]
    exact Submodule.span_le.2 fun r hr =>
      LinearMap.mem_ker.2 (capLin_eq_zero_of_mem_arrowRel hL hr))

/-- The value of the map of the capped strand on the class of a diagram. -/
theorem capMap_of (d : Diagram Unit) : capMap K L hL (of K true d) = capTerm K L d := by
  change capLin K L (Finsupp.single d 1) = _
  rw [capLin_single, one_smul]

/-- **Arrow diagrams on the capped strand have no relations besides those of one strand and
CP**: the map of the capped strand sends the class of a diagram on one strand, placed on the
capped strand, to the value of `L` on its class. -/
theorem capMap_of_cappedWord (D : StrandDiagram 1) :
    capMap K L hL (of K true (cappedWord (D.1 0))) = L (ArrowAlgebra.of K D) := by
  rw [capMap_of, capTerm_cappedWord]

end ArrowSpace

end WFoamB
