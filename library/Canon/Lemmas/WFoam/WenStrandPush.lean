import Canon.Lemmas.WFoam.WenStrand

/-!
# Arrow diagrams on the strand with a wen: placing after the wen is one to one

The value of a homomorphic expansion on the wen is an arrow diagram on one strand placed on
the strand after the wen (Bar-Natan and Dancso, *Finite type invariants of w-knotted objects
II*, Section 4.6). Every arrow diagram on the skeleton of the wen is of this form
(`WFoamB.ArrowSpace.part_wen_le_map`). This file shows that the form is unique: placing arrow
diagrams on one strand after the wen adds no relation between them.

The proof is a left inverse. A valid diagram on one open strand is sent to the class of the
diagram on one strand of its arrow ends, with the sign `-1` for every pair of an arrow tail and
a wen after it (`WFoamB.WenStrand.strandWenTerm`); every other diagram is sent to zero. This
map vanishes on the relations of arrow diagrams on skeleta with wens: TC, 4T and RI hold in the
algebra of arrow diagrams on one strand, VI, CP, CW and TV do not occur on a strand without
vertices and caps, W² removes two wens and changes the number of pairs by an even number, and
FR moves a wen past an arrow end and changes the number of pairs by one exactly when the end
is a tail. A diagram placed after the wen has its wen before all arrow ends, so it is sent to
its class (`WFoamB.ArrowSpace.exists_wenStrandPush`,
`WFoamB.ArrowSpace.injective_of_place_wen`). Hence every family of maps has exactly one value
on the wen (`WFoamB.ArrowSpace.existsUnique_isWenValue`).
-/

namespace WFoamB

open Diagram

namespace WenStrand

open ArrowWord StrandDiagram VertexPush CappedStrand

variable {d d' : Diagram Unit} {w : List Mark}

/-! ### Diagrams on one open strand -/

/-- The diagram `d` is a diagram on one open strand with the word `w`: it has two tangle ends,
no vertex, no cap, no closed component, and its only edge runs from the tangle end `0` to the
tangle end `1` and carries the word `w`. -/
def OnStrand (d : Diagram Unit) (w : List Mark) : Prop :=
  d.ends = 2 ∧ d.vertices = [] ∧ d.caps = 0 ∧ d.loops = [] ∧
    d.strands = [(End.tangle 0, w, End.tangle 1)]

/-- The skeleton of the diagram `d` is one open strand: `d` has two tangle ends, no vertex, no
cap, no closed component, and one edge, which runs from the tangle end `0` to the tangle end
`1`. -/
def OneStrand (d : Diagram Unit) : Prop :=
  d.ends = 2 ∧ d.vertices = [] ∧ d.caps = 0 ∧ d.loops = [] ∧
    (d.strands.map fun s => (s.1, s.2.2)) = [(End.tangle 0, End.tangle 1)]

/-- Whether a diagram has the skeleton of one open strand can be decided. -/
instance (d : Diagram Unit) : Decidable (OneStrand d) := by
  unfold OneStrand
  infer_instance

/-- A diagram on one open strand has the skeleton of one open strand. -/
theorem OnStrand.oneStrand (h : OnStrand d w) : OneStrand d :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2]; rfl⟩

/-- A diagram with the skeleton of one open strand is a diagram on one open strand. -/
theorem OneStrand.exists_onStrand (h : OneStrand d) : ∃ w, OnStrand d w := by
  obtain ⟨he, hv, hc, hl, hs⟩ := h
  obtain ⟨s, hs1, hs2⟩ := List.map_eq_singleton_iff.1 hs
  obtain ⟨a, u, b⟩ := s
  simp only [Prod.mk.injEq] at hs2
  obtain ⟨rfl, rfl⟩ := hs2
  exact ⟨u, he, hv, hc, hl, hs1⟩

/-- The word of a diagram on one open strand. -/
theorem wordFrom_of_onStrand (h : OnStrand d w) : wordFrom d (End.tangle 0) = w := by
  have k : d.strandFrom (End.tangle 0) = some (End.tangle 0, w, End.tangle 1) :=
    strandFrom_eq_of_perm (List.Perm.of_eq h.2.2.2.2) (s := (End.tangle 0, w, End.tangle 1))
      List.mem_cons_self (by
        intro t ht
        rw [List.mem_singleton.1 ht]
        exact fun _ => rfl)
  unfold wordFrom
  rw [k]

/-- A diagram on one open strand is the diagram with its word and its number of arrows. -/
theorem OnStrand.eq_strandMarks (h : OnStrand d w) : d = strandMarks w d.chords.length := by
  obtain ⟨he, hv, hc, hl, hs⟩ := h
  have hch : d.chords = List.replicate d.chords.length () :=
    eq_of_length_eq_unit (by rw [List.length_replicate])
  conv_lhs => rw [← mk_eta d, he, hv, hc, hl, hs, hch]
  rfl

/-- The word of the arrow ends of a valid diagram on one open strand is the word of a diagram
on one strand, with the same number of arrows. -/
theorem OnStrand.isValid (h : OnStrand d w) (hd : d.Valid) :
    IsValid (fun _ : Fin 1 => arrows w) ∧
      (ofWord fun _ : Fin 1 => arrows w).degree = d.chords.length := by
  rw [h.eq_strandMarks] at hd
  exact isValid_arrows hd

/-- A map of the words of a diagram on one open strand. -/
theorem OnStrand.mapWords (h : OnStrand d w) (g : List Mark → List Mark) :
    OnStrand (d.mapWords g) (g w) := by
  obtain ⟨he, hv, hc, hl, hs⟩ := h
  refine ⟨he, hv, hc, ?_, ?_⟩
  · change d.loops.map _ = []
    rw [hl]
    rfl
  · change d.strands.map _ = _
    rw [hs]
    rfl

/-- Replacing every mark of a diagram on one open strand by a word. -/
theorem OnStrand.bindMarks (h : OnStrand d w) (f : Mark → List Mark) :
    OnStrand (d.bindMarks f) (w.flatMap f) :=
  h.mapWords fun u => u.flatMap f

/-- Applying a function to every mark of a diagram on one open strand. -/
theorem OnStrand.mapMarks (h : OnStrand d w) (f : Mark → Mark) :
    OnStrand (d.mapMarks f) (w.map f) :=
  h.mapWords fun u => u.map f

/-- A map of the words keeps the skeleton. -/
theorem oneStrand_mapWords (g : List Mark → List Mark) (d : Diagram Unit) :
    OneStrand (d.mapWords g) ↔ OneStrand d := by
  have hs : ((d.mapWords g).strands.map fun s => (s.1, s.2.2)) =
      d.strands.map fun s => (s.1, s.2.2) := by
    change (d.strands.map _).map _ = _
    rw [List.map_map]
    rfl
  have hl : (d.mapWords g).loops = [] ↔ d.loops = [] := List.map_eq_nil_iff
  unfold OneStrand
  rw [hs, hl]
  rfl

/-- A diagram that is equal, as a diagram on a skeleton, to a diagram on one open strand is a
diagram on one open strand with the same word. -/
theorem OnStrand.of_same (h : OnStrand d w) (hs : Same d d') : OnStrand d' w :=
  ⟨hs.1.trans h.1, hs.2.1.trans h.2.1, hs.2.2.1.trans h.2.2.1,
    (loops_eq_nil_iff_of_same hs).2 h.2.2.2.1,
    List.perm_singleton.1 (h.2.2.2.2 ▸ hs.2.2.2.2.1)⟩

/-- Diagrams that are equal as diagrams on a skeleton both have the skeleton of one open
strand, or neither has. -/
theorem oneStrand_of_same (h : Same d d') : OneStrand d' → OneStrand d := by
  have hsym : Same d' d := ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm,
    h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩
  intro h'
  obtain ⟨u, hu⟩ := h'.exists_onStrand
  exact (hu.of_same hsym).oneStrand

/-- The words of a diagram on one open strand: its only word is the word of its strand. -/
theorem OnStrand.eq_of_mem_words (h : OnStrand d w) {u : List Mark} (hu : u ∈ d.words) :
    u = w := by
  unfold words at hu
  rw [h.2.2.2.1, h.2.2.2.2] at hu
  simpa using hu

/-! ### The map without signs -/

variable (K : Type*) [Field K]

/-- The image of a diagram under the map of the open strand, without signs: a valid diagram on
one open strand is sent to the class of the diagram on one strand of its arrow ends, its wens
left out. Every other diagram is sent to zero. -/
noncomputable def strandTerm (d : Diagram Unit) : ArrowAlgebra K 1 :=
  if d.Valid ∧ OneStrand d then
    ArrowAlgebra.of K (ofWord fun _ : Fin 1 => arrows (wordFrom d (End.tangle 0)))
  else 0

variable {K}

/-- The image of a valid diagram on one open strand. -/
theorem strandTerm_of_onStrand (hd : d.Valid) (h : OnStrand d w) :
    strandTerm K d = ArrowAlgebra.of K (ofWord fun _ : Fin 1 => arrows w) := by
  unfold strandTerm
  rw [if_pos ⟨hd, h.oneStrand⟩, wordFrom_of_onStrand h]

/-- A diagram that does not have the skeleton of one open strand is sent to zero. -/
theorem strandTerm_of_not_oneStrand (h : ¬OneStrand d) : strandTerm K d = 0 :=
  if_neg fun h' => h h'.2

/-- Renumbering the arrows of a diagram does not change its image. -/
theorem strandTerm_mapMarks (hd : d.Valid) (σ : ℕ → ℕ)
    (hd' : (d.mapMarks (Mark.map σ)).Valid) :
    strandTerm K (d.mapMarks (Mark.map σ)) = strandTerm K d := by
  by_cases hC : OneStrand d
  · obtain ⟨u, hu⟩ := hC.exists_onStrand
    have hu' := hu.mapMarks (Mark.map σ)
    rw [strandTerm_of_onStrand hd hu, strandTerm_of_onStrand hd' hu']
    refine (of_eq_of_rename _ _ σ ?_).symm
    rw [ofWord_val (hu'.isValid hd').1, ofWord_val (hu.isValid hd).1]
    funext i
    exact arrows_map σ u
  · rw [strandTerm_of_not_oneStrand hC, strandTerm_of_not_oneStrand (d := d.mapMarks (Mark.map σ))
      fun h' => hC ((oneStrand_mapWords (List.map (Mark.map σ)) d).1 h')]

/-- The image of the diagram in which an arrow end of a valid diagram on one open strand is
moved next to another arrow end: the same move in the diagram of its word. -/
theorem strandTerm_reattach (hd : d.Valid) (h : OnStrand d w) {x x' : ℕ ⊕ ℕ} (hne : x ≠ x')
    (hx : ofEnd x ∈ d.marks) (hx' : ofEnd x' ∈ d.marks) (β : Bool) :
    strandTerm K (ArrowRel.reattach d (ofEnd x) (ofEnd x') β) =
      ArrowAlgebra.of K ((ofWord fun _ : Fin 1 => arrows w).reattach x x' β) := by
  have hval := ArrowFlow.valid_reattach hd (fun h' => hne (ofEnd_injective h')) (ofEnd_ne_wen x)
    (ofEnd_ne_wen x') hx hx' β
  rw [ArrowFlow.reattach_eq] at hval ⊢
  rw [strandTerm_of_onStrand hval (h.bindMarks _), arrows_flatMap_reF]
  change _ = ArrowAlgebra.of K (ofWord fun i =>
    ((ofWord fun _ : Fin 1 => arrows w).1 i).flatMap (move x x' β))
  rw [ofWord_val (h.isValid hd).1]

/-- A diagram in which an arrow end is moved next to another one has the skeleton of one open
strand only if the diagram has it. -/
theorem strandTerm_reattach_of_not_oneStrand (hC : ¬OneStrand d) (m m' : Mark) (β : Bool) :
    strandTerm K (ArrowRel.reattach d m m' β) = 0 := by
  rw [ArrowFlow.reattach_eq]
  exact strandTerm_of_not_oneStrand fun h' => hC ((oneStrand_mapWords _ d).1 h')

/-- The relation TC on one open strand, without signs. -/
theorem strandTerm_tc (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    strandTerm K (ArrowRel.reattach d (Mark.over i) (Mark.over j) true) -
      strandTerm K (ArrowRel.reattach d (Mark.over i) (Mark.over j) false) = 0 := by
  by_cases hC : OneStrand d
  · obtain ⟨u, hu⟩ := hC.exists_onStrand
    have hdeg := (hu.isValid hd).2
    have h1 := strandTerm_reattach (K := K) hd hu (x := Sum.inl i) (x' := Sum.inl j)
      (fun h' => hij (Sum.inl.inj h')) (ArrowFlow.over_mem_marks hd hi)
      (ArrowFlow.over_mem_marks hd hj)
    have h2 : strandTerm K (ArrowRel.reattach d (Mark.over i) (Mark.over j) true) = _ := h1 true
    have h3 : strandTerm K (ArrowRel.reattach d (Mark.over i) (Mark.over j) false) = _ :=
      h1 false
    rw [h2, h3, of_reattach_tc _ (by rw [hdeg]; exact hi) (by rw [hdeg]; exact hj) hij]
  · rw [strandTerm_reattach_of_not_oneStrand hC, strandTerm_reattach_of_not_oneStrand hC,
      sub_zero]

/-- The relation RI on one open strand, without signs. -/
theorem strandTerm_ri (hd : d.Valid) {i : ℕ} (hi : i < d.chords.length) :
    strandTerm K (ArrowRel.reattach d (Mark.under i) (Mark.over i) true) -
      strandTerm K (ArrowRel.reattach d (Mark.under i) (Mark.over i) false) = 0 := by
  by_cases hC : OneStrand d
  · obtain ⟨u, hu⟩ := hC.exists_onStrand
    have hdeg := (hu.isValid hd).2
    have h1 := strandTerm_reattach (K := K) hd hu (x := Sum.inr i) (x' := Sum.inl i)
      Sum.inr_ne_inl (ArrowFlow.under_mem_marks hd hi) (ArrowFlow.over_mem_marks hd hi)
    have h2 : strandTerm K (ArrowRel.reattach d (Mark.under i) (Mark.over i) true) = _ := h1 true
    have h3 : strandTerm K (ArrowRel.reattach d (Mark.under i) (Mark.over i) false) = _ :=
      h1 false
    rw [h2, h3, of_reattach_ri _ (by rw [hdeg]; exact hi)]
  · rw [strandTerm_reattach_of_not_oneStrand hC, strandTerm_reattach_of_not_oneStrand hC,
      sub_zero]

/-- The relation 4T on one open strand, without signs. -/
theorem strandTerm_fourT (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    strandTerm K (ArrowRel.reattach d (Mark.under i) (Mark.over j) true) -
      strandTerm K (ArrowRel.reattach d (Mark.under i) (Mark.over j) false) +
      (strandTerm K (ArrowRel.reattach d (Mark.under i) (Mark.under j) true) -
        strandTerm K (ArrowRel.reattach d (Mark.under i) (Mark.under j) false)) = 0 := by
  by_cases hC : OneStrand d
  · obtain ⟨u, hu⟩ := hC.exists_onStrand
    have hdeg := (hu.isValid hd).2
    have h1 := strandTerm_reattach (K := K) hd hu (x := Sum.inr i) (x' := Sum.inl j)
      Sum.inr_ne_inl (ArrowFlow.under_mem_marks hd hi) (ArrowFlow.over_mem_marks hd hj)
    have h1' := strandTerm_reattach (K := K) hd hu (x := Sum.inr i) (x' := Sum.inr j)
      (fun h' => hij (Sum.inr.inj h')) (ArrowFlow.under_mem_marks hd hi)
      (ArrowFlow.under_mem_marks hd hj)
    have h2 : strandTerm K (ArrowRel.reattach d (Mark.under i) (Mark.over j) true) = _ := h1 true
    have h3 : strandTerm K (ArrowRel.reattach d (Mark.under i) (Mark.over j) false) = _ :=
      h1 false
    have h4 : strandTerm K (ArrowRel.reattach d (Mark.under i) (Mark.under j) true) = _ :=
      h1' true
    have h5 : strandTerm K (ArrowRel.reattach d (Mark.under i) (Mark.under j) false) = _ :=
      h1' false
    rw [h2, h3, h4, h5,
      of_reattach_fourT _ (by rw [hdeg]; exact hi) (by rw [hdeg]; exact hj) hij]
  · rw [strandTerm_reattach_of_not_oneStrand hC, strandTerm_reattach_of_not_oneStrand hC,
      strandTerm_reattach_of_not_oneStrand hC, strandTerm_reattach_of_not_oneStrand hC,
      sub_zero, add_zero]

/-! ### The signed map -/

/-- The exponent of the sign of a word on the open strand: the number of pairs of an arrow tail
and a wen after it. A wen before all arrow ends forms no pair. -/
def strandExp (w : List Mark) : ℕ :=
  edgeExp true (tailsWens w)

variable (K)

/-- The image of a diagram under the signed map of the open strand: a valid diagram on one open
strand is sent to the class of the diagram on one strand of its arrow ends, with the sign `-1`
for every pair of an arrow tail and a wen after it. Every other diagram is sent to zero. -/
noncomputable def strandWenTerm (d : Diagram Unit) : ArrowAlgebra K 1 :=
  (-1 : K) ^ strandExp (wordFrom d (End.tangle 0)) • strandTerm K d

/-- The signed map of the open strand, a linear map from the formal combinations of arrow
diagrams to the algebra of arrow diagrams on one strand. -/
noncomputable def strandWenLin : (Diagram Unit →₀ K) →ₗ[K] ArrowAlgebra K 1 :=
  Finsupp.linearCombination K (strandWenTerm K)

variable {K}

/-- The image of a valid diagram on one open strand. -/
theorem strandWenTerm_of_onStrand (hd : d.Valid) (h : OnStrand d w) :
    strandWenTerm K d =
      (-1 : K) ^ strandExp w • ArrowAlgebra.of K (ofWord fun _ : Fin 1 => arrows w) := by
  unfold strandWenTerm
  rw [wordFrom_of_onStrand h, strandTerm_of_onStrand hd h]

/-- A diagram that does not have the skeleton of one open strand is sent to zero. -/
theorem strandWenTerm_of_not_oneStrand (h : ¬OneStrand d) : strandWenTerm K d = 0 := by
  unfold strandWenTerm
  rw [strandTerm_of_not_oneStrand h, smul_zero]

/-- The image of a multiple of a diagram. -/
theorem strandWenLin_single (d : Diagram Unit) (r : K) :
    strandWenLin K (Finsupp.single d r) = r • strandWenTerm K d :=
  Finsupp.linearCombination_single K r d

/-- The image of a formal sum of diagrams with integer coefficients. -/
theorem strandWenLin_formalSum (ts : List (ℤ × Diagram Unit)) :
    strandWenLin K (ArrowRel.formalSum K ts) =
      (ts.map fun t => (t.1 : K) • strandWenTerm K t.2).sum := by
  unfold ArrowRel.formalSum
  rw [map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => strandWenLin_single t.2 _

/-- Two valid diagrams have images that differ by the factor `ε` as soon as, whenever the first
is a diagram on one open strand, so is the second, with the same arrow ends and a sign that
differs by `ε`. -/
theorem strandWenTerm_eq_smul_of_words (ε : K) (hd : d.Valid) (hd' : d'.Valid)
    (hC : OneStrand d' → OneStrand d)
    (h : ∀ w, OnStrand d w → ∃ w', OnStrand d' w' ∧ arrows w' = arrows w ∧
      (-1 : K) ^ strandExp w' = ε * (-1) ^ strandExp w) :
    strandWenTerm K d' = ε • strandWenTerm K d := by
  by_cases hCd : OneStrand d
  · obtain ⟨w, hw⟩ := hCd.exists_onStrand
    obtain ⟨w', hw', ea, hs⟩ := h w hw
    rw [strandWenTerm_of_onStrand hd hw, strandWenTerm_of_onStrand hd' hw', ea, hs, mul_smul]
  · rw [strandWenTerm_of_not_oneStrand hCd,
      strandWenTerm_of_not_oneStrand fun h' => hCd (hC h'), smul_zero]

/-- Diagrams that are equal as diagrams on a skeleton have the same image. -/
theorem strandWenTerm_eq_of_same (hd : d.Valid) (hd' : d'.Valid) (h : Same d d') :
    strandWenTerm K d = strandWenTerm K d' := by
  rw [strandWenTerm_eq_smul_of_words (1 : K) hd hd' (oneStrand_of_same h) fun w hw =>
    ⟨w, hw.of_same h, rfl, (one_mul _).symm⟩, one_smul]

/-- Renumbering the arrows of a diagram does not change its image. -/
theorem strandWenTerm_mapMarks (hd : d.Valid) (σ : ℕ → ℕ)
    (hd' : (d.mapMarks (Mark.map σ)).Valid) :
    strandWenTerm K (d.mapMarks (Mark.map σ)) = strandWenTerm K d := by
  unfold strandWenTerm
  rw [wordFrom_of_strands (d := d) (d' := d.mapMarks (Mark.map σ)) (List.map (Mark.map σ)) rfl
    rfl, strandTerm_mapMarks hd σ hd']
  unfold strandExp
  rw [tailsWens_map]

/-! ### The relations without wens -/

/-- The two diagrams of a relation that moves an arrow end next to another one have the same
sign, when the moved end is a head or both ends are tails. -/
theorem strandExp_reattach_congr {m m' : Mark}
    (h : tailWen m ++ tailWen m' = tailWen m' ++ tailWen m) (d : Diagram Unit) :
    strandExp (wordFrom (ArrowRel.reattach d m m' false) (End.tangle 0)) =
      strandExp (wordFrom (ArrowRel.reattach d m m' true) (End.tangle 0)) := by
  rw [wordFrom_of_strands (d := d) (d' := ArrowRel.reattach d m m' false)
      (fun w => w.flatMap (ArrowFlow.reF m m' false)) rfl rfl,
    wordFrom_of_strands (d := d) (d' := ArrowRel.reattach d m m' true)
      (fun w => w.flatMap (ArrowFlow.reF m m' true)) rfl rfl]
  unfold strandExp
  rw [tailsWens_flatMap_reF h]

/-- Moving the head of an arrow next to another arrow end does not change the sign. -/
theorem strandExp_reattach_under (a : ℕ) (m' : Mark) (β : Bool) (d : Diagram Unit) :
    strandExp (wordFrom (ArrowRel.reattach d (Mark.under a) m' β) (End.tangle 0)) =
      strandExp (wordFrom d (End.tangle 0)) := by
  rw [wordFrom_of_strands (d := d) (d' := ArrowRel.reattach d (Mark.under a) m' β)
      (fun w => w.flatMap (ArrowFlow.reF (Mark.under a) m' β)) rfl rfl]
  unfold strandExp
  rw [tailsWens_flatMap_reF_under]

/-- The signed map kills the relation TC. -/
theorem strandWenLin_tc (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    strandWenLin K (ArrowRel.formalSum K (ArrowRel.tcTerms d i j)) = 0 := by
  rw [strandWenLin_formalSum]
  unfold ArrowRel.tcTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, add_zero]
  unfold strandWenTerm
  rw [strandExp_reattach_congr (m := Mark.over i) (m' := Mark.over j) rfl, ← smul_neg,
    ← smul_add, ← sub_eq_add_neg, strandTerm_tc hd hi hj hij, smul_zero]

/-- The signed map kills the relation RI. -/
theorem strandWenLin_ri (hd : d.Valid) {i : ℕ} (hi : i < d.chords.length) :
    strandWenLin K (ArrowRel.formalSum K (ArrowRel.riTerms d i)) = 0 := by
  rw [strandWenLin_formalSum]
  unfold ArrowRel.riTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, add_zero]
  unfold strandWenTerm
  rw [strandExp_reattach_under, strandExp_reattach_under, ← smul_neg, ← smul_add,
    ← sub_eq_add_neg, strandTerm_ri hd hi, smul_zero]

/-- The signed map kills the relation 4T. -/
theorem strandWenLin_fourT (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    strandWenLin K (ArrowRel.formalSum K (ArrowRel.fourTTerms d i j)) = 0 := by
  rw [strandWenLin_formalSum]
  unfold ArrowRel.fourTTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, add_zero]
  unfold strandWenTerm
  rw [strandExp_reattach_under, strandExp_reattach_under, strandExp_reattach_under,
    strandExp_reattach_under, ← smul_neg, ← smul_neg, ← smul_add, ← smul_add, ← smul_add]
  have e : ∀ p q r s : ArrowAlgebra K 1, p + (-q + (r + -s)) = p - q + (r - s) := by
    intros
    abel
  rw [e, strandTerm_fourT hd hi hj hij, smul_zero]

/-- A diagram with a vertex is sent to zero. -/
theorem strandWenTerm_of_vertices_ne (h : d.vertices ≠ []) : strandWenTerm K d = 0 :=
  strandWenTerm_of_not_oneStrand fun hC => h hC.2.1

/-- A diagram with a cap is sent to zero. -/
theorem strandWenTerm_of_caps_ne (h : d.caps ≠ 0) : strandWenTerm K d = 0 :=
  strandWenTerm_of_not_oneStrand fun hC => h hC.2.2.1

/-- The signed map kills the relation VI: a diagram with a vertex is not a diagram on one open
strand. -/
theorem strandWenLin_vi {v : ℕ} (hv : v < d.vertices.length) (m : Mark) :
    strandWenLin K (ArrowRel.formalSum K (ArrowRel.viTerms d v m)) = 0 := by
  rw [strandWenLin_formalSum]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
  rw [strandWenTerm_of_vertices_ne, smul_zero]
  intro h0
  have h1 : d.vertices = [] := h0
  rw [h1] at hv
  exact absurd hv (Nat.not_lt_zero v)

/-! ### The relations of wens -/

/-- The image of a valid diagram whose words are changed by a map that keeps the arrow ends of
every word, in order: the image of the diagram, up to the factor `ε` by which the signs
differ. -/
theorem strandWenTerm_mapWords (ε : K) {g : List Mark → List Mark} (hd : d.Valid)
    (hf : ∀ w, (g w).filter (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen)
    (hs : ∀ w, OnStrand d w → (-1 : K) ^ strandExp (g w) = ε * (-1) ^ strandExp w) :
    strandWenTerm K (d.mapWords g) = ε • strandWenTerm K d :=
  strandWenTerm_eq_smul_of_words ε hd ((valid_mapWords_iff hf).2 hd) (oneStrand_mapWords g d).1
    fun w hw => ⟨g w, hw.mapWords g, arrows_of_filter hf w, hs w hw⟩

/-- A wen moved past the head of an arrow does not change the image. -/
theorem strandWenTerm_swapAdj_under (hd : d.Valid) (c : ℕ) :
    strandWenTerm K (d.mapWords (swapAdj Mark.wen (Mark.under c))) = strandWenTerm K d := by
  rw [strandWenTerm_mapWords (1 : K) hd (filter_swapAdj_wen _) fun w _ => ?_, one_smul]
  unfold strandExp
  rw [tailsWens_swapAdj_under, one_mul]

/-- Removing two neighbouring wens from every word does not change the image. -/
theorem strandWenTerm_dropWens (hd : d.Valid) :
    strandWenTerm K (d.mapWords dropWens) = strandWenTerm K d := by
  rw [strandWenTerm_mapWords (1 : K) hd filter_dropWens fun w _ => ?_, one_smul]
  rw [one_mul]
  exact neg_one_pow_eq_of_even_add (even_edgeExp_dropWens true w).1

/-- A wen moved past the tail of the arrow after it changes the sign of the image. -/
theorem strandWenTerm_swapAdj_over (hd : d.Valid) {c : ℕ}
    (hb : Before Mark.wen (Mark.over c) d) :
    strandWenTerm K (d.mapWords (swapAdj Mark.wen (Mark.over c))) = -strandWenTerm K d := by
  rw [strandWenTerm_mapWords (-1 : K) hd (filter_swapAdj_wen _) fun w hw => ?_, neg_one_smul]
  refine neg_one_pow_eq_neg_of_odd_add ?_
  obtain ⟨u, hu, hinf⟩ := hb
  rw [hw.eq_of_mem_words hu] at hinf
  have e := (edgeExp_swapAdj_over true c w).1
  rw [if_pos hinf] at e
  unfold strandExp
  rw [Nat.odd_iff]
  omega

/-- The signed map kills the relations of arrow diagrams on skeleta with wens. -/
theorem strandWenLin_eq_zero_of_mem_arrowRel {r : Diagram Unit →₀ K}
    (hr : r ∈ ArrowRel K false) : strandWenLin K r = 0 := by
  refine ArrowSpace.forall_mem_arrowRel K false (P := fun r => strandWenLin K r = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr
  · intro d d' hd hd' h
    rw [map_sub, strandWenLin_single, strandWenLin_single, strandWenTerm_eq_of_same hd hd' h,
      sub_self]
  · intro d σ hd hd'
    rw [map_sub, strandWenLin_single, strandWenLin_single, strandWenTerm_mapMarks hd σ hd',
      sub_self]
  · exact fun d a b hd ha hb hab => strandWenLin_tc hd ha hb hab
  · exact fun d a b hd ha hb hab => strandWenLin_fourT hd ha hb hab
  · exact fun d a hd ha => strandWenLin_ri hd ha
  · exact fun d v m _ hv _ _ => strandWenLin_vi hv m
  · intro d k a _ hk _
    rw [strandWenLin_single, one_smul]
    exact strandWenTerm_of_caps_ne (d := ArrowRel.cpTerm d k a) (by change d.caps ≠ 0; omega)
  · intro _ d c hd _ _
    rw [map_sub, strandWenLin_single, strandWenLin_single, strandWenTerm_swapAdj_under hd c,
      sub_self]
  · intro _ d hd _
    rw [map_sub, strandWenLin_single, strandWenLin_single, strandWenTerm_dropWens hd, sub_self]
  · intro _ d k _ hk _ _
    rw [map_sub, strandWenLin_single, strandWenLin_single,
      strandWenTerm_of_caps_ne (d := d) (by omega),
      strandWenTerm_of_caps_ne (d := dropAt (End.cap k) d) (by change d.caps ≠ 0; omega),
      sub_self]
  · intro _ d v _ hv _ _ _ _
    have h0 : d.vertices ≠ [] := fun h => by
      rw [h] at hv
      exact absurd hv (Nat.not_lt_zero v)
    have h1 : d.vertices.modify v not ≠ [] := fun h => by
      have hlen := List.length_modify not d.vertices v
      rw [h] at hlen
      exact h0 (List.length_eq_zero_iff.1 hlen.symm)
    have e1 : strandWenTerm K ((dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) d))).setVertices (d.vertices.modify v not)) = 0 :=
      strandWenTerm_of_vertices_ne h1
    rw [map_sub, strandWenLin_single, strandWenLin_single, strandWenTerm_of_vertices_ne h0, e1,
      sub_self]
  · intro _ d c hd _ hb
    rw [map_add, strandWenLin_single, strandWenLin_single, strandWenTerm_swapAdj_over hd hb,
      one_smul, one_smul, add_neg_cancel]

/-! ### Diagrams on one strand, placed after the wen -/

/-- A wen before a word of arrow ends forms no pair. -/
theorem strandExp_wen_cons_map_ofEnd (u : List (ℕ ⊕ ℕ)) :
    strandExp (Mark.wen :: u.map ofEnd) = 0 := by
  unfold strandExp
  rw [edgeExp_true, tailsWens_cons]
  change 0 + wenPairs (tailsWens (u.map ofEnd)) = 0
  rw [Nat.zero_add]
  refine wenPairs_eq_zero ?_
  rw [count_true_tailsWens]
  exact List.count_eq_zero.2 fun h => by
    obtain ⟨y, -, hy⟩ := List.mem_map.1 h
    exact ofEnd_ne_wen y hy

/-- A diagram on one strand placed after the wen is sent to its class. -/
theorem strandWenTerm_place (D : StrandDiagram 1) :
    strandWenTerm K (StrandDiagram.place wen ![End.tangle 0] D) = ArrowAlgebra.of K D := by
  have hv : (StrandDiagram.place wen ![End.tangle 0] D).Valid :=
    StrandDiagram.valid_place wen _ D (by decide) (by decide)
      fun i => ⟨(End.tangle 0, [Mark.wen], End.tangle 1), List.mem_cons_self, by
        rw [Subsingleton.elim i 0]
        rfl⟩
  have hw : (fun _ : Fin 1 => D.1 0) = D.1 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [place_wen] at hv ⊢
  rw [strandWenTerm_of_onStrand hv ⟨rfl, rfl, rfl, rfl, rfl⟩, strandExp_wen_cons_map_ofEnd,
    pow_zero, one_smul, arrows_cons_wen, arrows_map_ofEnd, hw]
  exact congrArg (ArrowAlgebra.of K) (dif_pos D.2)

end WenStrand

namespace ArrowSpace

/-- **Placing after the wen has a left inverse**: there is a linear map from the formal
combinations of arrow diagrams to the algebra of arrow diagrams on one strand that vanishes on
the relations of arrow diagrams on skeleta with wens and sends every combination of diagrams
on one strand, placed on the strand after the wen, to its class. The map leaves out the wens
of a diagram on one open strand and gives it the sign `-1` for every pair of an arrow tail and
a wen after it. -/
theorem exists_wenStrandPush (K : Type*) [Field K] :
    ∃ Φ : (Diagram Unit →₀ K) →ₗ[K] ArrowAlgebra K 1,
      (∀ r ∈ ArrowRel K false, Φ r = 0) ∧
      ∀ x : MonoidAlgebra K (StrandDiagram 1),
        Φ (Finsupp.mapDomain (StrandDiagram.place wen ![End.tangle 0]) x.coeff) =
          ArrowAlgebra.mk K 1 x := by
  refine ⟨WenStrand.strandWenLin K,
    fun r hr => WenStrand.strandWenLin_eq_zero_of_mem_arrowRel hr, fun x => ?_⟩
  refine MonoidAlgebra.induction_linear x ?_ ?_ ?_
  · change WenStrand.strandWenLin K (Finsupp.mapDomain _ 0) = _
    rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  · intro y z hy hz
    change WenStrand.strandWenLin K (Finsupp.mapDomain _ (y.coeff + z.coeff)) = _
    rw [Finsupp.mapDomain_add, map_add, map_add, hy, hz]
  · intro D r
    rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, WenStrand.strandWenLin_single,
      WenStrand.strandWenTerm_place]
    unfold ArrowAlgebra.of
    rw [← map_smul, MonoidAlgebra.smul_single', mul_one]

/-- **Placing arrow diagrams on one strand after the wen is one to one**: a linear map from the
algebra of arrow diagrams on one strand to the space of arrow diagrams on skeleta with wens
that sends the class of a combination of diagrams on one strand to the class of the combination
placed on the strand after the wen is injective. So the element of the algebra of arrow
diagrams on one strand that, placed after the wen, is a given arrow diagram on the skeleton of
the wen is unique. -/
theorem injective_of_place_wen (K : Type*) [Field K]
    (φ : ArrowAlgebra K 1 →ₗ[K] ArrowSpace.Raw K false)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram 1), φ (ArrowAlgebra.mk K 1 x) =
      ArrowSpace.mk K false (Finsupp.mapDomain
        (StrandDiagram.place wen ![End.tangle 0]) x.coeff)) :
    Function.Injective φ := by
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_wenStrandPush K
  have hle : ideal K false ≤ LinearMap.ker Φ := by
    rw [ideal_eq_span]
    exact Submodule.span_le.2 hΦ
  refine Function.LeftInverse.injective (g := (ideal K false).liftQ Φ hle) fun a => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  change (ideal K false).liftQ Φ hle (φ (ArrowAlgebra.mk K 1 x)) = ArrowAlgebra.mk K 1 x
  rw [hφ]
  exact hΦp x

/-- **The value on the wen is unique**: a family of maps has at most one value on the wen in
the completed algebra of arrow diagrams on one strand, since placing diagrams on one strand
after the wen is one to one. -/
theorem isWenValue_value_unique (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (W W' : GradedCompletion (ArrowAlgebra.degreePart K 1))
    (h : IsWenValue K Z W) (h' : IsWenValue K Z W') : W = W' := by
  obtain ⟨φ, hφ⟩ := exists_placeMap K false wen ![End.tangle 0] (by decide) (by decide)
    (by decide)
  refine GradedCompletion.ext fun m => ?_
  obtain ⟨x, hx1, hx2⟩ := h m
  obtain ⟨x', hx1', hx2'⟩ := h' m
  rw [← hx1, ← hx1']
  apply injective_of_place_wen K φ hφ
  rw [hφ, hφ, hx2, hx2']

/-- **Every family of maps has exactly one value on the wen**: the value of the family on the
wen is, degree by degree, the placing after the wen of an element of the algebra of arrow
diagrams on one strand, and placing is one to one. So `W = Z(wen)` is an element of the
completed algebra of arrow diagrams on one strand that `Z` determines. -/
theorem existsUnique_isWenValue (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m) :
    ∃! W : GradedCompletion (ArrowAlgebra.degreePart K 1), IsWenValue K Z W := by
  obtain ⟨W, hW⟩ := exists_isWenValue_of_family K Z
  exact ⟨W, hW, fun W' hW' => isWenValue_value_unique K Z W' W hW' hW⟩

end ArrowSpace

end WFoamB
