import Canon.Lemmas.WFoam.CappedWen
import Canon.Lemmas.WFoam.VertexPushWen
import Canon.Lemmas.WFoam.StrandMap.Reword
import Canon.Lemmas.WFoam.ArrowPlace
import Canon.WFoam.Expansion

/-!
# Arrow diagrams placed on parallel strands

Drawing an arrow diagram on `n` parallel strands, each of them open or capped, gives an element
of the space of arrow diagrams on foam skeleta (`WFoamB.ArrowSpace.placeMap`). This file shows
that no relation is added beside CP: for a linear map `L` on the algebra of arrow diagrams on `n`
strands which vanishes on the diagrams with a head at the top of a capped strand,
there is a linear map on the space of arrow diagrams whose value on a placed element is the
value of `L`. In particular the placing on open strands has a left inverse.

The map reads a valid diagram on `n` parallel strands as the diagram of its arrow ends, with
the sign `-1` for every pair of a wen and an arrow tail after it on the same strand.

## Main results

* `WFoamB.StrandsPush.StrandShape`: parallel strands, each open or capped.
* `WFoamB.ArrowSpace.exists_comp_placeMap`: extension of `L` to all arrow diagrams, and
  `WFoamB.ArrowSpace.exists_comp_placeMap_strands` for strands all open or all capped.
* `WFoamB.ArrowSpace.exists_leftInverse_placeMap_strands`, `injective_placeMap_strands`.
-/

namespace WFoamB

open Diagram ArrowSpace

namespace StrandsPush

open ArrowWord StrandDiagram VertexPush CappedStrand

variable {n : ℕ}

/-- Parallel strands, each open or capped: strand `j` runs from the tangle end `j` to the end
`top j`, different strands to different ends, and every cap is the end of a strand. -/
structure StrandShape (n : ℕ) where
  /-- The number of tangle ends. -/
  ends : ℕ
  /-- The number of caps. -/
  caps : ℕ
  /-- The end where a strand stops. -/
  top : Fin n → End
  top_injective : Function.Injective top
  exists_top : ∀ k < caps, ∃ j, top j = End.cap k

/-- The skeleton of parallel strands. -/
def StrandShape.skeleton (sh : StrandShape n) : Diagram Unit :=
  Diagram.mk sh.ends [] sh.caps
    ((List.finRange n).map fun j => (End.tangle j.1, [], sh.top j)) [] []

/-- The end where the strand `j` of `n` parallel strands stops. -/
def topEnd (capped : Bool) (n j : ℕ) : End :=
  if capped then End.cap j else End.tangle (n + j)

theorem topEnd_injective (capped : Bool) (n : ℕ) :
    Function.Injective fun j : Fin n => topEnd capped n j.1 := by
  intro i j e
  cases capped
  · exact Fin.ext (Nat.add_left_cancel (Sum.inl.inj e))
  · exact Fin.ext (Sum.inr.inj (Sum.inr.inj e))

/-- Parallel strands all open or all capped. -/
def parallel (capped : Bool) (n : ℕ) : StrandShape n where
  ends := (strands capped n).ends
  caps := (strands capped n).caps
  top j := topEnd capped n j.1
  top_injective := topEnd_injective capped n
  exists_top k hk := by
    cases capped
    · exact absurd hk (Nat.not_lt_zero k)
    · exact ⟨⟨k, hk⟩, rfl⟩

theorem skeleton_parallel (capped : Bool) (n : ℕ) :
    (parallel capped n).skeleton = strands capped n := by
  unfold StrandShape.skeleton parallel ArrowSpace.strands
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

variable {sh : StrandShape n} {d d' : Diagram Unit}

/-- The diagram `d` has the skeleton of parallel strands. -/
def IsStrands (sh : StrandShape n) (d : Diagram Unit) : Prop :=
  d.ends = sh.ends ∧ d.vertices = [] ∧ d.caps = sh.caps ∧
    d.loops = [] ∧ (d.strands.map fun s => (s.1, s.2.2)).Perm
      ((List.finRange n).map fun j => (End.tangle j.1, sh.top j))

instance (d : Diagram Unit) : Decidable (IsStrands sh d) := by
  unfold IsStrands
  infer_instance

/-- Every strand of such a diagram runs between the ends of one of the parallel strands. -/
theorem IsStrands.exists_of_mem (h : IsStrands sh d) {s : Strand} (hs : s ∈ d.strands) :
    ∃ j : Fin n, s.1 = End.tangle j.1 ∧ s.2.2 = sh.top j := by
  obtain ⟨j, -, hj⟩ := List.mem_map.1 (h.2.2.2.2.mem_iff.1 (List.mem_map_of_mem hs))
  exact ⟨j, (Prod.mk.inj hj).1.symm, (Prod.mk.inj hj).2.symm⟩

/-- Each of the parallel strands occurs. -/
theorem IsStrands.exists_strand (h : IsStrands sh d) (j : Fin n) :
    ∃ s ∈ d.strands, s.1 = End.tangle j.1 ∧ s.2.2 = sh.top j := by
  obtain ⟨s, hs, e⟩ := List.mem_map.1
    (h.2.2.2.2.mem_iff.2 (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩))
  exact ⟨s, hs, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

/-- The starts of the strands. -/
theorem IsStrands.starts_perm (h : IsStrands sh d) :
    (d.strands.map Prod.fst).Perm ((List.finRange n).map fun j => End.tangle j.1) := by
  have h1 := h.2.2.2.2.map Prod.fst
  rwa [List.map_map, List.map_map] at h1

/-- Different strands start at different ends. -/
theorem IsStrands.nodup_starts (h : IsStrands sh d) : (d.strands.map Prod.fst).Nodup :=
  h.starts_perm.nodup_iff.2 ((List.nodup_finRange n).map fun _ _ e => Fin.ext (Sum.inl.inj e))

/-- The word of the strand that starts at an end. -/
theorem IsStrands.wordFrom_fst (h : IsStrands sh d) {s : Strand} (hs : s ∈ d.strands) :
    wordFrom d s.1 = s.2.1 := by
  unfold wordFrom
  rw [strandFrom_eq_of_perm (List.Perm.refl _) hs fun t ht e =>
    List.inj_on_of_nodup_map h.nodup_starts ht hs e]

/-- All marks are marks of the parallel strands. -/
theorem IsStrands.marks_perm (h : IsStrands sh d) :
    d.marks.Perm ((List.finRange n).flatMap fun j => wordFrom d (End.tangle j.1)) := by
  have h1 : d.marks = (d.strands.map Prod.fst).flatMap (wordFrom d) := by
    rw [marks_eq_append, h.2.2.2.1, List.flatten_nil, List.append_nil, List.flatMap_map]
    unfold strandMarks
    rw [← List.flatMap_def]
    exact List.flatMap_congr fun s hs => (h.wordFrom_fst hs).symm
  rw [h1, ← List.flatMap_map (fun j : Fin n => End.tangle j.1) (wordFrom d)]
  exact List.Perm.flatMap_right _ h.starts_perm

/-- The arrow ends on each strand. -/
def strandArrows (n : ℕ) (d : Diagram Unit) : Fin n → List (ℕ ⊕ ℕ) :=
  fun j => arrows (wordFrom d (End.tangle j.1))

/-- The arrow ends of a valid diagram on parallel strands form a diagram on `n` strands. -/
theorem IsStrands.isValid (h : IsStrands sh d) (hd : d.Valid) :
    ArrowWord.degree (strandArrows n d) = d.chords.length ∧
      ArrowWord.IsValid (strandArrows n d) := by
  refine isValid_of_perm ?_
  have h2 := hd.2.filterMap toEnd?
  change (arrows _).Perm (arrows _) at h2
  rw [arrows_filter, arrows_passages] at h2
  have h3 : (arrows d.marks).Perm (ArrowWord.ends (strandArrows n d)) := by
    refine (h.marks_perm.filterMap toEnd?).trans (List.Perm.of_eq ?_)
    exact List.filterMap_flatMap
  exact h3.symm.trans h2

/-- The shape depends only on the ends of the edges and on the numbers of the other parts. -/
theorem isStrands_congr (he : d'.ends = d.ends) (hv : d'.vertices = d.vertices)
    (hc : d'.caps = d.caps) (hl : d'.loops = [] ↔ d.loops = [])
    (hs : (d'.strands.map fun s => (s.1, s.2.2)).Perm (d.strands.map fun s => (s.1, s.2.2))) :
    IsStrands sh d' ↔ IsStrands sh d := by
  unfold IsStrands
  rw [he, hv, hc, hl, hs.congr_left]

/-- Changing the words keeps the shape. -/
theorem isStrands_of_strands {g : Strand → Strand} (he : d'.ends = d.ends)
    (hv : d'.vertices = d.vertices) (hc : d'.caps = d.caps) (hl : d'.loops = [] ↔ d.loops = [])
    (hs : d'.strands = d.strands.map g) (hg : ∀ s, (g s).1 = s.1 ∧ (g s).2.2 = s.2.2) :
    IsStrands sh d' ↔ IsStrands sh d := by
  refine isStrands_congr he hv hc hl (List.Perm.of_eq ?_)
  rw [hs, List.map_map]
  exact List.map_congr_left fun s _ => Prod.ext (hg s).1 (hg s).2

/-- A map of the words keeps the shape. -/
theorem isStrands_mapWords (g : List Mark → List Mark) (d : Diagram Unit) :
    IsStrands sh (d.mapWords g) ↔ IsStrands sh d :=
  isStrands_of_strands (g := fun s => (s.1, g s.2.1, s.2.2)) rfl rfl rfl
    (List.map_eq_nil_iff (f := g)) rfl fun _ => ⟨rfl, rfl⟩

/-- Putting a mark next to an end keeps the shape. -/
theorem isStrands_insertAt (ε : End) (m : Mark) (d : Diagram Unit) :
    IsStrands sh (insertAt ε m d) ↔ IsStrands sh d :=
  isStrands_of_strands rfl rfl rfl Iff.rfl (ArrowFlow.strands_insertAt ε m d) fun s =>
    ⟨ArrowFlow.insS_fst ε m s, ArrowFlow.insS_snd ε m s⟩

/-- Removing a mark next to an end keeps the shape. -/
theorem isStrands_dropAt (ε : End) (d : Diagram Unit) :
    IsStrands sh (dropAt ε d) ↔ IsStrands sh d := by
  refine isStrands_of_strands (g := fun s => if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
    else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s) rfl rfl rfl Iff.rfl rfl
    fun s => ?_
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- Equal diagrams have the same shape. -/
theorem isStrands_of_same (h : Same d d') : IsStrands sh d' ↔ IsStrands sh d :=
  isStrands_congr h.1 h.2.1 h.2.2.1 (loops_eq_nil_iff_of_same h)
    (h.2.2.2.2.1.map fun s => (s.1, s.2.2))

/-- The sign of a diagram: `-1` for each pair of a wen and a tail after it on one strand. -/
def strandsSign (K : Type*) [Field K] (n : ℕ) (d : Diagram Unit) : K :=
  ∏ j : Fin n, (-1 : K) ^ capExp (wordFrom d (End.tangle j.1))

variable (K : Type*) [Field K] {M : Type*} [AddCommGroup M] [Module K M]
  (L : ArrowAlgebra K n →ₗ[K] M) (sh)

/-- The value of the extension of `L` on a diagram: a valid diagram on parallel strands is read
as the diagram of its arrow ends, with a sign; every other diagram goes to zero. -/
noncomputable def pushTerm (d : Diagram Unit) : M :=
  if d.Valid ∧ IsStrands sh d then
    strandsSign K n d • L (ArrowAlgebra.of K (ofWord (strandArrows n d)))
  else 0

/-- The extension of `L` to formal combinations of diagrams. -/
noncomputable def pushLin : (Diagram Unit →₀ K) →ₗ[K] M :=
  Finsupp.linearCombination K (pushTerm sh K L)

variable {sh} {K} {L}

theorem pushTerm_of_isStrands (hd : d.Valid) (h : IsStrands sh d) :
    pushTerm sh K L d = strandsSign K n d • L (ArrowAlgebra.of K (ofWord (strandArrows n d))) :=
  if_pos ⟨hd, h⟩

theorem pushTerm_of_not (h : ¬IsStrands sh d) : pushTerm sh K L d = 0 :=
  if_neg fun h' => h h'.2

theorem pushLin_single (d : Diagram Unit) (r : K) :
    pushLin sh K L (Finsupp.single d r) = r • pushTerm sh K L d :=
  Finsupp.linearCombination_single K r d

theorem pushLin_formalSum (ts : List (ℤ × Diagram Unit)) :
    pushLin sh K L (ArrowRel.formalSum K ts) =
      (ts.map fun t => (t.1 : K) • pushTerm sh K L t.2).sum := by
  unfold ArrowRel.formalSum
  rw [map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => pushLin_single t.2 _

/-- Two valid diagrams whose signs differ by `ε` and whose arrow ends agree. -/
theorem pushTerm_eq_smul_of_words (ε : K) (hd : d.Valid) (hd' : d'.Valid)
    (hC : IsStrands sh d' ↔ IsStrands sh d)
    (ha : IsStrands sh d → strandArrows n d' = strandArrows n d)
    (hs : IsStrands sh d → strandsSign K n d' = ε * strandsSign K n d) :
    pushTerm sh K L d' = ε • pushTerm sh K L d := by
  by_cases h : IsStrands sh d
  · rw [pushTerm_of_isStrands hd h, pushTerm_of_isStrands hd' (hC.2 h), ha h, hs h, mul_smul]
  · rw [pushTerm_of_not h, pushTerm_of_not fun h' => h (hC.1 h'), smul_zero]

/-- Equal diagrams have the same value. -/
theorem pushTerm_eq_of_same (hd : d.Valid) (hd' : d'.Valid) (h : Same d d') :
    pushTerm sh K L d = pushTerm sh K L d' := by
  have hw : IsStrands sh d → ∀ j : Fin n,
      wordFrom d' (End.tangle j.1) = wordFrom d (End.tangle j.1) := fun hC j => by
    obtain ⟨s, hs, hs1, -⟩ := hC.exists_strand j
    rw [← hs1, hC.wordFrom_fst hs,
      ((isStrands_of_same h).2 hC).wordFrom_fst (h.2.2.2.2.1.mem_iff.2 hs)]
  rw [pushTerm_eq_smul_of_words (1 : K) hd hd' (isStrands_of_same h)
    (fun hC => funext fun j => congrArg arrows (hw hC j))
    (fun hC => by
      rw [one_mul]
      exact Finset.prod_congr rfl fun j _ => by rw [hw hC j]), one_smul]

/-- The words of a diagram whose words are mapped. -/
theorem wordFrom_mapWords {g : List Mark → List Mark} (hg : g [] = []) (d : Diagram Unit)
    (ε : End) : wordFrom (d.mapWords g) ε = g (wordFrom d ε) :=
  wordFrom_of_strands g hg rfl ε

/-- The words of a diagram whose marks are replaced by words. -/
theorem wordFrom_bindMarks (f : Mark → List Mark) (d : Diagram Unit) (ε : End) :
    wordFrom (d.bindMarks f) ε = (wordFrom d ε).flatMap f :=
  wordFrom_of_strands (fun w => w.flatMap f) rfl rfl ε

/-- Renumbering the arrows does not change the value. -/
theorem pushTerm_mapMarks (hd : d.Valid) (σ : ℕ → ℕ) (hd' : (d.mapMarks (Mark.map σ)).Valid) :
    pushTerm sh K L (d.mapMarks (Mark.map σ)) = pushTerm sh K L d := by
  have hC : IsStrands sh (d.mapMarks (Mark.map σ)) ↔ IsStrands sh d :=
    isStrands_mapWords (List.map (Mark.map σ)) d
  by_cases h : IsStrands sh d
  · have hw : ∀ ε, wordFrom (d.mapMarks (Mark.map σ)) ε = (wordFrom d ε).map (Mark.map σ) :=
      wordFrom_of_strands (List.map (Mark.map σ)) rfl rfl
    rw [pushTerm_of_isStrands hd h, pushTerm_of_isStrands hd' (hC.2 h)]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [hw]
      unfold capExp
      rw [tailsWens_map]
    · refine congrArg L (of_eq_of_rename _ _ σ ?_).symm
      rw [ofWord_val ((hC.2 h).isValid hd').2, ofWord_val (h.isValid hd).2]
      funext j
      exact (congrArg arrows (hw _)).trans (arrows_map σ _)
  · rw [pushTerm_of_not h, pushTerm_of_not fun h' => h (hC.1 h')]

/-! ### TC, 4T, RI -/

/-- The value of a diagram in which an arrow end is moved. -/
theorem pushTerm_reattach (hd : d.Valid) (h : IsStrands sh d) {x x' : ℕ ⊕ ℕ} (hne : x ≠ x')
    (hx : ofEnd x ∈ d.marks) (hx' : ofEnd x' ∈ d.marks) (β : Bool) :
    pushTerm sh K L (ArrowRel.reattach d (ofEnd x) (ofEnd x') β) =
      strandsSign K n (ArrowRel.reattach d (ofEnd x) (ofEnd x') β) •
        L (ArrowAlgebra.of K ((ofWord (strandArrows n d)).reattach x x' β)) := by
  have hval := ArrowFlow.valid_reattach hd (fun h' => hne (ofEnd_injective h')) (ofEnd_ne_wen x)
    (ofEnd_ne_wen x') hx hx' β
  rw [pushTerm_of_isStrands hval ((isStrands_mapWords _ d).2 h)]
  congr 3
  unfold StrandDiagram.reattach
  rw [ofWord_val (h.isValid hd).2]
  congr 1
  funext j
  unfold strandArrows
  rw [ArrowFlow.reattach_eq, wordFrom_bindMarks, arrows_flatMap_reF]
  rfl

theorem pushTerm_reattach_of_not (hC : ¬IsStrands sh d) (m m' : Mark) (β : Bool) :
    pushTerm sh K L (ArrowRel.reattach d m m' β) = 0 :=
  pushTerm_of_not fun h' => hC ((isStrands_mapWords _ d).1 h')

/-- Moving a head does not change the sign. -/
theorem strandsSign_reattach_under (a : ℕ) (m' : Mark) (β : Bool) (d : Diagram Unit) :
    strandsSign K n (ArrowRel.reattach d (Mark.under a) m' β) = strandsSign K n d := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ArrowFlow.reattach_eq, wordFrom_bindMarks]
  unfold capExp
  rw [tailsWens_flatMap_reF_under]

/-- The two sides of TC have the same sign. -/
theorem strandsSign_reattach_congr {m m' : Mark}
    (h : tailWen m ++ tailWen m' = tailWen m' ++ tailWen m) (d : Diagram Unit) :
    strandsSign K n (ArrowRel.reattach d m m' false) =
      strandsSign K n (ArrowRel.reattach d m m' true) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ArrowFlow.reattach_eq, ArrowFlow.reattach_eq, wordFrom_bindMarks, wordFrom_bindMarks]
  unfold capExp
  rw [tailsWens_flatMap_reF h]

theorem pushLin_tc (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    pushLin sh K L (ArrowRel.formalSum K (ArrowRel.tcTerms d i j)) = 0 := by
  rw [pushLin_formalSum]
  unfold ArrowRel.tcTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, add_zero]
  by_cases hC : IsStrands sh d
  · have hdeg : (ofWord (strandArrows n d)).degree = d.chords.length := by
      unfold StrandDiagram.degree
      rw [ofWord_val (hC.isValid hd).2]
      exact (hC.isValid hd).1
    have h1 := pushTerm_reattach (K := K) (L := L) hd hC (x := Sum.inl i) (x' := Sum.inl j)
      (fun h' => hij (Sum.inl.inj h')) (ArrowFlow.over_mem_marks hd hi)
      (ArrowFlow.over_mem_marks hd hj)
    have h2 : pushTerm sh K L (ArrowRel.reattach d (Mark.over i) (Mark.over j) true) = _ :=
      h1 true
    have h3 : pushTerm sh K L (ArrowRel.reattach d (Mark.over i) (Mark.over j) false) = _ :=
      h1 false
    rw [h2, h3]
    change strandsSign K n (ArrowRel.reattach d (Mark.over i) (Mark.over j) true) • _ +
      -(strandsSign K n (ArrowRel.reattach d (Mark.over i) (Mark.over j) false) • _) = (0 : M)
    rw [strandsSign_reattach_congr (m := Mark.over i) (m' := Mark.over j) rfl, ← sub_eq_add_neg,
      ← smul_sub, ← map_sub, of_reattach_tc _ (by rw [hdeg]; exact hi) (by rw [hdeg]; exact hj)
        hij, map_zero, smul_zero]
  · rw [pushTerm_reattach_of_not hC, pushTerm_reattach_of_not hC, neg_zero, add_zero]

theorem pushLin_ri (hd : d.Valid) {i : ℕ} (hi : i < d.chords.length) :
    pushLin sh K L (ArrowRel.formalSum K (ArrowRel.riTerms d i)) = 0 := by
  rw [pushLin_formalSum]
  unfold ArrowRel.riTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, add_zero]
  by_cases hC : IsStrands sh d
  · have hdeg : (ofWord (strandArrows n d)).degree = d.chords.length := by
      unfold StrandDiagram.degree
      rw [ofWord_val (hC.isValid hd).2]
      exact (hC.isValid hd).1
    have h1 := pushTerm_reattach (K := K) (L := L) hd hC (x := Sum.inr i) (x' := Sum.inl i)
      Sum.inr_ne_inl (ArrowFlow.under_mem_marks hd hi) (ArrowFlow.over_mem_marks hd hi)
    have h2 : pushTerm sh K L (ArrowRel.reattach d (Mark.under i) (Mark.over i) true) = _ :=
      h1 true
    have h3 : pushTerm sh K L (ArrowRel.reattach d (Mark.under i) (Mark.over i) false) = _ :=
      h1 false
    rw [h2, h3]
    change strandsSign K n (ArrowRel.reattach d (Mark.under i) _ true) • _ +
      -(strandsSign K n (ArrowRel.reattach d (Mark.under i) _ false) • _) = (0 : M)
    rw [strandsSign_reattach_under, strandsSign_reattach_under, ← sub_eq_add_neg,
      ← smul_sub, ← map_sub, of_reattach_ri _ (by rw [hdeg]; exact hi), map_zero, smul_zero]
  · rw [pushTerm_reattach_of_not hC, pushTerm_reattach_of_not hC, neg_zero, add_zero]

theorem pushLin_fourT (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    pushLin sh K L (ArrowRel.formalSum K (ArrowRel.fourTTerms d i j)) = 0 := by
  rw [pushLin_formalSum]
  unfold ArrowRel.fourTTerms
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul, add_zero]
  by_cases hC : IsStrands sh d
  · have hdeg : (ofWord (strandArrows n d)).degree = d.chords.length := by
      unfold StrandDiagram.degree
      rw [ofWord_val (hC.isValid hd).2]
      exact (hC.isValid hd).1
    have h1 := pushTerm_reattach (K := K) (L := L) hd hC (x := Sum.inr i) (x' := Sum.inl j)
      Sum.inr_ne_inl (ArrowFlow.under_mem_marks hd hi) (ArrowFlow.over_mem_marks hd hj)
    have h1' := pushTerm_reattach (K := K) (L := L) hd hC (x := Sum.inr i) (x' := Sum.inr j)
      (fun h' => hij (Sum.inr.inj h')) (ArrowFlow.under_mem_marks hd hi)
      (ArrowFlow.under_mem_marks hd hj)
    have h2 : pushTerm sh K L (ArrowRel.reattach d (Mark.under i) (Mark.over j) true) = _ :=
      h1 true
    have h3 : pushTerm sh K L (ArrowRel.reattach d (Mark.under i) (Mark.over j) false) = _ :=
      h1 false
    have h4 : pushTerm sh K L (ArrowRel.reattach d (Mark.under i) (Mark.under j) true) = _ :=
      h1' true
    have h5 : pushTerm sh K L (ArrowRel.reattach d (Mark.under i) (Mark.under j) false) = _ :=
      h1' false
    have hu : ∀ m' β, strandsSign K n (ArrowRel.reattach d (ofEnd (Sum.inr i)) m' β) =
        strandsSign K n d := fun m' β => strandsSign_reattach_under i m' β d
    have e : ∀ p q r s : M, p + (-q + (r + -s)) = p - q + (r - s) := by
      intros
      abel
    rw [h2, h3, h4, h5, hu, hu, hu, hu, e, ← smul_sub, ← smul_sub, ← smul_add, ← map_sub,
      ← map_sub, ← map_add,
      of_reattach_fourT _ (by rw [hdeg]; exact hi) (by rw [hdeg]; exact hj) hij, map_zero,
      smul_zero]
  · rw [pushTerm_reattach_of_not hC, pushTerm_reattach_of_not hC,
      pushTerm_reattach_of_not hC, pushTerm_reattach_of_not hC]
    simp

/-! ### VI and CP -/

theorem pushTerm_of_vertices_ne (h : d.vertices ≠ []) : pushTerm sh K L d = 0 :=
  pushTerm_of_not fun hC => h hC.2.1

theorem pushLin_vi {v : ℕ} (hv : v < d.vertices.length) (m : Mark) :
    pushLin sh K L (ArrowRel.formalSum K (ArrowRel.viTerms d v m)) = 0 := by
  rw [pushLin_formalSum]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
  rw [pushTerm_of_vertices_ne, smul_zero]
  intro h0
  have h1 : d.vertices = [] := h0
  rw [h1] at hv
  exact absurd hv (Nat.not_lt_zero v)

variable (hL : ∀ D : StrandDiagram n,
  (∃ (j : Fin n) (k : ℕ) (u : List (ℕ ⊕ ℕ)) (a : ℕ), sh.top j = End.cap k ∧
    D.1 j = u ++ [Sum.inr a]) → L (ArrowAlgebra.of K D) = 0)

include hL in
theorem pushLin_cp {k : ℕ} (hk : k < d.caps) (i : ℕ) :
    pushLin sh K L (Finsupp.single (ArrowRel.cpTerm d k i) 1) = 0 := by
  rw [pushLin_single, one_smul]
  by_cases hC : (ArrowRel.cpTerm d k i).Valid ∧ IsStrands sh (ArrowRel.cpTerm d k i)
  · obtain ⟨hval, hcap⟩ := hC
    have hd0 := (isStrands_insertAt _ _ _).1 hcap
    obtain ⟨j, hj⟩ := sh.exists_top k (hd0.2.2.1 ▸ hk)
    obtain ⟨s, hs, hs1, hs2⟩ := hd0.exists_strand j
    have hs2' : s.2.2 = End.cap k := hs2.trans hj
    have hne : s.1 ≠ End.cap k := by rw [hs1]; intro e; cases e
    have hmem : (s.1, s.2.1 ++ [Mark.under i], s.2.2) ∈ (ArrowRel.cpTerm d k i).strands :=
      List.mem_map.2 ⟨s, hs, by rw [if_neg hne, if_pos hs2']⟩
    have hw : wordFrom (ArrowRel.cpTerm d k i) (End.tangle j.1) =
        s.2.1 ++ [ofEnd (Sum.inr i)] := by
      rw [← hs1]
      exact hcap.wordFrom_fst hmem
    rw [pushTerm_of_isStrands hval hcap, hL _ ⟨j, k, arrows s.2.1, i, hj, ?_⟩, smul_zero]
    rw [ofWord_val (hcap.isValid hval).2]
    exact (congrArg arrows hw).trans (arrows_concat _ _)
  · unfold pushTerm
    rw [if_neg hC]

omit hL

/-! ### The relations of wens -/

/-- A map of the words that keeps the arrow ends multiplies the value by the change of sign. -/
theorem pushTerm_mapWords (ε : K) {g : List Mark → List Mark} (hg : g [] = []) (hd : d.Valid)
    (hf : ∀ w, (g w).filter (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen)
    (hs : IsStrands sh d → ∏ j : Fin n, (-1 : K) ^ capExp (g (wordFrom d (End.tangle j.1))) =
      ε * strandsSign K n d) :
    pushTerm sh K L (d.mapWords g) = ε • pushTerm sh K L d :=
  pushTerm_eq_smul_of_words ε hd ((valid_mapWords_iff hf).2 hd) (isStrands_mapWords g d)
    (fun _ => funext fun j => by
      unfold strandArrows
      rw [wordFrom_mapWords hg, arrows_of_filter hf])
    (fun h => by
      rw [← hs h]
      exact Finset.prod_congr rfl fun j _ => by rw [wordFrom_mapWords hg])

theorem pushTerm_swapAdj_under (hd : d.Valid) (c : ℕ) :
    pushTerm sh K L (d.mapWords (swapAdj Mark.wen (Mark.under c))) =
      pushTerm sh K L d := by
  rw [pushTerm_mapWords (1 : K) rfl hd (filter_swapAdj_wen _) fun _ => ?_, one_smul]
  rw [one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold capExp
  rw [tailsWens_swapAdj_under]

theorem pushTerm_dropWens (hd : d.Valid) :
    pushTerm sh K L (d.mapWords dropWens) = pushTerm sh K L d := by
  rw [pushTerm_mapWords (1 : K) rfl hd filter_dropWens fun _ => ?_, one_smul]
  rw [one_mul]
  exact Finset.prod_congr rfl fun j _ =>
    neg_one_pow_eq_of_even_add (even_edgeExp_dropWens true _).2

/-- An arrow end lies on one strand. -/
theorem IsStrands.eq_of_over_mem (h : IsStrands sh d) (hd : d.Valid) {c : ℕ} {i j : Fin n}
    (hi : Mark.over c ∈ wordFrom d (End.tangle i.1))
    (hj : Mark.over c ∈ wordFrom d (End.tangle j.1)) : i = j := by
  have hn := (List.nodup_flatMap.1 (h.isValid hd).2.nodup).2
  by_contra hne
  have hm : ∀ k : Fin n, Mark.over c ∈ wordFrom d (End.tangle k.1) →
      Sum.inl c ∈ strandArrows n d k := fun k hk =>
    List.mem_filterMap.2 ⟨_, hk, rfl⟩
  have : Std.Symm (Function.onFun List.Disjoint (strandArrows n d)) :=
    ⟨fun _ _ h' => List.Disjoint.symm h'⟩
  exact hn.forall (List.mem_finRange i) (List.mem_finRange j) hne (hm i hi) (hm j hj)

theorem pushTerm_swapAdj_over (hd : d.Valid) {c : ℕ} (hb : Before Mark.wen (Mark.over c) d) :
    pushTerm sh K L (d.mapWords (swapAdj Mark.wen (Mark.over c))) =
      -pushTerm sh K L d := by
  rw [pushTerm_mapWords (-1 : K) rfl hd (filter_swapAdj_wen _) fun h => ?_, neg_one_smul]
  obtain ⟨u, hu, hinf⟩ := hb
  have hu' : u ∈ d.strands.map (fun s => s.2.1) := by
    unfold Diagram.words at hu
    rwa [h.2.2.2.1, List.append_nil] at hu
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu'
  obtain ⟨j₀, hj1, -⟩ := h.exists_of_mem hs
  rw [← h.wordFrom_fst hs, hj1] at hinf
  unfold strandsSign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), ← mul_assoc]
  have hexp := fun w : List Mark => (edgeExp_swapAdj_over true c w).2
  congr 1
  · refine neg_one_pow_eq_neg_of_odd_add (R := K) ?_
    have e := hexp (wordFrom d (End.tangle j₀.1))
    rw [if_pos hinf] at e
    unfold capExp
    rw [Nat.odd_iff]
    omega
  · refine Finset.prod_congr rfl fun j hj => ?_
    have e := hexp (wordFrom d (End.tangle j.1))
    rw [if_neg fun hinf' => Finset.ne_of_mem_erase hj (h.eq_of_over_mem hd (c := c)
      (hinf'.subset (by simp)) (hinf.subset (by simp)))] at e
    unfold capExp
    rw [e, Nat.add_zero]

/-- A wen next to a cap removed. -/
theorem pushTerm_dropAt_cap (hd : d.Valid) {k : ℕ}
    (hn : NextTo Mark.wen (End.cap k) d) (hd' : (dropAt (End.cap k) d).Valid) :
    pushTerm sh K L (dropAt (End.cap k) d) = pushTerm sh K L d := by
  have hC := isStrands_dropAt (sh := sh) (End.cap k) d
  have key : IsStrands sh d → ∀ j : Fin n,
      arrows (wordFrom (dropAt (End.cap k) d) (End.tangle j.1)) =
          arrows (wordFrom d (End.tangle j.1)) ∧
        capExp (wordFrom (dropAt (End.cap k) d) (End.tangle j.1)) =
          capExp (wordFrom d (End.tangle j.1)) := by
    intro h j
    obtain ⟨s, hs, hs1, hs2⟩ := h.exists_strand j
    have hne : s.1 ≠ End.cap k := by rw [hs1]; intro e; cases e
    by_cases hjk : s.2.2 = End.cap k
    · have hmem : (s.1, s.2.1.dropLast, s.2.2) ∈ (dropAt (End.cap k) d).strands :=
        List.mem_map.2 ⟨s, hs, by rw [if_neg hne, if_pos hjk]⟩
      rw [← hs1, (hC.2 h).wordFrom_fst hmem, h.wordFrom_fst hs]
      have hlast : s.2.1.getLast? = some Mark.wen := by
        obtain ⟨t, ht, h1⟩ := hn
        obtain ⟨i, hi1, hi2⟩ := h.exists_of_mem ht
        rcases h1 with ⟨e, -⟩ | ⟨e2, e⟩
        · rw [hi1] at e
          cases e
        · obtain rfl : i = j :=
            sh.top_injective ((hi2.symm.trans e2).trans (hjk.symm.trans hs2))
          rwa [List.inj_on_of_nodup_map h.nodup_starts hs ht (hs1.trans hi1.symm)]
      have hl : s.2.1.dropLast ++ [Mark.wen] = s.2.1 :=
        List.dropLast_append_getLast? _ hlast
      refine ⟨?_, ?_⟩
      · conv_rhs => rw [← hl, arrows_append]
        exact (List.append_nil _).symm
      · conv_rhs => rw [← hl, capExp_concat_wen]
    · have hmem : s ∈ (dropAt (End.cap k) d).strands :=
        List.mem_map.2 ⟨s, hs, by rw [if_neg hne, if_neg hjk]⟩
      rw [← hs1, (hC.2 h).wordFrom_fst hmem, h.wordFrom_fst hs]
      exact ⟨rfl, rfl⟩
  rw [pushTerm_eq_smul_of_words (1 : K) hd hd' hC
    (fun h => funext fun j => (key h j).1)
    (fun h => by
      rw [one_mul]
      exact Finset.prod_congr rfl fun j _ => by rw [(key h j).2]), one_smul]

include hL in
/-- The extension kills all relations of arrow diagrams on foam skeleta. -/
theorem pushLin_eq_zero_of_mem_arrowRel (o : Bool) {r : Diagram Unit →₀ K}
    (hr : r ∈ ArrowRel K o) : pushLin sh K L r = 0 := by
  refine ArrowSpace.forall_mem_arrowRel K o (P := fun r => pushLin sh K L r = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr
  · intro d d' hd hd' h
    rw [map_sub, pushLin_single, pushLin_single, pushTerm_eq_of_same hd hd' h, sub_self]
  · intro d σ hd hd'
    rw [map_sub, pushLin_single, pushLin_single, pushTerm_mapMarks hd σ hd', sub_self]
  · exact fun d a b hd ha hb hab => pushLin_tc hd ha hb hab
  · exact fun d a b hd ha hb hab => pushLin_fourT hd ha hb hab
  · exact fun d a hd ha => pushLin_ri hd ha
  · exact fun d v m _ hv _ _ => pushLin_vi hv m
  · exact fun d k a _ hk _ => pushLin_cp hL hk a
  · intro _ d c hd _ _
    rw [map_sub, pushLin_single, pushLin_single, pushTerm_swapAdj_under hd c, sub_self]
  · intro _ d hd _
    rw [map_sub, pushLin_single, pushLin_single, pushTerm_dropWens hd, sub_self]
  · intro _ d k hd _ hn hd'
    rw [map_sub, pushLin_single, pushLin_single, pushTerm_dropAt_cap hd hn hd', sub_self]
  · intro _ d v _ hv _ _ _ _
    have h0 : d.vertices ≠ [] := fun h => by
      rw [h] at hv
      exact absurd hv (Nat.not_lt_zero v)
    have h1 : d.vertices.modify v not ≠ [] := fun h => by
      have hlen := List.length_modify not d.vertices v
      rw [h] at hlen
      exact h0 (List.length_eq_zero_iff.1 hlen.symm)
    have e1 : pushTerm sh K L ((dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) d))).setVertices (d.vertices.modify v not)) = 0 :=
      pushTerm_of_vertices_ne h1
    rw [map_sub, pushLin_single, pushLin_single, pushTerm_of_vertices_ne h0, e1, sub_self]
  · intro _ d c hd _ hb
    rw [map_add, pushLin_single, pushLin_single, pushTerm_swapAdj_over hd hb, one_smul,
      one_smul, add_neg_cancel]

omit hL

/-! ### Placed diagrams -/

/-- The word drawn on the strand `j`. -/
def placedWord {k : ℕ} (f : Fin k → Fin n) (D : StrandDiagram k) (j : Fin n) : List Mark :=
  ((collect f j).flatMap D.1).map ofEnd

variable {k : ℕ} (f : Fin k ↪ Fin n) (D : StrandDiagram k)

/-- The strands of a diagram placed on parallel strands. -/
theorem strands_place :
    (StrandDiagram.place sh.skeleton (fun i => End.tangle (f i).1) D).strands =
      (List.finRange n).map fun j => (End.tangle j.1, placedWord f D j, sh.top j) := by
  unfold StrandDiagram.place StrandShape.skeleton
  simp only [Diagram.setStrands, Diagram.setChords, Diagram.strands_mk, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp, List.nil_append, placedWord, List.map_flatMap]
  congr 2
  refine congrArg (List.flatMap _) (List.filter_congr fun i _ => ?_)
  refine decide_eq_decide.2 ⟨fun e => Fin.ext (Sum.inl.inj e), fun e => ?_⟩
  rw [e]

/-- A placed diagram has the shape of parallel strands and no wens. -/
theorem isStrands_place :
    IsStrands sh (StrandDiagram.place sh.skeleton (fun i => End.tangle (f i).1) D) := by
  refine ⟨rfl, rfl, rfl, rfl, List.Perm.of_eq ?_⟩
  rw [strands_place, List.map_map]
  rfl

theorem wordFrom_place (j : Fin n) :
    wordFrom (StrandDiagram.place sh.skeleton (fun i => End.tangle (f i).1) D)
      (End.tangle j.1) = placedWord f D j := by
  refine (isStrands_place (sh := sh) f D).wordFrom_fst
    (s := (End.tangle j.1, placedWord f D j, sh.top j)) ?_
  rw [strands_place]
  exact List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩

/-- The skeleton of parallel strands carries no arrow end. -/
theorem bare_skeleton : ∀ x ∈ sh.skeleton.marks, x = Mark.wen := by
  intro x hx
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
  rcases List.mem_append.1 hl with h | h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hs
    exact absurd hxl List.not_mem_nil
  · exact absurd h List.not_mem_nil

/-- Every strand starts at its tangle end. -/
theorem skeleton_start (i : Fin k) :
    ∃ t ∈ sh.skeleton.strands, t.1 = End.tangle (f i).1 :=
  ⟨_, List.mem_map.2 ⟨f i, List.mem_finRange _, rfl⟩, rfl⟩

/-- The value on a placed diagram. -/
theorem pushTerm_place (hsk : sh.skeleton.Valid) :
    pushTerm sh K L (StrandDiagram.place sh.skeleton (fun i => End.tangle (f i).1) D) =
      L (ArrowAlgebra.placeHom K f f.injective (ArrowAlgebra.of K D)) := by
  have hv := StrandDiagram.valid_place sh.skeleton (fun i => End.tangle (f i).1) D
    hsk bare_skeleton (skeleton_start f)
  rw [pushTerm_of_isStrands hv (isStrands_place f D)]
  have h1 : strandsSign K n
      (StrandDiagram.place sh.skeleton (fun i => End.tangle (f i).1) D) = 1 :=
    Finset.prod_eq_one fun j _ => by
      rw [wordFrom_place, placedWord, capExp_map_ofEnd, pow_zero]
  rw [h1, one_smul, ArrowAlgebra.placeHom_of]
  unfold StrandDiagram.reword
  congr 3
  funext j
  unfold strandArrows
  rw [wordFrom_place, placedWord, arrows_map_ofEnd]

end StrandsPush

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool) {n : ℕ}

variable (n) in
/-- Arrow diagrams on `n` strands drawn on `n` parallel strands, open or capped, strand `j` on
strand `j`. -/
noncomputable def strandsPlace (capped : Bool) : ArrowAlgebra K n →ₗ[K] Raw K o :=
  placeMap K o (strands capped n) (fun i : Fin n => End.tangle i) (valid_strands capped n)
    (bare_strands capped n) (strands_start capped (Function.Embedding.refl (Fin n)))

theorem strandsPlace_of (capped : Bool) (D : StrandDiagram n) :
    strandsPlace K o n capped (ArrowAlgebra.of K D) =
      of K o (StrandDiagram.place (strands capped n) (fun i : Fin n => End.tangle i) D) := by
  change mk K o (Finsupp.mapDomain _ (MonoidAlgebra.single D (1 : K)).coeff) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
  rfl

open StrandsPush in
/-- **Placing on parallel strands adds no relation beside CP**: a linear map `L` on the algebra
of arrow diagrams on `n` strands which vanishes on the diagrams with a head at the top of a
capped strand extends to the space of arrow diagrams, with the value `L` of an element at its
placing on the strands. -/
theorem exists_comp_placeMap (sh : StrandShape n) (hv : sh.skeleton.Valid) {M : Type*}
    [AddCommGroup M] [Module K M] (L : ArrowAlgebra K n →ₗ[K] M)
    (hL : ∀ D : StrandDiagram n, (∃ (j : Fin n) (k : ℕ) (u : List (ℕ ⊕ ℕ)) (a : ℕ),
      sh.top j = End.cap k ∧ D.1 j = u ++ [Sum.inr a]) → L (ArrowAlgebra.of K D) = 0) :
    ∃ Φ : Raw K o →ₗ[K] M, ∀ (k : ℕ) (f : Fin k ↪ Fin n) (x : ArrowAlgebra K k),
      Φ (placeMap K o sh.skeleton (fun i => End.tangle (f i)) hv bare_skeleton
        (skeleton_start f) x) = L (ArrowAlgebra.placeHom K f f.injective x) := by
  have hle : ideal K o ≤ LinearMap.ker (pushLin sh K L) := by
    rw [ideal_eq_span]
    exact Submodule.span_le.2 fun r hr => pushLin_eq_zero_of_mem_arrowRel hL o hr
  refine ⟨(ideal K o).liftQ (pushLin sh K L) hle, fun k f x => ?_⟩
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    rw [map_smul, map_smul, map_smul, map_smul]
    congr 1
    change pushLin sh K L (Finsupp.mapDomain _ (MonoidAlgebra.single D (1 : K)).coeff) = _
    rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, pushLin_single, one_smul]
    exact pushTerm_place f D hv

open StrandsPush in
/-- The extension of a linear map for parallel strands all open or all capped. -/
theorem exists_comp_placeMap_strands (capped : Bool) {M : Type*} [AddCommGroup M] [Module K M]
    (L : ArrowAlgebra K n →ₗ[K] M)
    (hL : capped = true → ∀ D : StrandDiagram n,
      (∃ (j : Fin n) (u : List (ℕ ⊕ ℕ)) (a : ℕ), D.1 j = u ++ [Sum.inr a]) →
        L (ArrowAlgebra.of K D) = 0) :
    ∃ Φ : Raw K o →ₗ[K] M, ∀ (k : ℕ) (f : Fin k ↪ Fin n) (x : ArrowAlgebra K k),
      Φ (placeMap K o (strands capped n) (fun i => End.tangle (f i)) (valid_strands capped n)
        (bare_strands capped n) (strands_start capped f) x) =
          L (ArrowAlgebra.placeHom K f f.injective x) := by
  have hv : (parallel capped n).skeleton.Valid := by
    rw [skeleton_parallel]
    exact valid_strands capped n
  obtain ⟨Φ, hΦ⟩ := exists_comp_placeMap K o (parallel capped n) hv L (by
    rintro D ⟨j, k, u, a, hj, e⟩
    cases capped
    · cases hj
    · exact hL rfl D ⟨j, u, a, e⟩)
  refine ⟨Φ, fun k f x => ?_⟩
  have h : ∀ (s : Diagram Unit) (hs : s = (parallel capped n).skeleton) (hv' : s.Valid)
      (hb : ∀ x ∈ s.marks, x = Mark.wen) (he : ∀ i, ∃ t ∈ s.strands, t.1 = End.tangle (f i).1),
      Φ (placeMap K o s (fun i => End.tangle (f i)) hv' hb he x) =
        L (ArrowAlgebra.placeHom K f f.injective x) := by
    intro s hs hv' hb he
    subst hs
    exact hΦ k f x
  exact h _ (skeleton_parallel capped n).symm _ _ _

/-- **Placing on open parallel strands has a left inverse.** -/
theorem exists_leftInverse_placeMap_strands :
    ∃ Φ : Raw K o →ₗ[K] ArrowAlgebra K n,
      (∀ (k : ℕ) (f : Fin k ↪ Fin n) (x : ArrowAlgebra K k),
        Φ (placeMap K o (strands false n) (fun i => End.tangle (f i)) (valid_strands false n)
          (bare_strands false n) (strands_start false f) x) =
            ArrowAlgebra.placeHom K f f.injective x) ∧
      ∀ x, Φ (strandsPlace K o n false x) = x := by
  obtain ⟨Φ, hΦ⟩ := exists_comp_placeMap_strands K o false (LinearMap.id (R := K)
    (M := ArrowAlgebra K n)) fun h => absurd h (by decide)
  exact ⟨Φ, hΦ, fun x =>
    (hΦ n (Function.Embedding.refl _) x).trans
      (ArrowAlgebra.placeHom_id (Function.Embedding.refl (Fin n)).injective x)⟩

/-- Placing on open parallel strands, each strand once, is one to one. -/
theorem injective_placeMap_strands : Function.Injective (strandsPlace K o n false) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_leftInverse_placeMap_strands K o (n := n)
  exact Function.LeftInverse.injective (g := Φ) hΦ

end ArrowSpace

end WFoamB
