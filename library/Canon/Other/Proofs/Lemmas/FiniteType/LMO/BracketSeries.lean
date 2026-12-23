import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BlockSplice
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.VertexBound

/-!
# Series of chord diagrams with brackets of neighbours

The series all of whose parts are sums with at least `v` brackets of neighbours are multiplied by
adding `v`, moved strands keep them, and `ι_n` of such a series glued into circles is zero once
`2n < v`. A commutator of two horizontal chords has one bracket.

## Main definitions

* `Canon.FiniteType.bracketPart`, `Canon.FiniteType.bracketSeries`.

## Main results

* `Canon.FiniteType.mul_mem_bracketSeries`.
* `Canon.FiniteType.LMO.iotaSeries_glue_eq_zero`.
* `Canon.FiniteType.horizontalChord_commutator_mem_bracketPart`.
-/

noncomputable section

namespace Canon.FiniteType

open ChordWord BracketWord

variable {R : Type*} [CommRing R] {m m' v v' d : ℕ}

/-- Moving strands keeps the number of brackets. -/
theorem extendStrands_mem_bracketSpan (ι : Fin m ↪ Fin m')
    {x : FramedChordSpace R (Skeleton.strands m) d}
    (hx : x ∈ bracketSpan R (Skeleton.strands m) v d) :
    FramedChordSpace.extendStrands ι x ∈ bracketSpan R (Skeleton.strands m') v d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    let L' : (Skeleton.strands m').Component → List (Fin d ⊕ Fin v × Fin d × Fin d) :=
      extendWord ι L
    have hexp : ∀ s : Fin v → Bool, (fun c => expand s (L' c)) =
        extendWord ι fun c => expand s (L c) := fun s => funext fun c => by
      rcases c with c | c
      · exact c.elim0
      by_cases h : ∃ a, ι a = c
      · obtain ⟨a, rfl⟩ := h
        simp [L', extendWord, ι.injective.extend_apply]
      · simp [L', extendWord, Function.extend_apply' _ _ _ h, expand]
    have hcount : ∀ {α : Type} [DecidableEq α] (w : (Skeleton.strands m).Component → List α)
        (a : α), ∑ c, (extendWord ι w c).count a = ∑ c, (w c).count a := by
      intro α _ w a
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))
        fun k _ hk => ?_).symm.trans (by simp [extendWord, ι.injective.extend_apply])
      have : ¬∃ s, ι s = k := fun ⟨s, hs⟩ => hk (hs ▸ Finset.mem_map_of_mem ι (Finset.mem_univ s))
      simp [extendWord, Function.extend_apply' _ _ _ this]
    have key : FramedChordSpace.extendStrands ι (bracketSum R d L) = bracketSum R d L' := by
      rw [bracketSum, bracketSum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_zsmul, hexp]
      refine congrArg _ ?_
      by_cases hc : ∀ a, ∑ c, (expand s (L c)).count a = 2
      · let w : ChordWord (Skeleton.strands m) (Fin d) := ⟨fun c => expand s (L c), hc⟩
        rw [show (fun c => expand s (L c)) = w.word from rfl, classOf_word_fin,
          FramedChordSpace.extendStrands_ofDiagram, ChordDiagram.extendStrands_mk,
          ← classOf_word_fin]
        rfl
      · rw [classOf, dif_neg fun h => hc h.2, classOf, dif_neg fun h => hc fun a => ?_]
        · exact map_zero _
        · exact (hcount _ a).symm.trans (h.2 a)
    rw [key]
    refine Submodule.subset_span ⟨L', fun b => ?_, rfl⟩
    rw [← hL b, ← hcount (fun c => names (L c)) b]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases c with c | c
    · exact c.elim0
    by_cases h : ∃ a, ι a = c
    · obtain ⟨a, rfl⟩ := h
      simp [L', extendWord, ι.injective.extend_apply]
    · simp [L', extendWord, Function.extend_apply' _ _ _ h, names]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The sums of diagrams of all orders whose parts have `v` brackets. -/
def bracketPart (R : Type*) [CommRing R] (m v : ℕ) : Submodule R (ChordSum R m) :=
  ⨅ d, (bracketSpan R (Skeleton.strands m) v d).comap (DirectSum.component R ℕ _ d)

/-- Membership, part by part. -/
theorem mem_bracketPart {x : ChordSum R m} :
    x ∈ bracketPart R m v ↔ ∀ d, x d ∈ bracketSpan R (Skeleton.strands m) v d := by
  simp only [bracketPart, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

/-- A homogeneous sum has the brackets of its class. -/
theorem lof_mem_bracketPart {x : FramedChordSpace R (Skeleton.strands m) d}
    (hx : x ∈ bracketSpan R (Skeleton.strands m) v d) :
    DirectSum.lof R ℕ _ d x ∈ bracketPart R m v :=
  mem_bracketPart.2 fun e => by
    rcases eq_or_ne d e with rfl | h
    · simpa [DirectSum.lof_eq_of] using hx
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h.symm]

/-- Products add the numbers of brackets. -/
theorem mul_mem_bracketPart {x y : ChordSum R m} (hx : x ∈ bracketPart R m v)
    (hy : y ∈ bracketPart R m v') : x * y ∈ bracketPart R m (v + v') := by
  classical
  rw [← DirectSum.sum_support_of x, ← DirectSum.sum_support_of y, Finset.sum_mul_sum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [DirectSum.of_mul_of]
  exact lof_mem_bracketPart (stack_mem_bracketSpan (mem_bracketPart.1 hx i)
    (mem_bracketPart.1 hy j))

/-- Every sum has no brackets at least. -/
theorem mem_bracketPart_zero (x : ChordSum R m) : x ∈ bracketPart R m 0 :=
  mem_bracketPart.2 fun _ => mem_bracketSpan_zero _

/-- A multiple of a sum with brackets has them. -/
theorem mul_mem_bracketPart_left (y : ChordSum R m) {x : ChordSum R m}
    (hx : x ∈ bracketPart R m v) : y * x ∈ bracketPart R m v := by
  simpa using mul_mem_bracketPart (mem_bracketPart_zero y) hx

/-- A multiple of a sum with brackets has them. -/
theorem mul_mem_bracketPart_right (y : ChordSum R m) {x : ChordSum R m}
    (hx : x ∈ bracketPart R m v) : x * y ∈ bracketPart R m v := by
  simpa using mul_mem_bracketPart hx (mem_bracketPart_zero y)

/-- The series all of whose parts have `v` brackets. -/
def bracketSeries (R : Type*) [CommRing R] (m v : ℕ) : Submodule R (ChordSeries R m) :=
  ⨅ d, (bracketPart R m v).comap (GradedCompletion.component d)

/-- Membership, part by part. -/
theorem mem_bracketSeries {x : ChordSeries R m} :
    x ∈ bracketSeries R m v ↔ ∀ d, GradedCompletion.component d x ∈ bracketPart R m v := by
  simp [bracketSeries]

/-- The classes in a series with brackets have them. -/
theorem component_mem_bracketSpan {x : ChordSeries R m} (hx : x ∈ bracketSeries R m v) (d : ℕ) :
    ChordSeries.component R m d x ∈ bracketSpan R (Skeleton.strands m) v d :=
  mem_bracketPart.1 (mem_bracketSeries.1 hx d) d

/-- Products of series add the numbers of brackets. -/
theorem mul_mem_bracketSeries {x y : ChordSeries R m} (hx : x ∈ bracketSeries R m v)
    (hy : y ∈ bracketSeries R m v') : x * y ∈ bracketSeries R m (v + v') :=
  mem_bracketSeries.2 fun d => by
    rw [GradedCompletion.component_mul]
    exact sum_mem fun p _ =>
      mul_mem_bracketPart (mem_bracketSeries.1 hx p.1) (mem_bracketSeries.1 hy p.2)

/-- Every series has no brackets at least. -/
theorem mem_bracketSeries_zero (x : ChordSeries R m) : x ∈ bracketSeries R m 0 :=
  mem_bracketSeries.2 fun _ => mem_bracketPart_zero _

/-- A multiple of a series with brackets has them. -/
theorem mul_mem_bracketSeries_left (y : ChordSeries R m) {x : ChordSeries R m}
    (hx : x ∈ bracketSeries R m v) : y * x ∈ bracketSeries R m v := by
  simpa using mul_mem_bracketSeries (mem_bracketSeries_zero y) hx

/-- A multiple of a series with brackets has them. -/
theorem mul_mem_bracketSeries_right (y : ChordSeries R m) {x : ChordSeries R m}
    (hx : x ∈ bracketSeries R m v) : x * y ∈ bracketSeries R m v := by
  simpa using mul_mem_bracketSeries hx (mem_bracketSeries_zero y)

/-- Moved strands keep the brackets of a series. -/
theorem extendStrands_mem_bracketSeries (ι : Fin m ↪ Fin m') {x : ChordSeries R m}
    (hx : x ∈ bracketSeries R m v) : ChordSeries.extendStrands ι x ∈ bracketSeries R m' v :=
  mem_bracketSeries.2 fun d => by
    rw [← ChordSeries.lof_component, ChordSeries.component_extendStrands]
    exact lof_mem_bracketPart (extendStrands_mem_bracketSpan ι (component_mem_bracketSpan hx d))

/-- A horizontal chord as a class of order one. -/
theorem horizontalChord_eq_lof {p q : Fin m} (h : p ≠ q) :
    horizontalChord (R := R) p q = DirectSum.lof R ℕ _ 1
      (FramedChordSpace.ofDiagram R (ChordDiagram.mk (ChordWord.singleChord p q))) := by
  rw [horizontalChord, ChordSeries.chordFamily, if_neg h, ← ChordSeries.lof_component,
    ChordSeries.component_singleChord]

/-- The words of two chords from the strand `a`, to `b` and to `c`, with a bracket at `a`. -/
def centreWord (a b c : Fin m) :
    (Skeleton.strands m).Component → List (Fin 2 ⊕ Fin 1 × Fin 2 × Fin 2) :=
  Sum.elim (fun e => e.elim0) fun s => if s = a then [.inr (0, 1, 0)]
    else if s = b then [.inl 0] else if s = c then [.inl 1] else []

/-- Each bracket is in one word. -/
theorem count_names_centreWord (a b c : Fin m) (e : Fin 1) :
    ∑ s, (names (centreWord a b c s)).count e = 1 := by
  obtain rfl := Subsingleton.elim e 0
  rw [Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  rw [Finset.sum_eq_single a]
  · simp [centreWord, names]
  · intro s _ hs
    simp only [centreWord, Sum.elim_inr, if_neg hs]
    split_ifs <;> simp [names]
  · simp

/-- The commutator of chords from one strand to two others is one bracket on that strand. -/
theorem singleChord_commutator_eq {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    horizontalChord (R := R) a b * horizontalChord a c -
      horizontalChord a c * horizontalChord a b =
        DirectSum.lof R ℕ _ 2 (bracketSum R 2 (centreWord a b c)) := by
  rw [horizontalChord_eq_lof hab, horizontalChord_eq_lof hac]
  simp only [DirectSum.lof_eq_of, DirectSum.of_mul_of]
  rw [← map_sub]
  refine congrArg _ ?_
  show FramedChordSpace.stack _ _ - FramedChordSpace.stack _ _ = _
  rw [FramedChordSpace.stack_ofDiagram, FramedChordSpace.stack_ofDiagram, ChordDiagram.stack_mk,
    ChordDiagram.stack_mk, ← classOf_word, ← classOf_word]
  have hsign : sign (fun _ : Fin 1 => false) = 1 ∧ sign (fun _ : Fin 1 => true) = -1 := by
    simp [sign]
  have hf : finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0) = 0 ∧
      finSumFinEquiv (m := 1) (n := 1) (Sum.inr 0) = 1 := by decide
  symm
  show bracketSum R 2 (centreWord a b c) =
    classOf R 2 ((ChordWord.singleChord a b).stack (ChordWord.singleChord a c)).word -
      classOf R 2 ((ChordWord.singleChord a c).stack (ChordWord.singleChord a b)).word
  rw [bracketSum, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm,
    sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [show (Equiv.funUnique (Fin 1) Bool).symm false = fun _ => false from rfl, hsign.1,
      one_smul]
    refine (classOf_congr (finSumFinEquiv (m := 1) (n := 1)) fun s => .of_eq ?_).symm
    rcases s with e | s
    · exact e.elim0
    simp only [centreWord, Sum.elim_inr, ChordWord.stack, ChordWord.singleChord]
    rcases eq_or_ne s a with rfl | ha
    · simp [hab, hac, expand, hf]
    rcases eq_or_ne s b with rfl | hb
    · simp [ha, hbc, expand, hf]
    rcases eq_or_ne s c with rfl | hc
    · simp [ha, hb, expand, hf]
    simp [ha, hb, hc, expand]
  · rw [show (Equiv.funUnique (Fin 1) Bool).symm true = fun _ => true from rfl, hsign.2,
      neg_one_smul]
    refine congrArg _ (classOf_congr ((Equiv.sumComm _ _).trans (finSumFinEquiv (m := 1) (n := 1)))
      fun s => .of_eq ?_).symm
    rcases s with e | s
    · exact e.elim0
    simp only [centreWord, Sum.elim_inr, ChordWord.stack, ChordWord.singleChord]
    rcases eq_or_ne s a with rfl | ha
    · simp [hab, hac, expand, hf]
    rcases eq_or_ne s b with rfl | hb
    · simp [ha, hbc, expand, hf]
    rcases eq_or_ne s c with rfl | hc
    · simp [ha, hb, expand, hf]
    simp [ha, hb, hc, expand]

/-- Chords from one strand to two others commute up to a bracket on that strand. -/
theorem singleChord_commutator_mem_bracketPart {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    horizontalChord (R := R) a b * horizontalChord a c -
      horizontalChord a c * horizontalChord a b ∈ bracketPart R m 1 := by
  rw [singleChord_commutator_eq hab hac hbc]
  exact lof_mem_bracketPart
    (bracketSum_mem_bracketSpan _ (by simp) (by simp) (count_names_centreWord a b c))

/-- Two horizontal chords commute up to a bracket. -/
theorem horizontalChord_commutator_mem_bracketPart (i j k l : Fin m) :
    horizontalChord (R := R) i j * horizontalChord k l -
      horizontalChord k l * horizontalChord i j ∈ bracketPart R m 1 := by
  have hF := isInfinitesimalBraidFamily_horizontalChord (R := R) (m := m)
  rcases eq_or_ne i j with rfl | hij
  · simp [hF.diag]
  rcases eq_or_ne k l with rfl | hkl
  · simp [hF.diag]
  by_cases hik : i = k
  · subst hik
    rcases eq_or_ne j l with rfl | hjl
    · simp
    exact singleChord_commutator_mem_bracketPart hij hkl hjl
  by_cases hil : i = l
  · subst hil
    rw [hF.symm k i]
    rcases eq_or_ne j k with rfl | hjk
    · simp
    exact singleChord_commutator_mem_bracketPart hij (Ne.symm hkl) hjk
  by_cases hjk : j = k
  · subst hjk
    rw [hF.symm i j]
    exact singleChord_commutator_mem_bracketPart hij.symm hkl hil
  by_cases hjl : j = l
  · subst hjl
    rw [hF.symm i j, hF.symm k j]
    exact singleChord_commutator_mem_bracketPart hij.symm hkl.symm hik
  rw [(hF.disjoint hij hkl hik hil hjk hjl).eq, sub_self]
  exact zero_mem _

namespace LMO

variable {R : Type} [CommRing R] [Algebra ℚ R] {n k : ℕ}

/-- `ι_n` of a glued series with more than `2n` brackets is zero. -/
theorem iotaSeries_glue_eq_zero {p : Fin k → List (Fin m × Bool)} (hp : Gluing.IsGluing p)
    (h : 2 * n < v) {x : ChordSeries R m} (hx : x ∈ bracketSeries R m v) :
    iotaSeries n (fun d => FramedChordSpace.glue hp (ChordSeries.component R m d x)) = 0 :=
  iotaSeries_eq_zero_of_mem_bracketSpan h _
    fun d => glue_mem_bracketSpan hp (component_mem_bracketSpan hx d)

end LMO

end Canon.FiniteType
