import Canon.Lemmas.WFoam.Eval.Restrict
import Canon.Lemmas.WFoam.Eval.Symmetry
import Canon.Lemmas.WFoam.WenfulSpan

/-!
# The evaluation modulo wens next to arrow ends

A diagram on strands with an arrow end on a slot gives, in a frame in which this slot shares an
edge or a closed component with a wen, a diagram in `WFoamB.ArrowSpace.wenfulSpan`. So modulo
this subspace a box only matters through the diagrams without arrow ends on such slots: a box of
leading term `1` with both slots there may be replaced by `1`, and so may a crossing with one
slot there. In particular the crossings on edges and closed components with wens may be removed.

## Main definitions

* `WFoamB.ArrowAlgebra.endsOn`: the combinations of diagrams with an arrow end on given strands.
* `WFoamB.Diagram.OnWen`: a slot stands on an edge or closed component with a wen.

## Main results

* `WFoamB.ArrowSpace.fill_mem_wenfulSpan`, `WFoamB.ArrowSpace.boxEval_sub_mem_wenfulSpan`.
* `WFoamB.ArrowSpace.value_sub_value_removeChords_mem_wenfulSpan`.
-/

namespace WFoamB

open Diagram

namespace ArrowAlgebra

variable {K : Type*} [Field K] {n k : ℕ}

variable (K) in
/-- The combinations of diagrams with an arrow end on one of the strands of `S`. -/
noncomputable def endsOn (S : Set (Fin n)) : Submodule K (ArrowAlgebra K n) :=
  Submodule.span K {x | ∃ (D : StrandDiagram n) (i : Fin n), i ∈ S ∧ D.1 i ≠ [] ∧ x = of K D}

/-- More strands allow more diagrams. -/
theorem endsOn_mono {S T : Set (Fin n)} (h : S ⊆ T) : endsOn K S ≤ endsOn K T :=
  Submodule.span_mono fun _ ⟨D, i, hi, hD, e⟩ => ⟨D, i, h hi, hD, e⟩

/-- Products keep an arrow end on the strands of `S`, on either side. -/
theorem mul_mem_endsOn {S : Set (Fin n)} {x : ArrowAlgebra K n} (hx : x ∈ endsOn K S)
    (y : ArrowAlgebra K n) : x * y ∈ endsOn K S ∧ y * x ∈ endsOn K S := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [add_mul, mul_add, add_mem ha.1 hb.1, add_mem ha.2 hb.2]
  | smul c a _ ha =>
    exact ⟨by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha.1,
      by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha.2⟩
  | mem x hx =>
    obtain ⟨D, i, hi, hD, rfl⟩ := hx
    induction y using induction_of with
    | h0 => simp
    | hadd p q hp hq => simp [add_mul, mul_add, add_mem hp.1 hq.1, add_mem hp.2 hq.2]
    | hof c E =>
      rw [smul_mul_assoc, mul_smul_comm, ← of_mul, ← of_mul]
      constructor <;> refine Submodule.smul_mem _ c (Submodule.subset_span ⟨_, i, hi, ?_, rfl⟩)
      · change (StrandDiagram.stack D E).1 i ≠ []
        rw [StrandDiagram.stack_val]
        simp [hD]
      · change (StrandDiagram.stack E D).1 i ≠ []
        rw [StrandDiagram.stack_val]
        simp [hD]

/-- Placing the strands places the arrow ends. -/
theorem placeHom_mem_endsOn {S : Set (Fin k)} {T : Set (Fin n)} (f : Fin k → Fin n)
    (hf : Function.Injective f) (hT : ∀ i ∈ S, f i ∈ T) {x : ArrowAlgebra K k}
    (hx : x ∈ endsOn K S) : placeHom K f hf x ∈ endsOn K T := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem x hx =>
    obtain ⟨D, i, hi, hD, rfl⟩ := hx
    rw [placeHom_of]
    refine Submodule.subset_span ⟨_, f i, hT i hi, ?_, rfl⟩
    rw [StrandDiagram.reword_val (isRewiring_collect f)]
    simpa [collect_apply hf] using hD

/-- The positive degrees consist of diagrams with an arrow end on some strand. -/
theorem mem_endsOn_univ {d : ℕ} (hd : d ≠ 0) {x : ArrowAlgebra K n}
    (hx : x ∈ degreePart K n d) : x ∈ endsOn K (Set.univ : Set (Fin n)) := by
  unfold degreePart at hx
  induction hx using Submodule.span_induction with
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha
  | mem x hx =>
    obtain ⟨D, rfl, rfl⟩ := hx
    obtain ⟨i, hi⟩ : ∃ i, D.1 i ≠ [] := by
      by_contra h
      push Not at h
      refine hd ?_
      simp [StrandDiagram.degree, ArrowWord.degree, ArrowWord.ends, h]
    exact Submodule.subset_span ⟨D, i, Set.mem_univ i, hi, rfl⟩

/-- A series of leading term `1` differs from `1` by diagrams with arrow ends. -/
theorem component_sub_one_mem_endsOn_univ {X : Series K n}
    (h0 : GradedCompletion.component (degreePart K n) 0 X = 1) (d : ℕ) :
    GradedCompletion.component (degreePart K n) d (X - 1) ∈ endsOn K Set.univ := by
  rcases d with _ | m
  · rw [map_sub, h0, GradedCompletion.component_one, if_pos rfl, sub_self]
    exact zero_mem _
  · exact mem_endsOn_univ m.succ_ne_zero ((X - 1).2 (m + 1))

/-- Congruences modulo arrow ends on the strands of `S` may be multiplied. -/
theorem component_mul_sub_mul_mem_endsOn {S : Set (Fin n)} {A A' B B' : Series K n}
    (hA : ∀ d, GradedCompletion.component (degreePart K n) d (A - A') ∈ endsOn K S)
    (hB : ∀ d, GradedCompletion.component (degreePart K n) d (B - B') ∈ endsOn K S) (d : ℕ) :
    GradedCompletion.component (degreePart K n) d (A * B - A' * B') ∈ endsOn K S := by
  rw [show A * B - A' * B' = (A - A') * B + A' * (B - B') by rw [sub_mul, mul_sub]; abel, map_add,
    GradedCompletion.component_mul, GradedCompletion.component_mul]
  exact add_mem (Submodule.sum_mem _ fun p _ => (mul_mem_endsOn (hA p.1) _).1)
    (Submodule.sum_mem _ fun p _ => (mul_mem_endsOn (hB p.2) _).2)

/-- Placing the strands of a congruence modulo arrow ends places them. -/
theorem component_placeSeries_sub_mem_endsOn {S : Set (Fin k)} {T : Set (Fin n)}
    (f : Fin k → Fin n) (hf : Function.Injective f) (hT : ∀ i ∈ S, f i ∈ T) {X X' : Series K k}
    (h : ∀ d, GradedCompletion.component (degreePart K k) d (X - X') ∈ endsOn K S) (d : ℕ) :
    GradedCompletion.component (degreePart K n) d
      (placeSeries K f hf X - placeSeries K f hf X') ∈ endsOn K T := by
  rw [← map_sub, component_placeSeries]
  exact placeHom_mem_endsOn f hf hT (h d)

/-- Congruences modulo arrow ends on chosen strands may be put side by side. -/
theorem component_tensorSeries_sub_mem_endsOn {p q : ℕ} {S : Set (Fin p)} {T : Set (Fin q)}
    {U : Set (Fin (p + q))} (hS : ∀ i ∈ S, Fin.castAdd q i ∈ U)
    (hT : ∀ i ∈ T, Fin.natAdd p i ∈ U) {A A' : Series K p} {B B' : Series K q}
    (hA : ∀ d, GradedCompletion.component (degreePart K p) d (A - A') ∈ endsOn K S)
    (hB : ∀ d, GradedCompletion.component (degreePart K q) d (B - B') ∈ endsOn K T) (d : ℕ) :
    GradedCompletion.component (degreePart K (p + q)) d
      (tensorSeries A B - tensorSeries A' B') ∈ endsOn K U :=
  component_mul_sub_mul_mem_endsOn
    (component_placeSeries_sub_mem_endsOn _ _ hS hA)
    (component_placeSeries_sub_mem_endsOn _ _ hT hB) d

open Classical in
/-- Congruent boxes have congruent products. -/
theorem component_boxProd_sub_mem_endsOn {ι₂ ι₁ : Type} [Fintype ι₂] [Fintype ι₁]
    (e : BoxSlot ι₂ ι₁ ↪ Fin n) {T : Set (Fin n)} {X₂ X₂' : ι₂ → Series K 2}
    {X₁ X₁' : ι₁ → Series K 1}
    (h₂ : ∀ i d, GradedCompletion.component (degreePart K 2) d (X₂ i - X₂' i) ∈
      endsOn K {j | e (Sum.inl (i, j)) ∈ T})
    (h₁ : ∀ i d, GradedCompletion.component (degreePart K 1) d (X₁ i - X₁' i) ∈
      endsOn K {_j | e (Sum.inr i) ∈ T}) (d : ℕ) :
    GradedCompletion.component (degreePart K n) d (boxProd e X₂ X₁ - boxProd e X₂' X₁') ∈
      endsOn K T := by
  suffices ∀ (s : Finset (ι₂ ⊕ ι₁))
      (c : (↑s : Set (ι₂ ⊕ ι₁)).Pairwise (Function.onFun Commute (boxTerm e X₂ X₁)))
      (c' : (↑s : Set (ι₂ ⊕ ι₁)).Pairwise (Function.onFun Commute (boxTerm e X₂' X₁'))) (d : ℕ),
      GradedCompletion.component (degreePart K n) d (s.noncommProd (boxTerm e X₂ X₁) c -
        s.noncommProd (boxTerm e X₂' X₁') c') ∈ endsOn K T from this _ _ _ d
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ _ _ => by simp
  | insert a s ha ih =>
    intro c c' d
    rw [Finset.noncommProd_insert_of_notMem _ _ _ c ha,
      Finset.noncommProd_insert_of_notMem _ _ _ c' ha]
    refine component_mul_sub_mul_mem_endsOn (fun m => ?_) (ih _ _) d
    rcases a with i | i
    · simp only [boxTerm]
      refine component_placeSeries_sub_mem_endsOn _ _ ?_ (h₂ i) m
      exact fun j hj => hj
    · simp only [boxTerm]
      refine component_placeSeries_sub_mem_endsOn _ _ ?_ (h₁ i) m
      exact fun j hj => hj

/-- A crossing differs from `1` by diagrams with arrow ends on either strand. -/
theorem component_crossingSeries_sub_one_mem_endsOn [CharZero K] (s : Bool) (j : Fin 2) (d : ℕ) :
    GradedCompletion.component (degreePart K 2) d (crossingSeries K s - 1) ∈ endsOn K {j} := by
  rw [map_sub, component_crossingSeries, GradedCompletion.component_one]
  rcases d with _ | m
  · rw [if_pos rfl, pow_zero, pow_zero, show of K (1 : StrandDiagram 2) = 1 by
      rw [of, ← MonoidAlgebra.one_def, map_one]]
    simp
  · rw [if_neg m.succ_ne_zero, sub_zero]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, j, rfl, ?_, rfl⟩)
    rw [pow_arrow_val]
    fin_cases j <;> simp

end ArrowAlgebra

namespace Diagram

variable {σ : Type} {α β : Type*}

/-- The slot `a` stands on an edge or closed component with a wen. -/
def OnWen (d : Diagram σ) (ψ : Site → List α) (a : α) : Prop :=
  ∃ L ∈ d.siteLists, Sum.inl Mark.wen ∈ L ∧ ∃ x ∈ L, x ≠ Sum.inl Mark.wen ∧ a ∈ ψ x

/-- Renaming the slots. -/
theorem OnWen.map {d : Diagram σ} {ψ : Site → List α} {a : α} (h : d.OnWen ψ a) (f : α → β) :
    d.OnWen (fun x => (ψ x).map f) (f a) :=
  let ⟨L, hL, hw, x, hx, hne, ha⟩ := h
  ⟨L, hL, hw, x, hx, hne, List.mem_map_of_mem ha⟩

/-- A slot on an edge or closed component with a wen shares a word of the frame with a wen. -/
theorem OnWen.exists_word_frameWith {n : ℕ} {d : Diagram σ} {ψ : Site → List (Fin n)} {i : Fin n}
    (h : d.OnWen ψ i) :
    ∃ w ∈ (d.frameWith ψ).words, Mark.wen ∈ w ∧ Mark.over i.1 ∈ w := by
  obtain ⟨L, hL, hw, x, hx, hne, hi⟩ := h
  refine ⟨L.flatMap (siteWord ψ), ?_, List.mem_flatMap.2 ⟨_, hw, by simp [siteWord]⟩,
    List.mem_flatMap.2 ⟨x, hx, ?_⟩⟩
  · rcases List.mem_append.1 hL with hL | hL
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hL
      exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, rfl⟩)
    · obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hL
      exact List.mem_append_right _ (List.mem_map.2 ⟨w, hw', rfl⟩)
  · rcases x with m | ε
    · simp only [siteWord, if_neg fun e : m = Mark.wen => hne (congrArg Sum.inl e)]
      exact List.mem_map_of_mem hi
    · exact List.mem_map_of_mem hi

/-- A mark on a word with a wen puts the slots at its site on a component with a wen. -/
theorem onWen_of_mem_word {d : Diagram σ} {ψ : Site → List α} {w : List Mark} (hw : w ∈ d.words)
    (hwen : Mark.wen ∈ w) {x : Mark} (hx : x ∈ w) (hne : x ≠ Mark.wen) {a : α}
    (ha : a ∈ ψ (Sum.inl x)) : d.OnWen ψ a := by
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
    refine ⟨strandSites s, List.mem_append_left _ (List.mem_map_of_mem hs), ?_, Sum.inl x, ?_,
      fun e => hne (Sum.inl.inj e), ha⟩
    · simp [strandSites, hwen]
    · simp [strandSites, hx]
  · exact ⟨w.map Sum.inl, List.mem_append_right _ (List.mem_map_of_mem hw),
      List.mem_map_of_mem hwen, Sum.inl x, List.mem_map_of_mem hx,
      fun e => hne (Sum.inl.inj e), ha⟩

end Diagram

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] {o : Bool} {σ : Type} {n : ℕ}

/-- A diagram with an arrow end on a slot that shares a word with a wen lies in `wenfulSpan`. -/
theorem fill_mem_wenfulSpan {F : Diagram Unit} (hF : F.IsFrame n) {S : Set (Fin n)}
    (hS : ∀ i ∈ S, ∃ w ∈ F.words, Mark.wen ∈ w ∧ Mark.over i.1 ∈ w) {x : ArrowAlgebra K n}
    (hx : x ∈ endsOn K S) : fill K o F x ∈ wenfulSpan K o := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem x hx =>
    obtain ⟨D, i, hi, hD, rfl⟩ := hx
    obtain ⟨w, hw, hwen, hov⟩ := hS i hi
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hD
    rw [fill_of K o hF]
    refine of_mem_wenfulSpan (StrandDiagram.valid_fillIn hF D)
      ⟨w.flatMap (slotWord fun i => (D.1 i).map endMark), ?_,
        List.mem_flatMap.2 ⟨_, hwen, List.mem_singleton_self _⟩, endMark z,
        List.mem_flatMap.2 ⟨_, hov, ?_⟩, endMark_ne_wen z⟩
    · rw [StrandDiagram.fillIn, words_reword]
      exact List.mem_map_of_mem hw
    · change endMark z ∈ if h : i.1 < n then _ else []
      rw [dif_pos i.2]
      exact List.mem_map_of_mem hz

/-- A series of leading term `1` on slots next to wens may be left out modulo `wenfulSpan`. -/
theorem fillSeries_tensorSeries_sub_mem_wenfulSpan {p r : ℕ} {H : Diagram Unit}
    (hH : H.IsFrame (p + r)) {B : Series K p}
    (hB : GradedCompletion.component (degreePart K p) 0 B = 1)
    (hS : ∀ i : Fin p, ∃ u ∈ H.words, Mark.wen ∈ u ∧ Mark.over (Fin.castAdd r i).1 ∈ u)
    (R : Series K r) (m : ℕ) :
    fillSeries K o H (tensorSeries B R) m -
      fillSeries K o (H.regroup (collect (Fin.natAdd p : Fin r → Fin (p + r)))) R m ∈
        wenfulSpan K o := by
  rw [fillSeries_regroup K o hH (isRewiring_collect _),
    show rewordSeries K (collect (Fin.natAdd p : Fin r → Fin (p + r))) (isRewiring_collect _) R =
      tensorSeries (1 : Series K p) R by
        rw [tensorSeries, map_one, one_mul]
        exact rewordSeries_collect K ⟨Fin.natAdd p, Fin.natAdd_injective r p⟩ R,
    fillSeries, fillSeries, ← map_sub, ← map_sub]
  refine fill_mem_wenfulSpan hH (S := Set.range (Fin.castAdd r)) ?_
    (component_tensorSeries_sub_mem_endsOn (S := Set.univ) (T := ∅)
      (fun i _ => Set.mem_range_self i) (fun i hi => hi.elim)
      (component_sub_one_mem_endsOn_univ hB) (fun k => by rw [sub_self, map_zero]; exact zero_mem _)
      m)
  rintro _ ⟨i, rfl⟩
  exact hS i

open Classical in
/-- Boxes that differ by diagrams with arrow ends on slots next to wens have congruent
values. -/
theorem boxEval_sub_mem_wenfulSpan {ι₂ ι₁ : Type} [Fintype ι₂] [Fintype ι₁]
    {d : Diagram σ} {ψ : Site → List (BoxSlot ι₂ ι₁)} (hψ : d.IsLabelling ψ)
    {X₂ X₂' : ι₂ → Series K 2} {X₁ X₁' : ι₁ → Series K 1}
    (h₂ : ∀ i m, GradedCompletion.component (degreePart K 2) m (X₂ i - X₂' i) ∈
      endsOn K {j | d.OnWen ψ (Sum.inl (i, j))})
    (h₁ : ∀ i m, GradedCompletion.component (degreePart K 1) m (X₁ i - X₁' i) ∈
      endsOn K {_j | d.OnWen ψ (Sum.inr i)}) (m : ℕ) :
    boxEval K o X₂ X₁ ψ d m - boxEval K o X₂' X₁' ψ d m ∈ wenfulSpan K o := by
  set e := Fintype.equivFin (BoxSlot ι₂ ι₁)
  simp only [boxEval, fillSeries]
  rw [← map_sub, ← map_sub]
  refine fill_mem_wenfulSpan (hψ.map e).isFrame (S := e '' {s | d.OnWen ψ s}) ?_
    (component_boxProd_sub_mem_endsOn _ (fun i m => ?_) (fun i m => ?_) m)
  · rintro _ ⟨s, hs, rfl⟩
    exact (hs.map e).exists_word_frameWith
  · exact endsOn_mono (fun j hj => Set.mem_image_of_mem e hj) (h₂ i m)
  · exact endsOn_mono (fun j hj => Set.mem_image_of_mem e hj) (h₁ i m)

variable [CharZero K]

/-- **Crossings on edges and closed components with wens may be removed** modulo
`wenfulSpan`. -/
theorem value_sub_value_removeChords_mem_wenfulSpan (X : BoxValues K)
    (hX : ∀ s, X.crossing s = crossingSeries K s) {d : Diagram Bool} (hd : d.Valid)
    {cs : List ℕ} (hcs : ∀ c ∈ cs, c < d.chords.length →
      ∃ w ∈ d.words, Mark.wen ∈ w ∧ ∃ x ∈ w, x.chord = some c) (m : ℕ) :
    value K o X d m - value K o X (removeChords cs d) m ∈ wenfulSpan K o := by
  rw [value_removeChords K o X hd]
  refine boxEval_sub_mem_wenfulSpan hd.isLabelling_slotAt ?_ (fun i m => by simp) m
  rintro (⟨c, hc⟩ | v) k
  · by_cases h : c ∈ cs
    · obtain ⟨w, hw, hwen, x, hx, hxc⟩ := hcs c h hc
      simp only [Sum.elim_inl, if_pos h, BoxValues.two, hX]
      rcases ArrowFlow.mark_cases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
      · cases hxc
        exact endsOn_mono (Set.singleton_subset_iff.2 (onWen_of_mem_word hw hwen hx
          (over_ne_wen c) (by simp [slotAt, hc])))
          (component_crossingSeries_sub_one_mem_endsOn _ 0 k)
      · cases hxc
        exact endsOn_mono (Set.singleton_subset_iff.2 (onWen_of_mem_word hw hwen hx
          (under_ne_wen c) (by simp [slotAt, hc])))
          (component_crossingSeries_sub_one_mem_endsOn _ 1 k)
      · cases hxc
    · simp [h]
  · simp

end ArrowSpace

end WFoamB
