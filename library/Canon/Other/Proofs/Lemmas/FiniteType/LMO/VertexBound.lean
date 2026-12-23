import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.ChordWord
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ForestSwaps
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaDegree
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideDiagram

/-!
# `ι_n` of chord diagrams with brackets of neighbours

A family of words with `v` brackets gives the alternating sum of the diagrams of its choices. By
STU it is a diagram with `v` trivalent vertices, and so is its image under gluing. As `ι_n` loses
no vertices, it sends these sums above degree `n` once `2n < v`.

## Main definitions

* `Canon.FiniteType.bracketSpan`: the span of the alternating sums with `v` brackets.

## Main results

* `Canon.FiniteType.glue_mem_bracketSpan`, `Canon.FiniteType.stack_mem_bracketSpan`.
* `Canon.FiniteType.LMO.iotaSeries_eq_zero_of_mem_bracketSpan`.
-/

noncomputable section

namespace Canon.FiniteType

open ChordWord

namespace BracketWord

variable {α α' β β' : Type*} {s : β → Bool}

/-- The word with brackets whose letters and brackets are renamed. -/
def mapWord (f : α → α') (g : β → β') : List (α ⊕ β × α × α) → List (α' ⊕ β' × α' × α') :=
  List.map (Sum.map f (Prod.map g (Prod.map f f)))

/-- The word with brackets read backwards. -/
def flipWord (L : List (α ⊕ β × α × α)) : List (α ⊕ β × α × α) :=
  L.reverse.map (Sum.map id fun q => (q.1, q.2.2, q.2.1))

/-- A choice of a joined word. -/
theorem expand_append : ∀ L L' : List (α ⊕ β × α × α),
    expand s (L ++ L') = expand s L ++ expand s L'
  | [], _ => rfl
  | .inl a :: L, L' => by simp [expand, expand_append L L']
  | .inr (b, x, y) :: L, L' => by
    simp only [List.cons_append, expand, expand_append L L']
    split_ifs <;> simp

/-- The brackets of a joined word. -/
theorem names_append : ∀ L L' : List (α ⊕ β × α × α), names (L ++ L') = names L ++ names L'
  | [], _ => rfl
  | .inl a :: L, L' => by simp [names, names_append L L']
  | .inr (b, x, y) :: L, L' => by simp [names, names_append L L']

/-- A choice of a word joined from pieces. -/
theorem expand_flatMap {ι : Type*} (f : ι → List (α ⊕ β × α × α)) :
    ∀ l : List ι, expand s (l.flatMap f) = l.flatMap fun i => expand s (f i)
  | [] => rfl
  | i :: l => by simp [List.flatMap_cons, expand_append, expand_flatMap f l]

/-- The brackets of a word joined from pieces. -/
theorem names_flatMap {ι : Type*} (f : ι → List (α ⊕ β × α × α)) :
    ∀ l : List ι, names (l.flatMap f) = l.flatMap fun i => names (f i)
  | [] => rfl
  | i :: l => by simp [List.flatMap_cons, names_append, names_flatMap f l]

/-- A choice of a renamed word. -/
theorem expand_mapWord (f : α → α') (g : β → β') (t : β' → Bool) : ∀ L : List (α ⊕ β × α × α),
    expand t (mapWord f g L) = (expand (t ∘ g) L).map f
  | [] => rfl
  | .inl a :: L => by simpa [mapWord, expand] using expand_mapWord f g t L
  | .inr (b, x, y) :: L => by
    have ih := expand_mapWord f g t L
    simp only [mapWord, List.map_cons, Sum.map_inr, Prod.map_apply, expand,
      Function.comp_apply] at ih ⊢
    split_ifs <;> simp [ih]

/-- The brackets of a renamed word. -/
theorem names_mapWord (f : α → α') (g : β → β') : ∀ L : List (α ⊕ β × α × α),
    names (mapWord f g L) = (names L).map g
  | [] => rfl
  | .inl a :: L => by simpa [mapWord, names] using names_mapWord f g L
  | .inr (b, x, y) :: L => by simpa [mapWord, names] using names_mapWord f g L

/-- A choice of a reversed word. -/
theorem expand_flipWord : ∀ L : List (α ⊕ β × α × α),
    expand s (flipWord L) = (expand s L).reverse
  | [] => rfl
  | .inl a :: L => by
    have ih := expand_flipWord L
    simp only [flipWord, List.map_reverse] at ih
    simp [flipWord, expand_append, ih, expand]
  | .inr (b, x, y) :: L => by
    have ih := expand_flipWord L
    simp only [flipWord] at ih
    simp only [flipWord, List.reverse_cons, List.map_append, expand_append, ih, List.map_cons,
      List.map_nil, Sum.map_inr, expand]
    split_ifs <;> simp

/-- The brackets of a reversed word. -/
theorem names_flipWord : ∀ L : List (α ⊕ β × α × α), names (flipWord L) = (names L).reverse
  | [] => rfl
  | .inl a :: L => by
    have ih := names_flipWord L
    simp only [flipWord, List.map_reverse] at ih
    simp [flipWord, names_append, ih, names]
  | .inr (b, x, y) :: L => by
    have ih := names_flipWord L
    simp only [flipWord, List.map_reverse] at ih
    simp [flipWord, names_append, ih, names]

/-- All choices permute one word. -/
theorem perm_expand (s t : β → Bool) : ∀ L : List (α ⊕ β × α × α),
    (expand s L).Perm (expand t L)
  | [] => .nil
  | .inl a :: L => (perm_expand s t L).cons a
  | .inr (b, x, y) :: L => by
    have ih := perm_expand s t L
    simp only [expand]
    split_ifs
    · exact (ih.cons x).cons y
    · exact ((ih.cons x).cons y).trans (List.Perm.swap x y _)
    · exact ((ih.cons y).cons x).trans (List.Perm.swap y x _)
    · exact (ih.cons y).cons x

end BracketWord

open BracketWord

variable {X : Skeleton} {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

/-- The alternating sum of the diagrams of the choices of a family of words with brackets. -/
def bracketSum (R : Type*) [CommRing R] (d : ℕ) (L : X.Component → List (α ⊕ β × α × α)) :
    FramedChordSpace R X d :=
  ∑ s : β → Bool, BracketWord.sign s • classOf R d fun c => expand s (L c)

variable {R : Type*} [CommRing R] {d v : ℕ}

/-- The span of the alternating sums of families of words with `v` brackets, each in one word. -/
def bracketSpan (R : Type*) [CommRing R] (X : Skeleton) (v d : ℕ) :
    Submodule R (FramedChordSpace R X d) :=
  Submodule.span R {x | ∃ L : X.Component → List (Fin d ⊕ Fin v × Fin d × Fin d),
    (∀ b, ∑ c, (names (L c)).count b = 1) ∧ bracketSum R d L = x}

/-- Renaming chords and brackets does not change an alternating sum. -/
theorem bracketSum_mapWord {α' β' : Type*} [DecidableEq α'] [Fintype α'] [DecidableEq β']
    [Fintype β'] (e : α ≃ α') (f : β ≃ β') (L : X.Component → List (α ⊕ β × α × α)) :
    bracketSum R d (fun c => mapWord e f (L c)) = bracketSum R d L := by
  rw [bracketSum, bracketSum, ← Equiv.sum_comp (f.arrowCongr (Equiv.refl Bool))]
  refine Finset.sum_congr rfl fun s _ => congrArg₂ _ ?_ ?_
  · simp only [BracketWord.sign]
    rw [← Equiv.prod_comp f]
    simp
  · refine (classOf_congr e fun c => .of_eq ?_).symm
    rw [expand_mapWord]
    simp [Function.comp_def]

/-- Alternating sums on any names of chords and brackets are in the span. -/
theorem bracketSum_mem_bracketSpan (L : X.Component → List (α ⊕ β × α × α))
    (hα : Fintype.card α = d) (hβ : Fintype.card β = v)
    (hL : ∀ b, ∑ c, (names (L c)).count b = 1) : bracketSum R d L ∈ bracketSpan R X v d := by
  let e := Fintype.equivFinOfCardEq hα
  let f := Fintype.equivFinOfCardEq hβ
  refine Submodule.subset_span ⟨fun c => mapWord e f (L c), fun b => ?_, ?_⟩
  · rw [← hL (f.symm b)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [names_mapWord, ← f.apply_symm_apply b, List.count_map_of_injective _ _ f.injective,
      f.symm_apply_apply]
  · exact bracketSum_mapWord e f L

/-- Every class is a sum with no brackets. -/
theorem mem_bracketSpan_zero (x : FramedChordSpace R X d) : x ∈ bracketSpan R X 0 d := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    have h : ∀ (t : Fin 0 → Bool) (l : List (Fin d)),
        expand t (l.map Sum.inl : List (Fin d ⊕ Fin 0 × Fin d × Fin d)) = l := by
      intro t l
      induction l with
      | nil => rfl
      | cons a l ih => simp [expand, ih]
    refine Submodule.subset_span ⟨fun c => (w.word c).map .inl, fun b => b.elim0, ?_⟩
    rw [bracketSum, Fintype.sum_unique, ← classOf_word_fin]
    simp [BracketWord.sign, h]
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | smul r x hx => exact Submodule.smul_mem _ r hx

/-- An alternating sum less the one with two neighbouring letters exchanged has one bracket
more. -/
theorem bracketSum_sub_swap_mem (L : X.Component → List (α ⊕ β × α × α)) (c : X.Component)
    {l l' : List (α ⊕ β × α × α)} {p q : α} (hc : L c = l ++ .inl p :: .inl q :: l')
    (hα : Fintype.card α = d) (hβ : Fintype.card β = v)
    (hL : ∀ b, ∑ i, (names (L i)).count b = 1) :
    bracketSum R d L - bracketSum R d (Function.update L c (l ++ .inl q :: .inl p :: l')) ∈
      bracketSpan R X (v + 1) d := by
  let L' : X.Component → List (α ⊕ Option β × α × α) := Function.update
    (fun i => mapWord id some (L i)) c
    (mapWord id some l ++ .inr (none, p, q) :: mapWord id some l')
  have key : bracketSum R d L' =
      bracketSum R d L - bracketSum R d (Function.update L c (l ++ .inl q :: .inl p :: l')) := by
    rw [bracketSum, bracketSum, bracketSum, ← (Equiv.piOptionEquivProd).symm.sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun s _ => ?_
    · refine (congrArg₂ _ ?_ (congrArg _ (funext fun i => ?_)))
      · simp [BracketWord.sign, Fintype.prod_option]
      rcases eq_or_ne i c with rfl | hi
      · simp [L', hc, expand_append, expand_mapWord, expand, Function.comp_def]
      · simp [L', hi, expand_mapWord, Function.comp_def]
    · rw [← neg_smul]
      refine (congrArg₂ _ ?_ (congrArg _ (funext fun i => ?_)))
      · simp [BracketWord.sign, Fintype.prod_option]
      rcases eq_or_ne i c with rfl | hi
      · simp [L', expand_append, expand_mapWord, expand, Function.comp_def]
      · simp [L', hi, expand_mapWord, Function.comp_def]
  rw [← key]
  refine bracketSum_mem_bracketSpan L' hα (by simp [hβ]) fun b => ?_
  rcases b with _ | b
  · refine (Finset.sum_eq_single c (fun i _ hi => ?_) (by simp)).trans ?_
    · simp [L', hi, names_mapWord, List.count_eq_zero]
    · simp [L', names_append, names_mapWord, names, List.count, List.countP_map, Function.comp_def]
      rw [List.countP_eq_zero.2 (by simp), List.countP_eq_zero.2 (by simp)]
  · refine (Finset.sum_congr rfl fun i _ => ?_).trans (hL b)
    rcases eq_or_ne i c with rfl | hi
    · simp [L', hc, names_append, names_mapWord, names,
        List.count_map_of_injective, Option.some_injective]
    · simp [L', hi, names_mapWord, List.count_map_of_injective, Option.some_injective]

/-- Gluing keeps the number of brackets. -/
theorem glue_mem_bracketSpan {m k : ℕ} {p : Fin k → List (Fin m × Bool)}
    (hp : Gluing.IsGluing p) {x : FramedChordSpace R (Skeleton.strands m) d}
    (hx : x ∈ bracketSpan R (Skeleton.strands m) v d) :
    FramedChordSpace.glue hp x ∈ bracketSpan R (Skeleton.circles k) v d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    let word : (Fin v → Bool) → (Skeleton.strands m).Component → List (Fin d) :=
      fun s c => expand s (L c)
    by_cases hc : ∀ a, ∑ c, (word (fun _ => false) c).count a = 2
    · have hcs : ∀ s a, ∑ c, (word s c).count a = 2 := fun s a =>
        (Finset.sum_congr rfl fun c _ => (perm_expand s _ (L c)).count_eq a).trans (hc a)
      have hsign : ∀ s, Gluing.glueSign p (word s) = Gluing.glueSign p (word fun _ => false) :=
        fun s => by simp only [Gluing.glueSign, word, length_expand s fun _ => false]
      let L' : (Skeleton.circles k).Component → List (Fin d ⊕ Fin v × Fin d × Fin d) :=
        Sum.elim (fun c => (p c).flatMap fun y =>
          if y.2 then L (.inr y.1) else flipWord (L (.inr y.1))) fun c => c.elim0
      have key : FramedChordSpace.glue hp (bracketSum R d L) =
          Gluing.glueSign p (word fun _ => false) • bracketSum R d L' := by
        rw [bracketSum, bracketSum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_zsmul, smul_comm]
        refine congrArg _ ((congrArg _ (classOf_word_fin ⟨word s, hcs s⟩)).trans
          ((FramedChordSpace.glue_ofDiagram_mk hp _).trans ?_))
        show Gluing.glueClass R d p (word s) = _
        rw [Gluing.glueClass, hsign]
        refine congrArg _ (congrArg _ (funext fun c => ?_))
        rcases c with c | c
        · simp only [Gluing.glueWord, Sum.elim_inl, L', expand_flatMap]
          refine List.flatMap_congr fun y _ => ?_
          unfold Gluing.piece
          split_ifs <;> simp [word, expand_flipWord]
        · exact c.elim0
      rw [key]
      refine Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨L', fun b => ?_, rfl⟩)
      have h := hp.sum_pieces fun s => (names (L (.inr s))).count b
      rw [← hL b, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add]
      refine (Finset.sum_congr rfl fun c _ => ?_).trans h
      simp only [L', Sum.elim_inl, names_flatMap, List.count_flatMap, Function.comp_def]
      refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
      split_ifs <;> simp [names_flipWord]
    · rw [bracketSum, map_sum]
      refine sum_mem fun s _ => ?_
      rw [classOf, dif_neg fun h => hc fun a => Eq.trans (Finset.sum_congr rfl fun c _ =>
        (perm_expand _ s (L c)).count_eq a) (h.2 a)]
      simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The words of two families, the second below the first. -/
def stackWord {m : ℕ} {α α' β β' : Type*}
    (L : (Skeleton.strands m).Component → List (α ⊕ β × α × α))
    (L' : (Skeleton.strands m).Component → List (α' ⊕ β' × α' × α'))
    (c : (Skeleton.strands m).Component) :
    List ((α ⊕ α') ⊕ (β ⊕ β') × (α ⊕ α') × (α ⊕ α')) :=
  mapWord .inr .inr (L' c) ++ mapWord .inl .inl (L c)

/-- Stacked words have each bracket of either family once. -/
theorem count_names_stackWord {m : ℕ} {α α' β β' : Type*} [DecidableEq β] [DecidableEq β']
    {L : (Skeleton.strands m).Component → List (α ⊕ β × α × α)}
    {L' : (Skeleton.strands m).Component → List (α' ⊕ β' × α' × α')}
    (hL : ∀ b, ∑ c, (names (L c)).count b = 1) (hL' : ∀ b, ∑ c, (names (L' c)).count b = 1) :
    ∀ b, ∑ c, @List.count _ instBEqOfDecidableEq b (names (stackWord L L' c)) = 1 := by
  rintro (b | b)
  · refine (Finset.sum_congr rfl fun c _ => ?_).trans (hL b)
    simp [stackWord, names_append, names_mapWord, List.count_map_of_injective, Sum.inl_injective,
      List.count_eq_zero]
  · refine (Finset.sum_congr rfl fun c _ => ?_).trans (hL' b)
    simp [stackWord, names_append, names_mapWord, List.count_map_of_injective, Sum.inr_injective,
      List.count_eq_zero]

/-- The stack of two alternating sums is the alternating sum of the stacked words. -/
theorem stack_bracketSum {m i j : ℕ} {β β' : Type*} [DecidableEq β] [Fintype β] [DecidableEq β']
    [Fintype β'] (L : (Skeleton.strands m).Component → List (Fin i ⊕ β × Fin i × Fin i))
    (L' : (Skeleton.strands m).Component → List (Fin j ⊕ β' × Fin j × Fin j)) :
    FramedChordSpace.stack (bracketSum R i L) (bracketSum R j L') =
      bracketSum R (i + j) (stackWord L L') := by
  symm
  simp only [bracketSum, map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply,
    Finset.smul_sum]
  refine ((Equiv.sumArrowEquivProdArrow β β' Bool).symm.sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul]
  refine congrArg₂ _ ?_ ?_
  · simp only [BracketWord.sign, Fintype.prod_sum_type, mul_comm]
    rfl
  · by_cases hw : (∀ a, ∑ c, (expand s (L c)).count a = 2) ∧
      ∀ a, ∑ c, (expand t (L' c)).count a = 2
    · let w : ChordWord (Skeleton.strands m) (Fin i) := ⟨fun c => expand s (L c), hw.1⟩
      let w' : ChordWord (Skeleton.strands m) (Fin j) := ⟨fun c => expand t (L' c), hw.2⟩
      rw [show (fun c => expand s (L c)) = w.word from rfl,
        show (fun c => expand t (L' c)) = w'.word from rfl, classOf_word_fin w,
        classOf_word_fin w', FramedChordSpace.stack_ofDiagram, ChordDiagram.stack_mk,
        ← classOf_word]
      refine congrArg _ (funext fun c => ?_)
      simp [stackWord, ChordWord.stack, w, w', expand_append, expand_mapWord, Function.comp_def]
    · have hzero : classOf R i (fun c => expand s (L c)) = 0 ∨
          classOf R j (fun c => expand t (L' c)) = 0 := by
        rcases not_and_or.1 hw with h | h
        · exact .inl (dif_neg fun h' => h h'.2)
        · exact .inr (dif_neg fun h' => h h'.2)
      rw [classOf, dif_neg fun h => hw ?_]
      · rcases hzero with h | h <;> simp [h]
      refine ⟨fun a => Eq.trans ?_ (h.2 (.inl a)), fun a => Eq.trans ?_ (h.2 (.inr a))⟩ <;>
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp only [stackWord, expand_append, expand_mapWord, List.count_append]
        simp [List.count_map_of_injective, Sum.inl_injective, Sum.inr_injective,
          List.count_eq_zero, Function.comp_def]

/-- Stacking adds the numbers of brackets. -/
theorem stack_mem_bracketSpan {m i j v' : ℕ} {x : FramedChordSpace R (Skeleton.strands m) i}
    {y : FramedChordSpace R (Skeleton.strands m) j}
    (hx : x ∈ bracketSpan R (Skeleton.strands m) v i)
    (hy : y ∈ bracketSpan R (Skeleton.strands m) v' j) :
    FramedChordSpace.stack x y ∈ bracketSpan R (Skeleton.strands m) (v + v') (i + j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L, hL, rfl⟩ := hx
      obtain ⟨L', hL', rfl⟩ := hy
      rw [stack_bracketSum]
      exact bracketSum_mem_bracketSpan (stackWord L L') (by simp) (by simp)
        (count_names_stackWord hL hL')
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy
  | zero => simp
  | add x z _ _ hx hz => rw [map_add, LinearMap.add_apply]; exact add_mem hx hz
  | smul r x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx

namespace LMO

open LeggedGraph JacobiDiagram

variable {R : Type} [CommRing R] [Algebra ℚ R] {n k d v : ℕ}

/-- `ι_n` sends an alternating sum to zero once some circle has fewer points than `2n` and its
brackets. -/
theorem iotaChord_bracketSum_eq_zero_of_lt
    {L : (Skeleton.circles k).Component → List (Fin d ⊕ Fin v × Fin d × Fin d)}
    (hL : ∀ b, ∑ c, (names (L c)).count b = 1) {c : Fin k}
    (hlt : (expand (fun _ => false) (L (.inl c))).length < 2 * n + (names (L (.inl c))).length) :
    iotaChord R n k d (bracketSum R d L) = 0 := by
  by_cases hc : ∀ a, ∑ c, (expand (fun _ => false) (L c)).count a = 2
  swap
  · rw [bracketSum, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [classOf, dif_neg fun h => hc fun a => Eq.trans (Finset.sum_congr rfl fun c _ =>
      (perm_expand _ s (L c)).count_eq a) (h.2 a)]
    simp
  have hcs : ∀ (s : Fin v → Bool) a, ∑ c, (expand s (L c)).count a = 2 := fun s a =>
    (Finset.sum_congr rfl fun c _ => (perm_expand s _ (L c)).count_eq a).trans (hc a)
  let w : (Fin v → Bool) → ChordWord (Skeleton.circles k) (Fin d) :=
    fun s => ⟨fun c => expand s (L c), hcs s⟩
  let m : Fin k → ℕ := fun i => ((w fun _ => false).word (.inl i)).length
  have hlen : ∀ (s : Fin v → Bool) i, ((w s).word (.inl i)).length = m i :=
    fun s i => length_expand s _ _
  have hb : ∀ b, ∑ i, (names (L (.inl i))).count b = 1 := fun b => by
    rw [← hL b, Fintype.sum_sum_type]
    simp
  have hc' : ¬2 * n + (names (L (.inl c))).length ≤ m c := Nat.not_le.2 hlt
  have hval : iotaChord R n k d (bracketSum R d L) =
      ∑ s, BracketWord.sign s • iotaDiagram R n (w s).toJacobiDiagram := by
    rw [bracketSum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_zsmul, show (fun c => expand s (L c)) = (w s).word from rfl, classOf_word_fin,
      iotaChord_ofDiagram]
  rw [hval]
  let G := cls R (w fun _ => false).toJacobiDiagram.skeletonGraph
  let g : (Fin v → Bool) → ∀ i, LeggedSpace R (Fin (m i)) := fun s i =>
    mapLegsCls R (flipPerm s (m i) 0 (L (.inl i))) (forest R n (m i))
  let F : (Fin v → Bool) → LeggedSpace R (Fin (m c)) → TrivalentSpace R := fun s u =>
    TrivalentSpace.ofLegged (pairCls (-(2 * n : R)) G
      (familyCls R (fun i => Fin (m i)) (Function.update (g s) c u)))
  let Λ : (Fin v → Bool) → LeggedSpace R (Fin (m c)) →+ TrivalentSpace R := fun s =>
    AddMonoidHom.ofMapSub (F s) fun a b => by
      simp only [F]
      rw [familyCls_sub _ (Function.update (g s) c a) (Function.update (g s) c b)
        (Function.update (g s) c (a - b)) c (by simp) (fun i hi => by simp [hi])
        (fun i hi => by simp [hi])]
      exact map_sub (TrivalentSpace.ofLegged ∘ₗ pairCls (-(2 * n : R)) G) _ _
  have hterm : ∀ s, iotaDiagram R n (w s).toJacobiDiagram = Λ s (g s c) := fun s => by
    rw [iotaDiagram_of_places (w fun _ => false) (w s) m (hlen s)
      (Equiv.sigmaCongrRight fun i => flipPerm s (m i) 0 (L (.inl i))) fun q =>
        (getElem?_expand (L (.inl q.1)) (length_expand s _ _).le q.2).symm,
      circleForests, ← familyCls_mapLegsCls]
    exact congrArg (fun u => TrivalentSpace.ofLegged (pairCls _ G (familyCls R _ u)))
      (Function.update_eq_self c (g s)).symm
  simp only [hterm]
  refine sum_sign_forest_eq_zero (fun x hx => ?_) (L (.inl c))
    (show (expand (fun _ => false) (L (.inl c))).length = m c from rfl) ?_
    (Nat.lt_of_not_le hc') Λ fun b hbc t => ?_
  · have : algebraMap ℚ R (1 / 2) • (2 : R) • x = x := by
      rw [smul_smul, show (2 : R) = algebraMap ℚ R 2 by rw [map_ofNat], ← map_mul]
      norm_num
    rw [← this, two_smul, ← two_nsmul, hx, smul_zero]
  · exact List.nodup_iff_count_le_one.2 fun b =>
      (Finset.single_le_sum (f := fun i => (names (L (.inl i))).count b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans (hb b).le
  · have hg : ∀ u, Function.update (g (Function.update t b (!t b))) c u =
        Function.update (g t) c u := fun u => funext fun i => by
      by_cases hi : i = c
      · subst hi; simp
      rw [Function.update_of_ne hi, Function.update_of_ne hi]
      refine congrArg (fun e => mapLegsCls R e _) (flipPerm_congr _ _ fun b' hb' => ?_)
      refine Function.update_of_ne ?_ _ _
      rintro rfl
      have h1 := List.count_pos_iff.2 hbc
      have h2 := List.count_pos_iff.2 hb'
      have h3 := Finset.sum_le_sum_of_subset
        (f := fun i => (names (L (.inl i))).count b') (Finset.subset_univ {i, c})
      rw [Finset.sum_pair hi, hb] at h3
      omega
    exact AddMonoidHom.ext fun u => congrArg (fun f => TrivalentSpace.ofLegged
      (pairCls _ G (familyCls R _ f))) (hg u)

/-- `ι_n` sends sums with more than `2n` brackets above degree `n`. -/
theorem iotaChord_mem_degreeGTIdeal_of_mem_bracketSpan (h : 2 * n < v)
    {x : FramedChordSpace R (Skeleton.circles k) d}
    (hx : x ∈ bracketSpan R (Skeleton.circles k) v d) :
    iotaChord R n k d x ∈ degreeGTIdeal R n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    by_cases hc : ∀ a, ∑ c, (expand (fun _ => false) (L c)).count a = 2
    swap
    · rw [bracketSum, map_sum]
      refine sum_mem fun s _ => ?_
      rw [classOf, dif_neg fun h => hc fun a => Eq.trans (Finset.sum_congr rfl fun c _ =>
        (perm_expand _ s (L c)).count_eq a) (h.2 a)]
      simp
    have hcs : ∀ (s : Fin v → Bool) a, ∑ c, (expand s (L c)).count a = 2 := fun s a =>
      (Finset.sum_congr rfl fun c _ => (perm_expand s _ (L c)).count_eq a).trans (hc a)
    let w : (Fin v → Bool) → ChordWord (Skeleton.circles k) (Fin d) :=
      fun s => ⟨fun c => expand s (L c), hcs s⟩
    let m : Fin k → ℕ := fun i => ((w fun _ => false).word (.inl i)).length
    have hval : iotaChord R n k d (bracketSum R d L) =
        ∑ s, BracketWord.sign s • iotaDiagram R n (w s).toJacobiDiagram := by
      rw [bracketSum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_zsmul, show (fun c => expand s (L c)) = (w s).word from rfl, classOf_word_fin,
        iotaChord_ofDiagram]
    have hlen : ∀ (s : Fin v → Bool) i, ((w s).word (.inl i)).length = m i :=
      fun s i => length_expand s _ _
    have hb : ∀ b, ∑ i, (names (L (.inl i))).count b = 1 := fun b => by
      rw [← hL b, Fintype.sum_sum_type]
      simp
    by_cases hcase : ∀ i, 2 * n + (names (L (.inl i))).length ≤ m i
    · rw [hval]
      refine sum_mem fun s _ => zsmul_mem ?_ _
      refine TrivalentSpace.ofLegged_mem_degreeGTIdeal ?_
        (pairCls_skeletonGraph_mem_vertexPart (w s).toJacobiDiagram)
      have hv : v = ∑ i, (names (L (.inl i))).length := by
        calc v = ∑ b : Fin v, ∑ i, (names (L (.inl i))).count b := by simp [hb]
          _ = ∑ i, ∑ b : Fin v, (names (L (.inl i))).count b := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ => by
            simpa using Multiset.sum_count_eq_card (s := Finset.univ)
              (m := (names (L (.inl i)) : Multiset (Fin v))) (by simp)
      refine h.trans_le (hv ▸ le_add_left (Finset.sum_le_sum fun i _ => ?_))
      show _ ≤ ((w s).word (.inl i)).length - 2 * n
      have := hcase i
      rw [hlen]
      omega
    · obtain ⟨c, hc'⟩ := not_forall.1 hcase
      rw [iotaChord_bracketSum_eq_zero_of_lt hL (c := c) (Nat.lt_of_not_le hc')]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_of_tower_mem _ r hx

/-- The class of a series whose parts have more than `2n` brackets is zero. -/
theorem iotaSeries_eq_zero_of_mem_bracketSpan (h : 2 * n < v)
    (J : ∀ d, FramedChordSpace R (Skeleton.circles k) d)
    (hJ : ∀ d, J d ∈ bracketSpan R (Skeleton.circles k) v d) : iotaSeries n J = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2
    (sum_mem fun d _ => iotaChord_mem_degreeGTIdeal_of_mem_bracketSpan h (hJ d))

end LMO

end Canon.FiniteType
