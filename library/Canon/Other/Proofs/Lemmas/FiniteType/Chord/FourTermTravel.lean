import Canon.Other.Proofs.FiniteType.ChordSpace

/-!
# Tools for the four-term relation

`ChordWord.classOf` reads the class of a diagram off a family of words, and `travel` is the sum
that a travelling chord end collects on one word. A four-term sum is a sum of `travel`s, and
`travel`s over all possible fixed chords telescope.
-/

noncomputable section

namespace Canon.FiniteType

variable {X : Skeleton} {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
  {M : Type*} [AddCommGroup M] {R : Type*} [CommRing R] {n : ℕ}

namespace ChordWord

/-- The class in the framed space of the diagram drawn by a family of words; zero if these are
no chord word with `n` chords, which is not the case in any use. -/
def classOf (R : Type*) [CommRing R] (n : ℕ) (w : X.Component → List α) :
    FramedChordSpace R X n :=
  if h : Fintype.card α = n ∧ ∀ a, ∑ c, (w c).count a = 2 then
    FramedChordSpace.ofDiagram R ((⟨w, h.2⟩ : ChordWord X α).diagram h.1)
  else 0

theorem classOf_word (w : ChordWord X α) (h : Fintype.card α = n) :
    classOf R n w.word = FramedChordSpace.ofDiagram R (w.diagram h) :=
  dif_pos ⟨h, w.count_eq_two⟩

theorem classOf_word_fin (w : ChordWord X (Fin n)) :
    classOf R n w.word = FramedChordSpace.ofDiagram R (.mk w) := by
  rw [classOf_word w (Fintype.card_fin n), w.diagram_eq_mk _ (Equiv.refl _)]
  exact congrArg _ (congrArg _ (ChordWord.ext (funext fun c => by simp)))

theorem classOf_congr {w : X.Component → List α} {w' : X.Component → List β} (e : α ≃ β)
    (h : ∀ c, X.SameOrder c ((w c).map e) (w' c)) : classOf R n w = classOf R n w' := by
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr e
  have hcount : ∀ a, ∑ c, (w' c).count (e a) = ∑ c, (w c).count a := fun a =>
    Finset.sum_congr rfl fun c _ => by
      rw [← (h c).perm.count_eq, List.count_map_of_injective _ _ e.injective]
  by_cases hw : Fintype.card α = n ∧ ∀ a, ∑ c, (w c).count a = 2
  · have hw' : Fintype.card β = n ∧ ∀ b, ∑ c, (w' c).count b = 2 :=
      ⟨hcard ▸ hw.1, fun b => by rw [← e.apply_symm_apply b, hcount, hw.2]⟩
    rw [classOf, dif_pos hw, classOf, dif_pos hw']
    exact congrArg _ ((diagram_eq_iff _ _).2 ⟨e, h⟩)
  · rw [classOf, dif_neg hw, classOf, dif_neg fun hw' =>
      hw ⟨hcard.trans hw'.1, fun a => by rw [← hcount, hw'.2]⟩]

theorem classOf_congr_order {w w' : X.Component → List α}
    (h : ∀ c, X.SameOrder c (w c) (w' c)) : classOf R n w = classOf R n w' :=
  classOf_congr (Equiv.refl α) fun c => by simpa using h c

end ChordWord

omit [Fintype α] [Fintype β] in
theorem count_map {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).count (f a) = l.count a :=
  List.count_map_of_injective l f hf a

omit [DecidableEq β] [Fintype α] [Fintype β] in
/-- Counting in a word made of two mapped words with disjoint images. -/
theorem count_append_left {γ : Type*} [DecidableEq γ] {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hfg : ∀ x y, g y ≠ f x) (u : List α) (v : List β) (a : α) :
    (u.map f ++ v.map g).count (f a) = u.count a ∧
      (v.map g ++ u.map f).count (f a) = u.count a := by
  have : (v.map g).count (f a) = 0 := by simp [List.count_eq_zero, hfg a]
  simp [List.count_append, count_map hf, this]

/-- The sum, over the occurrences of `a` in the list, of `g` of the list with `m` put just after
that occurrence less `g` of the list with `m` put just before it. -/
def travel (a m : α) : List α → (List α → M) → M
  | [], _ => 0
  | x :: l, g =>
    (if x = a then g (x :: m :: l) - g (m :: x :: l) else 0) + travel a m l fun r => g (x :: r)

omit [Fintype α] in
theorem travel_eq_sum (a m : α) (l : List α) (g : List α → M) :
    travel a m l g = ∑ i : Fin l.length, if l.get i = a then
      g (l.insertIdx (i + 1) m) - g (l.insertIdx i m) else 0 := by
  induction l generalizing g with
  | nil => simp [travel]
  | cons x l ih =>
    simp [travel, ih, Fin.sum_univ_succ]
    rfl

omit [Fintype α] in
theorem travel_append (a m : α) (u v : List α) (g : List α → M) :
    travel a m (u ++ v) g =
      travel a m u (fun r => g (r ++ v)) + travel a m v (fun r => g (u ++ r)) := by
  induction u generalizing g with
  | nil => simp [travel]
  | cons x u ih => simp [travel, ih, add_assoc]

omit [Fintype α] [Fintype β] in
theorem travel_map {f : α → β} (hf : Function.Injective f) (a m : α) (l : List α)
    (g : List β → M) : travel (f a) (f m) (l.map f) g = travel a m l (fun r => g (r.map f)) := by
  induction l generalizing g with
  | nil => simp [travel]
  | cons x l ih => simp [travel, ih, hf.eq_iff]

omit [Fintype α] in
theorem travel_eq_zero {a m : α} {l : List α} (h : a ∉ l) (g : List α → M) :
    travel a m l g = 0 := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    rw [List.mem_cons, not_or] at h
    simp [travel, ih h.2, Ne.symm h.1]

omit [Fintype α] in
theorem travel_self (m : α) (l : List α) (g : List α → M) : travel m m l g = 0 := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    simp only [travel, ih, add_zero]
    split_ifs with hx
    · subst hx
      exact sub_self _
    · rfl

/-- Over all possible fixed chords, the moves of a travelling end along a word telescope. -/
theorem sum_travel (m : α) (l : List α) (g : List α → M) :
    ∑ a, travel a m l g = g (l ++ [m]) - g (m :: l) := by
  induction l generalizing g with
  | nil => simp [travel]
  | cons x l ih => simp [travel, Finset.sum_add_distrib, ih]

omit [Fintype α] in
theorem travel_add (a m : α) (l : List α) (g g' : List α → M) :
    travel a m l (fun r => g r + g' r) = travel a m l g + travel a m l g' := by
  induction l generalizing g g' with
  | nil => simp [travel]
  | cons x l ih => by_cases hx : x = a <;> simp [travel, hx, ih] <;> abel

omit [Fintype α] in
theorem travel_map_addHom {N : Type*} [AddCommGroup N] (φ : M →+ N) (a m : α) (l : List α)
    (g : List α → M) : travel a m l (fun r => φ (g r)) = φ (travel a m l g) := by
  induction l generalizing g with
  | nil => simp [travel]
  | cons x l ih => by_cases hx : x = a <;> simp [travel, ih, hx]

omit [DecidableEq α] [Fintype α] in
/-- A travelling end on a joined word travels on each of the pieces. -/
theorem travel_flatMap {κ M : Type*} [DecidableEq κ] [DecidableEq α] [AddCommGroup M]
    {S : List κ} (hS : S.Nodup) (a b : α) (v : κ → List α) (g : List α → M) :
    travel a b (S.flatMap v) g =
      (S.map fun i => travel a b (v i) fun r => g (S.flatMap (Function.update v i r))).sum := by
  induction S generalizing g with
  | nil => simp [travel]
  | cons i S ih =>
    obtain ⟨hi, hS⟩ := List.nodup_cons.1 hS
    rw [List.flatMap_cons, travel_append, ih hS, List.map_cons, List.sum_cons]
    refine congrArg₂ _ (congrArg _ (funext fun r => congrArg g ?_))
      (congrArg List.sum (List.map_congr_left fun t ht => congrArg _ (funext fun r => ?_)))
    · rw [List.flatMap_cons, Function.update_self]
      refine congrArg _ (List.flatMap_congr fun t ht => ?_)
      rw [Function.update_of_ne fun h : t = i => hi (h ▸ ht)]
    · rw [List.flatMap_cons, Function.update_of_ne fun h : i = t => hi (h ▸ ht)]

namespace FourTermData

theorem sum_fixedEnds (T : FourTermData X n) (f : ChordDiagram X n → M)
    (F : (X.Component → List (Fin n)) → M)
    (hF : ∀ w : ChordWord X (Fin n), F w.word = f (.mk w)) :
    ∑ p ∈ T.fixedEnds, (f (T.insertAfter p) - f (T.insertBefore p)) =
      ∑ c, travel T.fixedChord T.movingChord (T.word c)
        fun l => F (Function.update T.word c l) := by
  simp only [travel_eq_sum, fixedEnds, Finset.sum_filter, Fintype.sum_sigma, insertAfter,
    insertBefore, ← hF]
  rfl

end FourTermData

/-- The four-term relation in the framed space, read on words with arbitrary chord names. -/
theorem sum_travel_classOf_eq_zero (word : X.Component → List α) (a m : α) (ham : a ≠ m)
    (hcard : Fintype.card α = n)
    (hcount : ∀ b, ∑ c, (word c).count b = if b = m then 1 else 2) :
    ∑ c, travel a m (word c) (fun l => ChordWord.classOf R n (Function.update word c l)) = 0 := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let T : FourTermData X n :=
    { word := fun c => (word c).map e
      fixedChord := e a
      movingChord := e m
      fixedChord_ne_movingChord := e.injective.ne ham
      count_eq := fun b => by
        rw [← e.apply_symm_apply b]
        simp only [List.count_map_of_injective _ _ e.injective, e.injective.eq_iff]
        exact hcount _ }
  have h0 := T.sum_fixedEnds (FramedChordSpace.ofDiagram R) (ChordWord.classOf R n)
    fun w => ChordWord.classOf_word_fin w
  rw [FramedChordSpace.satisfiesFourTerm_ofDiagram R T] at h0
  rw [h0]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [travel_map e.injective]
  refine congrArg _ (funext fun r => ChordWord.classOf_congr e fun d => .of_eq ?_)
  by_cases hd : d = c <;> simp [T, hd]

end Canon.FiniteType
