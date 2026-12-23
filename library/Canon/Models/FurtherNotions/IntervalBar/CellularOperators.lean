import Canon.InfinityCat.RegularBimodule
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.BarConstruction
import Canon.Lemmas.FactorizationHomology.AssocRL.Inert
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# The steps of the cellular objects over `[2]` as operators of `AssocRL`

A monotone map `φ : [a] → [2]` without jumps has at most one step from `0` to `1`, then steps
inside `1`, and then at most one step from `1` to `2`.  These steps get the colours `L`, `M` and
`R`, and a morphism of such maps yields a morphism of the category of operators of `AssocRL`.  The
steps inside `0` and inside `2` belong to the outer algebras of a pair of bimodules and are left
out.

## Main definitions and results

* `ComparisonTheorems.IntervalModules.Cellular.steps`: the functor from the cellular objects over `[2]` to
  the operators of `AssocRL`, with `ComparisonTheorems.IntervalModules.Cellular.isInert_steps_map`.
* `ComparisonTheorems.IntervalModules.Cellular.stepsIncl`: the inclusion of these steps in all steps.
* `ComparisonTheorems.IntervalModules.Cellular.barSteps`: the steps of `0, 1, …, 1, 2` are the family
  `(M, A, …, A, N)`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat ComparisonTheorems.IntervalAlgebra AssocRL
  AssocRL.Operators

noncomputable section

namespace ComparisonTheorems.IntervalModules.Cellular

section Sorted

variable {X Y Z : Operators.{u}}

/-- A morphism is *sorted* if its map is monotone away from the base point and its fibres are listed
in increasing order of their numbers. -/
structure IsSorted (f : X ⟶ Y) : Prop where
  /-- The fibres are listed in increasing order. -/
  fibre : ∀ j, (Hom.fibre f j).Pairwise (· < ·)
  /-- The map is monotone away from the base point. -/
  mono : ∀ {i i' j j'}, Hom.map f i = some j → Hom.map f i' = some j' → i ≤ i' → j ≤ j'

/-- A sorted morphism is determined by its map. -/
theorem IsSorted.hom_ext {f g : X ⟶ Y} (hf : IsSorted f) (hg : IsSorted g)
    (h : Hom.map f = Hom.map g) : f = g :=
  Hom.ext h (funext fun j => (hf.fibre j).eq_of_mem_iff (hg.fibre j) fun i => by
    rw [Hom.mem_fibre, Hom.mem_fibre, h])

/-- The identity is sorted. -/
theorem isSorted_id : IsSorted (𝟙 X) :=
  ⟨fun _ => List.pairwise_singleton _ _, fun h h' hi =>
    (Option.some.inj h).symm.trans_le (hi.trans_eq (Option.some.inj h'))⟩

/-- A composite of sorted morphisms is sorted. -/
theorem IsSorted.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsSorted f) (hg : IsSorted g) :
    IsSorted (f ≫ g) := by
  refine ⟨fun k => List.pairwise_flatMap.2 ⟨fun j _ => hf.fibre j, (hg.fibre k).imp ?_⟩,
    fun {i i' k k'} h h' hi => ?_⟩
  · intro j j' hj i hi i' hi'
    exact lt_of_not_ge fun h => hj.not_ge (hf.mono ((Hom.mem_fibre f).1 hi')
      ((Hom.mem_fibre f).1 hi) h)
  obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨j', hj', hk'⟩ := Option.bind_eq_some_iff.1 h'
  exact hg.mono hk hk' (hf.mono hj hj' hi)

/-- The first element of an increasing list is the minimum. -/
theorem head?_eq_some {m : ℕ} {l : List (Fin m)} (hl : l.Pairwise (· < ·)) {i : Fin m}
    (hi : i ∈ l) (h : ∀ i' ∈ l, i ≤ i') : l.head? = some i := by
  cases l with
  | nil => simp at hi
  | cons a l =>
    rcases List.mem_cons.1 hi with rfl | hi
    · rfl
    · exact absurd (h a List.mem_cons_self) (not_le.2 ((List.pairwise_cons.1 hl).1 i hi))

/-- The last element of an increasing list is the maximum. -/
theorem getLast?_eq_some {m : ℕ} {l : List (Fin m)} (hl : l.Pairwise (· < ·)) {i : Fin m}
    (hi : i ∈ l) (h : ∀ i' ∈ l, i' ≤ i) : l.getLast? = some i := by
  rcases l.eq_nil_or_concat' with rfl | ⟨l, a, rfl⟩
  · simp at hi
  · rcases List.mem_append.1 hi with hi | hi
    · exact absurd (h a (by simp)) (not_le.2 ((List.pairwise_append.1 hl).2.2 i hi a
        (List.mem_singleton_self a)))
    · rw [List.mem_singleton.1 hi, List.getLast?_concat]

/-- The morphism of a partial map whose fibres are listed in increasing order. -/
def sortedHom (α : Fin X.card → Option (Fin Y.card))
    (h : ∀ i j, α i = some j → (X.colour i = .M ∨ X.colour i = Y.colour j) ∧
      (X.colour i = .L → ∀ i', α i' = some j → i ≤ i') ∧
        (X.colour i = .R → ∀ i', α i' = some j → i' ≤ i)) : X ⟶ Y :=
  ⟨(α, fun j => (List.finRange _).filter (α · = some j)), fun j =>
    have hm (i) : i ∈ (List.finRange X.card).filter (α · = some j) ↔ α i = some j := by simp
    have hl := (List.pairwise_lt_finRange X.card).filter (α · = some j)
    ⟨(List.nodup_finRange _).filter _, hm, fun i hi =>
      ⟨(h i j ((hm i).1 hi)).1,
        fun hL => head?_eq_some hl hi fun i' hi' => (h i j ((hm i).1 hi)).2.1 hL i' ((hm i').1 hi'),
        fun hR => getLast?_eq_some hl hi fun i' hi' =>
          (h i j ((hm i).1 hi)).2.2 hR i' ((hm i').1 hi')⟩⟩⟩

end Sorted

section Steps

/-- The extended values of a monotone map are monotone. -/
theorem monotone_valFn {a b : SimplexCategory} (f : a ⟶ b) : Monotone (DeltaN.valFn f) :=
  fun _ _ h => f.toOrderHom.monotone (Fin.mk_le_mk.2 (min_le_min_right _ h))

/-- The extended values of a composite. -/
theorem valFn_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (k : ℕ) :
    DeltaN.valFn (f ≫ g) k = DeltaN.valFn g (DeltaN.valFn f k) :=
  (DeltaN.valFn_eq g (f.toOrderHom _)).symm

/-- The cut of a map of intervals, on the numbers of the steps. -/
theorem cut_map_iff {x y : (DeltaN.{u} 1)ᵒᵖ} (f : x ⟶ y)
    (i : Fin (DeltaN.numCells x.unop.shape)) (j : Fin (DeltaN.numCells y.unop.shape)) :
    (DeltaN.cut.{u} 1).map f i = some j ↔
      DeltaN.valFn (f.unop 0) j ≤ i ∧ (i : ℕ) + 1 ≤ DeltaN.valFn (f.unop 0) (j + 1) := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv x.unop.shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv y.unop.shape).surjective j
  refine (DeltaN.cut_map_eq_some_iff f.unop c d).trans ?_
  rw [DeltaN.cellEquiv_one, DeltaN.cellEquiv_one]
  have e₁ := DeltaN.valFn_eq (f.unop 0) (d 0).castSucc
  have e₂ := DeltaN.valFn_eq (f.unop 0) (d 0).succ
  rw [Fin.val_castSucc] at e₁
  rw [Fin.val_succ] at e₂
  rw [e₁, e₂]
  refine ⟨fun h => ⟨(h 0).1, (h 0).2⟩, fun h k => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact ⟨h.1, h.2⟩

variable (X Y : (DeltaN.CellOver.{u} DeltaN.two)ᵒᵖ)

/-- The value of a monotone map to `[2]` at a point. -/
def label (k : ℕ) : ℕ :=
  DeltaN.valFn (X.unop.obj.hom 0) k

/-- The number of steps of a monotone map. -/
abbrev numSteps : ℕ :=
  DeltaN.numCells X.unop.obj.left.shape

/-- The values of a monotone map increase. -/
theorem label_le_succ (k : ℕ) : label X k ≤ label X (k + 1) :=
  monotone_valFn _ (Nat.le_succ k)

/-- The values of a monotone map to `[2]` are at most `2`. -/
theorem label_le_two (k : ℕ) : label X k ≤ 2 :=
  DeltaN.valFn_le _ k

/-- The values of a cellular object have no jumps. -/
theorem label_succ_le (k : ℕ) : label X (k + 1) ≤ label X k + 1 := by
  rcases lt_or_ge k (X.unop.obj.left.shape 0).len with h | h
  · have := X.unop.property 0 ⟨k, h⟩
    rw [← DeltaN.valFn_eq, ← DeltaN.valFn_eq] at this
    exact this
  · refine (le_of_eq ?_).trans (Nat.le_succ _)
    exact congrArg (fun z => ((X.unop.obj.hom 0).toOrderHom z : ℕ))
      (Fin.ext ((min_eq_right (h.trans (Nat.le_succ k))).trans (min_eq_right h).symm))

/-- The steps with an end over `1`. -/
def midSteps : Finset (Fin (numSteps X)) :=
  Finset.univ.filter fun i => label X i = 1 ∨ label X (i + 1) = 1

/-- A step has an end over `1` if the map has the value `1` at one of its two points. -/
theorem mem_midSteps {i : Fin (numSteps X)} :
    i ∈ midSteps X ↔ label X i = 1 ∨ label X (i + 1) = 1 := by
  simp [midSteps]

/-- The steps with an end over `1`, in increasing order. -/
def step (i : Fin (midSteps X).card) : Fin (numSteps X) :=
  (midSteps X).orderIsoOfFin rfl i

/-- The numbered steps have an end over `1`. -/
theorem step_mem (i : Fin (midSteps X).card) : step X i ∈ midSteps X :=
  ((midSteps X).orderIsoOfFin rfl i).2

/-- The steps with an end over `1` are numbered from left to right. -/
theorem step_le_step {i j : Fin (midSteps X).card} : step X i ≤ step X j ↔ i ≤ j :=
  ((midSteps X).orderIsoOfFin rfl).le_iff_le

/-- Different numbers belong to different steps. -/
theorem step_injective : Function.Injective (step X) :=
  fun _ _ h => ((midSteps X).orderIsoOfFin rfl).injective (Subtype.ext h)

/-- Every step with an end over `1` has a number. -/
theorem exists_step_eq {i : Fin (numSteps X)} (h : i ∈ midSteps X) : ∃ j, step X j = i :=
  ⟨((midSteps X).orderIsoOfFin rfl).symm ⟨i, h⟩, by
    rw [step, OrderIso.apply_symm_apply]⟩

/-- The colour of a step. -/
def stepColour (i : ℕ) : Colour :=
  if label X i = 0 then .L else if label X (i + 1) = 2 then .R else .M

variable {X Y}

/-- The cut functor on cellular objects over `[2]`. -/
abbrev cellCut : (DeltaN.CellOver.{u} DeltaN.two)ᵒᵖ ⥤ FinPtd.{u} :=
  ((DeltaN.cellular.{u} DeltaN.two).ι ⋙ Over.forget (DeltaN.of.{u} DeltaN.two)).op ⋙ DeltaN.cut 1

/-- The map of points of a morphism of cellular objects. -/
def pointMap (f : X ⟶ Y) : Y.unop.obj.left.shape 0 ⟶ X.unop.obj.left.shape 0 :=
  f.unop.hom.left 0

/-- A morphism of cellular objects keeps the values. -/
theorem label_eq (f : X ⟶ Y) (k : ℕ) :
    label Y k =
      label X (DeltaN.valFn (pointMap f) k) := by
  have h : Y.unop.obj.hom 0 = pointMap f ≫ X.unop.obj.hom 0 :=
    congrFun (Over.w f.unop.hom).symm 0
  rw [label, h, valFn_comp, label]

/-- A step goes to the step that covers it. -/
theorem cellCut_map_iff (f : X ⟶ Y) {i : Fin (numSteps X)} {j : Fin (numSteps Y)} :
    cellCut.map f i = some j ↔ DeltaN.valFn (pointMap f) j ≤ i ∧
      (i : ℕ) + 1 ≤ DeltaN.valFn (pointMap f) (j + 1) :=
  cut_map_iff (x := op X.unop.obj.left) (y := op Y.unop.obj.left) f.unop.hom.left.op i j

/-- The labels at the ends of a step and of the step that covers it. -/
theorem labels_of_cut (f : X ⟶ Y) {i : Fin (numSteps X)} {j : Fin (numSteps Y)}
    (h : cellCut.map f i = some j) :
    label Y j ≤ label X i ∧ label X (i + 1) ≤ label Y (j + 1) := by
  obtain ⟨h₁, h₂⟩ := (cellCut_map_iff f).1 h
  rw [label_eq f j, label_eq f (j + 1)]
  exact ⟨monotone_valFn _ h₁, monotone_valFn _ h₂⟩

/-- A step that covers a step with an end over `1` has an end over `1`. -/
theorem mem_midSteps_of_cut (f : X ⟶ Y) {i : Fin (numSteps X)} {j : Fin (numSteps Y)}
    (h : cellCut.map f i = some j) (hi : i ∈ midSteps X) : j ∈ midSteps Y := by
  have h₁ := labels_of_cut f h
  have h₂ := label_succ_le Y j
  have h₃ := label_le_succ X i
  rw [mem_midSteps] at hi ⊢
  omega

/-- The steps with an end over `1`, under a morphism of cellular objects. -/
def stepMap (f : X ⟶ Y) (i : Fin (midSteps X).card) : Option (Fin (midSteps Y).card) :=
  (cellCut.map f (step X i)).bind fun j : Fin (numSteps Y) =>
    if h : j ∈ midSteps Y then some (((midSteps Y).orderIsoOfFin rfl).symm ⟨j, h⟩) else none

/-- On the steps with an end over `1`, the map of numbers is the cut. -/
theorem stepMap_eq_some_iff (f : X ⟶ Y) {i : Fin (midSteps X).card} {j : Fin (midSteps Y).card} :
    stepMap f i = some j ↔ cellCut.map f (step X i) = some (step Y j) := by
  refine Option.bind_eq_some_iff.trans ⟨fun ⟨k, hk, h⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · split_ifs at h with hk'
    rw [hk, ← Option.some.inj h, step, OrderIso.apply_symm_apply]
    rfl
  · rw [dif_pos (step_mem Y j)]
    exact congrArg some (((midSteps Y).orderIsoOfFin rfl).symm_apply_apply j)

/-- The steps that a step covers give a multimorphism to its colour. -/
theorem stepMap_colour (f : X ⟶ Y) (i : Fin (midSteps X).card) (j : Fin (midSteps Y).card)
    (h : stepMap f i = some j) :
    (stepColour X (step X i) = .M ∨ stepColour X (step X i) = stepColour Y (step Y j)) ∧
      (stepColour X (step X i) = .L → ∀ i', stepMap f i' = some j → i ≤ i') ∧
        (stepColour X (step X i) = .R → ∀ i', stepMap f i' = some j → i' ≤ i) := by
  have h₁ := labels_of_cut f ((stepMap_eq_some_iff f).1 h)
  have h₂ := label_succ_le Y (step Y j)
  have h₃ := label_le_succ X (step X i)
  have h₄ := label_le_two Y (step Y j + 1)
  have h₅ := label_succ_le X (step X i)
  have hi := (mem_midSteps X).1 (step_mem X i)
  unfold stepColour
  refine ⟨?_, fun hL i' _ => ?_, fun hR i' _ => ?_⟩
  · split_ifs <;> first | (exact .inl rfl) | (exact .inr rfl) | omega
  · have h₀ : label X (step X i) = 0 := by
      by_contra h
      rw [if_neg h] at hL
      split_ifs at hL
    refine (step_le_step X).1 (le_of_not_gt fun hlt => ?_)
    have h₆ := monotone_valFn (X.unop.obj.hom 0) (Nat.succ_le_of_lt (Fin.lt_def.1 hlt))
    have h₇ := label_le_succ X (step X i')
    have h₈ := (mem_midSteps X).1 (step_mem X i')
    change label X (step X i' + 1) ≤ label X (step X i) at h₆
    omega
  · have h₀ : label X (step X i + 1) = 2 := by
      by_contra h
      rw [if_neg h] at hR
      split_ifs at hR
    refine (step_le_step X).1 (le_of_not_gt fun hlt => ?_)
    have h₆ := monotone_valFn (X.unop.obj.hom 0) (Nat.succ_le_of_lt (Fin.lt_def.1 hlt))
    have h₇ := label_le_succ X (step X i')
    have h₈ := (mem_midSteps X).1 (step_mem X i')
    have h₉ := label_le_two X (step X i' + 1)
    change label X (step X i + 1) ≤ label X (step X i') at h₆
    omega

variable (X) in
/-- The steps with an end over `1`, with their colours. -/
abbrev stepsObj : Operators.{u} :=
  .of fun i : Fin (midSteps X).card => stepColour X (step X i)

/-- The morphism of the steps of a morphism of cellular objects. -/
abbrev stepsHom (f : X ⟶ Y) : stepsObj X ⟶ stepsObj Y :=
  sortedHom (X := stepsObj X) (Y := stepsObj Y) (stepMap f) (stepMap_colour f)

/-- A morphism of cellular objects gives a sorted morphism of their steps. -/
theorem isSorted_stepsHom (f : X ⟶ Y) : IsSorted (stepsHom f) := by
  refine ⟨fun j => (List.pairwise_lt_finRange _).filter _, fun {i i' j j'} h h' hi => ?_⟩
  obtain ⟨h₁, -⟩ := (cellCut_map_iff f).1 ((stepMap_eq_some_iff f).1 h)
  obtain ⟨-, h₂⟩ := (cellCut_map_iff f).1 ((stepMap_eq_some_iff f).1 h')
  refine (step_le_step Y).1 (le_of_not_gt fun hlt => ?_)
  have h₃ := monotone_valFn (pointMap f) (Nat.succ_le_of_lt (Fin.lt_def.1 hlt))
  have h₄ := Fin.le_def.1 ((step_le_step X).2 hi)
  change DeltaN.valFn (pointMap f) (step Y j' + 1) ≤ _ at h₃
  omega

/-- The functor from the cellular objects over `[2]` to the operators of `AssocRL` that keeps the
steps with an end over `1`. -/
def steps : (DeltaN.CellOver.{u} DeltaN.two)ᵒᵖ ⥤ Operators.{u} where
  obj X := stepsObj X
  map f := stepsHom f
  map_id X := (isSorted_stepsHom (𝟙 X)).hom_ext isSorted_id (funext fun i =>
    (stepMap_eq_some_iff (𝟙 X)).2 (congrFun (cellCut.map_id X) (step X i)))
  map_comp {X Y Z} f g := (isSorted_stepsHom (f ≫ g)).hom_ext
    ((isSorted_stepsHom f).comp (isSorted_stepsHom g)) (funext fun i => Option.ext fun k => by
      have hc : cellCut.map (f ≫ g) (step X i) = (cellCut.map f (step X i)).bind (cellCut.map g) :=
        congrFun (cellCut.map_comp f g) (step X i)
      refine (stepMap_eq_some_iff (f ≫ g)).trans ?_
      rw [hc]
      refine Option.bind_eq_some_iff.trans (Iff.trans ?_ Option.bind_eq_some_iff.symm)
      constructor
      · rintro ⟨j, hj, hk⟩
        obtain ⟨j, rfl⟩ := exists_step_eq Y (mem_midSteps_of_cut f hj (step_mem X i))
        exact ⟨j, (stepMap_eq_some_iff f).2 hj, (stepMap_eq_some_iff g).2 hk⟩
      · rintro ⟨j, hj, hk⟩
        exact ⟨_, (stepMap_eq_some_iff f).1 hj, (stepMap_eq_some_iff g).1 hk⟩)

/-- The inclusion of the steps with an end over `1` in all steps. -/
def stepsIncl : steps.{u} ⋙ AssocRL.Operators.forget ⟶ cellCut where
  app X := fun i => some (step X i)
  naturality X Y f := funext fun i => Option.ext fun k => by
    refine Option.bind_eq_some_iff.trans ⟨?_, fun h => ?_⟩
    · rintro ⟨j, hj, hk⟩
      rw [← Option.some.inj hk]
      exact (stepMap_eq_some_iff f).1 hj
    · obtain ⟨j, rfl⟩ := exists_step_eq Y (mem_midSteps_of_cut f h (step_mem X i))
      exact ⟨j, (stepMap_eq_some_iff f).2 h, rfl⟩

/-- A monotone map from `[a]` has `a` steps. -/
theorem numSteps_eq : numSteps X = (X.unop.obj.left.shape 0).len := by
  simp [DeltaN.numCells]

/-- The inclusion of an interval keeps the labels. -/
theorem labels_of_isInert (f : X ⟶ Y) (hf : DeltaN.IsInert f.unop.hom.left)
    {i : Fin (numSteps X)} {j : Fin (numSteps Y)} (h : cellCut.map f i = some j) :
    label X i = label Y j ∧ label X (i + 1) = label Y (j + 1) := by
  obtain ⟨h₁, h₂⟩ := (cellCut_map_iff f).1 h
  have hj : (j : ℕ) < (Y.unop.obj.left.shape 0).len := j.is_lt.trans_eq numSteps_eq
  have e₁ : DeltaN.valFn (pointMap f) j = _ + (j : ℕ) :=
    (DeltaN.valFn_eq (pointMap f) (Fin.castSucc ⟨j, hj⟩)).trans (hf 0 (Fin.castSucc ⟨j, hj⟩))
  have e₂ : DeltaN.valFn (pointMap f) (j + 1) = _ + ((j : ℕ) + 1) :=
    (DeltaN.valFn_eq (pointMap f) (Fin.succ ⟨j, hj⟩)).trans (hf 0 (Fin.succ ⟨j, hj⟩))
  have e₃ : DeltaN.valFn (pointMap f) j = i := by omega
  have e₄ : DeltaN.valFn (pointMap f) (j + 1) = i + 1 := by omega
  rw [label_eq f j, label_eq f (j + 1), e₃, e₄]
  exact ⟨rfl, rfl⟩

/-- The inclusion of an interval goes to an inert morphism. -/
theorem isInert_steps_map (f : X ⟶ Y) (hf : DeltaN.IsInert f.unop.hom.left) :
    IsInert (steps.map f) := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · obtain ⟨i, hi, hu⟩ : ∃! i : Fin (numSteps X), cellCut.map f i = some (step Y j) :=
      DeltaN.existsUnique_cut_map_eq_some_of_isInert hf (step Y j)
    have hl := labels_of_isInert f hf hi
    obtain ⟨i, rfl⟩ := exists_step_eq X ((mem_midSteps X).2 (by
      rw [hl.1, hl.2]
      exact (mem_midSteps Y).1 (step_mem Y j)))
    exact ⟨i, (stepMap_eq_some_iff f).2 hi, fun i' h' =>
      step_injective X (hu _ ((stepMap_eq_some_iff f).1 h'))⟩
  · have hl := labels_of_isInert f hf ((stepMap_eq_some_iff f).1 h)
    change stepColour X (step X i) = stepColour Y (step Y j)
    rw [stepColour, stepColour, hl.1, hl.2]

end Steps

section Bar

/-- The image of a step under products of neighbouring factors covers it. -/
theorem barFun_map' {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) (i : Fin (a + 2)) :
    DeltaN.barFun f (SimplexCategory.II.map' f i).castSucc ≤ i.castSucc ∧
      i.succ ≤ DeltaN.barFun f (SimplexCategory.II.map' f i).succ := by
  obtain ⟨y, hy⟩ | hy := Fin.eq_castSucc_or_eq_last (SimplexCategory.II.map' f i)
  · obtain ⟨h₁, h₂⟩ := (SimplexCategory.II.map'_eq_castSucc_iff f i y).1 hy
    rw [hy]
    refine ⟨?_, ?_⟩
    · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨z, rfl⟩
      · exact Fin.zero_le _
      · exact (DeltaN.barFun_mid f z.castSucc).trans_le
          (Fin.succ_le_castSucc_iff.2 (h₂ _ Fin.castSucc_lt_succ))
    · exact (Fin.succ_le_succ_iff.2 h₁).trans_eq (DeltaN.barFun_mid f y).symm
  · have h := (SimplexCategory.II.map'_eq_last_iff f i).1 hy
    rw [hy]
    exact ⟨(DeltaN.barFun_mid f (Fin.last b)).trans_le (Fin.succ_le_castSucc_iff.2 (h _)),
      (Fin.le_last _).trans_eq (DeltaN.barFun_last f).symm⟩

variable (X : (DeltaN.{u} 1)ᵒᵖ)

/-- The values of the monotone map `0, 1, …, 1, 2`. -/
theorem label_bar : label (DeltaN.bar.op.obj X) 0 = 0 ∧
    (∀ k ≤ (X.unop.shape 0).len, label (DeltaN.bar.op.obj X) (k + 1) = 1) ∧
      label (DeltaN.bar.op.obj X) ((X.unop.shape 0).len + 2) = 2 := by
  refine ⟨rfl, fun k hk => ?_, ?_⟩
  · exact (DeltaN.valFn_eq (DeltaN.barCell (X.unop.shape 0))
      (Fin.castSucc ⟨k, Nat.lt_succ_of_le hk⟩).succ).trans
        (congrArg Fin.val (DeltaN.barCellFun_mid _ ⟨k, Nat.lt_succ_of_le hk⟩))
  · exact (DeltaN.valFn_eq (DeltaN.barCell (X.unop.shape 0)) (Fin.last _).succ).trans
      (congrArg Fin.val (DeltaN.barCellFun_last _))

/-- Every step of `0, 1, …, 1, 2` has an end over `1`. -/
theorem mem_midSteps_bar (i : Fin (numSteps (DeltaN.bar.op.obj X))) :
    i ∈ midSteps (DeltaN.bar.op.obj X) := by
  obtain ⟨-, h, -⟩ := label_bar X
  have hi : (i : ℕ) < (X.unop.shape 0).len + 2 := i.is_lt.trans_eq numSteps_eq
  rw [mem_midSteps]
  rcases Nat.eq_zero_or_pos i with h₀ | h₀
  · rw [h₀]
    exact .inr (h 0 (Nat.zero_le _))
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
    rw [hk]
    exact .inl (h k (by omega))

/-- The steps of the monotone map `0, 1, …, 1, 2`. -/
def barStep (i : Fin ((X.unop.shape 0).len + 2)) : Fin (midSteps (DeltaN.bar.op.obj X)).card :=
  ((midSteps (DeltaN.bar.op.obj X)).orderIsoOfFin rfl).symm
    ⟨Fin.cast numSteps_eq.symm i, mem_midSteps_bar X _⟩

/-- The steps of `0, 1, …, 1, 2` are numbered from left to right without gaps. -/
theorem step_barStep (i : Fin ((X.unop.shape 0).len + 2)) :
    step (DeltaN.bar.op.obj X) (barStep X i) = Fin.cast numSteps_eq.symm i := by
  rw [step, barStep, OrderIso.apply_symm_apply]

/-- The numbers of the steps of `0, 1, …, 1, 2` increase. -/
theorem barStep_le_barStep {i j : Fin ((X.unop.shape 0).len + 2)} :
    barStep X i ≤ barStep X j ↔ i ≤ j := by
  rw [← step_le_step, step_barStep, step_barStep]
  rfl

/-- Every number belongs to one step of `0, 1, …, 1, 2`. -/
theorem barStep_bijective : Function.Bijective (barStep X) := by
  refine ⟨fun i j h => le_antisymm ((barStep_le_barStep X).1 h.le) ((barStep_le_barStep X).1 h.ge),
    fun j => ⟨Fin.cast numSteps_eq (step (DeltaN.bar.op.obj X) j),
      step_injective _ (step_barStep X _)⟩⟩

/-- The colours of the steps of `0, 1, …, 1, 2` are those of the family `(M, A, …, A, N)`. -/
theorem stepColour_barStep (i : Fin ((X.unop.shape 0).len + 2)) :
    stepColour (DeltaN.bar.op.obj X) (step (DeltaN.bar.op.obj X) (barStep X i)) = barColour i := by
  obtain ⟨h₀, h₁, h₂⟩ := label_bar X
  rw [step_barStep, stepColour, barColour]
  change (if label (DeltaN.bar.op.obj X) (i : ℕ) = 0 then _ else
    if label (DeltaN.bar.op.obj X) ((i : ℕ) + 1) = 2 then _ else _) = _
  induction i using Fin.cases with
  | zero => exact (if_pos h₀).trans (if_pos rfl).symm
  | succ i =>
    rw [if_neg (by rw [Fin.val_succ, h₁ i (by omega)]; decide), if_neg (Fin.succ_ne_zero i)]
    induction i using Fin.lastCases with
    | last => exact (if_pos h₂).trans (if_pos (Fin.succ_last _)).symm
    | cast i =>
      rw [if_neg (by rw [Fin.val_succ, h₁ _ (by simp)]; decide),
        if_neg (by simp [Fin.ext_iff]; omega)]

/-- The morphisms of the two-sided bar construction multiply neighbouring factors. -/
theorem cellCut_map_barStep {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y)
    (i : Fin ((X.unop.shape 0).len + 2)) :
    cellCut.map (DeltaN.bar.op.map f) (step _ (barStep X i)) =
      some (step _ (barStep Y (SimplexCategory.II.map' (f.unop 0).toOrderHom i))) := by
  obtain ⟨h₁, h₂⟩ := barFun_map' (f.unop 0).toOrderHom i
  rw [step_barStep, step_barStep]
  exact (cellCut_map_iff _).2
    ⟨(DeltaN.valFn_eq (DeltaN.barMap (f.unop 0)) (Fin.castSucc _)).trans_le h₁,
      LE.le.trans_eq h₂ (DeltaN.valFn_eq (DeltaN.barMap (f.unop 0)) (Fin.succ _)).symm⟩

/-- The steps of the monotone map `0, 1, …, 1, 2` are the family `(M, A, …, A, N)`. -/
abbrev barStepsHom : (toSmallSimplex.{u} ⋙ barFunctor).obj X ⟶ (DeltaN.bar.op ⋙ steps).obj X :=
  sortedHom (X := .of (barColour (a := (X.unop.shape 0).len)))
    (Y := stepsObj (DeltaN.bar.op.obj X)) (fun i => some (barStep X i)) fun i j h => by
      obtain rfl := Option.some.inj h
      refine ⟨.inr (stepColour_barStep X i).symm, fun _ i' h' => ?_, fun _ i' h' => ?_⟩
      · exact ((barStep_bijective X).1 (Option.some.inj h')).ge
      · exact ((barStep_bijective X).1 (Option.some.inj h')).le

/-- The comparison of the family `(M, A, …, A, N)` with the steps is sorted. -/
theorem isSorted_barStepsHom : IsSorted (barStepsHom X) :=
  ⟨fun _ => (List.pairwise_lt_finRange _).filter _, fun h h' hi => by
    rw [← Option.some.inj h, ← Option.some.inj h']
    exact (barStep_le_barStep X).2 hi⟩

/-- The structure maps of the two-sided bar construction are sorted. -/
theorem isSorted_barFunctor_map {I J : AsSmall.{u} SimplexCategoryᵒᵖ} (f : I ⟶ J) :
    IsSorted (barFunctor.map f) :=
  ⟨fun j => pairwise_sortedFibre _ j, fun h h' hi => by
    rw [← Option.some.inj h, ← Option.some.inj h']
    exact SimplexCategory.II.monotone_map' _ hi⟩

/-- The steps of the monotone maps `0, 1, …, 1, 2` are the families `(M, A, …, A, N)`. -/
def barSteps : toSmallSimplex.{u} ⋙ barFunctor ⟶ DeltaN.bar.op ⋙ steps where
  app X := barStepsHom X
  naturality X Y f := by
    refine ((isSorted_barFunctor_map _).comp (isSorted_barStepsHom Y)).hom_ext
      ((isSorted_barStepsHom X).comp (isSorted_stepsHom _)) (funext fun i => ?_)
    exact ((stepMap_eq_some_iff (DeltaN.bar.op.map f)).2 (cellCut_map_barStep f i)).symm

/-- The families `(M, A, …, A, N)` and the steps agree up to the numbers of their members. -/
theorem isInert_barSteps_app : IsInert (barSteps.app X) := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · obtain ⟨i, rfl⟩ := (barStep_bijective X).2 j
    exact ⟨i, rfl, fun i' h => (barStep_bijective X).1 (Option.some.inj h)⟩
  · rw [← Option.some.inj h]
    exact (stepColour_barStep X i).symm

end Bar

end ComparisonTheorems.IntervalModules.Cellular
