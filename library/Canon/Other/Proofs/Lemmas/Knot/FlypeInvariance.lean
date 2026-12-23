import Canon.Other.Proofs.Knot.Diagram.Flype
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SumPlanarity
import Canon.Other.Proofs.Lemmas.Knot.TurnOver

/-!
# What a flype keeps

A diagram before a flype is the numerator closure of a sum of a tangle, a crossing and a second
tangle; after it, the second tangle is turned over and the crossing is on its other side. Counting
labellings shows that the two diagrams have as many pieces, as many components, and as many
pieces after any crossing is cut out, so they are reduced together. Both are planar, and when
they are connected they alternate together.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum Function

variable {b : ℕ}

/-- The rule that a map of the slots of each crossing leaves the values unchanged. -/
def stepRule {n : ℕ} (g : Fin n → Fin 4 → Fin 4) (c : Fin n) (v : Fin 4 → ZMod 2) : Prop :=
  ∀ s, v (g c s) = v s

/-- Turning a tangle over reverses its ends and the slots at each crossing. -/
theorem labellingCount_turnOver (T : UnorientedVirtualTangleDiagram 4) {δ : ZMod 2}
    (R : Fin T.numCrossings → (Fin 4 → ZMod 2) → Prop) (e : Fin 4 → ZMod 2) :
    T.turnOver.labellingCount δ R e =
      T.labellingCount δ (fun c v => R c fun s => v (1 - s)) (e ∘ Fin.rev) := by
  refine congrArg (2 ^ T.numFreeCircles * ·) ?_
  set φ : (Fin T.numCrossings × Fin 4) ⊕ Fin 4 ≃ (Fin T.numCrossings × Fin 4) ⊕ Fin 4 :=
    Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.subLeft 1)) Fin.revPerm
  refine Set.ncard_congr (fun f _ => fun x => f (φ.symm x)) ?_ ?_ ?_
  · rintro f ⟨h₁, h₂, h₃⟩
    refine ⟨fun x => ?_, fun c => ?_, fun i => ?_⟩
    · refine Eq.trans ?_ (h₁ (φ.symm x))
      exact congrArg f (congrArg (fun z => φ.symm (T.edge z)) (φ.apply_symm_apply x).symm)
    · convert h₂ c using 1
      funext s
      exact congrArg f (φ.symm_apply_apply (inl (c, s)))
    · exact h₃ (Fin.rev i)
  · exact fun f g _ _ h => φ.symm.surjective.injective_comp_right h
  · rintro g ⟨h₁, h₂, h₃⟩
    refine ⟨fun x => g (φ x), ⟨fun x => ?_, fun c => ?_, fun i => ?_⟩,
      funext fun x => congrArg g (φ.apply_symm_apply x)⟩
    · exact (congrArg g (φ.apply_symm_apply _)).trans (h₁ (φ x))
    · exact h₂ c
    · exact (h₃ (Fin.rev i)).trans (congrArg e (Fin.rev_rev i))

/-- For rules that leave values unchanged along maps which reflect into their inverses, a turned
over tangle has the labellings of the tangle with the ends reversed. -/
theorem labellingCount_turnOver_stepRule (T : UnorientedVirtualTangleDiagram 4)
    {g : Fin T.numCrossings → Fin 4 → Fin 4}
    (hg : ∀ c s, g c (1 - g c (1 - s)) = s) (e : Fin 4 → ZMod 2) :
    T.turnOver.labellingCount 0 (stepRule g) e =
      T.labellingCount 0 (stepRule g) ![e 3, e 2, e 1, e 0] := by
  refine (labellingCount_turnOver T _ e).trans (congrArg₂ (T.labellingCount 0) ?_ ?_)
  · funext c v
    refine propext ⟨fun h s => ?_, fun h s => ?_⟩
    · have h' := h (1 - g c s)
      simp only [sub_sub_cancel] at h'
      have e' : g c (1 - g c s) = 1 - s := by
        simpa using hg c (1 - s)
      rw [e', sub_sub_cancel] at h'
      exact h'.symm
    · have h' := h (1 - g c s)
      have e' : g c (1 - g c s) = 1 - s := by simpa using hg c (1 - s)
      rw [e'] at h'
      exact h'.symm
  · funext i
    fin_cases i <;> rfl

/-- Values constant across each crossing, or across each pair of opposite slots, add up to zero
there, so the ends of such a labelling have an even sum. -/
theorem labellingCount_stepRule_eq_zero (D : UnorientedVirtualTangleDiagram b)
    {g : Fin D.numCrossings → Fin 4 → Fin 4} (hg : ∀ c, g c = (· + 1) ∨ g c = (· + 2))
    {e : Fin b → ZMod 2} (he : ∑ i, e i ≠ 0) : D.labellingCount 0 (stepRule g) e = 0 := by
  refine labellingCount_eq_zero_of_sum_ne (fun c v h => ?_) he
  have key : ∀ v : Fin 4 → ZMod 2,
      ((∀ s, v (s + 1) = v s) → ∑ s, v s = 0) ∧ ((∀ s, v (s + 2) = v s) → ∑ s, v s = 0) := by
    decide
  rcases hg c with hc | hc
  exacts [(key v).1 fun s => by simpa [hc] using h s, (key v).2 fun s => by simpa [hc] using h s]

/-- Adding one everywhere keeps the rules that leave values unchanged. -/
theorem labellingCount_stepRule_translate (D : UnorientedVirtualTangleDiagram b)
    (g : Fin D.numCrossings → Fin 4 → Fin 4) (e : Fin b → ZMod 2) :
    D.labellingCount 0 (stepRule g) (fun i => e i + 1) = D.labellingCount 0 (stepRule g) e := by
  rw [labellingCount_translate (R := stepRule g) (e := e)]
  congr 1
  funext c v
  simp [stepRule]

/-- The labelling count of a numerator closure, for rules that keep values along maps of
slots. -/
noncomputable def closureCount (T : UnorientedVirtualTangleDiagram 4)
    (g : Fin T.numCrossings → Fin 4 → Fin 4) : ℕ :=
  (T.joinLastEnds (b := 2)).joinLastEnds.labellingCount 0 (stepRule g) Fin.elim0

/-- The count of a numerator closure gives the number of classes of the edges and the slot maps
together with the free circles. -/
theorem closureCount_eq_pow (T : UnorientedVirtualTangleDiagram 4)
    {g : Fin T.numCrossings → Fin 4 → Fin 4} (hg : ∀ c, Injective (g c)) :
    T.closureCount g = 2 ^ (numClassesUnder T.numeratorClosure.edge
      (fun x : Fin T.numCrossings × Fin 4 => ((x.1, g x.1 x.2) : Fin T.numCrossings × Fin 4)) +
        T.numeratorClosure.numFreeCircles) :=
  labellingCount_toUnorientedDiagram (T.joinLastEnds (b := 2)).joinLastEnds _
    (g := fun s c => g c s) hg fun _ _ => Iff.rfl

private theorem step_addCases_left {n m : ℕ} (f : Fin n → Fin 4 → Fin 4)
    (h : Fin m → Fin 4 → Fin 4) :
    stepRule (Fin.addCases f h) ∘ Fin.castAdd m = stepRule f := by
  funext c v
  simp [stepRule]

private theorem step_addCases_right {n m : ℕ} (f : Fin n → Fin 4 → Fin 4)
    (h : Fin m → Fin 4 → Fin 4) :
    stepRule (Fin.addCases f h) ∘ Fin.natAdd n = stepRule h := by
  funext c v
  simp [stepRule]

variable (T₁ T₂ : UnorientedVirtualTangleDiagram 4) (p : Bool)
  (g₁ : Fin T₁.numCrossings → Fin 4 → Fin 4) (g₂ : Fin T₂.numCrossings → Fin 4 → Fin 4)
  (gc : Fin 4 → Fin 4)

/-- The slot maps of the crossings before a flype. -/
def stepsBefore : Fin ((T₁.numCrossings + 1) + T₂.numCrossings) → Fin 4 → Fin 4 :=
  Fin.addCases (Fin.addCases g₁ fun _ => gc) g₂

/-- The slot maps of the crossings after a flype. -/
def stepsAfter : Fin ((T₁.numCrossings + T₂.numCrossings) + 1) → Fin 4 → Fin 4 :=
  Fin.addCases (Fin.addCases g₁ g₂) fun _ => gc

private theorem crossing_count (a b c d : ZMod 2) :
    ((singleCrossing p).labellingCount 0 (stepRule fun _ => (· + 1)) ![a, b, c, d] =
        if a = b ∧ b = c ∧ c = d then 1 else 0) ∧
      ((singleCrossing p).labellingCount 0 (stepRule fun _ => (· + 2)) ![a, b, c, d] =
        if a = c ∧ b = d then 1 else 0) ∧
      (singleCrossing p).labellingCount 0 (stepRule fun _ => id) ![a, b, c, d] = 1 := by
  classical
  have key : ∀ (k : Fin 4) (a b c d : ZMod 2),
      ((∀ s, ![a, b, c, d] (s + 1 + k) + 0 = ![a, b, c, d] (s + k) + 0) ↔
        a = b ∧ b = c ∧ c = d) ∧
      ((∀ s, ![a, b, c, d] (s + 2 + k) + 0 = ![a, b, c, d] (s + k) + 0) ↔ a = c ∧ b = d) := by
    decide
  exact ⟨(labellingCount_singleCrossing p (stepRule fun _ => (· + 1)) _).trans
      (if_congr (key _ a b c d).1 rfl rfl),
    (labellingCount_singleCrossing p (stepRule fun _ => (· + 2)) _).trans
      (if_congr (key _ a b c d).2 rfl rfl),
    (labellingCount_singleCrossing p (stepRule fun _ => id) _).trans (if_pos fun _ => rfl)⟩

private theorem sum_two (f : ZMod 2 → ℕ) : ∑ a, f a = f 0 + f 1 := Fin.sum_univ_two f

private theorem before_eq :
    ((T₁.sum (singleCrossing p)).sum T₂).closureCount (stepsBefore T₁ T₂ g₁ g₂ gc) =
      ∑ x, ∑ y, ∑ u, ∑ v, (∑ a, ∑ a', T₁.labellingCount 0 (stepRule g₁) ![x, a, a', y] *
        (singleCrossing p).labellingCount 0 (stepRule fun _ => gc) ![a, u, v, a']) *
          T₂.labellingCount 0 (stepRule g₂) ![u, x, y, v] := by
  refine (labellingCount_numeratorClosure _ _).trans ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [add_zero, add_zero]
  refine (labellingCount_sum (T₁.sum (singleCrossing p)) T₂ _ _).trans ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [add_zero, add_zero]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (labellingCount_sum T₁ (singleCrossing p) _ _).trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [add_zero, add_zero]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact congrArg₂ (T₁.labellingCount 0)
        ((congrArg (· ∘ Fin.castAdd _) (step_addCases_left _ _)).trans
          (step_addCases_left _ _)) rfl
    · exact congrArg₂ ((singleCrossing p).labellingCount 0)
        ((congrArg (· ∘ Fin.natAdd _) (step_addCases_left _ _)).trans
          (step_addCases_right _ _)) rfl
  · exact congrArg₂ (T₂.labellingCount 0) (step_addCases_right _ _) rfl

private theorem after_eq (hg₂ : ∀ c s, g₂ c (1 - g₂ c (1 - s)) = s) :
    ((T₁.sum T₂.turnOver).sum (singleCrossing p)).closureCount (stepsAfter T₁ T₂ g₁ g₂ gc) =
      ∑ x, ∑ y, ∑ u, ∑ v, (∑ a, ∑ a', T₁.labellingCount 0 (stepRule g₁) ![x, a, a', y] *
        T₂.labellingCount 0 (stepRule g₂) ![a', v, u, a]) *
          (singleCrossing p).labellingCount 0 (stepRule fun _ => gc) ![u, x, y, v] := by
  refine (labellingCount_numeratorClosure _ _).trans ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [add_zero, add_zero]
  refine (labellingCount_sum (T₁.sum T₂.turnOver) (singleCrossing p) _ _).trans ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [add_zero, add_zero]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (labellingCount_sum T₁ T₂.turnOver _ _).trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [add_zero, add_zero]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact congrArg₂ (T₁.labellingCount 0)
        ((congrArg (· ∘ Fin.castAdd _) (step_addCases_left _ _)).trans
          (step_addCases_left _ _)) rfl
    · refine Eq.trans ?_ (labellingCount_turnOver_stepRule T₂ hg₂ ![a, u, v, a'])
      exact congrArg₂ (T₂.turnOver.labellingCount 0)
        ((congrArg (· ∘ Fin.natAdd _) (step_addCases_left _ _)).trans
          (step_addCases_right _ _)) rfl
  · exact congrArg₂ ((singleCrossing p).labellingCount 0) (step_addCases_right _ _) rfl

/-- The counts before and after a flype agree, when values are kept across each crossing, across
each pair of opposite slots, or across all crossings but one. -/
theorem closureCount_flype
    (h : (∀ c, g₁ c = (· + 2)) ∧ (∀ c, g₂ c = (· + 2)) ∧ gc = (· + 2) ∨
      (∀ c, g₁ c = (· + 1)) ∧ (∀ c, g₂ c = (· + 1)) ∧ gc = id ∨
      gc = (· + 1) ∧ ((∀ c, g₁ c = (· + 1)) ∧ (∀ c, g₂ c = (· + 1) ∨ g₂ c = id) ∨
        (∀ c, g₁ c = (· + 1) ∨ g₁ c = id) ∧ ∀ c, g₂ c = (· + 1))) :
    ((T₁.sum (singleCrossing p)).sum T₂).closureCount (stepsBefore T₁ T₂ g₁ g₂ gc) =
      ((T₁.sum T₂.turnOver).sum (singleCrossing p)).closureCount
        (stepsAfter T₁ T₂ g₁ g₂ gc) := by
  have hs : ∀ g : Fin 4 → Fin 4, g = (· + 1) ∨ g = (· + 2) ∨ g = id →
      ∀ s, g (1 - g (1 - s)) = s := by
    rintro g (rfl | rfl | rfl) <;> decide
  have hg₂ : ∀ c s, g₂ c (1 - g₂ c (1 - s)) = s := fun c => hs _ <| by
    rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    exacts [.inr (.inl (h c)), .inl (h c), (h c).elim .inl (.inr ∘ .inr), .inl (h c)]
  rw [before_eq, after_eq _ _ _ _ _ _ hg₂]
  rcases h with ⟨-, -, rfl⟩ | ⟨h₁, h₂, rfl⟩ | ⟨rfl, h⟩
  · simp [(crossing_count p _ _ _ _).2.1, sum_two]
    ring
  · have t₁ : ∀ q r s, T₁.labellingCount 0 (stepRule g₁) ![1, q, r, s] =
        T₁.labellingCount 0 (stepRule g₁) ![0, q + 1, r + 1, s + 1] := fun q r s => by
      rw [← labellingCount_stepRule_translate T₁]
      congr 1; funext i; fin_cases i <;> rfl
    have t₂ : ∀ q r s, T₂.labellingCount 0 (stepRule g₂) ![1, q, r, s] =
        T₂.labellingCount 0 (stepRule g₂) ![0, q + 1, r + 1, s + 1] := fun q r s => by
      rw [← labellingCount_stepRule_translate T₂]
      congr 1; funext i; fin_cases i <;> rfl
    have z₁ : ∀ q r s, q + r + s ≠ 0 → T₁.labellingCount 0 (stepRule g₁) ![0, q, r, s] = 0 :=
      fun q r s h => labellingCount_stepRule_eq_zero T₁ (fun c => .inl (h₁ c))
        (by simpa [Fin.sum_univ_four] using h)
    have z₂ : ∀ q r s, q + r + s ≠ 0 → T₂.labellingCount 0 (stepRule g₂) ![0, q, r, s] = 0 :=
      fun q r s h => labellingCount_stepRule_eq_zero T₂ (fun c => .inl (h₂ c))
        (by simpa [Fin.sum_univ_four] using h)
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    simp (disch := decide) only [(crossing_count p _ _ _ _).2.2, sum_two, t₁, t₂, h11, zero_add,
      z₁, z₂]
    ring
  · rcases h with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · have z₁ : ∀ q r s t, q + r + s + t ≠ 0 →
          T₁.labellingCount 0 (stepRule g₁) ![q, r, s, t] = 0 := fun q r s t h =>
        labellingCount_stepRule_eq_zero T₁ (fun c => .inl (h₁ c))
          (by simpa [Fin.sum_univ_four] using h)
      simp (disch := decide) [(crossing_count p _ _ _ _).1, sum_two, z₁]
    · have z₂ : ∀ q r s t, q + r + s + t ≠ 0 →
          T₂.labellingCount 0 (stepRule g₂) ![q, r, s, t] = 0 := fun q r s t h =>
        labellingCount_stepRule_eq_zero T₂ (fun c => .inl (h₂ c))
          (by simpa [Fin.sum_univ_four] using h)
      simp (disch := decide) [(crossing_count p _ _ _ _).1, sum_two, z₂]

section Diagrams

variable (T : UnorientedVirtualTangleDiagram 4)

/-- Values constant across every crossing count the pieces of a numerator closure. -/
theorem closureCount_turn :
    T.closureCount (fun _ => (· + 1)) = 2 ^ T.numeratorClosure.numPieces :=
  closureCount_eq_pow T fun _ => add_left_injective 1

/-- Values equal at opposite slots count the components of a numerator closure. -/
theorem closureCount_opposite :
    T.closureCount (fun _ => (· + 2)) = 2 ^ T.numeratorClosure.numComponents :=
  closureCount_eq_pow T fun _ => add_left_injective 2

/-- A crossing of a numerator closure is nugatory exactly when cutting it out raises the count
of pieces. -/
theorem isNugatory_numeratorClosure_iff (c : Fin T.numCrossings) :
    T.numeratorClosure.IsNugatory c ↔
      T.closureCount (fun _ => (· + 1)) <
        T.closureCount (fun c' => if c' = c then id else (· + 1)) := by
  have hinj : ∀ c', Injective (if c' = c then id else (· + 1) : Fin 4 → Fin 4) := fun c' => by
    split_ifs
    exacts [injective_id, add_left_injective 1]
  have h : (fun x : Fin T.numCrossings × Fin 4 =>
      ((x.1, (if x.1 = c then id else (· + 1) : Fin 4 → Fin 4) x.2) :
        Fin T.numCrossings × Fin 4)) = T.numeratorClosure.turnExcept c := by
    funext x
    show _ = ite (x.1 = c) x (x.1, x.2 + 1)
    split_ifs <;> rfl
  rw [closureCount_turn, closureCount_eq_pow T hinj, h, Nat.pow_lt_pow_iff_right Nat.one_lt_two]
  exact (Nat.add_lt_add_iff_right).symm

private theorem addCases_const {n m : ℕ} {α : Sort*} (a : α) :
    Fin.addCases (fun _ : Fin n => a) (fun _ : Fin m => a) = fun _ => a :=
  funext fun c => Fin.addCases (fun i => Fin.addCases_left i) (fun i => Fin.addCases_right i) c

private theorem stepsBefore_const (a : Fin 4 → Fin 4) :
    stepsBefore T₁ T₂ (fun _ => a) (fun _ => a) a = fun _ => a := by
  funext d
  simp [stepsBefore, addCases_const]

private theorem stepsAfter_const (a : Fin 4 → Fin 4) :
    stepsAfter T₁ T₂ (fun _ => a) (fun _ => a) a = fun _ => a := by
  funext d
  simp [stepsAfter, addCases_const]

/-- A flype keeps the number of pieces. -/
theorem numPieces_flype :
    ((T₁.sum (singleCrossing p)).sum T₂).numeratorClosure.numPieces =
      ((T₁.sum T₂.turnOver).sum (singleCrossing p)).numeratorClosure.numPieces := by
  refine Nat.pow_right_injective (le_refl 2) ?_
  refine ((closureCount_turn _).symm.trans ?_).trans (closureCount_turn _)
  have h := closureCount_flype T₁ T₂ p (fun _ => (· + 1)) (fun _ => (· + 1)) (· + 1)
    (.inr (.inr ⟨rfl, .inl ⟨fun _ => rfl, fun _ => .inl rfl⟩⟩))
  exact (congrArg _ (stepsBefore_const T₁ T₂ _).symm).trans
    (h.trans (congrArg _ (stepsAfter_const T₁ T₂ _)))

/-- A flype keeps the number of components. -/
theorem numComponents_flype :
    ((T₁.sum (singleCrossing p)).sum T₂).numeratorClosure.numComponents =
      ((T₁.sum T₂.turnOver).sum (singleCrossing p)).numeratorClosure.numComponents := by
  refine Nat.pow_right_injective (le_refl 2) ?_
  refine ((closureCount_opposite _).symm.trans ?_).trans (closureCount_opposite _)
  have h := closureCount_flype T₁ T₂ p (fun _ => (· + 2)) (fun _ => (· + 2)) (· + 2)
    (.inl ⟨fun _ => rfl, fun _ => rfl, rfl⟩)
  exact (congrArg _ (stepsBefore_const T₁ T₂ _).symm).trans
    (h.trans (congrArg _ (stepsAfter_const T₁ T₂ _)))

/-- A flype keeps a diagram reduced. -/
theorem isReduced_flype :
    ((T₁.sum (singleCrossing p)).sum T₂).numeratorClosure.IsReduced ↔
      ((T₁.sum T₂.turnOver).sum (singleCrossing p)).numeratorClosure.IsReduced := by
  -- cutting out corresponding crossings raises the number of pieces in both diagrams or in neither
  have key : ∀ (c : Fin ((T₁.numCrossings + 1) + T₂.numCrossings))
      (c' : Fin ((T₁.numCrossings + T₂.numCrossings) + 1))
      (g₁ : Fin T₁.numCrossings → Fin 4 → Fin 4) (g₂ : Fin T₂.numCrossings → Fin 4 → Fin 4)
      (gc : Fin 4 → Fin 4),
      (stepsBefore T₁ T₂ g₁ g₂ gc = fun d => if d = c then id else (· + 1)) →
      (stepsAfter T₁ T₂ g₁ g₂ gc = fun d => if d = c' then id else (· + 1)) →
      ((∀ d, g₁ d = (· + 1)) ∧ (∀ d, g₂ d = (· + 1)) ∧ gc = id ∨
        gc = (· + 1) ∧ ((∀ d, g₁ d = (· + 1)) ∧ (∀ d, g₂ d = (· + 1) ∨ g₂ d = id) ∨
          (∀ d, g₁ d = (· + 1) ∨ g₁ d = id) ∧ ∀ d, g₂ d = (· + 1))) →
      (((T₁.sum (singleCrossing p)).sum T₂).numeratorClosure.IsNugatory c ↔
        ((T₁.sum T₂.turnOver).sum (singleCrossing p)).numeratorClosure.IsNugatory c') := by
    intro c c' g₁ g₂ gc hb ha hg
    refine (isNugatory_numeratorClosure_iff ((T₁.sum (singleCrossing p)).sum T₂) c).trans
      (Iff.trans ?_
        (isNugatory_numeratorClosure_iff ((T₁.sum T₂.turnOver).sum (singleCrossing p)) c').symm)
    rw [closureCount_turn, closureCount_turn, numPieces_flype]
    have h := closureCount_flype T₁ T₂ p g₁ g₂ gc (.inr hg)
    rw [hb, ha] at h
    exact h ▸ Iff.rfl
  have cut : ∀ (n : ℕ) (i d : Fin n), (if d = i then id else (· + 1) : Fin 4 → Fin 4) = (· + 1) ∨
      (if d = i then id else (· + 1) : Fin 4 → Fin 4) = id := fun n i d => by
    split_ifs
    exacts [.inr rfl, .inl rfl]
  have hleft := fun i : Fin T₁.numCrossings => key (Fin.castAdd _ (Fin.castAdd 1 i))
    (Fin.castAdd 1 (Fin.castAdd _ i)) (fun d => if d = i then id else (· + 1)) (fun _ => (· + 1))
    (· + 1)
    (funext fun d => Fin.addCases (fun d => Fin.addCases (fun d => by
        simp [stepsBefore, (Fin.castAdd_injective _ _).eq_iff]) (fun d => by
        simp [stepsBefore, Fin.ext_iff]; omega) d) (fun d => by
        simp [stepsBefore, Fin.ext_iff]; omega) d)
    (funext fun d => Fin.addCases (fun d => Fin.addCases (fun d => by
        simp [stepsAfter, (Fin.castAdd_injective _ _).eq_iff]) (fun d => by
        simp [stepsAfter, Fin.ext_iff]; omega) d) (fun d => by
        simp [stepsAfter, Fin.ext_iff]; omega) d)
    (.inr ⟨rfl, .inr ⟨cut _ i, fun _ => rfl⟩⟩)
  have hmid := fun i : Fin 1 => key (Fin.castAdd _ (Fin.natAdd _ i)) (Fin.natAdd _ i)
    (fun _ => (· + 1)) (fun _ => (· + 1)) id
    (funext fun d => Fin.addCases (fun d => Fin.addCases (fun d => by
        simp [stepsBefore, Fin.ext_iff]; omega) (fun d => by
        simp [stepsBefore, Subsingleton.elim d i]) d) (fun d => by
        simp [stepsBefore, Fin.ext_iff]; omega) d)
    (funext fun d => Fin.addCases (fun d => Fin.addCases (fun d => by
        simp [stepsAfter, Fin.ext_iff]; omega) (fun d => by
        simp [stepsAfter, Fin.ext_iff]; omega) d) (fun d => by
        simp [stepsAfter, Subsingleton.elim d i]) d)
    (.inl ⟨fun _ => rfl, fun _ => rfl, rfl⟩)
  have hright := fun i : Fin T₂.numCrossings => key (Fin.natAdd _ i)
    (Fin.castAdd 1 (Fin.natAdd _ i)) (fun _ => (· + 1)) (fun d => if d = i then id else (· + 1))
    (· + 1)
    (funext fun d => Fin.addCases (fun d => Fin.addCases (fun d => by
        simp [stepsBefore, Fin.ext_iff]; omega) (fun d => by
        simp [stepsBefore, Fin.ext_iff]; omega) d) (fun d => by
        simp [stepsBefore, (Fin.natAdd_injective _ _).eq_iff]) d)
    (funext fun d => Fin.addCases (fun d => Fin.addCases (fun d => by
        simp [stepsAfter, Fin.ext_iff]; omega) (fun d => by
        simp [stepsAfter, Fin.ext_iff]) d) (fun d => by
        simp [stepsAfter, Fin.ext_iff]; omega) d)
    (.inr ⟨rfl, .inl ⟨fun _ => rfl, cut _ i⟩⟩)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ : ∀ c : Fin ((T₁.numCrossings + T₂.numCrossings) + 1),
        ¬ ((T₁.sum T₂.turnOver).sum (singleCrossing p)).numeratorClosure.IsNugatory c := by
      intro c
      induction c using Fin.addCases with
      | left c =>
        induction c using Fin.addCases with
        | left i => exact fun hc => h _ ((hleft i).2 hc)
        | right i => exact fun hc => h _ ((hright i).2 hc)
      | right i => exact fun hc => h _ ((hmid i).2 hc)
    exact h₁
  · have h₁ : ∀ c : Fin ((T₁.numCrossings + 1) + T₂.numCrossings),
        ¬ ((T₁.sum (singleCrossing p)).sum T₂).numeratorClosure.IsNugatory c := by
      intro c
      induction c using Fin.addCases with
      | left c =>
        induction c using Fin.addCases with
        | left i => exact fun hc => h _ ((hleft i).1 hc)
        | right i => exact fun hc => h _ ((hmid i).1 hc)
      | right i => exact fun hc => h _ ((hright i).1 hc)
    exact h₁

end Diagrams

section Alternating

/-- The rule that the value at a slot is the parity of the slot. -/
def parityRule {n : ℕ} (_ : Fin n) (v : Fin 4 → ZMod 2) : Prop :=
  ∀ s : Fin 4, v s = ((s : ℕ) : ZMod 2)

/-- A numerator closure alternates exactly when its slot parities change along every edge. -/
theorem isAlternating_numeratorClosure_iff (T : UnorientedVirtualTangleDiagram 4) :
    T.numeratorClosure.IsAlternating ↔
      0 < (T.joinLastEnds (b := 2)).joinLastEnds.labellingCount 1 parityRule Fin.elim0 := by
  set D := (T.joinLastEnds (b := 2)).joinLastEnds
  have key : ∀ a b : Fin 4,
      ((a : ℕ) % 2 ≠ (b : ℕ) % 2) ↔ ((b : ℕ) : ZMod 2) = ((a : ℕ) : ZMod 2) + 1 := by decide
  have hedge : ∀ x, D.edge (inl x) = inl (T.numeratorClosure.edge x) := fun x => by
    show _ = inl (Equiv.sumEmpty _ _ (D.edge (inl x)))
    rcases D.edge (inl x) with y | i
    exacts [rfl, i.elim0]
  rw [labellingCount_pos_iff]
  constructor
  · intro h
    refine ⟨Sum.elim (fun x => ((x.2 : ℕ) : ZMod 2)) fun i => i.elim0, ?_, fun c s => rfl,
      fun i => i.elim0⟩
    rintro (x | i)
    · exact (congrArg (Sum.elim _ _) (hedge x)).trans ((key _ _).1 (h x))
    · exact i.elim0
  · rintro ⟨f, h₁, h₂, -⟩ ⟨c, s⟩
    refine (key _ _).2 ?_
    exact (h₂ _ _).symm.trans ((congrArg f (hedge (c, s))).symm.trans
      ((h₁ (inl (c, s))).trans (congrArg (· + 1) (h₂ c s))))

/-- In a planar tangle the checkerboard colouring turns an alternating labelling into one that is
constant across every crossing. -/
theorem IsPlanar.labellingCount_turn_pos {T : UnorientedVirtualTangleDiagram 4}
    (hT : T.IsPlanar) {e : Fin 4 → ZMod 2} (he : 0 < T.labellingCount 1 parityRule e)
    (k : ZMod 2) :
    0 < T.labellingCount 0 (stepRule fun _ => (· + 1))
      fun i => e i + ((i : ℕ) : ZMod 2) + k := by
  obtain ⟨f, h₁, h₂, h₃⟩ := labellingCount_pos_iff.1 he
  have hcyc : T.IsEdgeCycle fun _ => (1 : ZMod 2) :=
    ⟨fun _ => rfl, fun _ => (by decide : ∑ _s : Fin 4, (1 : ZMod 2) = 0)⟩
  obtain ⟨F, hF, hrim⟩ := hT.exists_potential hcyc
  have a₁ : F (inr 0) = F (inr 1) + 1 := hrim 1 0 rfl
  have a₂ : F (inr 1) = F (inr 2) + 1 := hrim 2 1 rfl
  have a₃ : F (inr 2) = F (inr 3) + 1 := hrim 3 2 rfl
  refine labellingCount_pos_iff.2 ⟨fun x => f x + F x + (F (inr 0) + k), fun x => ?_,
    fun c s => ?_, fun i => ?_⟩
  · have := hF.1 x
    have := h₁ x
    grind
  · have := hF.2 c s
    have := h₂ c (s + 1)
    have := h₂ c s
    have : (((s + 1 : Fin 4) : ℕ) : ZMod 2) = ((s : ℕ) : ZMod 2) + 1 :=
      (by decide : ∀ s : Fin 4, (((s + 1 : Fin 4) : ℕ) : ZMod 2) = ((s : ℕ) : ZMod 2) + 1) s
    grind
  · have := h₃ i
    fin_cases i <;> simp at this ⊢ <;> grind

/-- Turning over exchanges the two parities. -/
theorem labellingCount_turnOver_parityRule (T : UnorientedVirtualTangleDiagram 4)
    (e : Fin 4 → ZMod 2) :
    T.turnOver.labellingCount 1 parityRule e =
      T.labellingCount 1 parityRule ![e 3 + 1, e 2 + 1, e 1 + 1, e 0 + 1] := by
  refine (labellingCount_turnOver T _ e).trans (labellingCount_translate.trans
    (congrArg₂ (T.labellingCount 1) ?_ ?_))
  · funext c v
    refine propext ((by decide : ∀ v : Fin 4 → ZMod 2,
      (∀ s : Fin 4, v (1 - s) + 1 = ((s : ℕ) : ZMod 2)) ↔ ∀ s : Fin 4, v s = ((s : ℕ) : ZMod 2)) v)
  · funext i
    fin_cases i <;> rfl

/-- The crossing alternates with exactly one choice of parities at its ends. -/
theorem labellingCount_singleCrossing_parityRule (a b c d : ZMod 2) :
    (singleCrossing p).labellingCount 1 parityRule ![a, b, c, d] =
      if a = (if p then 1 else 0) + 1 ∧ b = (if p then 1 else 0) ∧
        c = (if p then 1 else 0) + 1 ∧ d = (if p then 1 else 0) then 1 else 0 := by
  classical
  refine (labellingCount_singleCrossing p parityRule _).trans (if_congr ?_ rfl rfl)
  revert p a b c d
  unfold parityRule
  decide

private theorem count_after (a b : ZMod 2) :
    T₁.labellingCount 0 (stepRule fun _ => (· + 1)) ![1, a, b, 1] *
      T₂.labellingCount 0 (stepRule fun _ => (· + 1)) ![b, 1, 1, a] +
    (T₁.labellingCount 0 (stepRule fun _ => (· + 1)) ![0, 0, 0, 0] *
      T₂.labellingCount 0 (stepRule fun _ => (· + 1)) ![0, 0, 0, 0] +
    if a = 1 ∧ b = 1 then 0 else
      T₁.labellingCount 0 (stepRule fun _ => (· + 1)) ![1, 1, 1, 1] *
        T₂.labellingCount 0 (stepRule fun _ => (· + 1)) ![1, 1, 1, 1]) ≤
      ((T₁.sum T₂.turnOver).sum (singleCrossing p)).closureCount fun _ => (· + 1) := by
  refine le_of_le_of_eq ?_ (((congrArg _ (stepsAfter_const T₁ T₂ (· + 1))).symm.trans
    (after_eq T₁ T₂ p _ _ _ fun _ => by decide)).symm)
  simp only [(crossing_count p _ _ _ _).1, sum_two]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl <;> simp <;> omega

private theorem count_before (a b : ZMod 2) :
    T₁.labellingCount 0 (stepRule fun _ => (· + 1)) ![a, 1, 1, b] *
      T₂.labellingCount 0 (stepRule fun _ => (· + 1)) ![1, a, b, 1] +
    (T₁.labellingCount 0 (stepRule fun _ => (· + 1)) ![0, 0, 0, 0] *
      T₂.labellingCount 0 (stepRule fun _ => (· + 1)) ![0, 0, 0, 0] +
    if a = 1 ∧ b = 1 then 0 else
      T₁.labellingCount 0 (stepRule fun _ => (· + 1)) ![1, 1, 1, 1] *
        T₂.labellingCount 0 (stepRule fun _ => (· + 1)) ![1, 1, 1, 1]) ≤
      ((T₁.sum (singleCrossing p)).sum T₂).closureCount fun _ => (· + 1) := by
  refine le_of_le_of_eq ?_ (((congrArg _ (stepsBefore_const T₁ T₂ (· + 1))).symm.trans
    (before_eq T₁ T₂ p _ _ _)).symm)
  simp only [(crossing_count p _ _ _ _).1, sum_two]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl <;> simp <;> omega

/-- The parities that the crossing imposes on the two tangles before a flype. -/
private theorem alternates_before_iff (k : ZMod 2)
    (hk : k = if p then 1 else 0) :
    0 < (((T₁.sum (singleCrossing p)).sum T₂).joinLastEnds
      (b := 2)).joinLastEnds.labellingCount 1 parityRule Fin.elim0 ↔
      ∃ x y, 0 < T₁.labellingCount 1 parityRule ![x, k, k + 1, y + 1] ∧
        0 < T₂.labellingCount 1 parityRule ![k + 1, x + 1, y, k] := by
  subst hk
  set k : ZMod 2 := if p then 1 else 0
  have eq : ∀ x y : ZMod 2,
      ((T₁.sum (singleCrossing p)).sum T₂).labellingCount 1 parityRule ![x, x + 1, y, y + 1] =
        ∑ u, ∑ v, (∑ a, ∑ a', T₁.labellingCount 1 parityRule ![x, a, a', y + 1] *
          if a + 1 = k + 1 ∧ u = k ∧ v = k + 1 ∧ a' + 1 = k then 1 else 0) *
            T₂.labellingCount 1 parityRule ![u + 1, x + 1, y, v + 1] := fun x y => by
    refine (labellingCount_sum (T₁.sum (singleCrossing p)) T₂ _ _).trans ?_
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    refine congrArg₂ (· * ·) ((labellingCount_sum T₁ (singleCrossing p) _ _).trans ?_) rfl
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    exact congrArg₂ (· * ·) rfl (labellingCount_singleCrossing_parityRule p _ _ _ _)
  refine (Iff.of_eq (congrArg (0 < ·) ((labellingCount_numeratorClosure
    ((T₁.sum (singleCrossing p)).sum T₂) parityRule).trans
    (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => eq x y)))).trans ?_
  have ite_pos : ∀ (P : Prop) [Decidable P], (0 < if P then 1 else 0) ↔ P := fun P _ => by
    split_ifs with h <;> simp [h]
  simp only [Finset.sum_pos_iff, Finset.mem_univ, true_and, CanonicallyOrderedAdd.mul_pos, ite_pos]
  constructor
  · rintro ⟨x, y, u, v, ⟨a, a', hT, ha, hu, hv, ha'⟩, hS⟩
    obtain rfl : a = k := add_right_cancel ha
    obtain rfl : a' = k + 1 := by grind
    subst hu hv
    refine ⟨x, y, hT, ?_⟩
    rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hS
  · rintro ⟨x, y, hT, hS⟩
    refine ⟨x, y, k, k + 1, ⟨k, k + 1, hT, rfl, rfl, rfl, by grind⟩, ?_⟩
    rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The parities that the crossing imposes on the two tangles after a flype. -/
private theorem alternates_after_iff (k : ZMod 2)
    (hk : k = if p then 1 else 0) :
    0 < (((T₁.sum T₂.turnOver).sum (singleCrossing p)).joinLastEnds
      (b := 2)).joinLastEnds.labellingCount 1 parityRule Fin.elim0 ↔
      ∃ a a', 0 < T₁.labellingCount 1 parityRule ![k + 1, a, a', k] ∧
        0 < T₂.labellingCount 1 parityRule ![a', k, k + 1, a] := by
  subst hk
  set k : ZMod 2 := if p then 1 else 0
  have eq : ∀ x y : ZMod 2,
      ((T₁.sum T₂.turnOver).sum (singleCrossing p)).labellingCount 1 parityRule
          ![x, x + 1, y, y + 1] =
        ∑ u, ∑ v, (∑ a, ∑ a', T₁.labellingCount 1 parityRule ![x, a, a', y + 1] *
          T₂.labellingCount 1 parityRule ![a' + 1 + 1, v + 1, u + 1, a + 1 + 1]) *
            if u + 1 = k + 1 ∧ x + 1 = k ∧ y = k + 1 ∧ v + 1 = k then 1 else 0 := fun x y => by
    refine (labellingCount_sum (T₁.sum T₂.turnOver) (singleCrossing p) _ _).trans ?_
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    refine congrArg₂ (· * ·) ((labellingCount_sum T₁ T₂.turnOver _ _).trans ?_)
      (labellingCount_singleCrossing_parityRule p _ _ _ _)
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    exact congrArg₂ (· * ·) rfl (labellingCount_turnOver_parityRule T₂ _)
  refine (Iff.of_eq (congrArg (0 < ·) ((labellingCount_numeratorClosure
    ((T₁.sum T₂.turnOver).sum (singleCrossing p)) parityRule).trans
    (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => eq x y)))).trans ?_
  have ite_pos : ∀ (P : Prop) [Decidable P], (0 < if P then 1 else 0) ↔ P := fun P _ => by
    split_ifs with h <;> simp [h]
  simp only [Finset.sum_pos_iff, Finset.mem_univ, true_and, CanonicallyOrderedAdd.mul_pos, ite_pos]
  have e : ∀ z : ZMod 2, z + 1 + 1 = z := by decide
  constructor
  · rintro ⟨x, y, u, v, ⟨a, a', hT, hS⟩, hu, hx, hy, hv⟩
    obtain rfl : u = k := add_right_cancel hu
    obtain rfl : x = k + 1 := by grind
    obtain rfl : v = k + 1 := by grind
    subst hy
    exact ⟨a, a', by simpa [e] using hT, by simpa [e] using hS⟩
  · rintro ⟨a, a', hT, hS⟩
    refine ⟨k + 1, k + 1, k, k + 1, ⟨a, a', ?_, ?_⟩, rfl, by grind, rfl, by grind⟩
    · simpa [e] using hT
    · simpa [e] using hS

/-- In a connected diagram a flype keeps alternation. -/
theorem isAlternating_flype (h₁ : T₁.IsPlanar) (h₂ : T₂.IsPlanar)
    (hc : ((T₁.sum (singleCrossing p)).sum T₂).numeratorClosure.IsConnected) :
    ((T₁.sum (singleCrossing p)).sum T₂).numeratorClosure.IsAlternating ↔
      ((T₁.sum T₂.turnOver).sum (singleCrossing p)).numeratorClosure.IsAlternating := by
  set k : ZMod 2 := if p then 1 else 0 with hk
  -- a connected diagram has only the two constant labellings
  have hB : ((T₁.sum (singleCrossing p)).sum T₂).closureCount (fun _ => (· + 1)) = 2 := by
    rw [closureCount_turn, show _ = 1 from hc, pow_one]
  have hA : ((T₁.sum T₂.turnOver).sum (singleCrossing p)).closureCount (fun _ => (· + 1)) = 2 := by
    rw [closureCount_turn, ← numPieces_flype T₁ T₂ p, show _ = 1 from hc, pow_one]
  have hconst : ∀ a : ZMod 2, 0 < T₁.labellingCount 0 (stepRule fun _ => (· + 1)) ![a, a, a, a] *
      T₂.labellingCount 0 (stepRule fun _ => (· + 1)) ![a, a, a, a] := fun a => by
    rw [show (![a, a, a, a] : Fin 4 → ZMod 2) = fun _ => a from funext fun i => by
      fin_cases i <;> rfl]
    exact Nat.mul_pos (labellingCount_const_pos a fun _ _ => rfl)
      (labellingCount_const_pos a fun _ _ => rfl)
  have two : ∀ {a b : ZMod 2} {z : ℕ}, 0 < z →
      z + (T₁.labellingCount 0 (stepRule fun _ => (· + 1)) ![0, 0, 0, 0] *
        T₂.labellingCount 0 (stepRule fun _ => (· + 1)) ![0, 0, 0, 0] +
      if a = 1 ∧ b = 1 then 0 else
        T₁.labellingCount 0 (stepRule fun _ => (· + 1)) ![1, 1, 1, 1] *
          T₂.labellingCount 0 (stepRule fun _ => (· + 1)) ![1, 1, 1, 1]) ≤ 2 →
      a = 1 ∧ b = 1 := fun {a b z} hz h => by
    by_contra hab
    rw [if_neg hab] at h
    have := hconst 0
    have := hconst 1
    omega
  have shift₁ : ∀ x y a a' : ZMod 2, 0 < T₁.labellingCount 1 parityRule ![x, a, a', y] →
      0 < T₁.labellingCount 0 (stepRule fun _ => (· + 1)) ![x + k, a + 1 + k, a' + k, y + 1 + k] :=
    fun x y a a' h => by
      convert h₁.labellingCount_turn_pos h k using 2
      funext i; fin_cases i <;> simp <;> grind
  have shift₂ : ∀ x y a a' : ZMod 2, 0 < T₂.labellingCount 1 parityRule ![x, a, a', y] →
      0 < T₂.labellingCount 0 (stepRule fun _ => (· + 1)) ![x + k, a + 1 + k, a' + k, y + 1 + k] :=
    fun x y a a' h => by
      convert h₂.labellingCount_turn_pos h k using 2
      funext i; fin_cases i <;> simp <;> grind
  -- both alternate exactly when the two tangles alternate with the parities of the crossing
  let P := 0 < T₁.labellingCount 1 parityRule ![k + 1, k, k + 1, k] ∧
    0 < T₂.labellingCount 1 parityRule ![k + 1, k, k + 1, k]
  have hBefore := alternates_before_iff T₁ T₂ p k hk
  have hAfter := alternates_after_iff T₁ T₂ p k hk
  rw [isAlternating_numeratorClosure_iff, isAlternating_numeratorClosure_iff]
  refine hBefore.trans (Iff.trans (Iff.trans (b := P) ?_ ?_) hAfter.symm)
  · constructor
    · rintro ⟨x, y, u, v⟩
      have u' := shift₁ _ _ _ _ u
      have v' := shift₂ _ _ _ _ v
      have e : ∀ z : ZMod 2, z + 1 + 1 = z := by decide
      have e' : k + 1 + k = 1 := by grind
      simp only [e, e'] at u' v'
      have := (count_before T₁ T₂ p (x + k) (y + k)).trans hB.le
      obtain ⟨hx, hy⟩ := two (Nat.mul_pos u' v') this
      obtain rfl : x = k + 1 := by grind
      obtain rfl : y = k + 1 := by grind
      exact ⟨by simpa [e] using u, by simpa [e] using v⟩
    · rintro ⟨u, v⟩
      have e : k + 1 + 1 = k := by grind
      exact ⟨k + 1, k + 1, by rwa [e], by rwa [e]⟩
  · constructor
    · rintro ⟨u, v⟩
      exact ⟨k, k + 1, u, v⟩
    · rintro ⟨a, a', u, v⟩
      have u' := shift₁ _ _ _ _ u
      have v' := shift₂ _ _ _ _ v
      have e' : k + 1 + k = 1 := by grind
      simp only [e'] at u' v'
      have := (count_after T₁ T₂ p (a + 1 + k) (a' + k)).trans hA.le
      obtain ⟨ha, ha'⟩ := two (Nat.mul_pos u' v') this
      obtain rfl : a = k := by grind
      obtain rfl : a' = k + 1 := by grind
      exact ⟨u, v⟩

end Alternating

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.UnorientedDiagram

open UnorientedVirtualTangleDiagram

variable {D D' : UnorientedDiagram}

/-- Diagrams that differ by a renumbering alternate together. -/
theorem IsIso.isAlternating_iff (h : D.IsIso D') : D.IsAlternating ↔ D'.IsAlternating := by
  obtain ⟨-, e, r, h⟩ := isIso_iff.1 h
  have hpar : ∀ x, ((slotEquiv e r x).2 : ℕ) % 2 = (x.2 : ℕ) % 2 := by
    rintro ⟨c, s⟩
    show ((s + if r c then 2 else 0 : Fin 4) : ℕ) % 2 = (s : ℕ) % 2
    cases r c <;> revert s <;> decide
  constructor
  · intro ha y
    obtain ⟨x, rfl⟩ := (slotEquiv e r).surjective y
    rw [← h, hpar, hpar]
    exact ha x
  · intro ha x
    have := ha (slotEquiv e r x)
    rwa [← h, hpar, hpar] at this

/-- Diagrams that differ by a renumbering are reduced together. -/
theorem IsIso.isReduced_iff (h : D.IsIso D') : D.IsReduced ↔ D'.IsReduced := by
  have hp := h.numClassesUnder_turn_eq
  obtain ⟨-, e, r, h⟩ := isIso_iff.1 h
  have key : ∀ c, D.IsNugatory c ↔ D'.IsNugatory (e c) := fun c => by
    have hstep : ∀ x, slotEquiv e r (D.turnExcept c x) = D'.turnExcept (e c) (slotEquiv e r x) := by
      intro x
      have he : (slotEquiv e r x).1 = e c ↔ x.1 = c := e.injective.eq_iff
      simp only [turnExcept, he]
      split_ifs
      · rfl
      · exact slotEquiv_add e r x.1 x.2 1
    rw [IsNugatory, IsNugatory, hp, numClassesUnder_congr (slotEquiv e r) h hstep]
  constructor
  · intro hr c
    obtain ⟨c, rfl⟩ := e.surjective c
    exact fun hc => hr c ((key c).2 hc)
  · exact fun hr c hc => hr (e c) ((key c).1 hc)

/-- Diagrams that differ by a renumbering are connected together. -/
theorem IsIso.isConnected_iff (h : D.IsIso D') : D.IsConnected ↔ D'.IsConnected := by
  rw [IsConnected, IsConnected, h.numPieces_eq]

namespace IsFlype

variable (h : D.IsFlype D')
include h

/-- A flype keeps the number of crossings. -/
theorem numCrossings_eq : D.numCrossings = D'.numCrossings := by
  obtain ⟨T₁, T₂, p, -, -, i, i'⟩ := h
  rw [i.numCrossings_eq, i'.numCrossings_eq]
  show T₁.numCrossings + 1 + T₂.numCrossings = T₁.numCrossings + T₂.numCrossings + 1
  omega

/-- A flype keeps the number of pieces. -/
theorem numPieces_eq : D.numPieces = D'.numPieces := by
  obtain ⟨T₁, T₂, p, -, -, i, i'⟩ := h
  rw [i.numPieces_eq, i'.numPieces_eq, numPieces_flype T₁ T₂ p]

/-- A flype keeps the number of components. -/
theorem numComponents_eq : D.numComponents = D'.numComponents := by
  obtain ⟨T₁, T₂, p, -, -, i, i'⟩ := h
  rw [i.numComponents_eq, i'.numComponents_eq, numComponents_flype T₁ T₂ p]

/-- A flype keeps a diagram connected. -/
theorem isConnected_iff : D.IsConnected ↔ D'.IsConnected := by
  rw [IsConnected, IsConnected, h.numPieces_eq]

/-- A flype keeps a diagram reduced. -/
theorem isReduced_iff : D.IsReduced ↔ D'.IsReduced := by
  obtain ⟨T₁, T₂, p, -, -, i, i'⟩ := h
  rw [i.isReduced_iff, i'.isReduced_iff, isReduced_flype T₁ T₂ p]

/-- A diagram that can be flyped, and the result, are planar. -/
theorem isPlanar : D.IsPlanar ∧ D'.IsPlanar := by
  obtain ⟨T₁, T₂, p, h₁, h₂, i, i'⟩ := h
  exact ⟨i.isPlanar_iff.2 ((h₁.sum (isPlanar_singleCrossing p)).sum h₂).numeratorClosure,
    i'.isPlanar_iff.2 ((h₁.sum h₂.turnOver).sum (isPlanar_singleCrossing p)).numeratorClosure⟩

/-- A flype of a connected diagram keeps alternation. -/
theorem isAlternating_iff (hc : D.IsConnected) : D.IsAlternating ↔ D'.IsAlternating := by
  obtain ⟨T₁, T₂, p, h₁, h₂, i, i'⟩ := h
  rw [i.isAlternating_iff, i'.isAlternating_iff,
    isAlternating_flype T₁ T₂ p h₁ h₂ (i.isConnected_iff.1 hc)]

end IsFlype

/-- Flype-related diagrams have the same numbers of crossings, pieces and components, and are
planar, reduced and, when connected, alternating together. -/
theorem FlypeEquiv.invariants (h : D.FlypeEquiv D') :
    D.numCrossings = D'.numCrossings ∧ D.numPieces = D'.numPieces ∧
      D.numComponents = D'.numComponents ∧ (D.IsPlanar ↔ D'.IsPlanar) ∧
      (D.IsReduced ↔ D'.IsReduced) ∧
      (D.IsConnected → (D.IsAlternating ↔ D'.IsAlternating)) := by
  induction h with
  | rel a b h =>
    rcases h with h | h
    · exact ⟨h.numCrossings_eq, h.numPieces_eq, h.numComponents_eq, h.isPlanar_iff,
        h.isReduced_iff, fun _ => h.isAlternating_iff⟩
    · exact ⟨h.numCrossings_eq, h.numPieces_eq, h.numComponents_eq,
        iff_of_true h.isPlanar.1 h.isPlanar.2, h.isReduced_iff, h.isAlternating_iff⟩
  | refl a => exact ⟨rfl, rfl, rfl, Iff.rfl, Iff.rfl, fun _ => Iff.rfl⟩
  | symm a b _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih
    exact ⟨h₁.symm, h₂.symm, h₃.symm, h₄.symm, h₅.symm,
      fun hc => (h₆ (h₂.trans hc)).symm⟩
  | trans a b c _ _ ih ih' =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih
    obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := ih'
    exact ⟨h₁.trans k₁, h₂.trans k₂, h₃.trans k₃, h₄.trans k₄, h₅.trans k₅,
      fun hc => (h₆ hc).trans (k₆ (h₂.symm.trans hc))⟩

/-- A diagram that is flype-related to a connected one is connected. -/
theorem FlypeEquiv.isConnected_iff (h : D.FlypeEquiv D') : D.IsConnected ↔ D'.IsConnected := by
  rw [IsConnected, IsConnected, h.invariants.2.1]

end Canon.UnorientedDiagram
