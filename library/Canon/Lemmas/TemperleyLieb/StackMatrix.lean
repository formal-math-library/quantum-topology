/-
The compatible-colouring matrix of a pairing, and the product formula for stacking:
`colMatrix C σ * colMatrix C τ = (number of colours) ^ loops • colMatrix C (stack σ τ).1`.
-/
import Canon.Lemmas.TemperleyLieb.Semantics

namespace TemperleyLiebB

open Sum

variable {C : Type*}

/-- The 0/1 matrix of a pairing `f` of `m` bottom and `n` top points: the entry at a colouring
of the bottom points and a colouring of the top points is `1` when together they are compatible
with `f`. -/
noncomputable def colMatrix (C : Type*) {m n : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) :
    Matrix (Fin m → C) (Fin n → C) ℕ :=
  fun c c' => wt f (Sum.elim c c')

/-- A colouring of two strips is compatible with the two pairings side by side exactly when
each part is compatible with its pairing. -/
theorem compat_sumMap {X Y : Type*} (σ : X → X) (τ : Y → Y) (c : X → C) (c' : Y → C) :
    Compat (Sum.map σ τ) (Sum.elim c c') ↔ Compat σ c ∧ Compat τ c' := by
  unfold Compat
  constructor
  · intro h
    exact ⟨fun x => h (inl x), fun y => h (inr y)⟩
  · rintro ⟨h1, h2⟩ (x | y)
    · exact h1 x
    · exact h2 y

/-- The weight of two pairings side by side is the product of the weights. -/
theorem wt_sumMap {X Y : Type*} (σ : X → X) (τ : Y → Y) (c : X → C) (c' : Y → C) :
    wt (Sum.map σ τ) (Sum.elim c c') = wt σ c * wt τ c' := by
  classical
  unfold wt
  rw [show Compat (Sum.map σ τ) (Sum.elim c c') = (Compat σ c ∧ Compat τ c') from
    propext (compat_sumMap σ τ c c')]
  by_cases h1 : Compat σ c <;> by_cases h2 : Compat τ c' <;> simp [h1, h2]

/-- Two pairings side by side form a pairing. -/
theorem isPairing_sumMap {X Y : Type*} {σ : X → X} {τ : Y → Y} (hσ : IsPairing σ ∅)
    (hτ : IsPairing τ ∅) : IsPairing (Sum.map σ τ) ∅ := by
  refine ⟨?_, ?_⟩
  · rintro (x | y)
    · simp [hσ.1 x]
    · simp [hτ.1 y]
  · rintro (x | y)
    · simpa using (hσ.2 x)
    · simpa using (hτ.2 y)

/-- A family of pairs of distinct points, none of them retired, can be joined in turn. -/
theorem joinable_map_finRange {W : Type*} :
    ∀ (m : ℕ) (g : Fin m → W × W) (D : Set W), (∀ j, (g j).1 ∉ D ∧ (g j).2 ∉ D) →
      (∀ i j, (g i).1 ≠ (g j).2) → (∀ i j, (g i).1 = (g j).1 → i = j) →
      (∀ i j, (g i).2 = (g j).2 → i = j) → Joinable D ((List.finRange m).map g) := by
  intro m
  induction m with
  | zero => intro g D _ _ _ _; simp [Joinable]
  | succ m ih =>
    intro g D hD h12 h1 h2
    rw [List.finRange_succ, List.map_cons, List.map_map]
    refine ⟨(hD 0).1, (hD 0).2, h12 0 0, ?_⟩
    refine ih (fun j => g j.succ) _ (fun j => ⟨?_, ?_⟩) (fun i j => h12 i.succ j.succ)
      (fun i j e => Fin.succ_injective _ (h1 _ _ e)) (fun i j e => Fin.succ_injective _ (h2 _ _ e))
    · simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun e => Fin.succ_ne_zero j (h1 _ _ e), h12 j.succ 0, (hD j.succ).1⟩
    · simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun e => h12 0 j.succ e.symm, fun e => Fin.succ_ne_zero j (h2 _ _ e), (hD j.succ).2⟩

/-- The points of a family of pairs indexed by `Fin m`. -/
theorem mem_pairPoints_map_finRange {W : Type*} (m : ℕ) (g : Fin m → W × W) (w : W) :
    w ∈ pairPoints ((List.finRange m).map g) ↔ ∃ j, w = (g j).1 ∨ w = (g j).2 := by
  simp [pairPoints]

section stack

variable {l m p : ℕ}

/-- The middle pairs of two stacked strips. -/
def midPair (l m p : ℕ) (j : Fin m) :
    ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) × ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) :=
  (inl (inr j), inr (inl j))

/-- The pairing of all points of two stacked strips after the middle points have been joined. -/
def stackAll (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p) :
    (((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) → ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p))) × ℕ :=
  ((List.finRange m).map (midPair l m p)).foldl joinStep (Sum.map σ τ, 0)

/-- `stack` in terms of `stackAll`: the pairing. -/
theorem stack_fst (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p)
    (x : Fin l ⊕ Fin p) : (stack σ τ).1 x =
      Sum.elim (Sum.elim inl fun _ => x) (Sum.elim (fun _ => x) inr)
        ((stackAll σ τ).1 (Sum.map inl inr x)) :=
  rfl

/-- `stack` in terms of `stackAll`: the number of loops. -/
theorem stack_snd (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p) :
    (stack σ τ).2 = (stackAll σ τ).2 :=
  rfl

/-- After all middle points are joined, the pairing of the stacked strips is an involution whose
fixed points are exactly the middle points. -/
theorem isPairing_stackAll {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) :
    IsPairing (stackAll σ τ).1 {w | ∃ j : Fin m, w = inl (inr j) ∨ w = inr (inl j)} := by
  have hj : Joinable (∅ : Set ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)))
      ((List.finRange m).map (midPair l m p)) :=
    joinable_map_finRange m _ _ (fun j => by simp) (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
  have := isPairing_foldl_joinStep _ _ 0 _ (isPairing_sumMap hσ hτ) hj
  have e : (∅ : Set ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p))) ∪
      pairPoints ((List.finRange m).map (midPair l m p)) =
      {w | ∃ j : Fin m, w = inl (inr j) ∨ w = inr (inl j)} := by
    ext w
    rw [Set.empty_union, mem_pairPoints_map_finRange]
    rfl
  rw [e] at this
  exact this

/-- The pairing induced by stacking is a pairing of the outer points, and it is the restriction
of the pairing of all points. -/
theorem stackAll_outer {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) (x : Fin l ⊕ Fin p) :
    (stackAll σ τ).1 (Sum.map inl inr x) = Sum.map inl inr ((stack σ τ).1 x) := by
  obtain ⟨hinv, hfix⟩ := isPairing_stackAll hσ hτ
  rw [stack_fst]
  generalize hw : (stackAll σ τ).1 (Sum.map inl inr x) = w
  have hx : (stackAll σ τ).1 w = Sum.map inl inr x := by rw [← hw, hinv]
  rcases w with (a | j) | (j | c)
  · rfl
  · exfalso
    have h1 : (stackAll σ τ).1 (inl (inr j)) = inl (inr j) := (hfix _).2 ⟨j, Or.inl rfl⟩
    rw [h1] at hx
    rcases x with x | x <;> simp at hx
  · exfalso
    have h1 : (stackAll σ τ).1 (inr (inl j)) = inr (inl j) := (hfix _).2 ⟨j, Or.inr rfl⟩
    rw [h1] at hx
    rcases x with x | x <;> simp at hx
  · rfl

/-- Stacking two pairings without fixed points gives a pairing without fixed points. -/
theorem isPairing_stack {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) : IsPairing (stack σ τ).1 ∅ := by
  obtain ⟨hinv, hfix⟩ := isPairing_stackAll hσ hτ
  have inj : Function.Injective (Sum.map (inl : Fin l → Fin l ⊕ Fin m) (inr : Fin p →
      Fin m ⊕ Fin p)) :=
    Sum.map_injective.2 ⟨inl_injective, inr_injective⟩
  refine ⟨fun x => inj ?_, fun x => ?_⟩
  · rw [← stackAll_outer hσ hτ, ← stackAll_outer hσ hτ, hinv]
  · simp only [Set.mem_empty_iff_false, iff_false]
    intro e
    have h1 : (stackAll σ τ).1 (Sum.map inl inr x) = Sum.map inl inr x := by
      rw [stackAll_outer hσ hτ, e]
    obtain ⟨j, hj⟩ := (hfix _).1 h1
    rcases x with x | x <;> simp at hj

variable [Fintype C] [Nonempty C]

/-- Stacking multiplies the colouring matrices, up to the factor
(number of colours) ^ (number of closed loops). -/
theorem colMatrix_mul {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) :
    colMatrix C σ * colMatrix C τ = Fintype.card C ^ (stack σ τ).2 • colMatrix C (stack σ τ).1 := by
  classical
  ext cA cC
  obtain ⟨hinv, hfix⟩ := isPairing_stackAll hσ hτ
  let d : Fin m → C := fun _ => Classical.arbitrary C
  let c0 : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → C := Sum.elim (Sum.elim cA d) (Sum.elim d cC)
  have hpaint : ∀ β : Fin m → C,
      paint m (midPair l m p) β c0 = Sum.elim (Sum.elim cA β) (Sum.elim β cC) := by
    intro β
    have hm := paint_of_mem m (midPair l m p) β c0 (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
    funext w
    rcases w with (a | j) | (j | c)
    · exact paint_of_not_mem m _ β c0 _ (fun j => by simp [midPair])
    · exact (hm j).1
    · exact (hm j).2
    · exact paint_of_not_mem m _ β c0 _ (fun j => by simp [midPair])
  have hj : Joinable (∅ : Set ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)))
      ((List.finRange m).map (midPair l m p)) :=
    joinable_map_finRange m _ _ (fun j => by simp) (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
  have key := sumOver_wt ((List.finRange m).map (midPair l m p)) (Sum.map σ τ) 0 ∅
    (isPairing_sumMap hσ hτ) hj c0
  rw [sumOver_map_finRange] at key
  simp only [pow_zero, one_mul, hpaint, wt_sumMap] at key
  rw [Matrix.mul_apply, Matrix.smul_apply]
  simp only [colMatrix]
  rw [key, stack_snd]
  simp only [stackAll, smul_eq_mul]
  congr 1
  -- the weight of the full pairing is the weight of its restriction to the outer points
  unfold wt
  have hiff : Compat (stackAll σ τ).1 c0 ↔ Compat (stack σ τ).1 (Sum.elim cA cC) := by
    unfold Compat
    constructor
    · intro H x
      have h1 := H (Sum.map inl inr x)
      rw [stackAll_outer hσ hτ] at h1
      rcases x with x | x <;> rcases hx : (stack σ τ).1 _ with y | y <;> simp_all [c0]
    · intro H w
      rcases w with (a | j) | (j | c)
      · have h1 := H (inl a)
        have h2 := stackAll_outer hσ hτ (inl a)
        simp only [Sum.map_inl] at h2
        rw [h2]
        rcases hx : (stack σ τ).1 (inl a) with y | y <;> simp_all [c0]
      · rw [(hfix _).2 ⟨j, Or.inl rfl⟩]
      · rw [(hfix _).2 ⟨j, Or.inr rfl⟩]
      · have h1 := H (inr c)
        have h2 := stackAll_outer hσ hτ (inr c)
        simp only [Sum.map_inr] at h2
        rw [h2]
        rcases hx : (stack σ τ).1 (inr c) with y | y <;> simp_all [c0]
  simp only [stackAll] at hiff
  rw [show Compat (List.foldl joinStep (Sum.map σ τ, 0)
      (List.map (midPair l m p) (List.finRange m))).1 c0 =
      Compat (stack σ τ).1 (Sum.elim cA cC) from propext hiff]

end stack

end TemperleyLiebB
