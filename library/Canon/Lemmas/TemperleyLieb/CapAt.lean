/-
Caps and cups at two neighbouring points of a Temperley–Lieb diagram: stacking with a cap joins
two neighbouring end points of a pairing.
-/
import Canon.Lemmas.TemperleyLieb.CupCap
import Canon.Lemmas.TemperleyLieb.Bend
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Lemmas.TemperleyLieb.Generator

/-!
# Caps and cups at two neighbouring points

The cap at the places `j`, `j + 1` is the diagram with `n + 2` bottom points and `n` top points
in which the bottom points `j` and `j + 1` are joined by an arc and every other bottom point is
joined to the top point above it; the cup is its reflection.

* `TemperleyLiebB.stack_capAtPartner_eq`: stacking a cap on a pairing joins the top points `j`
  and `j + 1` of the pairing (a `splice`), and closes a loop when they were the two ends of an
  arc;
* `TemperleyLiebB.capAtPartner_stack_spec`: stacking a pairing on a cap adds an arc between the
  bottom points `j` and `j + 1`;
* `TemperleyLiebB.Diagram.capAt_comp_cupAt`: the cup stacked on the cap is the generator.
-/

namespace TemperleyLiebB

open Sum

variable {m n p : ℕ}

/-- The increasing map from `n` points to `n + 2` points that leaves out the places `j` and
`j + 1`. -/
def skipTwo (j : ℕ) (i : Fin n) : Fin (n + 2) :=
  if (i : ℕ) < j then ⟨i, Nat.lt_add_right 2 i.isLt⟩ else ⟨i + 2, Nat.add_lt_add_right i.isLt 2⟩

/-- The value of `skipTwo j i`: `i` below `j`, and `i + 2` from `j` on. -/
theorem skipTwo_val (j : ℕ) (i : Fin n) :
    (skipTwo j i : ℕ) = if (i : ℕ) < j then (i : ℕ) else i + 2 := by
  unfold skipTwo
  split_ifs <;> rfl

/-- `skipTwo j` is injective. -/
theorem skipTwo_injective (j : ℕ) : Function.Injective (skipTwo j : Fin n → Fin (n + 2)) := by
  intro i i' h
  have h1 := congrArg Fin.val h
  rw [skipTwo_val, skipTwo_val] at h1
  apply Fin.ext
  split_ifs at h1 <;> omega

/-- `skipTwo j` misses the position `j`. -/
theorem skipTwo_ne_left (j : ℕ) (i : Fin n) : (skipTwo j i : ℕ) ≠ j := by
  rw [skipTwo_val]
  split_ifs <;> omega

/-- `skipTwo j` misses the position `j + 1`. -/
theorem skipTwo_ne_right (j : ℕ) (i : Fin n) : (skipTwo j i : ℕ) ≠ j + 1 := by
  rw [skipTwo_val]
  split_ifs <;> omega

/-- Every place other than `j` and `j + 1` is reached by `skipTwo j`. -/
theorem exists_skipTwo_eq {j : ℕ} (hj : j ≤ n) {k : Fin (n + 2)} (h1 : (k : ℕ) ≠ j)
    (h2 : (k : ℕ) ≠ j + 1) : ∃ i : Fin n, skipTwo j i = k := by
  have hk := k.isLt
  by_cases h : (k : ℕ) < j
  · refine ⟨⟨k, by omega⟩, Fin.ext ?_⟩
    rw [skipTwo_val, if_pos h]
  · refine ⟨⟨k - 2, by omega⟩, Fin.ext ?_⟩
    rw [skipTwo_val, if_neg (by simp only; omega)]
    simp only
    omega

/-- The pairing of the cap at the places `j`, `j + 1`: the bottom points `j` and `j + 1` are
joined, and every other bottom point is joined to the top point above it. -/
def capAtPartner (j : ℕ) (hj : j ≤ n) : Fin (n + 2) ⊕ Fin n → Fin (n + 2) ⊕ Fin n
  | inl i =>
    if _ : (i : ℕ) = j then inl ⟨j + 1, by omega⟩
    else if _ : (i : ℕ) = j + 1 then inl ⟨j, by omega⟩
    else if _ : (i : ℕ) < j then inr ⟨i, by omega⟩
    else inr ⟨i - 2, by have := i.isLt; omega⟩
  | inr i => inl (skipTwo j i)

section partner

variable {j : ℕ} (hj : j ≤ n)

/-- The lower end `j` of the cap diagram is joined to the lower end `j + 1`. -/
theorem capAtPartner_inl_left :
    capAtPartner j hj (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩ := by
  simp [capAtPartner]

/-- The lower end `j + 1` of the cap diagram is joined to the lower end `j`. -/
theorem capAtPartner_inl_right :
    capAtPartner j hj (inl ⟨j + 1, by omega⟩) = inl ⟨j, by omega⟩ := by
  simp [capAtPartner]

/-- An upper end `i` of the cap diagram is joined to the lower end `skipTwo j i`. -/
theorem capAtPartner_inr (i : Fin n) : capAtPartner j hj (inr i) = inl (skipTwo j i) := rfl

/-- The lower end `skipTwo j i` of the cap diagram is joined to the upper end `i`. -/
theorem capAtPartner_inl_skipTwo (i : Fin n) : capAtPartner j hj (inl (skipTwo j i)) = inr i := by
  have h1 := skipTwo_ne_left j i
  have h2 := skipTwo_ne_right j i
  have h3 := skipTwo_val j i
  unfold capAtPartner
  simp only [dif_neg h1, dif_neg h2]
  by_cases h : (i : ℕ) < j
  · rw [if_pos h] at h3
    rw [dif_pos (by omega)]
    exact congrArg inr (Fin.ext h3)
  · rw [if_neg h] at h3
    rw [dif_neg (by omega)]
    exact congrArg inr (Fin.ext (by simp only; omega))

/-- A bottom point of the cap is one of the two joined points or lies under a top point. -/
theorem eq_or_eq_or_exists_skipTwo (k : Fin (n + 2)) :
    k = ⟨j, by omega⟩ ∨ k = ⟨j + 1, by omega⟩ ∨ ∃ i : Fin n, k = skipTwo j i := by
  by_cases h1 : (k : ℕ) = j
  · exact Or.inl (Fin.ext h1)
  · by_cases h2 : (k : ℕ) = j + 1
    · exact Or.inr (Or.inl (Fin.ext h2))
    · obtain ⟨i, hi⟩ := exists_skipTwo_eq hj h1 h2
      exact Or.inr (Or.inr ⟨i, hi.symm⟩)

/-- The partner function of the cap diagram is a pairing of all the ends. -/
theorem isPairing_capAtPartner : IsPairing (capAtPartner j hj) ∅ := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rcases w with k | i
    · rcases eq_or_eq_or_exists_skipTwo hj k with rfl | rfl | ⟨i, rfl⟩
      · rw [capAtPartner_inl_left, capAtPartner_inl_right]
      · rw [capAtPartner_inl_right, capAtPartner_inl_left]
      · rw [capAtPartner_inl_skipTwo, capAtPartner_inr]
    · rw [capAtPartner_inr, capAtPartner_inl_skipTwo]
  · simp only [Set.mem_empty_iff_false, iff_false]
    rcases w with k | i
    · rcases eq_or_eq_or_exists_skipTwo hj k with rfl | rfl | ⟨i, rfl⟩
      · rw [capAtPartner_inl_left]
        intro h
        have := congrArg Fin.val (inl_injective h)
        simp at this
      · rw [capAtPartner_inl_right]
        intro h
        have := congrArg Fin.val (inl_injective h)
        simp at this
      · rw [capAtPartner_inl_skipTwo]
        exact inr_ne_inl
    · rw [capAtPartner_inr]
      exact inl_ne_inr

/-- Compatibility of a colouring with the cap: the two joined points have one colour, and every
other bottom point has the colour of the top point above it. -/
theorem compat_capAtPartner_iff {C : Type*} (Y : Fin (n + 2) → C) (Z : Fin n → C) :
    Compat (capAtPartner j hj) (Sum.elim Y Z) ↔
      Y ⟨j, by omega⟩ = Y ⟨j + 1, by omega⟩ ∧ ∀ i, Y (skipTwo j i) = Z i := by
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have := h (inl ⟨j, by omega⟩)
      rw [capAtPartner_inl_left] at this
      exact this.symm
    · exact h (inr i)
  · rintro ⟨h1, h2⟩ w
    rcases w with k | i
    · rcases eq_or_eq_or_exists_skipTwo hj k with rfl | rfl | ⟨i, rfl⟩
      · rw [capAtPartner_inl_left]
        exact h1.symm
      · rw [capAtPartner_inl_right]
        exact h1
      · rw [capAtPartner_inl_skipTwo]
        exact (h2 i).symm
    · exact h2 i

/-- The place on the boundary of the partner of a point of the cap, in terms of the place of the
point. -/
theorem boundaryPos_capAtPartner (w : Fin (n + 2) ⊕ Fin n) :
    boundaryPos (capAtPartner j hj w) =
      if boundaryPos w = j then j + 1 else if boundaryPos w = j + 1 then j
      else if boundaryPos w < j then 2 * n + 1 - boundaryPos w
      else if boundaryPos w < n + 2 then 2 * n + 3 - boundaryPos w
      else if 2 * n + 1 - boundaryPos w < j then 2 * n + 1 - boundaryPos w
      else 2 * n + 3 - boundaryPos w := by
  rcases w with k | i
  · rcases eq_or_eq_or_exists_skipTwo hj k with rfl | rfl | ⟨i, rfl⟩
    · rw [capAtPartner_inl_left, boundaryPos_inl, boundaryPos_inl]
      exact (if_pos rfl).symm
    · rw [capAtPartner_inl_right, boundaryPos_inl, boundaryPos_inl]
      show j = if j + 1 = j then _ else if j + 1 = j + 1 then j else _
      rw [if_neg (by omega), if_pos rfl]
    · rw [capAtPartner_inl_skipTwo, boundaryPos_inl, boundaryPos_inr]
      have h1 := skipTwo_val j i
      have hi := i.isLt
      by_cases h : (i : ℕ) < j
      · rw [if_pos h] at h1
        rw [h1, if_neg (by omega), if_neg (by omega), if_pos h]
        omega
      · rw [if_neg h] at h1
        rw [h1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        omega
  · rw [capAtPartner_inr, boundaryPos_inl, boundaryPos_inr]
    have h1 := skipTwo_val j i
    have hi := i.isLt
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), h1]
    by_cases h : (i : ℕ) < j
    · rw [if_pos h, if_pos (by omega)]
      omega
    · rw [if_neg h, if_neg (by omega)]
      omega

/-- The pairing of the cap is crossingless. -/
theorem isDiagram_capAtPartner : IsDiagram (capAtPartner j hj) := by
  obtain ⟨h1, h2⟩ := isPairing_capAtPartner hj
  refine ⟨h1, fun x e => (Set.notMem_empty x) ((h2 x).1 e), fun x y => ?_⟩
  rw [boundaryPos_capAtPartner, boundaryPos_capAtPartner]
  have hx := boundaryPos_lt x
  have hy := boundaryPos_lt y
  intro a b c
  split_ifs at b c <;> omega

end partner

section stack

variable {j : ℕ} (hj : j ≤ n)

/-- The embedding of the points of a strip with `n` top points into those of a strip with `n + 2`
top points that leaves out the top points `j` and `j + 1`. -/
theorem sumMap_skipTwo_cases (w : Fin m ⊕ Fin (n + 2)) :
    w = inr ⟨j, by omega⟩ ∨ w = inr ⟨j + 1, by omega⟩ ∨
      ∃ x : Fin m ⊕ Fin n, w = Sum.map id (skipTwo j) x := by
  rcases w with i | k
  · exact Or.inr (Or.inr ⟨inl i, rfl⟩)
  · rcases eq_or_eq_or_exists_skipTwo hj k with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨inr i, rfl⟩)

/-- **Stacking a cap on a pairing.**  Let `f` be a pairing of `m` bottom and `n + 2` top points,
and let `g` be the pairing of `m` bottom and `n` top points obtained from `f` by joining its top
points `j` and `j + 1` and forgetting them.  Then the cap at `j`, `j + 1` stacked on `f` is `g`,
and a loop is closed exactly when the top points `j` and `j + 1` of `f` were the two ends of one
arc. -/
theorem stack_capAtPartner_eq {f : Fin m ⊕ Fin (n + 2) → Fin m ⊕ Fin (n + 2)}
    {g : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsPairing f ∅) (hg : IsPairing g ∅)
    (hfg : ∀ x, Sum.map id (skipTwo j) (g x) =
      splice f (inr ⟨j, by omega⟩) (inr ⟨j + 1, by omega⟩) (Sum.map id (skipTwo j) x)) :
    stack f (capAtPartner j hj) =
      (g, if f (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩ then 1 else 0) := by
  classical
  set J : Fin (n + 2) := ⟨j, by omega⟩ with hJ
  set J' : Fin (n + 2) := ⟨j + 1, by omega⟩ with hJ'
  have hJJ' : J ≠ J' := by
    intro e
    have := congrArg Fin.val e
    simp [hJ, hJ'] at this
  have hsJ : ∀ i : Fin n, skipTwo j i ≠ J := fun i e =>
    skipTwo_ne_left j i (congrArg Fin.val e)
  have hsJ' : ∀ i : Fin n, skipTwo j i ≠ J' := fun i e =>
    skipTwo_ne_right j i (congrArg Fin.val e)
  have hcap := isPairing_capAtPartner hj
  have e1 := colMatrix_mul (C := Bool) hf hcap
  have e2 : colMatrix Bool f * colMatrix Bool (capAtPartner j hj) =
      2 ^ (if f (inr J) = inr J' then 1 else 0) • colMatrix Bool g := by
    ext X Z
    rw [Matrix.mul_apply, Matrix.smul_apply]
    simp only [colMatrix]
    -- the middle colourings compatible with the cap are `Z` with one colour at `j`, `j + 1`
    let Y₀ : Fin (n + 2) → Bool := Function.extend (skipTwo j) Z fun _ => false
    have hY₀ : ∀ i, Y₀ (skipTwo j i) = Z i := fun i =>
      (skipTwo_injective j).extend_apply Z _ i
    let Yb : Bool → Fin (n + 2) → Bool := fun b => Function.update (Function.update Y₀ J b) J' b
    have hYJ : ∀ b, Yb b J = b := fun b => by simp [Yb, hJJ']
    have hYJ' : ∀ b, Yb b J' = b := fun b => by simp [Yb]
    have hYs : ∀ b i, Yb b (skipTwo j i) = Z i := fun b i => by
      simp [Yb, hsJ i, hsJ' i, hY₀ i]
    have hinj : Function.Injective Yb := fun b b' e => by
      have := congrFun e J
      rwa [hYJ, hYJ] at this
    have hcapY : ∀ b, wt (capAtPartner j hj) (Sum.elim (Yb b) Z) = 1 := by
      intro b
      unfold wt
      rw [if_pos]
      rw [compat_capAtPartner_iff hj]
      exact ⟨(hYJ b).trans (hYJ' b).symm, hYs b⟩
    have hzero : ∀ Y : Fin (n + 2) → Bool, Y ∉ Finset.image Yb Finset.univ →
        wt f (Sum.elim X Y) * wt (capAtPartner j hj) (Sum.elim Y Z) = 0 := by
      intro Y hY
      have : ¬ Compat (capAtPartner j hj) (Sum.elim Y Z) := by
        intro hc
        obtain ⟨c1, c2⟩ := (compat_capAtPartner_iff hj Y Z).1 hc
        apply hY
        rw [Finset.mem_image]
        refine ⟨Y J, Finset.mem_univ _, ?_⟩
        funext k
        rcases eq_or_eq_or_exists_skipTwo hj k with rfl | rfl | ⟨i, rfl⟩
        · exact hYJ _
        · rw [hYJ']
          exact c1
        · rw [hYs, c2]
      unfold wt
      rw [if_neg this, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image Yb Finset.univ))
      (fun Y _ hY => hzero Y hY), Finset.sum_image (fun b _ b' _ e => hinj e)]
    simp only [hcapY, mul_one]
    have hupd : ∀ b, Sum.elim X (Yb b) =
        Function.update (Function.update (Sum.elim X Y₀) (inr J) b) (inr J') b := by
      intro b
      funext w
      rcases w with i | k
      · rw [Function.update_of_ne inl_ne_inr, Function.update_of_ne inl_ne_inr]
        rfl
      · show Function.update (Function.update Y₀ J b) J' b k = _
        by_cases h1 : k = J'
        · rw [h1, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h1, Function.update_of_ne (fun e => h1 (inr_injective e))]
          by_cases h2 : k = J
          · rw [h2, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h2, Function.update_of_ne (fun e => h2 (inr_injective e))]
            rfl
    simp only [hupd]
    rw [sum_wt_update hf (Set.notMem_empty _) (Set.notMem_empty _)
      (fun e => hJJ' (inr_injective e)), Fintype.card_bool]
    have hcomp : Compat (splice f (inr J) (inr J')) (Sum.elim X Y₀) ↔
        Compat g (Sum.elim X Z) := by
      have hemb : ∀ x : Fin m ⊕ Fin n,
          Sum.elim X Y₀ (Sum.map id (skipTwo j) x) = Sum.elim X Z x := by
        rintro (i | i)
        · rfl
        · exact hY₀ i
      constructor
      · intro h x
        rw [← hemb, ← hemb, hfg]
        exact h _
      · intro h w
        rcases sumMap_skipTwo_cases hj w with rfl | rfl | ⟨x, rfl⟩
        · rw [splice_left]
        · rw [splice_right]
        · rw [← hfg, hemb, hemb]
          exact h x
    have hwt : wt (splice f (inr J) (inr J')) (Sum.elim X Y₀) = wt g (Sum.elim X Z) := by
      unfold wt
      rw [show Compat (splice f (inr J) (inr J')) (Sum.elim X Y₀) = Compat g (Sum.elim X Z) from
        propext hcomp]
    rw [hwt]
    by_cases hl : f (inr J) = inr J'
    · rw [if_pos hl, if_pos hl, pow_one, smul_eq_mul]
    · rw [if_neg hl, if_neg hl, pow_zero, one_mul, one_smul]
  rw [e1, Fintype.card_bool] at e2
  obtain ⟨h0, hg'⟩ := eq_of_pow_smul_colMatrix_eq (isPairing_stack hf hcap) hg e2
  exact Prod.ext hg' h0

/-- **Stacking a pairing on a cap.**  Let `g` be a pairing of `n` bottom and `p` top points, and
let `h` be the pairing of `n + 2` bottom and `p` top points that has an arc between the bottom
points `j` and `j + 1` and is `g` on the other points.  Then `g` stacked on the cap at `j`,
`j + 1` is `h`, and no loop is closed. -/
theorem capAtPartner_stack_eq {g : Fin n ⊕ Fin p → Fin n ⊕ Fin p}
    {h : Fin (n + 2) ⊕ Fin p → Fin (n + 2) ⊕ Fin p} (hg : IsPairing g ∅) (hh : IsPairing h ∅)
    (hjj : h (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩)
    (hgh : ∀ x, h (Sum.map (skipTwo j) id x) = Sum.map (skipTwo j) id (g x)) :
    stack (capAtPartner j hj) g = (h, 0) := by
  have hjj' : h (inl ⟨j + 1, by omega⟩) = inl ⟨j, by omega⟩ := by rw [← hjj, hh.1]
  have hemb : ∀ (X : Fin (n + 2) → Bool) (Z : Fin p → Bool) (x : Fin n ⊕ Fin p),
      Sum.elim X Z (Sum.map (skipTwo j) id x) = Sum.elim (fun i => X (skipTwo j i)) Z x := by
    rintro X Z (i | i) <;> rfl
  refine stack_eq_of_compat (isPairing_capAtPartner hj) hg hh (fun X Y Z h1 h2 => ?_)
    (fun X Z h1 => ⟨fun i => X (skipTwo j i), ?_, ?_⟩) (fun X Y Y' Z h1 _ h3 _ => ?_)
  · obtain ⟨c1, c2⟩ := (compat_capAtPartner_iff hj X Y).1 h1
    have hY : Y = fun i => X (skipTwo j i) := funext fun i => (c2 i).symm
    subst hY
    rintro (k | i)
    · rcases eq_or_eq_or_exists_skipTwo hj k with rfl | rfl | ⟨i, rfl⟩
      · rw [hjj]
        exact c1.symm
      · rw [hjj']
        exact c1
      · have := hgh (inl i)
        simp only [Sum.map_inl] at this
        rw [this, hemb]
        exact h2 (inl i)
    · have := hgh (inr i)
      simp only [Sum.map_inr, id] at this
      rw [this, hemb]
      exact h2 (inr i)
  · rw [compat_capAtPartner_iff hj]
    refine ⟨?_, fun i => rfl⟩
    have := h1 (inl ⟨j, by omega⟩)
    rw [hjj] at this
    exact this.symm
  · intro x
    rw [← hemb, ← hemb, ← hgh]
    exact h1 _
  · obtain ⟨_, c2⟩ := (compat_capAtPartner_iff hj X Y).1 h1
    obtain ⟨_, c2'⟩ := (compat_capAtPartner_iff hj X Y').1 h3
    funext i
    rw [← c2, ← c2']

/-- Skipping two upper ends misses the upper end `j`. -/
theorem sumMap_skipTwo_ne_left (x : Fin m ⊕ Fin n) :
    Sum.map id (skipTwo j) x ≠ (inr ⟨j, by omega⟩ : Fin m ⊕ Fin (n + 2)) := by
  rcases x with i | i
  · exact inl_ne_inr
  · exact fun e => skipTwo_ne_left j i (congrArg Fin.val (inr_injective e))

/-- Skipping two upper ends misses the upper end `j + 1`. -/
theorem sumMap_skipTwo_ne_right (x : Fin m ⊕ Fin n) :
    Sum.map id (skipTwo j) x ≠ (inr ⟨j + 1, by omega⟩ : Fin m ⊕ Fin (n + 2)) := by
  rcases x with i | i
  · exact inl_ne_inr
  · exact fun e => skipTwo_ne_right j i (congrArg Fin.val (inr_injective e))

/-- Skipping two upper ends is injective. -/
theorem sumMap_skipTwo_injective :
    Function.Injective (Sum.map id (skipTwo j) : Fin m ⊕ Fin n → Fin m ⊕ Fin (n + 2)) :=
  Sum.map_injective.2 ⟨Function.injective_id, skipTwo_injective j⟩

/-- Joining the top points `j` and `j + 1` of a pairing gives a pairing of the other points. -/
theorem exists_sumMap_skipTwo_eq_splice {f : Fin m ⊕ Fin (n + 2) → Fin m ⊕ Fin (n + 2)}
    (hf : IsPairing f ∅) (x : Fin m ⊕ Fin n) :
    ∃ x' : Fin m ⊕ Fin n, Sum.map id (skipTwo j) x' =
      splice f (inr ⟨j, by omega⟩) (inr ⟨j + 1, by omega⟩) (Sum.map id (skipTwo j) x) := by
  have hne : (inr ⟨j, by omega⟩ : Fin m ⊕ Fin (n + 2)) ≠ inr ⟨j + 1, by omega⟩ := fun e => by
    have := congrArg Fin.val (inr_injective e)
    simp at this
  have hsp := isPairing_splice hf (Set.notMem_empty _) (Set.notMem_empty _) hne
  rcases sumMap_skipTwo_cases hj (splice f (inr ⟨j, by omega⟩) (inr ⟨j + 1, by omega⟩)
    (Sum.map id (skipTwo j) x)) with e | e | ⟨x', e⟩
  · have h1 := hsp.1 (Sum.map id (skipTwo j) x)
    rw [e, splice_left] at h1
    exact absurd h1.symm (sumMap_skipTwo_ne_left hj x)
  · have h1 := hsp.1 (Sum.map id (skipTwo j) x)
    rw [e, splice_right] at h1
    exact absurd h1.symm (sumMap_skipTwo_ne_right hj x)
  · exact ⟨x', e.symm⟩

/-- A lower end is `j`, `j + 1` or one that is not skipped. -/
theorem sumMap_skipTwo_id_cases (w : Fin (n + 2) ⊕ Fin p) :
    w = inl ⟨j, by omega⟩ ∨ w = inl ⟨j + 1, by omega⟩ ∨
      ∃ x : Fin n ⊕ Fin p, w = Sum.map (skipTwo j) id x := by
  rcases w with k | i
  · rcases eq_or_eq_or_exists_skipTwo hj k with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨inl i, rfl⟩)
  · exact Or.inr (Or.inr ⟨inr i, rfl⟩)

/-- Skipping two lower ends misses the lower end `j`. -/
theorem sumMap_skipTwo_id_ne_left (x : Fin n ⊕ Fin p) :
    Sum.map (skipTwo j) id x ≠ (inl ⟨j, by omega⟩ : Fin (n + 2) ⊕ Fin p) := by
  rcases x with i | i
  · exact fun e => skipTwo_ne_left j i (congrArg Fin.val (inl_injective e))
  · exact inr_ne_inl

/-- Skipping two lower ends misses the lower end `j + 1`. -/
theorem sumMap_skipTwo_id_ne_right (x : Fin n ⊕ Fin p) :
    Sum.map (skipTwo j) id x ≠ (inl ⟨j + 1, by omega⟩ : Fin (n + 2) ⊕ Fin p) := by
  rcases x with i | i
  · exact fun e => skipTwo_ne_right j i (congrArg Fin.val (inl_injective e))
  · exact inr_ne_inl

/-- Skipping two lower ends is injective. -/
theorem sumMap_skipTwo_id_injective :
    Function.Injective (Sum.map (skipTwo j) id : Fin n ⊕ Fin p → Fin (n + 2) ⊕ Fin p) :=
  Sum.map_injective.2 ⟨skipTwo_injective j, Function.injective_id⟩

/-- A pairing of `n` bottom and `p` top points extends to a pairing of `n + 2` bottom and `p`
top points with an arc between the bottom points `j` and `j + 1`. -/
theorem exists_isPairing_arc {g : Fin n ⊕ Fin p → Fin n ⊕ Fin p} (hg : IsPairing g ∅) :
    ∃ h : Fin (n + 2) ⊕ Fin p → Fin (n + 2) ⊕ Fin p, IsPairing h ∅ ∧
      h (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩ ∧
      ∀ x, h (Sum.map (skipTwo j) id x) = Sum.map (skipTwo j) id (g x) := by
  classical
  set J : Fin (n + 2) ⊕ Fin p := inl ⟨j, by omega⟩ with hJ
  set J' : Fin (n + 2) ⊕ Fin p := inl ⟨j + 1, by omega⟩ with hJ'
  have hne : J' ≠ J := fun e => by
    have := congrArg Fin.val (inl_injective e)
    simp at this
  let h : Fin (n + 2) ⊕ Fin p → Fin (n + 2) ⊕ Fin p := fun w =>
    if w = J then J' else if w = J' then J
    else if hx : ∃ x : Fin n ⊕ Fin p, w = Sum.map (skipTwo j) id x then
      Sum.map (skipTwo j) id (g (Classical.choose hx))
    else w
  have h1 : h J = J' := if_pos rfl
  have h2 : h J' = J := by
    show (if J' = J then J' else if J' = J' then J else _) = J
    rw [if_neg hne, if_pos rfl]
  have h3 : ∀ x, h (Sum.map (skipTwo j) id x) = Sum.map (skipTwo j) id (g x) := by
    intro x
    have hx : ∃ x' : Fin n ⊕ Fin p, Sum.map (skipTwo j) id x = Sum.map (skipTwo j) id x' :=
      ⟨x, rfl⟩
    show (if Sum.map (skipTwo j) id x = J then J' else if Sum.map (skipTwo j) id x = J' then J
      else if hx : ∃ x' : Fin n ⊕ Fin p, Sum.map (skipTwo j) id x = Sum.map (skipTwo j) id x' then
        Sum.map (skipTwo j) id (g (Classical.choose hx))
      else Sum.map (skipTwo j) id x) = _
    rw [if_neg (sumMap_skipTwo_id_ne_left hj x), if_neg (sumMap_skipTwo_id_ne_right hj x),
      dif_pos hx, ← sumMap_skipTwo_id_injective (j := j) (Classical.choose_spec hx)]
  refine ⟨h, ⟨fun w => ?_, fun w => ?_⟩, h1, h3⟩
  · rcases sumMap_skipTwo_id_cases hj w with rfl | rfl | ⟨x, rfl⟩
    · rw [h1, h2]
    · rw [h2, h1]
    · rw [h3, h3, hg.1]
  · simp only [Set.mem_empty_iff_false, iff_false]
    rcases sumMap_skipTwo_id_cases hj w with rfl | rfl | ⟨x, rfl⟩
    · rw [h1]
      exact hne
    · rw [h2]
      exact hne.symm
    · rw [h3]
      exact fun e => (Set.notMem_empty x) ((hg.2 x).1 (sumMap_skipTwo_id_injective e))

/-- A pairing `g` stacked on the cap at `j`, `j + 1`: the result has an arc between the bottom
points `j` and `j + 1` and is `g` on the other points, and no loop is closed. -/
theorem capAtPartner_stack_spec {g : Fin n ⊕ Fin p → Fin n ⊕ Fin p} (hg : IsPairing g ∅) :
    (stack (capAtPartner j hj) g).1 (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩ ∧
    (∀ x, (stack (capAtPartner j hj) g).1 (Sum.map (skipTwo j) id x) =
      Sum.map (skipTwo j) id (g x)) ∧
    (stack (capAtPartner j hj) g).2 = 0 := by
  obtain ⟨h, hh, h1, h2⟩ := exists_isPairing_arc hj hg
  rw [capAtPartner_stack_eq hj hg hh h1 h2]
  exact ⟨h1, h2, rfl⟩

end stack

namespace Diagram

variable (j : ℕ) (hj : j ≤ n)

/-- The cap at the places `j`, `j + 1`: the diagram with `n + 2` bottom points and `n` top points
in which the bottom points `j` and `j + 1` are joined by an arc, and every other bottom point is
joined to the top point above it. -/
def capAt : Diagram (n + 2) n :=
  ⟨capAtPartner j hj, isDiagram_capAtPartner hj⟩

/-- The cup at the places `j`, `j + 1`: the reflection of the cap, with `n` bottom points and
`n + 2` top points, of which the top points `j` and `j + 1` are joined by an arc. -/
def cupAt : Diagram n (n + 2) :=
  (capAt j hj).flip

/-- The cup stacked on the cap is the diagram of the generator at `j`, and no loop is closed. -/
theorem capAt_comp_cupAt :
    (capAt j hj).comp (cupAt j hj) = cupCap j (Nat.add_lt_add_right (Nat.lt_succ_of_le hj) 1) ∧
      (capAt j hj).loops (cupAt j hj) = 0 := by
  have hcc := isPairing_cupCapPartner j (Nat.add_lt_add_right (Nat.lt_succ_of_le hj) 1)
  have key := capAtPartner_stack_eq hj (g := flipPartner (capAtPartner j hj))
    (h := cupCapPartner j (Nat.add_lt_add_right (Nat.lt_succ_of_le hj) 1))
    (isPairing_flipPartner (isPairing_capAtPartner hj)) hcc
    (cupCapPartner_inl_left j _) (fun x => ?_)
  · exact ⟨Subtype.ext (congrArg Prod.fst key), congrArg Prod.snd key⟩
  · rcases x with i | k
    · have h1 : flipPartner (capAtPartner j hj) (Sum.inl i) = Sum.inr (skipTwo j i) := rfl
      rw [h1]
      exact cupCapPartner_inl_of_ne j _ _ (skipTwo_ne_left j i) (skipTwo_ne_right j i)
    · rcases eq_or_eq_or_exists_skipTwo hj k with rfl | rfl | ⟨i, rfl⟩
      · have h1 : flipPartner (capAtPartner j hj) (Sum.inr ⟨j, by omega⟩) =
            Sum.inr ⟨j + 1, by omega⟩ := by
          simp [flipPartner, capAtPartner_inl_left hj]
        rw [h1]
        exact cupCapPartner_inr_left j _
      · have h1 : flipPartner (capAtPartner j hj) (Sum.inr ⟨j + 1, by omega⟩) =
            Sum.inr ⟨j, by omega⟩ := by
          simp [flipPartner, capAtPartner_inl_right hj]
        rw [h1]
        exact cupCapPartner_inr_right j _
      · have h1 : flipPartner (capAtPartner j hj) (Sum.inr (skipTwo j i)) = Sum.inl i := by
          simp [flipPartner, capAtPartner_inl_skipTwo hj]
        rw [h1]
        exact cupCapPartner_inr_of_ne j _ _ (skipTwo_ne_left j i) (skipTwo_ne_right j i)

end Diagram

end TemperleyLiebB
