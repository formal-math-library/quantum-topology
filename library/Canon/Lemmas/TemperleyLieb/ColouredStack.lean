/-
Stacking with coloured loops: the laws of `TemperleyLiebB.markedLoops` and of
`TemperleyLiebB.Diagram.colouredLoops`.
-/
import Canon.TemperleyLieb.ColouredCompose
import Canon.Lemmas.TemperleyLieb.ShadedStack
import Canon.Lemmas.TemperleyLieb.StackLaws
import Canon.Lemmas.TemperleyLieb.ComposeLaws

/-!
# Stacking with coloured loops

`markedLoops κ σ τ` counts the closed loops of a stacking that close at a middle point marked by
`κ`. When the two pairings respect markings of the three rows of points, this is the number of
closed loops through marked points, and it does not depend on the order in which the middle
points are joined. The proof follows the colouring matrices of
`Canon.Lemmas.TemperleyLieb.StackMatrix`, restricted to the two-colourings that are `false` at
every unmarked point:

* `markedMatrix_mul`: stacking multiplies the restricted matrices, up to the factor
  `2 ^ markedLoops`;
* `markedLoops_assoc`: the marked loops of the two ways of stacking three pairings agree;
* `compat_stack`: a stack of pairings that respect a colouring respects it;
* `Diagram.IsColoured.comp`, `Diagram.isColoured_id`, `Diagram.colouredLoops_assoc`,
  `Diagram.colouredLoops_id_left`, `Diagram.colouredLoops_id_right`: the same for diagrams;
* `Diagram.sum_colouredLoops`: the loops of all the colours together are the closed loops.
-/

namespace TemperleyLiebB

open Sum

section Marked

variable {W : Type*} [DecidableEq W]

open Classical in
/-- The weight of a two-colouring with respect to a marking `κ` of the points: `1` if the
colouring is compatible with the pairing and is `false` at every unmarked point that is not
retired, else `0`. -/
noncomputable def markedWt (κ : W → Bool) (σ : W → W) (D : Set W) (c : W → Bool) : ℕ :=
  if Compat σ c ∧ ∀ w, w ∉ D → κ w = false → c w = false then 1 else 0

/-- Summing the restricted weight over the colour given to two joined points of one mark: the
restricted weight of the spliced pairing, times `2` if the two points were the ends of one arc
and are marked. -/
theorem sum_markedWt_update {κ : W → Bool} {σ : W → W} {D : Set W} (h : IsPairing σ D)
    (hκ : ∀ w, κ (σ w) = κ w) {y y' : W} (hy : y ∉ D) (hy' : y' ∉ D) (hne : y ≠ y')
    (hyy : κ y' = κ y) (c : W → Bool) :
    ∑ a : Bool, markedWt κ σ D (Function.update (Function.update c y a) y' a) =
      (if σ y = y' ∧ κ y = true then 2 else 1) *
        markedWt κ (splice σ y y') (insert y (insert y' D)) c := by
  classical
  have key : ∀ a : Bool, (Compat σ (Function.update (Function.update c y a) y' a) ∧
      ∀ w, w ∉ D → κ w = false → Function.update (Function.update c y a) y' a w = false) ↔
      ((Compat (splice σ y y') c ∧
          ∀ w, w ∉ insert y (insert y' D) → κ w = false → c w = false) ∧
        (σ y ≠ y' → a = c (σ y)) ∧ (κ y = false → a = false)) := by
    intro a
    rw [compat_update_iff h hy hy' hne]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, fun w hw hκw => ?_⟩, h2, fun hκy => ?_⟩
      · simp only [Set.mem_insert_iff, not_or] at hw
        have := h3 w hw.2.2 hκw
        rwa [Function.update_of_ne hw.2.1, Function.update_of_ne hw.1] at this
      · have := h3 y hy hκy
        rwa [Function.update_of_ne hne, Function.update_self] at this
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨h1, h3⟩, fun w hw hκw => ?_⟩
      by_cases e1 : w = y'
      · rw [e1, Function.update_self]
        exact h4 (by rw [← hyy, ← e1]; exact hκw)
      · rw [Function.update_of_ne e1]
        by_cases e2 : w = y
        · rw [e2, Function.update_self]
          exact h4 (by rw [← e2]; exact hκw)
        · rw [Function.update_of_ne e2]
          exact h2 w (by simp [e1, e2, hw]) hκw
  have hσy : σ y ≠ y' → σ y ∉ insert y (insert y' D) := by
    intro hl
    simp only [Set.mem_insert_iff, not_or]
    refine ⟨fun e => hy ((h.2 y).1 e), hl, fun e => hy ?_⟩
    have := (h.2 (σ y)).2 e
    rw [h.1] at this
    exact (h.2 y).1 this.symm
  have hc : (Compat (splice σ y y') c ∧
      ∀ w, w ∉ insert y (insert y' D) → κ w = false → c w = false) →
      ¬ σ y = y' → κ y = false → c (σ y) = false :=
    fun hQ hl hk => hQ.2 (σ y) (hσy hl) (by rw [hκ]; exact hk)
  simp only [markedWt, key]
  rw [Fintype.sum_bool]
  rcases Classical.propComplete (Compat (splice σ y y') c ∧
      ∀ w, w ∉ insert y (insert y' D) → κ w = false → c w = false) with eQ | eQ <;>
    rcases Classical.propComplete (σ y = y') with el | el <;>
    rcases hk : κ y with _ | _ <;> rcases hcy : c (σ y) with _ | _ <;>
    simp only [eQ, el, hk, hcy, ne_eq] at hc ⊢ <;> simp at hc ⊢

/-- A splice of two points of one colour keeps a pairing compatible with the colouring. -/
theorem splice_colour {C : Type*} {κ : W → C} {σ : W → W} (hκ : ∀ w, κ (σ w) = κ w) {y y' : W}
    (hyy : κ y' = κ y) (w : W) : κ (splice σ y y' w) = κ w := by
  unfold splice
  split_ifs with h1 h2 h3
  · rfl
  · rw [hκ, hyy, ← h2, hκ]
  · rw [hκ, ← hyy, ← h3, hκ]
  · exact hκ w

/-- Joining a list of pairs of points of one colour keeps a pairing compatible with the
colouring. -/
theorem compat_foldl_joinStep {C : Type*} (κ : W → C) (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ), Compat σ κ → (∀ y ∈ L, κ y.2 = κ y.1) →
      Compat (L.foldl joinStep (σ, n)).1 κ := by
  induction L with
  | nil => intro σ n h _; exact h
  | cons y L ih =>
    intro σ n h hL
    exact ih _ _ (splice_colour h (hL y List.mem_cons_self))
      fun z hz => hL z (List.mem_cons_of_mem _ hz)

/-- Joining a list of pairs of points of one mark, summed over the two-colourings of the joined
points that are `false` at the unmarked ones: the restricted weight of the resulting pairing
times `2 ^` (loops closed on the way at marked points). -/
theorem sumOver_markedWt (κ : W → Bool) (L : List ((W × W) × Bool)) :
    ∀ (σ : W → W) (e o : ℕ) (D : Set W), IsPairing σ D → (∀ w, κ (σ w) = κ w) →
      Joinable D (L.map Prod.fst) → (∀ y ∈ L, κ y.1.1 = y.2 ∧ κ y.1.2 = y.2) →
      ∀ c : W → Bool,
        2 ^ e * sumOver (L.map Prod.fst) (markedWt κ σ D) c =
          2 ^ (L.foldl shadedJoinStep (σ, e, o)).2.1 *
            markedWt κ (L.foldl shadedJoinStep (σ, e, o)).1
              (D ∪ pairPoints (L.map Prod.fst)) c := by
  induction L with
  | nil =>
    intro σ e o D _ _ _ _ c
    have : D ∪ pairPoints ([] : List (W × W)) = D := by
      ext w; simp [pairPoints]
    simp [sumOver, this]
  | cons y L ih =>
    intro σ e o D h hκ hj hm c
    rw [List.map_cons] at hj
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have hy := hm y List.mem_cons_self
    have hyy : κ y.1.2 = κ y.1.1 := hy.2.trans hy.1.symm
    have hloc : (fun c' : W → Bool =>
        ∑ a : Bool, markedWt κ σ D (Function.update (Function.update c' y.1.1 a) y.1.2 a)) =
        fun c' => (if σ y.1.1 = y.1.2 ∧ κ y.1.1 = true then 2 else 1) *
          markedWt κ (splice σ y.1.1 y.1.2) (insert y.1.1 (insert y.1.2 D)) c' :=
      funext fun c' => sum_markedWt_update h hκ h1 h2 h3 hyy c'
    have key := ih (splice σ y.1.1 y.1.2) (shadedJoinStep (σ, e, o) y).2.1
      (shadedJoinStep (σ, e, o) y).2.2 _ (isPairing_splice h h1 h2 h3)
      (splice_colour hκ hyy) h4 (fun z hz => hm z (List.mem_cons_of_mem _ hz)) c
    have e1 : List.foldl shadedJoinStep (σ, e, o) (y :: L) =
        List.foldl shadedJoinStep (splice σ y.1.1 y.1.2, (shadedJoinStep (σ, e, o) y).2.1,
          (shadedJoinStep (σ, e, o) y).2.2) L := rfl
    have e2 : D ∪ pairPoints (y.1 :: L.map Prod.fst) =
        insert y.1.1 (insert y.1.2 D) ∪ pairPoints (L.map Prod.fst) := by
      ext w
      simp only [pairPoints, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff,
        exists_eq_or_imp]
      grind
    have e3 : (shadedJoinStep (σ, e, o) y).2.1 =
        if σ y.1.1 = y.1.2 ∧ κ y.1.1 = true then e + 1 else e := by
      simp only [shadedJoinStep]
      rw [hy.1]
      by_cases hl : σ y.1.1 = y.1.2
      · rcases hb : y.2 with _ | _ <;> simp [hl]
      · simp [hl]
    rw [List.map_cons, e1, e2, ← key, e3]
    simp only [sumOver]
    rw [hloc, sumOver_mul_left]
    by_cases hl : σ y.1.1 = y.1.2 ∧ κ y.1.1 = true
    · simp only [hl, and_self, if_true, pow_succ]; ring
    · simp only [hl, if_false, one_mul]

end Marked

section Stack

variable {l m p q : ℕ}

/-- The marking of the points of two stacked strips given by markings of the three rows of
points. -/
def stackMark (κl : Fin l → Bool) (κm : Fin m → Bool) (κp : Fin p → Bool) :
    (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → Bool :=
  Sum.elim (Sum.elim κl κm) (Sum.elim κm κp)

open Classical in
/-- The 0/1 matrix of a pairing `σ` of `l` bottom and `m` top points with marked points: the
entry at a two-colouring of the bottom points and a two-colouring of the top points is `1` when
together they are compatible with `σ` and both are `false` at every unmarked point. -/
noncomputable def markedMatrix (κl : Fin l → Bool) (κm : Fin m → Bool)
    (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) : Matrix (Fin l → Bool) (Fin m → Bool) ℕ :=
  fun X Y => if Compat σ (Sum.elim X Y) ∧ (∀ x, κl x = false → X x = false) ∧
    (∀ y, κm y = false → Y y = false) then 1 else 0

/-- The restricted matrix at the two colourings that are `false` everywhere is `1`. -/
theorem markedMatrix_false (κl : Fin l → Bool) (κm : Fin m → Bool)
    (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) :
    markedMatrix κl κm σ (fun _ => false) (fun _ => false) = 1 := by
  classical
  unfold markedMatrix
  rw [if_pos]
  refine ⟨fun w => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  rcases w with w | w <;> rcases σ _ with v | v <;> rfl

/-- A colouring of the points of two stacked strips is compatible with the pairing of all the
points after the middle points are joined exactly when its restriction to the outer points is
compatible with the stacked pairing. -/
theorem compat_stackAll_iff {C : Type*} {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅)
    (X : Fin l → C) (d d' : Fin m → C) (Z : Fin p → C) :
    Compat (stackAll σ τ).1 (Sum.elim (Sum.elim X d) (Sum.elim d' Z)) ↔
      Compat (stack σ τ).1 (Sum.elim X Z) := by
  obtain ⟨hinv, hfix⟩ := isPairing_stackAll hσ hτ
  unfold Compat
  constructor
  · intro H x
    have h1 := H (Sum.map inl inr x)
    rw [stackAll_outer hσ hτ] at h1
    rcases x with x | x <;> rcases hx : (stack σ τ).1 _ with y | y <;> simp_all
  · intro H w
    rcases w with (a | j) | (j | c)
    · have h1 := H (inl a)
      have h2 := stackAll_outer hσ hτ (inl a)
      simp only [Sum.map_inl] at h2
      rw [h2]
      rcases hx : (stack σ τ).1 (inl a) with y | y <;> simp_all
    · rw [(hfix _).2 ⟨j, Or.inl rfl⟩]
    · rw [(hfix _).2 ⟨j, Or.inr rfl⟩]
    · have h1 := H (inr c)
      have h2 := stackAll_outer hσ hτ (inr c)
      simp only [Sum.map_inr] at h2
      rw [h2]
      rcases hx : (stack σ τ).1 (inr c) with y | y <;> simp_all

/-- Stacking multiplies the restricted matrices, up to the factor
`2 ^` (number of closed loops that close at a marked middle point). -/
theorem markedMatrix_mul {κl : Fin l → Bool} {κm : Fin m → Bool} {κp : Fin p → Bool}
    {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) (hσκ : Compat σ (Sum.elim κl κm))
    (hτκ : Compat τ (Sum.elim κm κp)) :
    markedMatrix κl κm σ * markedMatrix κm κp τ =
      2 ^ markedLoops κm σ τ • markedMatrix κl κp (stack σ τ).1 := by
  classical
  ext X Z
  let d : Fin m → Bool := fun _ => false
  let c0 : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → Bool := Sum.elim (Sum.elim X d) (Sum.elim d Z)
  let L : List ((((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) × ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p))) ×
      Bool) := (List.finRange m).map fun j => (midPair l m p j, κm j)
  have hL : L.map Prod.fst = (List.finRange m).map (midPair l m p) := by
    simp [L, List.map_map, Function.comp_def]
  have hpaint : ∀ β : Fin m → Bool,
      paint m (midPair l m p) β c0 = Sum.elim (Sum.elim X β) (Sum.elim β Z) := by
    intro β
    have hm := paint_of_mem m (midPair l m p) β c0 (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
    funext w
    rcases w with (a | j) | (j | c)
    · exact paint_of_not_mem m _ β c0 _ (fun j => by simp [midPair])
    · exact (hm j).1
    · exact (hm j).2
    · exact paint_of_not_mem m _ β c0 _ (fun j => by simp [midPair])
  have hj : Joinable (∅ : Set ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p))) (L.map Prod.fst) := by
    rw [hL]
    exact joinable_map_finRange m _ _ (fun j => by simp) (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
  have hκ0 : ∀ w, stackMark κl κm κp (Sum.map σ τ w) = stackMark κl κm κp w := by
    rintro (x | x)
    · exact hσκ x
    · exact hτκ x
  have hm : ∀ y ∈ L, stackMark κl κm κp y.1.1 = y.2 ∧ stackMark κl κm κp y.1.2 = y.2 := by
    intro y hy
    simp only [L, List.mem_map, List.mem_finRange, true_and] at hy
    obtain ⟨j, rfl⟩ := hy
    exact ⟨rfl, rfl⟩
  have key := sumOver_markedWt (stackMark κl κm κp) L (Sum.map σ τ) 0 0 ∅
    (isPairing_sumMap hσ hτ) hκ0 hj hm c0
  have hfold := (foldl_shadedJoinStep L (Sum.map σ τ) 0 0 0 rfl).1
  rw [hL] at hfold
  rw [hfold, hL, sumOver_map_finRange] at key
  simp only [pow_zero, one_mul, hpaint] at key
  rw [Matrix.mul_apply, Matrix.smul_apply]
  have hlhs : ∀ Y : Fin m → Bool, markedMatrix κl κm σ X Y * markedMatrix κm κp τ Y Z =
      markedWt (stackMark κl κm κp) (Sum.map σ τ) ∅
        (Sum.elim (Sum.elim X Y) (Sum.elim Y Z)) := by
    intro Y
    have hall : (∀ w : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p), w ∉ (∅ : Set _) →
        stackMark κl κm κp w = false → Sum.elim (Sum.elim X Y) (Sum.elim Y Z) w = false) ↔
        (∀ x, κl x = false → X x = false) ∧ (∀ y, κm y = false → Y y = false) ∧
          (∀ z, κp z = false → Z z = false) := by
      constructor
      · intro H
        exact ⟨fun x => H (inl (inl x)) (Set.notMem_empty _),
          fun y => H (inl (inr y)) (Set.notMem_empty _),
          fun z => H (inr (inr z)) (Set.notMem_empty _)⟩
      · rintro ⟨H1, H2, H3⟩ ((x | y) | (y | z)) -
        · exact H1 x
        · exact H2 y
        · exact H2 y
        · exact H3 z
    unfold markedMatrix markedWt
    rw [show Compat (Sum.map σ τ) (Sum.elim (Sum.elim X Y) (Sum.elim Y Z)) =
      (Compat σ (Sum.elim X Y) ∧ Compat τ (Sum.elim Y Z)) from
        propext (compat_sumMap σ τ _ _), show (∀ w : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p),
          w ∉ (∅ : Set _) → stackMark κl κm κp w = false →
            Sum.elim (Sum.elim X Y) (Sum.elim Y Z) w = false) = _ from propext hall]
    rcases Classical.propComplete (Compat σ (Sum.elim X Y)) with e1 | e1 <;>
      rcases Classical.propComplete (Compat τ (Sum.elim Y Z)) with e2 | e2 <;>
      rcases Classical.propComplete (∀ x, κl x = false → X x = false) with e3 | e3 <;>
      rcases Classical.propComplete (∀ y, κm y = false → Y y = false) with e4 | e4 <;>
      rcases Classical.propComplete (∀ z, κp z = false → Z z = false) with e5 | e5 <;>
      simp only [e1, e2, e3, e4, e5] <;> simp
  rw [Finset.sum_congr rfl fun Y _ => hlhs Y, key]
  have hloops : (List.foldl shadedJoinStep (Sum.map σ τ, 0, 0) L).2.1 = markedLoops κm σ τ := rfl
  rw [hloops, smul_eq_mul]
  congr 1
  have hrhs : (∀ w : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p),
      w ∉ (∅ : Set _) ∪ pairPoints ((List.finRange m).map (midPair l m p)) →
        stackMark κl κm κp w = false → c0 w = false) ↔
      (∀ x, κl x = false → X x = false) ∧ (∀ z, κp z = false → Z z = false) := by
    constructor
    · intro H
      refine ⟨fun x => H (inl (inl x)) ?_, fun z => H (inr (inr z)) ?_⟩ <;>
        · rw [Set.empty_union, mem_pairPoints_map_finRange]
          simp [midPair]
    · rintro ⟨H1, H3⟩ ((x | y) | (y | z)) hw
      · exact H1 x
      · intro _; rfl
      · intro _; rfl
      · exact H3 z
  unfold markedWt markedMatrix
  rw [show Compat (List.foldl joinStep (Sum.map σ τ, 0)
      (List.map (midPair l m p) (List.finRange m))).1 c0 =
      Compat (stack σ τ).1 (Sum.elim X Z) from propext (compat_stackAll_iff hσ hτ X d d Z),
    show (∀ w : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p),
      w ∉ (∅ : Set _) ∪ pairPoints ((List.finRange m).map (midPair l m p)) →
        stackMark κl κm κp w = false → c0 w = false) = _ from propext hrhs]
  congr

/-- A stack of two pairings that respect a colouring of the three rows of points respects
it. -/
theorem compat_stack {C : Type*} {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅)
    {cl : Fin l → C} {cm : Fin m → C} {cp : Fin p → C} (hσc : Compat σ (Sum.elim cl cm))
    (hτc : Compat τ (Sum.elim cm cp)) : Compat (stack σ τ).1 (Sum.elim cl cp) := by
  rw [← compat_stackAll_iff hσ hτ cl cm cm cp]
  refine compat_foldl_joinStep _ _ _ 0 ?_ ?_
  · rintro (x | x)
    · exact hσc x
    · exact hτc x
  · intro y hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hy
    obtain ⟨j, rfl⟩ := hy
    rfl

/-- The loops closed at marked middle points when three pairings that respect markings of the
four rows of points are stacked do not depend on the order of stacking. -/
theorem markedLoops_assoc {κl : Fin l → Bool} {κm : Fin m → Bool} {κp : Fin p → Bool}
    {κq : Fin q → Bool} {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    {ρ : Fin p ⊕ Fin q → Fin p ⊕ Fin q} (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅)
    (hρ : IsPairing ρ ∅) (hσκ : Compat σ (Sum.elim κl κm)) (hτκ : Compat τ (Sum.elim κm κp))
    (hρκ : Compat ρ (Sum.elim κp κq)) :
    markedLoops κm σ τ + markedLoops κp (stack σ τ).1 ρ =
      markedLoops κp τ ρ + markedLoops κm σ (stack τ ρ).1 := by
  have hστ := isPairing_stack hσ hτ
  have hτρ := isPairing_stack hτ hρ
  have cστ := compat_stack hσ hτ hσκ hτκ
  have cτρ := compat_stack hτ hρ hτκ hρκ
  have e1 : markedMatrix κl κm σ * markedMatrix κm κp τ * markedMatrix κp κq ρ =
      2 ^ (markedLoops κm σ τ + markedLoops κp (stack σ τ).1 ρ) •
        markedMatrix κl κq (stack (stack σ τ).1 ρ).1 := by
    rw [markedMatrix_mul hσ hτ hσκ hτκ, Matrix.smul_mul, markedMatrix_mul hστ hρ cστ hρκ,
      smul_smul, ← pow_add]
  have e2 : markedMatrix κl κm σ * (markedMatrix κm κp τ * markedMatrix κp κq ρ) =
      2 ^ (markedLoops κp τ ρ + markedLoops κm σ (stack τ ρ).1) •
        markedMatrix κl κq (stack σ (stack τ ρ).1).1 := by
    rw [markedMatrix_mul hτ hρ hτκ hρκ, Matrix.mul_smul, markedMatrix_mul hσ hτρ hσκ cτρ,
      smul_smul, ← pow_add, add_comm]
  rw [Matrix.mul_assoc, e2] at e1
  have h1 := congrFun (congrFun e1 (fun _ => false)) (fun _ => false)
  simp only [Matrix.smul_apply, markedMatrix_false, smul_eq_mul, mul_one] at h1
  exact (Nat.pow_right_injective (le_refl 2) h1).symm

/-- The loops closed at marked middle points are among the closed loops of the stacking. -/
theorem markedLoops_le (κ : Fin m → Bool) (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m)
    (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p) : markedLoops κ σ τ ≤ (stack σ τ).2 := by
  have h := (foldl_shadedJoinStep ((List.finRange m).map fun j : Fin m =>
    ((Sum.inl (Sum.inr j), Sum.inr (Sum.inl j)), κ j))
    (Sum.map σ τ : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → _) 0 0 0 rfl).2
  rw [List.map_map] at h
  exact Nat.le.intro h

end Stack

section Sum

variable {W : Type*} [DecidableEq W] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Joining a list of pairs that carry colours, and counting for each colour the loops closed
at a pair of that colour: the counts of all the colours add up to the number of closed loops. -/
theorem sum_foldl_shadedJoinStep (L : List ((W × W) × ι)) :
    ∀ (s : W → W) (e o : ι → ℕ) (c : ℕ), ∑ i, e i = c →
      ∑ i, ((L.map fun y => (y.1, decide (y.2 = i))).foldl shadedJoinStep (s, e i, o i)).2.1 =
        ((L.map Prod.fst).foldl joinStep (s, c)).2 := by
  induction L with
  | nil => intro s e o c h; exact h
  | cons y L ih =>
    intro s e o c h
    simp only [List.map_cons, List.foldl_cons]
    have hstep : ∀ i, shadedJoinStep (s, e i, o i) (y.1, decide (y.2 = i)) =
        (splice s y.1.1 y.1.2,
          (if s y.1.1 = y.1.2 then (if y.2 = i then e i + 1 else e i) else e i),
          (if s y.1.1 = y.1.2 then (if y.2 = i then o i else o i + 1) else o i)) := by
      intro i
      simp only [shadedJoinStep]
      by_cases hl : s y.1.1 = y.1.2 <;> by_cases hi : y.2 = i <;> simp [hl, hi]
    simp only [hstep]
    refine ih _ _ _ _ ?_
    by_cases hl : s y.1.1 = y.1.2
    · simp only [hl, if_true]
      have : ∀ i, (if y.2 = i then e i + 1 else e i) = e i + if y.2 = i then 1 else 0 := by
        intro i; split_ifs <;> rfl
      simp only [this, Finset.sum_add_distrib, h, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    · simp only [hl, if_false, h]

variable {l m p : ℕ}

/-- The loops closed at the middle points of each colour add up to the closed loops of the
stacking. -/
theorem sum_markedLoops (col : Fin m → ι) (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m)
    (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p) :
    ∑ i, markedLoops (fun j => decide (col j = i)) σ τ = (stack σ τ).2 := by
  have h := sum_foldl_shadedJoinStep ((List.finRange m).map fun j : Fin m =>
    (((Sum.inl (Sum.inr j), Sum.inr (Sum.inl j)) :
      ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) × ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p))), col j))
    (Sum.map σ τ) (fun _ => 0) (fun _ => 0) 0 (by simp)
  simp only [List.map_map, Function.comp_def] at h
  exact h

end Sum

namespace Diagram

variable {ι : Type*} {l m p q : ℕ}

/-- The marking of the boundary points of a colour, in terms of the colouring of the
boundary. -/
theorem elim_decide_colour [DecidableEq ι] (col : ℕ → ι) (i : ι) :
    (Sum.elim (fun x : Fin l => decide (col x = i)) (fun y : Fin m => decide (col y = i))) =
      fun w => decide (boundaryColour col w = i) := by
  funext w
  rcases w with w | w <;> rfl

/-- The pairing of a diagram that respects a colouring is compatible with the marking of the
points of each colour. -/
theorem IsColoured.compat_decide [DecidableEq ι] {col : ℕ → ι} {a : Diagram l m}
    (ha : a.IsColoured col) (i : ι) :
    Compat a.1 (Sum.elim (fun x : Fin l => decide (col x = i))
      (fun y : Fin m => decide (col y = i))) := by
  rw [elim_decide_colour]
  intro w
  show decide (boundaryColour col (a.1 w) = i) = decide (boundaryColour col w = i)
  rw [ha w]

/-- The identity diagram respects every colouring. -/
theorem isColoured_id (col : ℕ → ι) (n : ℕ) : (Diagram.id n).IsColoured col := by
  intro x
  rcases x with x | x <;> rfl

/-- The composite of two diagrams that respect a colouring respects it. -/
theorem IsColoured.comp {col : ℕ → ι} {a : Diagram l m} {b : Diagram m p}
    (ha : a.IsColoured col) (hb : b.IsColoured col) : (a.comp b).IsColoured col :=
  compat_stack a.isPairing b.isPairing (cl := fun x : Fin l => col x)
    (cm := fun y : Fin m => col y) (cp := fun z : Fin p => col z) ha hb

variable [DecidableEq ι]

/-- The closed loops of one colour are among the closed loops of the stacking. -/
theorem colouredLoops_le (col : ℕ → ι) (i : ι) (a : Diagram l m) (b : Diagram m p) :
    a.colouredLoops col i b ≤ a.loops b :=
  markedLoops_le _ a.1 b.1

/-- The closed loops of all the colours together are the closed loops of the stacking. -/
theorem sum_colouredLoops [Fintype ι] (col : ℕ → ι) (a : Diagram l m) (b : Diagram m p) :
    ∑ i, a.colouredLoops col i b = a.loops b :=
  sum_markedLoops (fun j : Fin m => col j) a.1 b.1

/-- The closed loops of each colour that appear when three diagrams that respect a colouring
are stacked do not depend on the order of stacking. -/
theorem colouredLoops_assoc {col : ℕ → ι} (i : ι) {a : Diagram l m} {b : Diagram m p}
    {c : Diagram p q} (ha : a.IsColoured col) (hb : b.IsColoured col) (hc : c.IsColoured col) :
    a.colouredLoops col i b + (a.comp b).colouredLoops col i c =
      b.colouredLoops col i c + a.colouredLoops col i (b.comp c) :=
  markedLoops_assoc a.isPairing b.isPairing c.isPairing (ha.compat_decide i)
    (hb.compat_decide i) (hc.compat_decide i)

/-- Stacking on the identity diagram closes no loop of any colour. -/
theorem colouredLoops_id_left (col : ℕ → ι) (i : ι) (a : Diagram l m) :
    (Diagram.id l).colouredLoops col i a = 0 := by
  have h := colouredLoops_le col i (Diagram.id l) a
  rw [loops_id_left] at h
  exact Nat.le_zero.mp h

/-- Stacking the identity diagram on a diagram closes no loop of any colour. -/
theorem colouredLoops_id_right (col : ℕ → ι) (i : ι) (a : Diagram l m) :
    a.colouredLoops col i (Diagram.id m) = 0 := by
  have h := colouredLoops_le col i a (Diagram.id m)
  rw [loops_id_right] at h
  exact Nat.le_zero.mp h

end Diagram

end TemperleyLiebB
