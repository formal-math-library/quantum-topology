import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.CutScalar

/-!
# A grid of crossings on a tensor power

Letters on any number of strands act on the labellings of the strands by windows. The letters of
the grid in which `a` parallels cross `b` parallels act as one braiding of the tensor power `a`
with the tensor power `b`, by the two hexagons.

## Main results

* `Canon.CableFormula.windowAction_gridLetters`
-/

noncomputable section

open Matrix Finset

namespace Canon.CableFormula

open QHolonomicity QHolonomicity.WeightModule

variable {K : Type*} [Field K] {A : Kˣ} {ι : Type*}

/-- The labels in the window of `r` positions that begins at `o`. -/
def windowPart {n : ℕ} (o r : ℕ) (h : o + r ≤ n) (x : Fin n → ι) (i : Fin r) : ι :=
  x ⟨o + i, by omega⟩

variable [Fintype ι] [DecidableEq ι]

/-- A map of the labels in a window, the other positions being left alone. -/
def windowMatrix (n o r : ℕ) (h : o + r ≤ n) (B : Matrix (Fin r → ι) (Fin r → ι) K) :
    Matrix (Fin n → ι) (Fin n → ι) K :=
  of fun x y => if ∀ q : Fin n, (q : ℕ) < o ∨ o + r ≤ q → x q = y q then
    B (windowPart o r h x) (windowPart o r h y) else 0

/-- A labelling with its window replaced. -/
def windowUpdate {n : ℕ} (o r : ℕ) (x : Fin n → ι) (z : Fin r → ι) (q : Fin n) : ι :=
  if h : o ≤ q ∧ (q : ℕ) < o + r then z ⟨q - o, by omega⟩ else x q

omit [Fintype ι] [DecidableEq ι] in
theorem windowPart_windowUpdate {n o r : ℕ} (h : o + r ≤ n) (x : Fin n → ι) (z : Fin r → ι) :
    windowPart o r h (windowUpdate o r x z) = z := by
  funext i
  rw [windowPart, windowUpdate, dif_pos ⟨by simp, by simp⟩]
  exact congrArg z (Fin.ext (by simp))

omit [Fintype ι] [DecidableEq ι] in
theorem windowUpdate_of_outside {n o r : ℕ} (x : Fin n → ι) (z : Fin r → ι) {q : Fin n}
    (hq : (q : ℕ) < o ∨ o + r ≤ q) : windowUpdate o r x z q = x q := by
  rw [windowUpdate, dif_neg (by omega)]

/-- A sum weighted by a map of a window runs over the labels of the window. -/
theorem sum_windowMatrix {n o r : ℕ} (h : o + r ≤ n) (B : Matrix (Fin r → ι) (Fin r → ι) K)
    (x : Fin n → ι) (F : (Fin n → ι) → K) :
    ∑ y, windowMatrix n o r h B x y * F y =
      ∑ z, B (windowPart o r h x) z * F (windowUpdate o r x z) := by
  refine (Fintype.sum_of_injective (fun z => windowUpdate o r x z) (fun z z' e => ?_) _ _
    (fun y hy => ?_) fun z => ?_).symm
  · simpa [windowPart_windowUpdate h] using congrArg (windowPart o r h) e
  · rw [windowMatrix, Matrix.of_apply, if_neg, zero_mul]
    intro ho
    refine hy ⟨windowPart o r h y, funext fun q => ?_⟩
    by_cases hq : o ≤ q ∧ (q : ℕ) < o + r
    · show windowUpdate o r x (windowPart o r h y) q = y q
      rw [windowUpdate, dif_pos hq, windowPart]
      exact congrArg y (Fin.ext (by simp; omega))
    · rw [← ho q (by omega)]
      exact windowUpdate_of_outside _ _ (by omega)
  · rw [windowMatrix, Matrix.of_apply, if_pos fun q hq => (windowUpdate_of_outside x z hq).symm,
      windowPart_windowUpdate]

omit [Fintype ι] in
theorem windowMatrix_one {n o r : ℕ} (h : o + r ≤ n) :
    windowMatrix n o r h (1 : Matrix (Fin r → ι) (Fin r → ι) K) = 1 := by
  ext x y
  simp only [windowMatrix, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  rw [Matrix.one_apply_ne hxy]
  split_ifs with ho
  · refine Matrix.one_apply_ne fun e => hxy (funext fun q => ?_)
    by_cases hq : o ≤ q ∧ (q : ℕ) < o + r
    · have := congrFun e ⟨q - o, by omega⟩
      simp only [windowPart] at this
      convert this using 2 <;> exact Fin.ext (by simp; omega)
    · exact ho q (by omega)
  · rfl

theorem windowMatrix_mul {n o r : ℕ} (h : o + r ≤ n) (B C : Matrix (Fin r → ι) (Fin r → ι) K) :
    windowMatrix n o r h (B * C) = windowMatrix n o r h B * windowMatrix n o r h C := by
  ext x y
  rw [Matrix.mul_apply, sum_windowMatrix]
  simp only [windowMatrix, Matrix.of_apply, windowPart_windowUpdate, Matrix.mul_apply]
  split_ifs with ho
  · refine sum_congr rfl fun z _ => ?_
    rw [if_pos]
    intro q hq
    rw [windowUpdate_of_outside x z hq, ho q hq]
  · refine (sum_eq_zero fun z _ => ?_).symm
    rw [if_neg, mul_zero]
    exact fun h' => ho fun q hq => by rw [← h' q hq, windowUpdate_of_outside x z hq]

omit [Fintype ι] in
theorem windowMatrix_window {n o r o' r' : ℕ} (h : o + r ≤ n) (h' : o' + r' ≤ r)
    (B : Matrix (Fin r' → ι) (Fin r' → ι) K) :
    windowMatrix n o r h (windowMatrix r o' r' h' B) =
      windowMatrix n (o + o') r' (by omega) B := by
  ext x y
  simp only [windowMatrix, Matrix.of_apply]
  by_cases ha : ∀ q : Fin n, (q : ℕ) < o + o' ∨ o + o' + r' ≤ q → x q = y q
  · have h2 : ∀ q : Fin r, (q : ℕ) < o' ∨ o' + r' ≤ q →
        windowPart o r h x q = windowPart o r h y q := fun q hq =>
      ha _ (by simp only; omega)
    rw [if_pos ha, if_pos fun q hq => ha q (by omega), if_pos h2]
    congr 1 <;> funext i <;> simp only [windowPart] <;> congr 1 <;> exact Fin.ext (by simp; omega)
  · rw [if_neg ha]
    split_ifs with h1 h2
    · refine absurd (fun q hq => ?_) ha
      by_cases hin : o ≤ q ∧ (q : ℕ) < o + r
      · have := h2 ⟨q - o, by omega⟩ (by simp only; omega)
        simp only [windowPart] at this
        convert this using 2 <;> exact Fin.ext (by simp; omega)
      · exact h1 q (by omega)
    all_goals rfl

variable (A) in
/-- The crossing of a letter on two positions. -/
def twoSite (M : WeightModule K ι) (pos : Bool) : Matrix (Fin 2 → ι) (Fin 2 → ι) K :=
  of fun x y => crossingMatrix A pos M (x 0, x 1) (y 0, y 1)

variable (A) in
/-- A letter, numbered by the natural number of its right strand, on `n` strands. -/
def letterAction (M : WeightModule K ι) (n : ℕ) (a : ℕ × Bool) :
    Matrix (Fin n → ι) (Fin n → ι) K :=
  if h : a.1 + 2 ≤ n then windowMatrix n a.1 2 h (twoSite A M a.2) else 1

variable (A) in
/-- Letters acting one after another, the first one first. -/
def windowAction (M : WeightModule K ι) (n : ℕ) (v : List (ℕ × Bool)) :
    Matrix (Fin n → ι) (Fin n → ι) K :=
  (v.reverse.map (letterAction A M n)).prod

theorem windowAction_append (M : WeightModule K ι) (n : ℕ) (u v : List (ℕ × Bool)) :
    windowAction A M n (u ++ v) = windowAction A M n v * windowAction A M n u := by
  simp [windowAction, List.reverse_append]

/-- Shifted letters act in a window. -/
theorem windowAction_shift (M : WeightModule K ι) {n o r : ℕ} (h : o + r ≤ n) :
    ∀ v : List (ℕ × Bool), (∀ a ∈ v, a.1 + 2 ≤ r) →
      windowAction A M n (v.map (Prod.map (o + ·) id)) =
        windowMatrix n o r h (windowAction A M r v)
  | [], _ => by simp [windowAction, windowMatrix_one]
  | a :: v, hv => by
    have ha := hv a (by simp)
    rw [List.map_cons, ← List.singleton_append, windowAction_append,
      show a :: v = [a] ++ v from rfl, windowAction_append, windowMatrix_mul,
      windowAction_shift M h v fun b hb => hv b (List.mem_cons_of_mem _ hb)]
    congr 1
    simp only [windowAction, List.reverse_singleton, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Matrix.mul_one, letterAction, Prod.map_fst, Prod.map_snd, id]
    rw [dif_pos (by omega), dif_pos ha, windowMatrix_window]

/-- The letters by which one strand crosses `b` strands on its left. -/
def rowLetters (b : ℕ) : List ℕ := List.range b

/-- The letters by which `a` parallels cross `b` parallels, the leftmost of the `a` first. -/
def gridLetters : ℕ → ℕ → List ℕ
  | 0, _ => []
  | a + 1, b => (gridLetters a b).map (1 + ·) ++ rowLetters b

theorem add_two_le_of_mem_gridLetters : ∀ {a b i : ℕ}, i ∈ gridLetters a b → i + 2 ≤ a + b
  | 0, b, i, h => by simp [gridLetters] at h
  | a + 1, b, i, h => by
    simp only [gridLetters, rowLetters, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with ⟨j, hj, rfl⟩ | h
    · have := add_two_le_of_mem_gridLetters hj; omega
    · omega

theorem length_gridLetters : ∀ a b : ℕ, (gridLetters a b).length = a * b
  | 0, b => by simp [gridLetters]
  | a + 1, b => by
    simp [gridLetters, rowLetters, length_gridLetters a b]
    ring

omit [Fintype ι] [DecidableEq ι] in
theorem rMatrix_eq_one_of_trivial {κ : Type*} [Fintype κ] [DecidableEq κ] {μ : Type*} [Fintype μ]
    [DecidableEq μ] [Subsingleton μ] (B : Kˣ) (P : WeightModule K κ) (T : WeightModule K μ)
    (hw : T.wt = 0) (a b : κ) (l l' : μ) :
    rMatrix B P T a l b l' = if b = a then 1 else 0 := by
  rw [rMatrix_eq_lower B P T a b l l' (k := 0) (by simp [hw]), Subsingleton.elim l' l]
  simp [hw, Matrix.one_apply]

theorem braiding_power_zero_right {κ : Type*} [Fintype κ] [DecidableEq κ] (pos : Bool)
    (P : WeightModule K κ) (M : WeightModule K ι) (u u' : κ) (l l' : Fin 0 → ι) :
    braiding A pos P (M.power A 0) u l u' l' = if u' = u then 1 else 0 := by
  cases pos
  · simp only [braiding, Bool.false_eq_true, if_false]
    rw [rMatrix_eq_one_of_trivial _ _ _ (by funext x; simp [power, WeightModule.unit,
      WeightModule.dual])]
    simp [eq_comm]
  · simp only [braiding, if_true]
    exact rMatrix_eq_one_of_trivial _ _ _ rfl _ _ _ _

theorem braiding_power_zero_left {κ : Type*} [Fintype κ] [DecidableEq κ] (pos : Bool)
    (P : WeightModule K κ) (M : WeightModule K ι) (u u' : Fin 0 → ι) (l l' : κ) :
    braiding A pos (M.power A 0) P u l u' l' = if l' = l then 1 else 0 := by
  obtain rfl := Subsingleton.elim u u'
  cases pos <;> simp [braiding, rMatrix, power, WeightModule.unit, WeightModule.dual,
    Matrix.one_apply, eq_comm]

omit [Fintype ι] in
theorem power_succ (M : WeightModule K ι) (a : ℕ) : M.power A (a + 1) =
    ((M.power A a).tensor A M).reindex
      ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => ι)) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem power_succ_symm (a : ℕ) (x : Fin (a + 1) → ι) :
    ((Equiv.prodComm (Fin a → ι) ι).trans (Fin.consEquiv fun _ => ι)).symm x =
      (fun i => x i.succ, x 0) := rfl

variable (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (M : WeightModule K ι)

include hA

/-- A row of crossings is the braiding of the module with a power of it. -/
theorem windowAction_rowLetters (pos : Bool) : ∀ (b : ℕ) (x y : Fin (b + 1) → ι),
    windowAction A M (b + 1) ((rowLetters b).map (·, pos)) x y =
      if pos then braiding A pos (M.power A b) M (fun i => y i.succ) (y 0)
        (fun i => x i.castSucc) (x (Fin.last b))
      else braiding A pos M (M.power A b) (y 0) (fun i => y i.succ) (x (Fin.last b))
        (fun i => x i.castSucc)
  | 0, x, y => by
    simp only [rowLetters, List.range_zero, List.map_nil, windowAction, List.reverse_nil,
      List.prod_nil, Matrix.one_apply]
    cases pos
    · simp only [Bool.false_eq_true, if_false, braiding_power_zero_right]
      exact if_congr (by simp [funext_iff, Fin.forall_fin_one]) rfl rfl
    · simp only [if_true, braiding_power_zero_left]
      exact if_congr (by simp [funext_iff, Fin.forall_fin_one]) rfl rfl
  | b + 1, x, y => by
    have hrow : (rowLetters (b + 1)).map (·, pos) = [(0, pos)] ++
        ((rowLetters b).map (·, pos)).map (Prod.map (1 + ·) id) := by
      simp [rowLetters, List.range_succ_eq_map, Function.comp_def, add_comm]
    have hsh := windowAction_shift (A := A) M (n := b + 2) (o := 1) (r := b + 1) (by omega)
      ((rowLetters b).map (·, pos)) (by simp [rowLetters])
    rw [hrow, windowAction_append, hsh, Matrix.mul_apply, sum_windowMatrix]
    simp only [windowAction_rowLetters pos b]
    have hone : ∀ z, windowAction A M (b + 2) [(0, pos)] (windowUpdate 1 (b + 1) x z) y =
        if (fun i : Fin b => z i.succ) = (fun i : Fin b => y i.succ.succ) then
          crossingMatrix A pos M (x 0, z 0) (y 0, y 1) else 0 := by
      intro z
      simp only [windowAction, List.reverse_singleton, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, Matrix.mul_one, letterAction]
      rw [dif_pos (by omega)]
      simp only [windowMatrix, twoSite, Matrix.of_apply, windowPart]
      refine if_congr ⟨fun h => funext fun i => ?_, fun h q hq => ?_⟩ ?_ rfl
      · have := h i.succ.succ (Or.inr (by simp))
        rwa [windowUpdate, dif_pos ⟨by simp, by simp only [Fin.val_succ]; omega⟩,
          show (⟨((i.succ.succ : Fin (b + 2)) : ℕ) - 1, by simp⟩ : Fin (b + 1)) = i.succ
            from Fin.ext (by simp)] at this
      · obtain ⟨i, rfl⟩ : ∃ i : Fin b, q = i.succ.succ :=
          ⟨⟨q - 2, by omega⟩, Fin.ext (by simp; omega)⟩
        rw [windowUpdate, dif_pos ⟨by simp, by simp; omega⟩]
        exact (congrArg z (Fin.ext (by simp))).trans (congrFun h i)
      · simp [windowUpdate]
    simp only [hone, mul_ite, mul_zero]
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_succ, Fin.cons_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    have hx : ∀ i : Fin (b + 1), windowPart 1 (b + 1) (by omega) x i = x i.succ := fun i =>
      congrArg x (Fin.ext (by simp; omega))
    simp only [hx, Fin.succ_last]
    cases pos
    · simp only [Bool.false_eq_true, if_false, power_succ, braiding_reindex_right,
        power_succ_symm, braiding_tensor_right hA, crossingMatrix, Matrix.of_apply]
      exact sum_congr rfl fun p _ => by simp [mul_comm]
    · simp only [if_true, power_succ, braiding_reindex_left, power_succ_symm,
        braiding_tensor_left hA, crossingMatrix, Matrix.of_apply]
      exact sum_congr rfl fun p _ => by simp [mul_comm]

/-- A grid of crossings is the braiding of two powers of the module. -/
theorem windowAction_gridLetters (pos : Bool) : ∀ (a b : ℕ) (x y : Fin (a + b) → ι),
    windowAction A M (a + b) ((gridLetters a b).map (·, pos)) x y =
      if pos then braiding A pos (M.power A b) (M.power A a)
        (windowPart a b le_rfl y) (windowPart 0 a (by omega) y)
        (windowPart 0 b (by omega) x) (windowPart b a (by omega) x)
      else braiding A pos (M.power A a) (M.power A b)
        (windowPart 0 a (by omega) y) (windowPart a b le_rfl y)
        (windowPart b a (by omega) x) (windowPart 0 b (by omega) x)
  | 0, b, x, y => by
    simp only [gridLetters, List.map_nil, windowAction, List.reverse_nil, List.prod_nil,
      Matrix.one_apply]
    have e : x = y ↔ windowPart 0 b (by omega) x = windowPart 0 b le_rfl y := by
      refine ⟨fun h => h ▸ rfl, fun h => funext fun q => ?_⟩
      have := congrFun h ⟨q, by omega⟩
      simp only [windowPart] at this
      convert this using 2 <;> exact Fin.ext (by simp)
    cases pos
    · simp only [Bool.false_eq_true, if_false, braiding_power_zero_left]
      exact if_congr e rfl rfl
    · simp only [if_true, braiding_power_zero_right]
      exact if_congr e rfl rfl
  | a + 1, b, x, y => by
    have hgrid : (gridLetters (a + 1) b).map (·, pos) =
        ((gridLetters a b).map (·, pos)).map (Prod.map (1 + ·) id) ++
          ((rowLetters b).map (·, pos)).map (Prod.map (0 + ·) id) := by
      simp [gridLetters, Function.comp_def]
    have hr := windowAction_shift (A := A) M (n := a + 1 + b) (o := 0) (r := b + 1) (by omega)
      ((rowLetters b).map (·, pos)) (by simp [rowLetters])
    have hg := windowAction_shift (A := A) M (n := a + 1 + b) (o := 1) (r := a + b) (by omega)
      ((gridLetters a b).map (·, pos)) (by
        simp only [List.mem_map, forall_exists_index, and_imp]
        rintro _ i hi rfl
        exact add_two_le_of_mem_gridLetters hi)
    rw [hgrid, windowAction_append, hr, hg, Matrix.mul_apply, sum_windowMatrix]
    simp only [windowAction_rowLetters hA M pos b]
    have hwin : ∀ z : Fin (b + 1) → ι,
        windowMatrix (a + 1 + b) 1 (a + b) (by omega)
            (windowAction A M (a + b) ((gridLetters a b).map (·, pos)))
            (windowUpdate 0 (b + 1) x z) y =
          if z 0 = y ⟨0, by omega⟩ then
            if pos then braiding A pos (M.power A b) (M.power A a)
              (windowPart (a + 1) b (by omega) y) (windowPart 1 a (by omega) y)
              (fun i => z i.succ) (windowPart (b + 1) a (by omega) x)
            else braiding A pos (M.power A a) (M.power A b)
              (windowPart 1 a (by omega) y) (windowPart (a + 1) b (by omega) y)
              (windowPart (b + 1) a (by omega) x) (fun i => z i.succ)
          else 0 := by
      intro z
      simp only [windowMatrix, Matrix.of_apply]
      refine if_congr ⟨fun h => ?_, fun h q hq => ?_⟩ ?_ rfl
      · simpa [windowUpdate] using h ⟨0, by omega⟩ (Or.inl Nat.one_pos)
      · obtain rfl : q = ⟨0, by omega⟩ := Fin.ext (by simp only; omega)
        simpa [windowUpdate] using h
      · rw [windowAction_gridLetters pos a b]
        have e1 : windowPart 0 b (by omega)
            (windowPart 1 (a + b) (by omega) (windowUpdate 0 (b + 1) x z)) =
              fun i => z i.succ := funext fun i => by
          simp only [windowPart, windowUpdate]
          rw [dif_pos (by omega)]
          exact congrArg z (Fin.ext (by simp; omega))
        have e2 : windowPart b a (by omega)
            (windowPart 1 (a + b) (by omega) (windowUpdate 0 (b + 1) x z)) =
              windowPart (b + 1) a (by omega) x := funext fun i => by
          simp only [windowPart, windowUpdate]
          rw [dif_neg (by omega)]
          exact congrArg x (Fin.ext (by simp; omega))
        have e3 : windowPart a b le_rfl (windowPart 1 (a + b) (by omega) y) =
            windowPart (a + 1) b (by omega) y := funext fun i =>
          congrArg y (Fin.ext (by simp; omega))
        have e4 : windowPart 0 a (by omega) (windowPart 1 (a + b) (by omega) y) =
            windowPart 1 a (by omega) y := funext fun i =>
          congrArg y (Fin.ext (by simp))
        rw [e1, e2, e3, e4]
    simp only [hwin, mul_ite, mul_zero]
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_succ, Fin.cons_zero]
    rw [Finset.sum_eq_single (y ⟨0, by omega⟩) (fun i _ hi =>
      Finset.sum_eq_zero fun z _ => if_neg hi) (by simp)]
    simp only [if_true]
    have hy : (fun i : Fin a => windowPart 0 (a + 1) (by omega) y i.succ) =
        windowPart 1 a (by omega) y := funext fun i => congrArg y (Fin.ext (by simp; omega))
    have hy0 : windowPart 0 (a + 1) (by omega) y 0 = y ⟨0, by omega⟩ := congrArg y (Fin.ext (by
        simp))
    have hx1 : (fun i : Fin a => windowPart b (a + 1) (by omega) x i.succ) =
        windowPart (b + 1) a (by omega) x := funext fun i => congrArg x (Fin.ext (by simp; omega))
    have hx0 : windowPart b (a + 1) (by omega) x 0 =
        windowPart 0 (b + 1) (by omega) x (Fin.last b) := congrArg x (Fin.ext (by simp))
    have hxb : (fun i : Fin b => windowPart 0 (b + 1) (by omega) x i.castSucc) =
        windowPart 0 b (by omega) x := funext fun i => congrArg x (Fin.ext (by simp))
    cases pos
    · simp only [Bool.false_eq_true, if_false, power_succ, braiding_reindex_left, power_succ_symm,
        braiding_tensor_left hA, hy, hy0, hx1, hx0, hxb]
      exact sum_congr rfl fun p _ => mul_comm _ _
    · simp only [if_true, power_succ, braiding_reindex_right, power_succ_symm,
        braiding_tensor_right hA, hy, hy0, hx1, hx0, hxb]
      exact sum_congr rfl fun p _ => mul_comm _ _

end Canon.CableFormula

end
