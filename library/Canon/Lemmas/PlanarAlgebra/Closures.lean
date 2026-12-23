import Canon.Lemmas.PlanarAlgebra.SliceOperators
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Closing and adding strings, on matrices and on slice operators

Closing the last string of a tangle around the right takes the partial trace of its matrix over
the last point; closing the first string around the left takes the partial trace over the first
point; a string added on the left extends the matrix by an untouched first point; closing all
strings gives the trace.  This file defines these operations on matrices indexed by colourings
and shows that the operators of the corresponding lists of slices have these matrices.
-/

namespace PlanarAlgebraB.WordCalc

universe u

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ → Type u}

/-- The partial trace of a matrix over the last point of the colourings. -/
def partialTrace {a b : ℕ} (M : Matrix (Fin (a + 1) → I) (Fin (b + 1) → I) K) :
    Matrix (Fin a → I) (Fin b → I) K :=
  fun α β => ∑ c : I, M (Fin.snoc α c) (Fin.snoc β c)

/-- The partial trace of a matrix over the first point of the colourings. -/
def partialTraceLeft {a b : ℕ} (M : Matrix (Fin (a + 1) → I) (Fin (b + 1) → I) K) :
    Matrix (Fin a → I) (Fin b → I) K :=
  fun α β => ∑ c : I, M (Fin.cons c α) (Fin.cons c β)

/-- The matrix `M` with one more point on the left of the colourings, left untouched. -/
def addStrandLeftMat {a b : ℕ} (M : Matrix (Fin a → I) (Fin b → I) K) :
    Matrix (Fin (a + 1) → I) (Fin (b + 1) → I) K :=
  fun α β => if α 0 = β 0 then M (Fin.tail α) (Fin.tail β) else 0

omit [DecidableEq I] in
/-- The entries of the partial trace over the last point: the sum over the colours `c` of the
entries of `M` at the colourings extended by `c` at the end. -/
theorem partialTrace_apply {a b : ℕ} (M : Matrix (Fin (a + 1) → I) (Fin (b + 1) → I) K)
    (α : Fin a → I) (β : Fin b → I) :
    partialTrace M α β = ∑ c : I, M (Fin.snoc α c) (Fin.snoc β c) :=
  rfl

omit [DecidableEq I] in
/-- The entries of the partial trace over the first point: the sum over the colours `c` of the
entries of `M` at the colourings extended by `c` at the beginning. -/
theorem partialTraceLeft_apply {a b : ℕ} (M : Matrix (Fin (a + 1) → I) (Fin (b + 1) → I) K)
    (α : Fin a → I) (β : Fin b → I) :
    partialTraceLeft M α β = ∑ c : I, M (Fin.cons c α) (Fin.cons c β) :=
  rfl

omit [Fintype I] in
/-- The entries of the matrix with an untouched point added on the left: the entry of `M` at the
colourings without their first point if the two first colours agree, and `0` otherwise. -/
theorem addStrandLeftMat_apply {a b : ℕ} (M : Matrix (Fin a → I) (Fin b → I) K)
    (α : Fin (a + 1) → I) (β : Fin (b + 1) → I) :
    addStrandLeftMat M α β = if α 0 = β 0 then M (Fin.tail α) (Fin.tail β) else 0 :=
  rfl

omit [DecidableEq I] in
/-- The trace of the partial trace over the last point is the trace. -/
theorem trace_partialTrace {k : ℕ} (M : Matrix (Fin (k + 1) → I) (Fin (k + 1) → I) K) :
    Matrix.trace (partialTrace M) = Matrix.trace M := by
  unfold Matrix.trace
  rw [← (Fin.snocEquiv fun _ => I).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

omit [DecidableEq I] in
/-- On colourings of one point the two partial traces agree. -/
theorem partialTrace_eq_partialTraceLeft (M : Matrix (Fin 1 → I) (Fin 1 → I) K) :
    partialTrace M = partialTraceLeft M := by
  ext α β
  rw [partialTrace_apply, partialTraceLeft_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : ∀ γ : Fin 0 → I, Fin.snoc γ c = (Fin.cons c γ : Fin 1 → I) := by
    intro γ
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rw [e, e]

omit [Fintype I] [DecidableEq I] in
/-- The words of the colourings that end with a given colour. -/
theorem ofFn_snoc {n : ℕ} (α : Fin n → I) (c : I) :
    List.ofFn (Fin.snoc α c : Fin (n + 1) → I) = List.ofFn α ++ [c] := by
  rw [List.ofFn_succ_last]
  simp

omit [Fintype I] in
/-- The coefficient of a word after a cap that contracts the last letter of a combination of
words with a letter on its right. -/
theorem cf_cap_mul_wd {a : ℕ} {u : List I} (hu : u.length = a) (c : I) {Y : W K I}
    (hY : Y ∈ Deg K I (a + 1)) : cf u (locAt a 2 capOp (Y * wd [c])) = cf (u ++ [c]) Y := by
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨z, hz, rfl⟩ := hY
    obtain ⟨z, d, rfl⟩ : ∃ z' d, z = z' ++ [d] :=
      ⟨z.dropLast, z.getLast (by rintro rfl; simp at hz),
        (List.dropLast_append_getLast _).symm⟩
    have hz' : z.length = a := by simpa using hz
    have e : (wd (z ++ [d]) * wd [c] : W K I) = wd z * wd [d, c] * wd [] := by
      rw [wd_nil, mul_one, wd_cons d [c]]
      simp only [wd_append, mul_assoc]
    rw [e, locAt_wd_mul a 2 capOp z [d, c] [] hz' rfl, capOp_wd_pair, wd_nil, mul_one, cf_wd]
    by_cases hdc : d = c
    · subst hdc
      rw [if_pos rfl, mul_one, cf_wd]
      by_cases hzu : z = u
      · subst hzu; simp
      · rw [if_neg hzu, if_neg]
        intro h
        exact hzu (List.append_inj' h rfl).1
    · rw [if_neg hdc, mul_zero, cf_zero, if_neg]
      intro h
      exact hdc (List.cons.inj (List.append_inj' h rfl).2).1
  | zero => simp [cf_zero]
  | add y z _ _ hy hz => rw [add_mul, map_add, cf_add, cf_add, hy, hz]
  | smul r y _ hy => rw [smul_mul_assoc, map_smul, cf_smul, cf_smul, hy]

omit [Fintype I] in
/-- The coefficient of a word after a cap that contracts a letter with the first letter of a
combination of words on its right. -/
theorem cf_cap_wd_mul {a : ℕ} (u : List I) (c : I) {Y : W K I} (hY : Y ∈ Deg K I (a + 1)) :
    cf u (locAt 0 2 capOp (wd [c] * Y)) = cf (c :: u) Y := by
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨z, hz, rfl⟩ := hY
    obtain ⟨d, z, rfl⟩ := List.exists_cons_of_length_eq_add_one hz
    have e : (wd [c] * wd (d :: z) : W K I) = wd [] * wd [c, d] * wd z := by
      rw [wd_nil, one_mul, wd_cons d z, wd_cons c [d], mul_assoc]
    rw [e, locAt_wd_mul 0 2 capOp [] [c, d] z rfl rfl, capOp_wd_pair, wd_nil, one_mul, cf_wd]
    by_cases hcd : c = d
    · subst hcd
      rw [if_pos rfl, one_mul, cf_wd]
      by_cases hzu : z = u
      · subst hzu; simp
      · rw [if_neg hzu, if_neg]
        intro h
        exact hzu (List.cons.inj h).2
    · rw [if_neg hcd, zero_mul, cf_zero, if_neg]
      intro h
      exact hcd (List.cons.inj h).1.symm
  | zero => simp [cf_zero]
  | add y z _ _ hy hz => rw [mul_add, map_add, cf_add, cf_add, hy, hz]
  | smul r y _ hy => rw [mul_smul_comm, map_smul, cf_smul, cf_smul, hy]

omit [Fintype I] in
/-- The coefficient of a word that starts with a letter, in a letter times a combination of
words. -/
theorem cf_cons_wd_mul (u : List I) (c d : I) (Y : W K I) :
    cf (c :: u) (wd [d] * Y) = if c = d then cf u Y else 0 := by
  induction Y using induction_wd with
  | zero => simp [cf_zero]
  | add f g hf hg => rw [mul_add, cf_add, cf_add, hf, hg]; split_ifs <;> simp
  | smul_wd r z =>
    rw [mul_smul_comm, cf_smul, cf_smul, ← wd_cons, cf_wd, cf_wd]
    by_cases hcd : c = d
    · subst hcd
      rw [if_pos rfl]
      by_cases hzu : z = u
      · subst hzu; simp
      · rw [if_neg hzu, if_neg]
        intro h
        exact hzu (List.cons.inj h).2
    · rw [if_neg hcd, if_neg, mul_zero]
      intro h
      exact hcd (List.cons.inj h).1.symm

variable (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

/-- Moving every slice of a list to the right by the length of a word makes its operator act
after that word. -/
theorem wordOp_map_shift_of_length {u : List I} {i : ℕ} (hu : u.length = i)
    (w : List (ℕ × (Bool ⊕ Sigma L))) (x : W K I) :
    wordOp τ (w.map fun g => (i + g.1, g.2)) (wd u * x) = wd u * wordOp τ w x := by
  subst hu
  exact wordOp_map_shift τ u w x

/-- A list with its last string closed around the right: the matrix is the partial trace over
the last point. -/
theorem toMat_closeRight {a b : ℕ} {w : List (ℕ × (Bool ⊕ Sigma L))} (h : Wf (a + 1) w (b + 1)) :
    toMat a b (wordOp τ ((a, Sum.inl true) :: (w ++ [(b, Sum.inl false)]))) =
      partialTrace (toMat (a + 1) (b + 1) (wordOp τ w)) := by
  ext α β
  rw [toMat_apply, partialTrace_apply, wordOp_cons, wordOp_append, wordOp_cons, wordOp_nil,
    LinearMap.comp_id, LinearMap.comp_apply, LinearMap.comp_apply]
  have e1 : sliceOp τ (b, Sum.inl false) (wd (List.ofFn β)) =
      ∑ e : I, wd (List.ofFn β ++ [e]) * wd [e] := by
    have := sliceOp_cup_wd τ (u := List.ofFn β) (i := b) (by simp) []
    rw [List.append_nil] at this
    rw [this]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← wd_append]
    simp
  rw [e1, map_sum, map_sum, cf_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [wordOp_mul_right τ h (wd_mem_Deg' (by simp)), sliceOp_cap,
    cf_cap_mul_wd (by simp) e ((h.mapsDeg τ).map_mem (wd_mem_Deg' (by simp))), toMat_apply,
    ofFn_snoc, ofFn_snoc]

/-- A list with its first string closed around the left: the matrix is the partial trace over
the first point. -/
theorem toMat_closeLeft {a b : ℕ} {w : List (ℕ × (Bool ⊕ Sigma L))} (h : Wf (a + 1) w (b + 1)) :
    toMat a b (wordOp τ ((0, Sum.inl true) ::
      (w.map (fun g => (1 + g.1, g.2)) ++ [(0, Sum.inl false)]))) =
      partialTraceLeft (toMat (a + 1) (b + 1) (wordOp τ w)) := by
  ext α β
  rw [toMat_apply, partialTraceLeft_apply, wordOp_cons, wordOp_append, wordOp_cons, wordOp_nil,
    LinearMap.comp_id, LinearMap.comp_apply, LinearMap.comp_apply]
  have e1 : sliceOp τ (0, Sum.inl false) (wd (List.ofFn β)) =
      ∑ e : I, wd [e] * wd (e :: List.ofFn β) := by
    have := sliceOp_cup_wd τ (u := []) (i := 0) rfl (List.ofFn β)
    rw [List.nil_append] at this
    rw [this]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← wd_append]
    simp
  rw [e1, map_sum, map_sum, cf_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [wordOp_map_shift_of_length τ (u := [e]) (i := 1) rfl, sliceOp_cap,
    cf_cap_wd_mul _ e ((h.mapsDeg τ).map_mem (wd_mem_Deg' (by simp))), toMat_apply,
    List.ofFn_cons, List.ofFn_cons]

/-- A list moved one string to the right: the matrix gets an untouched first point. -/
theorem toMat_addStrandLeft (a b : ℕ) (w : List (ℕ × (Bool ⊕ Sigma L))) :
    toMat (a + 1) (b + 1) (wordOp τ (w.map fun g => (1 + g.1, g.2))) =
      addStrandLeftMat (toMat a b (wordOp τ w)) := by
  ext α β
  have hα : List.ofFn α = α 0 :: List.ofFn (Fin.tail α) := List.ofFn_succ
  have hβ : List.ofFn β = β 0 :: List.ofFn (Fin.tail β) := List.ofFn_succ
  rw [toMat_apply, addStrandLeftMat_apply, hα, hβ, wd_cons (β 0),
    wordOp_map_shift_of_length τ (u := [β 0]) (i := 1) rfl, cf_cons_wd_mul, toMat_apply]

/-- A list with its first string closed around the left behind a new first string: the matrix
is the partial trace over the first point, extended by an untouched first point. -/
theorem toMat_capLeft {a b : ℕ} {w : List (ℕ × (Bool ⊕ Sigma L))} (h : Wf (a + 1) w (b + 1)) :
    toMat (a + 1) (b + 1) (wordOp τ ((1, Sum.inl true) ::
      (w.map (fun g => (2 + g.1, g.2)) ++ [(1, Sum.inl false)]))) =
      addStrandLeftMat (partialTraceLeft (toMat (a + 1) (b + 1) (wordOp τ w))) := by
  have e : ((1, Sum.inl true) :: (w.map (fun g => (2 + g.1, g.2)) ++ [(1, Sum.inl false)]) :
      List (ℕ × (Bool ⊕ Sigma L))) =
      ((0, Sum.inl true) :: (w.map (fun g => (1 + g.1, g.2)) ++ [(0, Sum.inl false)])).map
        fun g => (1 + g.1, g.2) := by
    simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, Nat.add_zero]
    congr 2
    refine List.map_congr_left fun g _ => ?_
    simp only [Function.comp_apply, ← Nat.add_assoc]
  rw [e, toMat_addStrandLeft, toMat_closeLeft τ h]

/-- Caps at the positions `0`, `1`, …, read from the top, are nested caps. -/
theorem wordOp_caps_zero (m : ℕ) :
    wordOp τ ((List.range m).map fun t => ((t, Sum.inl true) : ℕ × (Bool ⊕ Sigma L))) =
      caps 0 m := by
  simpa using wordOp_caps τ 0 m

/-- Cups at the positions …, `1`, `0`, read from the top, are nested cups. -/
theorem wordOp_cups_zero (m : ℕ) :
    wordOp τ ((List.range m).reverse.map fun t =>
      ((t, Sum.inl false) : ℕ × (Bool ⊕ Sigma L))) = cups 0 m := by
  simpa using wordOp_cups τ 0 m

/-- A list with all its strings closed around the left: the one entry of the matrix is the
trace. -/
theorem toMat_closureLeft {k : ℕ} {w : List (ℕ × (Bool ⊕ Sigma L))} (h : Wf k w k) :
    toMat 0 0 (wordOp τ ((List.range k).map (fun t => (t, Sum.inl true)) ++
      (w.map (fun g => (k + g.1, g.2)) ++
        (List.range k).reverse.map fun t => (t, Sum.inl false)))) =
      fun _ _ => Matrix.trace (toMat k k (wordOp τ w)) := by
  ext α β
  have e0 : (wd (List.ofFn β) : W K I) = wd [] * 1 := by
    rw [List.ofFn_zero, wd_nil, mul_one]
  rw [toMat_apply, wordOp_append, wordOp_append, wordOp_caps_zero, wordOp_cups_zero,
    LinearMap.comp_apply, LinearMap.comp_apply, e0, cups_apply 0 k rfl, map_sumW, map_sumW]
  have term : ∀ y : List I, y.length = k →
      caps 0 k (wordOp τ (w.map fun g => (k + g.1, g.2)) (wd [] * wd y.reverse * wd y * 1)) =
        cf y (wordOp τ w (wd y)) • (1 : W K I) := by
    intro y hy
    have e1 : (wd [] * wd y.reverse * wd y * 1 : W K I) = wd y.reverse * wd y := by
      rw [wd_nil, one_mul, mul_one]
    have e2 : (wd y.reverse * wordOp τ w (wd y) : W K I) =
        wd [] * wd y.reverse * wordOp τ w (wd y) * 1 := by
      rw [wd_nil, one_mul, mul_one]
    rw [e1, wordOp_map_shift_of_length τ (u := y.reverse) (i := k) (by simp [hy]), e2,
      caps_apply_mem 0 k rfl hy ((h.mapsDeg τ).map_mem (wd_mem_Deg' hy)), wd_nil, one_mul]
  rw [sumW_congr term]
  unfold sumW Matrix.trace
  rw [cf_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [cf_smul, List.ofFn_zero, ← wd_nil, cf_wd, if_pos rfl, mul_one, Matrix.diag_apply,
    toMat_apply]

omit [Fintype I] in
/-- On colourings of no point, a matrix extended by a first point is a scalar matrix. -/
theorem addStrandLeftMat_eq_smul_one (M : Matrix (Fin 0 → I) (Fin 0 → I) K) :
    addStrandLeftMat M = M default default • (1 : Matrix (Fin 1 → I) (Fin 1 → I) K) := by
  ext α β
  rw [addStrandLeftMat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Subsingleton.elim (Fin.tail α) default, Subsingleton.elim (Fin.tail β) default]
  by_cases h : α 0 = β 0
  · have hαβ : α = β := by
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact h
    rw [if_pos h, if_pos hαβ, mul_one]
  · rw [if_neg h, if_neg, mul_zero]
    intro hαβ
    exact h (congrFun hαβ 0)

/-- A single box at the far left has the matrix of its label. -/
theorem toMat_box {k : ℕ} (x : L k) : toMat k k (wordOp τ [(0, Sum.inr ⟨k, x⟩)]) = τ k x := by
  rw [wordOp_cons, wordOp_nil, LinearMap.comp_id, sliceOp_box]
  have h : toMat k k (locAt 0 k (matOp (τ k x))) = toMat k k (matOp (τ k x)) := by
    refine toMat_congr fun y hy => ?_
    have e : y = 1 * y * 1 := by rw [one_mul, mul_one]
    rw [e, locAt_mul 0 k _ one_mem_Deg hy, one_mul, mul_one, one_mul, mul_one]
  rw [h, toMat_matOp]

/-- A closed loop has the number of colours as its matrix. -/
theorem toMat_loop :
    toMat 0 0 (wordOp τ [(0, Sum.inl true), (0, Sum.inl false)]) = (Fintype.card I : K) • 1 := by
  ext α β
  rw [toMat_apply, wordOp_loop τ 0 (Nat.zero_le 0) (wd_mem_Deg' (by simp)), cf_smul, cf_wd_ofFn,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

/-- A cup above a cap at the same position: two equal letters are replaced by all pairs of
equal letters, two unequal letters give zero. -/
theorem wordOp_cup_cap_wd {j : ℕ} {u : List I} (hu : u.length = j) (c d : I) (t : List I) :
    wordOp τ [(j, Sum.inl false), (j, Sum.inl true)] (wd (u ++ [c, d] ++ t)) =
      if c = d then ∑ e : I, wd (u ++ [e, e] ++ t) else 0 := by
  rw [wordOp_cons, wordOp_cons, wordOp_nil, LinearMap.comp_id, LinearMap.comp_apply,
    sliceOp_cap_wd τ hu]
  split_ifs
  · exact sliceOp_cup_wd τ hu t
  · exact map_zero _

/-- A cup above a cap at two neighbouring strings is not the identity, when there are two
colours and the scalars are not all equal. -/
theorem toMat_cup_cap_ne_one [Nontrivial K] {p q : I} (hpq : p ≠ q) {j k : ℕ} (hj : j + 2 ≤ k) :
    toMat k k (wordOp τ [(j, Sum.inl false), (j, Sum.inl true)]) ≠ 1 := by
  intro h
  obtain ⟨β, hβ⟩ := exists_ofFn_of_length (w := List.replicate j q ++ [p, q] ++
    List.replicate (k - (j + 2)) q) (d := k) (by simp; omega)
  have h1 := congrFun (congrFun h β) β
  rw [toMat_apply, ← hβ, wordOp_cup_cap_wd τ (by simp), if_neg hpq, cf_zero, Matrix.one_apply,
    if_pos rfl] at h1
  exact zero_ne_one h1

end PlanarAlgebraB.WordCalc
