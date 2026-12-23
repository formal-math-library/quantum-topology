/-
The circles and the diagram of a flat tangle, read off from its evaluation with two colours.
-/
import Canon.TemperleyLieb.Linearization
import Canon.Lemmas.PlanarAlgebra.TensorOperations
import Canon.Lemmas.TemperleyLieb.Interchange
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram

/-!
# Circles and diagrams of flat tangles

Colour the strings of a flat tangle with two colours in all possible ways.  The number of the
colourings that extend given colours of the end points is two to the number of the circles of the
tangle if the given colours are constant on the arcs of its diagram, and zero otherwise.  This
number therefore determines the diagram and the number of circles.  As it is known how it changes
under the operations on tangles, so are the diagram and the circles.

## Main results

* `TemperleyLiebB.eval_noBox`: the evaluation of a flat tangle with two colours;
* `TemperleyLiebB.exists_removeCircles_eq`: every diagram is left by a flat tangle without circles;
* `TemperleyLiebB.removeCircles_addStrand`, `TemperleyLiebB.removeCircles_act`: the diagram and the
  circles of a flat tangle with one more string, and of a flat tangle in an annular tangle.
-/

namespace TemperleyLiebB

open PlanarAlgebraB PlanarAlgebraB.WordCalc Sum

/-- The matrices, on the colourings of `k` points with two colours, of the labels of flat tangles:
there are no labels. -/
def noBox (k : ℕ) (x : NoLabel k) : Matrix (Fin k → Bool) (Fin k → Bool) ℤ :=
  x.elim

/-- The word of a colouring of `a` points, cut after `i` and after `i + m` letters. -/
theorem ofFn_colRestr {a i m r : ℕ} (U : ℕ → Bool) (h : i + m + r = a) :
    List.ofFn (colRestr a U) = List.ofFn (colRestr i U) ++
      List.ofFn (colRestr m fun p => U (i + p)) ++
        List.ofFn (colRestr r fun p => U (i + m + p)) := by
  refine List.ext_getElem (by simp; omega) fun p h₁ h₂ => ?_
  simp only [List.getElem_append, List.getElem_ofFn, List.length_append, List.length_ofFn, colRestr]
  split_ifs with h₃ h₄
  · rfl
  · congr 1
    omega
  · congr 1
    omega

/-- A colouring of `a` points is the restriction of a colouring `U` of the natural numbers exactly
when it has the values of `U` on the first `a` points. -/
theorem eq_colRestr_iff {a : ℕ} (α : Fin a → Bool) (U : ℕ → Bool) :
    α = colRestr a U ↔ ∀ p < a, colExt α p = U p := by
  constructor
  · rintro rfl p hp
    exact colExt_apply _ hp
  · exact fun h => funext fun p => (colExt_apply α p.2).symm.trans (h p p.2)

/-- The matrix of a cup: the entry at colourings of the upper and of the lower end points is one if
they are constant on the arcs of the cup and of the vertical strings, and zero otherwise. -/
theorem toMat_cup {a b i : ℕ} (h : i + 2 ≤ a) (hb : b = a - 2) (α : Fin a → Bool)
    (β : Fin b → Bool) [Decidable (sliceRel a i 2 0 (colExt β) (colExt α))] :
    toMat a b (sliceOp noBox (i, Sum.inl false)) α β =
      if sliceRel a i 2 0 (colExt β) (colExt α) then 1 else 0 := by
  have key : ∀ e : Bool, cf (List.ofFn α) (wd (List.ofFn (colRestr i (colExt β)) ++ [e, e] ++
      List.ofFn (colRestr (a - 2 - i) fun p => colExt β (i + 0 + p))) : W ℤ Bool) =
        if sliceRel a i 2 0 (colExt β) (colExt α) ∧ colExt α i = e then 1 else 0 := by
    intro e
    let U : ℕ → Bool := fun p => if p < i then colExt β p else if p < i + 2 then e else
      colExt β (p - 2)
    have hU : List.ofFn (colRestr i (colExt β)) ++ [e, e] ++
        List.ofFn (colRestr (a - 2 - i) fun p => colExt β (i + 0 + p)) =
          List.ofFn (colRestr a U) := by
      rw [ofFn_colRestr U (show i + 2 + (a - 2 - i) = a by omega)]
      refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
      · exact congrArg _ (colRestr_congr fun p hp => (if_pos hp).symm)
      · simp [colRestr, U]
      · refine congrArg _ (colRestr_congr fun p hp => ?_)
        simp only [U]
        rw [if_neg (by omega), if_neg (by omega)]
        congr 1
        omega
    have hiff : α = colRestr a U ↔
        sliceRel a i 2 0 (colExt β) (colExt α) ∧ colExt α i = e := by
      rw [eq_colRestr_iff]
      constructor
      · intro hα
        have h1 := hα i (by omega)
        have h2 := hα (i + 1) (by omega)
        simp only [U] at h1 h2
        rw [if_neg (by omega), if_pos (by omega)] at h1 h2
        refine ⟨⟨fun t ht => ?_, fun t ht ht' => ?_, fun _ => h1.trans h2.symm,
          fun h => absurd h (by decide)⟩, h1⟩
        · rw [hα t (by omega)]
          exact (if_pos ht).symm
        · rw [hα (t + 2) ht']
          simp only [U]
          rw [if_neg (by omega), if_neg (by omega)]
          rfl
      · rintro ⟨⟨s1, s2, s3, -⟩, he⟩ p hp
        simp only [U]
        split_ifs with h1 h2
        · exact (s1 p h1).symm
        · obtain rfl | rfl : p = i ∨ p = i + 1 := by omega
          · exact he
          · exact (s3 rfl).symm.trans he
        · have := s2 (p - 2) (by omega) (by omega)
          rw [Nat.sub_add_cancel (by omega)] at this
          exact this.symm
    rw [hU, cf_wd_ofFn]
    simp only [hiff]
  have hβ : List.ofFn β = List.ofFn (colRestr i (colExt β)) ++
      List.ofFn (colRestr (a - 2 - i) fun p => colExt β (i + 0 + p)) := by
    have h1 := ofFn_colRestr (colExt β) (show i + 0 + (a - 2 - i) = b by omega)
    rw [colRestr_colExt] at h1
    rw [h1]
    simp
  rw [toMat_apply, hβ, sliceOp_cup_wd noBox (by simp), cf_sum]
  simp only [key]
  by_cases hs : sliceRel a i 2 0 (colExt β) (colExt α)
  · simp [hs]
  · simp [hs]

/-- The matrix of a cap: the entry at colourings of the upper and of the lower end points is one if
they are constant on the arcs of the cap and of the vertical strings, and zero otherwise. -/
theorem toMat_cap {a b i : ℕ} (h : i ≤ a) (hb : b = a + 2) (α : Fin a → Bool)
    (β : Fin b → Bool) [Decidable (sliceRel a i 0 2 (colExt β) (colExt α))] :
    toMat a b (sliceOp noBox (i, Sum.inl true)) α β =
      if sliceRel a i 0 2 (colExt β) (colExt α) then 1 else 0 := by
  let U : ℕ → Bool := fun p => if p < i then colExt β p else colExt β (p + 2)
  have hβ : List.ofFn β = List.ofFn (colRestr i (colExt β)) ++ [colExt β i, colExt β (i + 1)] ++
      List.ofFn (colRestr (a - i) fun p => colExt β (i + 2 + p)) := by
    have h1 := ofFn_colRestr (colExt β) (show i + 2 + (a - i) = b by omega)
    rw [colRestr_colExt] at h1
    rw [h1]
    simp [colRestr]
  have hU : List.ofFn (colRestr i (colExt β)) ++
      List.ofFn (colRestr (a - i) fun p => colExt β (i + 2 + p)) = List.ofFn (colRestr a U) := by
    rw [ofFn_colRestr U (show i + 0 + (a - i) = a by omega)]
    refine congrArg₂ _ ?_ ?_
    · simp only [List.ofFn_zero, List.append_nil]
      exact congrArg _ (colRestr_congr fun p hp => (if_pos hp).symm)
    · refine congrArg _ (colRestr_congr fun p hp => ?_)
      simp only [U]
      rw [if_neg (by omega)]
      congr 1
      omega
  have hiff : sliceRel a i 0 2 (colExt β) (colExt α) ↔
      colExt β i = colExt β (i + 1) ∧ α = colRestr a U := by
    rw [eq_colRestr_iff]
    constructor
    · rintro ⟨s1, s2, -, s4⟩
      refine ⟨s4 rfl, fun p hp => ?_⟩
      simp only [U]
      split_ifs with h1
      · exact (s1 p h1).symm
      · exact (s2 p (by omega) hp).symm
    · rintro ⟨hc, hα⟩
      refine ⟨fun t ht => ?_, fun t ht ht' => ?_, fun h => absurd h (by decide), fun _ => hc⟩
      · rw [hα t (by omega)]
        exact (if_pos ht).symm
      · rw [hα (t + 0) ht']
        exact (if_neg (by omega)).symm
  rw [toMat_apply, hβ, sliceOp_cap_wd noBox (by simp), hU]
  by_cases hc : colExt β i = colExt β (i + 1)
  · rw [if_pos hc, cf_wd_ofFn]
    simp only [hiff, hc, true_and]
  · rw [if_neg hc, cf_zero, if_neg fun hs => hc (hiff.1 hs).1]

/-- The matrix of a slice is the colouring matrix of its diagram. -/
theorem toMat_slice {a : ℕ} (g : Slice NoLabel) (h : g.Fits false a) (α : Fin a → Bool)
    (β : Fin (a - g.top + g.bot) → Bool) :
    toMat a (a - g.top + g.bot) (sliceOp noBox g) α β =
      colMatrix Bool (lin.sliceDiagram a g h).1 β α := by
  classical
  obtain ⟨D, hD, hR⟩ := lin.isRel_sliceDiagram a g h
  obtain rfl : lin.sliceDiagram a g h = D := Finsupp.single_left_injective one_ne_zero hD
  have h1 : colMatrix Bool (lin.sliceDiagram a g h).1 β α =
      if sliceRel a g.pos g.top g.bot (colExt β) (colExt α) then 1 else 0 := by
    have h2 := hR (colExt β) (colExt α)
    rw [colRestr_colExt, colRestr_colExt] at h2
    unfold colMatrix wt
    simp only [h2]
  rw [h1]
  rcases g with ⟨i, (_ | _) | x⟩
  · rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact toMat_cup h rfl α β
  · rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact toMat_cap h rfl α β
  · exact x.2.elim

/-- The matrix of a list of slices: two to the number of its circles times the colouring matrix
of its diagram. -/
theorem toMat_wordOp {a b : ℕ} (w : List (Slice NoLabel)) (h : Valid false a w b)
    (α : Fin a → Bool) (β : Fin b → Bool) :
    toMat a b (wordOp noBox w) α β =
      ((2 ^ (lin.stackWord a w b h).2 *
        colMatrix Bool (lin.stackWord a w b h).1.1 β α : ℕ) : ℤ) := by
  induction w generalizing a with
  | nil =>
    obtain rfl : a = b := h
    rw [wordOp_nil, toMat_id]
    show (1 : Matrix (Fin a → Bool) (Fin a → Bool) ℤ) α β =
      ((2 ^ 0 * colMatrix Bool (idPartner a) β α : ℕ) : ℤ)
    rw [pow_zero, one_mul, colMatrix_idPartner, Matrix.one_apply, Matrix.one_apply]
    by_cases hαβ : α = β
    · rw [if_pos hαβ, if_pos hαβ.symm, Nat.cast_one]
    · rw [if_neg hαβ, if_neg fun h => hαβ h.symm, Nat.cast_zero]
  | cons g w ih =>
    have hg : toMat a b (wordOp noBox (g :: w)) =
        toMat a (a - g.top + g.bot) (sliceOp noBox g) *
          toMat (a - g.top + g.bot) b (wordOp noBox w) :=
      toMat_comp a _ ((Tensor.wf_of_valid h.2).mapsDeg noBox)
    have h1 := congrFun (congrFun (colMatrix_mul (C := Bool)
      (lin.stackWord (a - g.top + g.bot) w b h.2).1.isPairing
        (lin.sliceDiagram a g h.1).isPairing) β) α
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.card_bool] at h1
    rw [hg, Matrix.mul_apply]
    simp only [ih h.2, toMat_slice g h.1]
    show _ = ((2 ^ ((lin.stackWord (a - g.top + g.bot) w b h.2).2 +
      (lin.stackWord (a - g.top + g.bot) w b h.2).1.loops (lin.sliceDiagram a g h.1)) *
        colMatrix Bool (stack (lin.stackWord (a - g.top + g.bot) w b h.2).1.1
          (lin.sliceDiagram a g h.1).1).1 β α : ℕ) : ℤ)
    rw [pow_add, mul_assoc]
    refine Eq.trans ?_ (congrArg (fun n : ℕ =>
      ((2 ^ (lin.stackWord (a - g.top + g.bot) w b h.2).2 * n : ℕ) : ℤ)) h1)
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by ring

/-- **The evaluation of a flat tangle with two colours** is two to the number of its circles times
the colouring matrix of the diagram that is left when they are removed. -/
theorem eval_noBox {a b : ℕ} (T : TangleB NoLabel false a b) (α : Fin a → Bool)
    (β : Fin b → Bool) :
    Tensor.eval noBox T α β =
      ((2 ^ (lin.removeCircles T).2 * colMatrix Bool (lin.removeCircles T).1.1 β α : ℕ) : ℤ) := by
  obtain ⟨w⟩ := T
  exact toMat_wordOp w.1 w.2 α β

/-- A flat tangle whose evaluation with two colours is two to the power `m` times the colouring
matrix of a diagram has that diagram and `m` circles. -/
theorem removeCircles_eq_of_eval {a b : ℕ} {T : TangleB NoLabel false a b} {D : Diagram b a}
    {m : ℕ} (h : ∀ α β, Tensor.eval noBox T α β = ((2 ^ m * colMatrix Bool D.1 β α : ℕ) : ℤ)) :
    lin.removeCircles T = (D, m) := by
  have e : (2 : ℕ) ^ (lin.removeCircles T).2 • colMatrix Bool (lin.removeCircles T).1.1 =
      2 ^ m • colMatrix Bool D.1 := by
    ext β α
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    exact Int.ofNat_inj.1 ((eval_noBox T α β).symm.trans (h α β))
  obtain ⟨h1, h2⟩ := eq_of_pow_smul_colMatrix_eq (lin.removeCircles T).1.isPairing D.isPairing e
  exact Prod.ext (Subtype.ext h2) h1

/-- A flat tangle whose evaluation with two colours is two to the power `m` has `m` circles beside
vertical strands. -/
theorem removeCircles_eq_id {n m : ℕ} {T : TangleB NoLabel false n n}
    (h : Tensor.eval noBox T = (2 ^ m : ℤ) • 1) : lin.removeCircles T = (Diagram.id n, m) := by
  refine removeCircles_eq_of_eval fun α β => ?_
  have h1 : colMatrix Bool (Diagram.id n).1 β α = if β = α then 1 else 0 := by
    refine (congrFun (congrFun (colMatrix_idPartner Bool n) β) α).trans (Matrix.one_apply)
  rw [h, h1, Matrix.smul_apply, Matrix.one_apply]
  by_cases h2 : α = β
  · rw [if_pos h2, if_pos h2.symm, smul_eq_mul, mul_one, mul_one]
    push_cast
    rfl
  · rw [if_neg h2, if_neg (Ne.symm h2), smul_zero, mul_zero, Nat.cast_zero]

/-- A cup above a cap at the same place leaves the diagram of the generator and has no circle. -/
theorem removeCircles_cup_cap {n i : ℕ} (hi : i + 1 < n)
    (h : Valid false n [(Slice.cup i : Slice NoLabel), Slice.cap i] n) :
    lin.removeCircles (TangleB.ofWord _ h) = (Diagram.cupCap i hi, 0) := by
  have h1 := isLoopFree_two lin.sliceDiagram lin.stackWord lin.isRel_sliceDiagram
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (Slice.cup i) (Slice.cap i) h
    (fun X _ t => if t < i then X t else X (t + 2)) (fun X Y Z hXY _ t ht => by
      obtain ⟨s1, s2, -, -⟩ := hXY
      split_ifs with hti
      · exact (s1 t hti).symm
      · exact (s2 t (not_lt.1 hti) ht).symm)
  have h2 : IsLoopFree (Diagram.cupCap i hi, 0) _ := ⟨rfl, isRel_single (Diagram.cupCap i hi)⟩
  refine h1.ext h2 fun X Z => ?_
  refine Iff.trans ?_ (compat_cupCap_iff (Diagram.cupCap i hi).isPairing
    (isCupCapAt_cupCapPartner i hi) _ _).symm
  constructor
  · rintro ⟨⟨-, -, -, s4⟩, ⟨t1, t2, t3, -⟩⟩
    refine ⟨hi, s4 rfl, t3 rfl, fun p hp hp' => ?_⟩
    rcases lt_or_ge (p : ℕ) i with hpi | hpi
    · exact (if_pos hpi).symm.trans (t1 p hpi)
    · have h3 := t2 (p - 2) (show i ≤ p - 2 by omega) (show p - 2 + 2 < n by omega)
      have h4 : (p : ℕ) - 2 + 2 = p := by omega
      exact (congrArg X h4).symm.trans ((if_neg (show ¬ (p : ℕ) - 2 + 0 < i by omega)).symm.trans
        (h3.trans (congrArg Z h4)))
  · rintro ⟨_, e1, e2, e3⟩
    refine ⟨⟨fun t ht => (if_pos ht).symm, fun t ht _ => (if_neg (not_lt.2 ht)).symm,
      fun h => absurd h (show ¬ (0 : ℕ) = 2 by decide), fun _ => e1⟩, ⟨fun t ht => ?_,
        fun t ht ht' => ?_, fun _ => e2, fun h => absurd h (show ¬ (0 : ℕ) = 2 by decide)⟩⟩
    · exact (if_pos ht).trans (e3 ⟨t, lt_trans ht (Nat.lt_of_succ_lt hi)⟩ (Nat.ne_of_lt ht)
        (Nat.ne_of_lt (Nat.lt_succ_of_lt ht)))
    · exact (if_neg (not_lt.2 ht)).trans (e3 ⟨t + 2, ht'⟩ (show t + 2 ≠ i from by
        have : i ≤ t := ht
        omega) (show t + 2 ≠ i + 1 from by
        have : i ≤ t := ht
        omega))

/-- Every diagram is left by a flat tangle without circles. -/
theorem exists_removeCircles_eq {n : ℕ} (D : Diagram n n) :
    ∃ T : TangleB NoLabel false n n, lin.removeCircles T = (D, 0) := by
  induction D using Diagram.induction_cupCap with
  | hid => exact ⟨1, rfl⟩
  | hstep d i hi ih hloop =>
    obtain ⟨T, hT⟩ := ih
    have h : Valid false n [(Slice.cup i : Slice NoLabel), Slice.cap i] n :=
      ⟨show i + 2 ≤ n by omega, show i ≤ n - 2 + 0 by omega,
        show n - 2 + 0 - 0 + 2 = n by omega⟩
    refine ⟨(TangleB.ofWord _ h).comp T, ?_⟩
    rw [lin.removeCircles_comp, hT, removeCircles_cup_cap hi h]
    exact Prod.ext rfl ((Nat.zero_add _).trans hloop)

/-- Adding a string on the right of a flat tangle adds one to its diagram and no circle. -/
theorem removeCircles_addStrand {a b : ℕ} (T : TangleB NoLabel false a b) :
    lin.removeCircles T.addStrand =
      ((lin.removeCircles T).1.tensor (Diagram.id 1), (lin.removeCircles T).2) := by
  refine removeCircles_eq_of_eval fun α β => ?_
  have h1 := colMatrix_tensorPartner Bool (lin.removeCircles T).1.1 (idPartner 1) β α
  rw [colMatrix_idPartner, Matrix.one_apply] at h1
  have h2 : ((fun j => β (Fin.natAdd b j)) = fun j : Fin 1 => α (Fin.natAdd a j)) ↔
      α (Fin.last a) = β (Fin.last b) :=
    ⟨fun h => (congrFun h 0).symm, fun h => funext fun j => by
      rw [Subsingleton.elim j 0]
      exact h.symm⟩
  refine Eq.trans ?_ (congrArg (fun n : ℕ => ((2 ^ (lin.removeCircles T).2 * n : ℕ) : ℤ)) h1).symm
  rw [Tensor.eval_addStrand, addStrandMat_apply, eval_noBox]
  by_cases h3 : α (Fin.last a) = β (Fin.last b)
  · rw [if_pos h3, if_pos (h2.2 h3), mul_one]
    rfl
  · rw [if_neg h3, if_neg (mt h2.1 h3), mul_zero, mul_zero, Nat.cast_zero]

/-- The circles of a flat tangle stay circles when it is put into an annular tangle: two flat
tangles with the same diagram, one of which has `m` circles more, give two flat tangles with the
same diagram, one of which has `m` circles more. -/
theorem removeCircles_act {j k : ℕ} (A : AnnularTangle NoLabel j k)
    {T T' : TangleB NoLabel false j j} {m : ℕ}
    (h : lin.removeCircles T = ((lin.removeCircles T').1, (lin.removeCircles T').2 + m)) :
    lin.removeCircles (A.act T) =
      ((lin.removeCircles (A.act T')).1, (lin.removeCircles (A.act T')).2 + m) := by
  have e : Tensor.eval noBox T = (2 ^ m : ℤ) • Tensor.eval noBox T' := by
    ext α β
    rw [Matrix.smul_apply, eval_noBox, eval_noBox, h]
    push_cast
    rw [smul_eq_mul, pow_add]
    ring
  refine removeCircles_eq_of_eval fun α β => ?_
  rw [Tensor.eval_act, e, map_smul, ← Tensor.eval_act, Matrix.smul_apply, eval_noBox]
  push_cast
  rw [smul_eq_mul, pow_add]
  ring

/-- The evaluation of a closed network with two colours is a power of two. -/
theorem exists_eval_eq_pow {s : Bool} (T : TangleB NoLabel s 0 0) :
    ∃ m : ℕ, ∀ α β, Tensor.eval noBox T α β = 2 ^ m := by
  have h1 : ∀ (n : ℕ) (S : TangleB NoLabel false n n),
      Tensor.eval noBox S (fun _ => true) (fun _ => true) = 2 ^ (lin.removeCircles S).2 := by
    intro n S
    rw [eval_noBox, colMatrix_const, mul_one]
    push_cast
    rfl
  cases s with
  | false =>
    refine ⟨(lin.removeCircles T).2, fun α β => ?_⟩
    rw [Subsingleton.elim α fun _ => true, Subsingleton.elim β fun _ => true, h1]
  | true =>
    refine ⟨(lin.removeCircles T.addStrandLeft).2, fun α β => ?_⟩
    rw [← h1, Tensor.eval_addStrandLeft, addStrandLeftMat_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end TemperleyLiebB
