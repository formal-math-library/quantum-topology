import Canon.Lemmas.Supplements.CobordismAction.StraightStrand

/-!
# Flat bordisms of revolution with a strand on the axis

In a flat bordism of revolution the first time is the first coordinate, and the other two times are
functions of the last coordinate plus multiples of the square of the distance from the last axis.
The points near the axis carry a strand of a standard cell.

## Main definitions

* `Supplements.revolutionTime`: the times.
* `Supplements.IsRevolution`: the conditions, on the half plane of revolution.
* `Supplements.revolutionTuple`: the bordism with its strand.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l : ℕ} {k k' len : Fin 3 → ℕ} {I : ∀ i : Fin 3, IntSimplex (k i) l}
  {A : Fin 2 → (Fin (l + 1) → ℝ) → ℝ} {B : Fin 2 → ℝ × (Fin (l + 1) → ℝ) → ℝ} {ε : ℝ}
  {χ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- The times of a bordism of revolution. -/
def revolutionTime (A : Fin 2 → (Fin (l + 1) → ℝ) → ℝ) (B : Fin 2 → ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (e : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) : Fin 3 → ℝ :=
  Fin.cons (e.1 0) fun i => A i e.2 * (e.1 0 ^ 2 + e.1 1 ^ 2) + B i (e.1 2, e.2)

/-- The last two times at a point of the half plane of revolution, given by the square of its
distance from the axis and its last coordinate. -/
def halfPlaneTime (A : Fin 2 → (Fin (l + 1) → ℝ) → ℝ) (B : Fin 2 → ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (i : Fin 2) (p : ℝ × ℝ × ExtSimplex l) : ℝ :=
  A i p.2.2.1 * p.1 + B i (p.2.1, p.2.2.1)

/-- The slope of a time along the axis. -/
def axisSlope (B : Fin 2 → ℝ × (Fin (l + 1) → ℝ) → ℝ) (i : Fin 2) (p : ℝ × ℝ × ExtSimplex l) : ℝ :=
  fderiv ℝ (B i) (p.2.1, p.2.2.1) (1, 0)

/-- The points of the half plane of revolution with times in the box. -/
def halfPlane (I : ∀ i : Fin 3, IntSimplex (k i) l) (A : Fin 2 → (Fin (l + 1) → ℝ) → ℝ)
    (B : Fin 2 → ℝ × (Fin (l + 1) → ℝ) → ℝ) : Set (ℝ × ℝ × ExtSimplex l) :=
  {p | 0 ≤ p.1 ∧ ∀ i : Fin 2, (I i.succ).a 0 p.2.2 < halfPlaneTime A B i p ∧
    halfPlaneTime A B i p < (I i.succ).b (Fin.last _) p.2.2}

/-- The time `t` lies in the interval `j`. -/
def InInterval {n : ℕ} (J : IntSimplex n l) (j : Fin (n + 1)) (s : ExtSimplex l) (t : ℝ) : Prop :=
  J.a j s ≤ t ∧ t ≤ J.b j s

/-- The functions `A` and `B` give the times of a bordism of revolution with a strand of width `ε`
and height `χ` on its axis: the points with times in the box are bounded, the first direction is cut
outside the bordism, the second one outside the strand and where both times are independent, and the
third one where its time is not stationary and the strand is at rest. -/
structure IsRevolution (I : ∀ i : Fin 3, IntSimplex (k i) l) (A : Fin 2 → (Fin (l + 1) → ℝ) → ℝ)
    (B : Fin 2 → ℝ × (Fin (l + 1) → ℝ) → ℝ) (ε : ℝ) (χ : ℝ × (Fin (l + 1) → ℝ) → ℝ) : Prop where
  /-- The points are bounded. -/
  bounded : ∃ R, ∀ p ∈ halfPlane I A B, p.1 ≤ R ∧ |p.2.1| ≤ R
  /-- The first direction is cut outside the bordism. -/
  avoid : ∀ p ∈ halfPlane I A B, ∀ x, x ^ 2 ≤ p.1 → ∀ j, ¬ InInterval (I 0) j p.2.2 x
  /-- At the cuts in the second direction both times are independent. -/
  cut_one : ∀ p ∈ halfPlane I A B, ∀ j, InInterval (I 1) j p.2.2 (halfPlaneTime A B 0 p) →
    2 * ε ^ 2 ≤ p.1 ∧ A 0 p.2.2.1 * axisSlope B 1 p - A 1 p.2.2.1 * axisSlope B 0 p ≠ 0
  /-- At the cuts in the last direction its time is not stationary. -/
  cut_two : ∀ p ∈ halfPlane I A B, ∀ j, InInterval (I 2) j p.2.2 (halfPlaneTime A B 1 p) →
    2 * ε ^ 2 ≤ p.1 ∧ A 1 p.2.2.1 ≠ 0 ∨
      axisSlope B 1 p ≠ 0 ∧ fderiv ℝ χ (p.2.1, p.2.2.1) (1, 0) = 0

/-- A point of the bordism lies over the half plane. -/
theorem mem_halfPlane {D : Set (SpacePoint l)} {q : SpacePoint l}
    (hq : q ∈ timeDomain I (revolutionTime A B) D) :
    (q.1 0 ^ 2 + q.1 1 ^ 2, q.1 2, q.2) ∈ halfPlane I A B :=
  ⟨by positivity, fun i => hq.2 i.succ⟩

/-- The times of a bordism of revolution are smooth. -/
theorem contDiff_revolutionTime (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ∀ i, ContDiff ℝ ∞ (B i)) :
    ContDiff ℝ ∞ (revolutionTime A B) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun e : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) => e.1 i :=
    fun i => (contDiff_apply ℝ ℝ i).comp contDiff_fst
  refine contDiff_pi.2 (Fin.cases (h 0) fun i => ?_)
  exact (((hA i).comp contDiff_snd).mul (((h 0).pow 2).add ((h 1).pow 2))).add
    ((hB i).comp ((h 2).prodMk contDiff_snd))

/-- The derivative of the last two times in a direction of `ℝ³`. -/
theorem fderiv_revolutionTime (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (e : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) (v : Fin 3 → ℝ) (i : Fin 2) :
    fderiv ℝ (revolutionTime A B) e (v, 0) i.succ =
      2 * (e.1 0 * v 0 + e.1 1 * v 1) * A i e.2 + v 2 * fderiv ℝ (B i) (e.1 2, e.2) (1, 0) := by
  have h : ∀ i : Fin 3, HasFDerivAt (fun e : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) => e.1 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)) e := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin (l + 1) → ℝ))).hasFDerivAt
  have h₁ : HasFDerivAt (fun e => revolutionTime A B e i.succ) _ e :=
    ((((hA i).differentiable (by simp) e.2).hasFDerivAt.comp e hasFDerivAt_snd).mul
      (((h 0).pow 2).add ((h 1).pow 2))).add (((hB i).differentiable (by simp)
        (e.1 2, e.2)).hasFDerivAt.comp e ((h 2).prodMk hasFDerivAt_snd))
  have h₂ := hasFDerivAt_pi'.1
    ((contDiff_revolutionTime hA hB).differentiable (by simp) e).hasFDerivAt i.succ
  have h₃ : ((v 2, 0) : ℝ × (Fin (l + 1) → ℝ)) = v 2 • (1, 0) := by simp
  refine (DFunLike.congr_fun (h₂.unique h₁) (v, 0)).trans ?_
  have h₄ : fderiv ℝ (B i) (e.1 2, e.2) (v 2, 0) =
      v 2 * fderiv ℝ (B i) (e.1 2, e.2) (1, 0) := by
    rw [h₃, map_smul, smul_eq_mul]
  simp [h₄]
  ring

/-- A direction in which the square of the distance from the axis changes at a given rate. -/
theorem exists_direction {u : Fin 3 → ℝ} (h : u 0 ^ 2 + u 1 ^ 2 ≠ 0) (m n : ℝ) :
    ∃ v : Fin 3 → ℝ, 2 * (u 0 * v 0 + u 1 * v 1) = m ∧ v 2 = n := by
  refine ⟨![m / (2 * (u 0 ^ 2 + u 1 ^ 2)) * u 0, m / (2 * (u 0 ^ 2 + u 1 ^ 2)) * u 1, n], ?_, rfl⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

/-- Two linear equations with independent rows have a solution. -/
theorem exists_solution {a₀ b₀ a₁ b₁ : ℝ} (h : a₀ * b₁ - a₁ * b₀ ≠ 0) (w₀ w₁ : ℝ) :
    ∃ m n, m * a₀ + n * b₀ = w₀ ∧ m * a₁ + n * b₁ = w₁ := by
  refine ⟨(w₀ * b₁ - w₁ * b₀) / (a₀ * b₁ - a₁ * b₀), (a₀ * w₁ - a₁ * w₀) / (a₀ * b₁ - a₁ * b₀),
    ?_, ?_⟩ <;>
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    ring

/-- The points of a bordism of revolution that is there when `P` holds. -/
def allPoints (l : ℕ) (P : Prop) : Set (SpacePoint l) := {_q | P}

section Conditions

variable (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hε : 0 < ε) {P : Prop}
  (h : P → IsRevolution I A B ε χ)

include hA hB hε h

/-- The times of a bordism of revolution satisfy the conditions on times. -/
theorem isTimeMap_revolution : IsTimeMap I (revolutionTime A B) (allPoints l P) where
  smooth := contDiff_revolutionTime hA hB
  isOpen := isOpen_const
  isClosed q hq _ := (closure_nonempty_iff.1 ⟨q, hq⟩).some_mem
  bounded := by
    by_cases hP : P
    · obtain ⟨R, hR⟩ := (h hP).bounded
      refine (isCompact_univ_pi fun _ : Fin 3 =>
        isCompact_Icc (a := -(R + 1)) (b := R + 1)).isBounded.subset ?_
      rintro _ ⟨q, hq, rfl⟩
      have h₁ := mem_halfPlane hq
      obtain ⟨h₂, h₃⟩ := hR _ h₁
      have h₀ := h₁.1
      dsimp only at h₀ h₂ h₃
      have key : ∀ x : ℝ, x ^ 2 ≤ R → x ∈ Set.Icc (-(R + 1)) (R + 1) := fun x hx =>
        abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) (by linarith))
      have h₄ : q.1 0 ∈ Set.Icc (-(R + 1)) (R + 1) := key _ (by nlinarith [sq_nonneg (q.1 1)])
      have h₅ : q.1 1 ∈ Set.Icc (-(R + 1)) (R + 1) := key _ (by nlinarith [sq_nonneg (q.1 0)])
      have h₆ : q.1 2 ∈ Set.Icc (-(R + 1)) (R + 1) := abs_le.1 (by linarith)
      intro i _
      fin_cases i
      exacts [h₄, h₅, h₆]
    · refine Bornology.isBounded_empty.subset ?_
      rintro _ ⟨q, hq, -⟩
      exact hP hq.1
  cut i j q hq h₁ h₂ w := by
    have hp := mem_halfPlane hq
    have hd := fderiv_revolutionTime hA hB (q.1, q.2.1)
    have hne : ∀ {t : ℝ}, 2 * ε ^ 2 ≤ t → t ≠ 0 := fun ht =>
      ((mul_pos two_pos (pow_pos hε 2)).trans_le ht).ne'
    match i, j, h₁, h₂ with
    | 0, j, h₁, h₂ =>
      exact absurd ⟨h₁, h₂⟩
        ((h hq.1).avoid _ hp (q.1 0) (le_add_of_nonneg_right (sq_nonneg _)) j)
    | 1, j, h₁, h₂ =>
      obtain ⟨h₃, h₄⟩ := (h hq.1).cut_one _ hp j ⟨h₁, h₂⟩
      obtain ⟨m, n, hm, hn⟩ := exists_solution h₄ (w 1) (w 2)
      obtain ⟨v, rfl, rfl⟩ := exists_direction (hne h₃) m n
      refine ⟨v, fun j' hj' => ?_⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 (lt_of_lt_of_le one_pos hj'))
      refine (hd v i).trans ?_
      fin_cases i
      exacts [hm, hn]
    | 2, j, h₁, h₂ =>
      have h₅ : ∃ v : Fin 3 → ℝ, fderiv ℝ (revolutionTime A B) (q.1, q.2.1) (v, 0) 2 = w 2 := by
        rcases (h hq.1).cut_two _ hp j ⟨h₁, h₂⟩ with ⟨h₃, h₄⟩ | ⟨h₃, -⟩
        · obtain ⟨v, hm, hn⟩ := exists_direction (hne h₃) (w 2 / A 1 q.2.1) 0
          refine ⟨v, (hd v 1).trans ?_⟩
          change 2 * (q.1 0 * v 0 + q.1 1 * v 1) * _ + _ = _
          rw [hm, hn, zero_mul, add_zero]
          exact div_mul_cancel₀ _ h₄
        · refine ⟨![0, 0, w 2 / axisSlope B 1 (q.1 0 ^ 2 + q.1 1 ^ 2, q.1 2, q.2)],
            (hd _ 1).trans ?_⟩
          change 2 * (q.1 0 * 0 + q.1 1 * 0) * _ + w 2 / _ * _ = _
          rw [mul_zero, mul_zero, add_zero, mul_zero, zero_mul, zero_add]
          exact div_mul_cancel₀ _ h₃
      obtain ⟨v, hv⟩ := h₅
      refine ⟨v, fun j' hj' => ?_⟩
      obtain rfl : j' = 2 := le_antisymm (Fin.le_last j') hj'
      exact hv

/-- The axis of a bordism of revolution carries a strand. -/
theorem isStraightPicture_revolution (op : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1))
    {a b : ℕ} (ha : a < len 0) (hb : b < len 1) (hχ : IsStrandHeight (len 2) χ) :
    IsStraightPicture (Cell.standard len) op I (revolutionTime A B) (allPoints l P)
      (strandCoord a b ε (fun _ _ => 0) χ) (strandTube ε fun _ _ => 0) := by
  have hlt : ∀ q ∈ strandTube (l := l) ε (fun _ _ => 0), ¬ 2 * ε ^ 2 ≤ q.1 0 ^ 2 + q.1 1 ^ 2 :=
    fun q hq => not_le.2 (by
      have key : ∀ x : ℝ, |x - 0| < ε → x ^ 2 < ε ^ 2 := fun x hx =>
        sq_lt_sq.2 (by rwa [sub_zero, ← abs_of_pos hε] at hx)
      linarith [key _ hq.1, key _ hq.2])
  refine isStraightPicture_strand op ha hb hε (fun _ => contDiff_const) hχ
    (fun q hq i hi j hij => ?_) fun q hq j h₁ h₂ => ?_
  · have hp := mem_halfPlane hq.1
    match i, j, hi, hij with
    | 0, j, _, hij =>
      exact (h hq.1.1).avoid _ hp (q.1 0) (le_add_of_nonneg_right (sq_nonneg _)) j hij
    | 1, j, _, hij => exact hlt q hq.2 ((h hq.1.1).cut_one _ hp j hij).1
    | 2, _, hi, _ => exact hi rfl
  · rcases (h hq.1.1).cut_two _ (mem_halfPlane hq.1) j ⟨h₁, h₂⟩ with ⟨h₃, -⟩ | ⟨h₃, h₄⟩
    · exact absurd h₃ (hlt q hq.2)
    · refine ⟨h₄, ?_⟩
      rw [show (2 : Fin 3) = Fin.succ 1 from rfl, fderiv_revolutionTime hA hB (q.1, q.2.1)]
      change 2 * (q.1 0 * 0 + q.1 1 * 0) * _ + 1 * _ ≠ 0
      rw [mul_zero, mul_zero, add_zero, mul_zero, zero_mul, zero_add, one_mul]
      exact h₃

end Conditions

/-- All points have a label when the label is not the base point. -/
theorem iUnion_allPoints {m : ℕ} (c : Fin (m + 1)) :
    ⋃ j : Fin m, allPoints l (c = j.succ) = allPoints l (c ≠ 0) := by
  ext q
  exact Set.mem_iUnion.trans ⟨fun ⟨j, hj⟩ => hj.trans_ne j.succ_ne_zero,
    fun hc => (Fin.exists_succ_eq.2 hc).imp fun _ h => h.symm⟩

/-- A bordism of revolution with a strand through the gap `(a, b)` of a standard cell on its axis,
with the label `c`.  For the base point `0` it is empty. -/
def revolutionTuple (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hε : 0 < ε)
    {a b : ℕ} (ha : a < len 0) (hb : b < len 1) (hχ : IsStrandHeight (len 2) χ) {m : ℕ}
    (c : Fin (m + 1)) (h : c ≠ 0 → IsRevolution I A B ε χ) :
    FlatTuple (Cell.standard len) m k l 3 where
  op := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  I := I
  time := revolutionTime A B
  place := Prod.fst
  read := Prod.fst
  coord := strandCoord a b ε (fun _ _ => 0) χ
  tube := strandTube ε fun _ _ => 0
  part j := allPoints l (c = j.succ)
  isOpen_part _ := isOpen_const
  disjoint _ _ hij := Set.disjoint_left.2 fun _ h₁ h₂ =>
    hij (Fin.succ_injective _ (h₁.symm.trans h₂))
  isTimeMap := iUnion_allPoints c ▸ isTimeMap_revolution hA hB hε h
  isPositionMap := iUnion_allPoints c ▸ (isTimeMap_revolution hA hB hε h).isPositionMap
  isStraightPicture := iUnion_allPoints c ▸ isStraightPicture_revolution hA hB hε h _ ha hb hχ

end Supplements
