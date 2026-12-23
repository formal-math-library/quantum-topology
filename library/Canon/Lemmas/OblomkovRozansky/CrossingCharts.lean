/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.InvariantCoordinates
import Canon.Lemmas.OblomkovRozansky.ParabolicLocus
import Canon.OblomkovRozansky.Convolution
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The two charts of the fibre of a convolution with a crossing

Let `u' = g₂⁻¹ g₃` lie in the parabolic of the strands `j, j + 1` and `Y₂ = 0`. The bottom row
`(a, b)` of the block of `u'` is a point of the projective line, fixed up to scale by the middle
copy of `B`, which acts freely. On each of the charts `b ≠ 0` and `a ≠ 0` the orbits have a slice,
with coordinates a point of `𝒳_2` and the ratio of `a` and `b`.

## Main definitions

* `OblomkovRozansky.fibreAmbient`: the set of these points.
* `OblomkovRozansky.chartScalar`, `OblomkovRozansky.chartPoint`, `OblomkovRozansky.chartFrame`.
* `OblomkovRozansky.evalChart`: a polynomial with invariant coefficients as a function on a chart.

## Main results

* `OblomkovRozansky.eq_smul_chartPoint`: the decomposition along a chart.
* `OblomkovRozansky.exists_evalChart_eq`: invariant functions restrict to polynomials on a chart.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-- An elementary matrix with one entry off the diagonal, as a unit. -/
def transvectionUnit (k l : Fin n) (h : k ≠ l) (t : ℂ) : GL (Fin n) ℂ :=
  ⟨transvection k l t, transvection k l (-t),
    by rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same _ _ h, neg_add_cancel, transvection_zero]⟩

/-! ### The middle copy -/

/-- The middle copy of `B` in the group of `𝒳_3`. -/
def middleHom (n : ℕ) : EquivGroup Unit n 1 →* EquivGroup (GL (Fin n) ℂ) n 3 where
  toFun h := (1, Pi.mulSingle 1 (h.2.1 0), 1)
  map_one' := by simp
  map_mul' g h := by simp [Pi.mulSingle_mul]

/-- An element of `B` as one of the middle copy. -/
def middleBorel (b : borelSubgroup n) : EquivGroup (GL (Fin n) ℂ) n 3 :=
  (1, Pi.mulSingle 1 b, 1)

theorem middleHom_apply (h : EquivGroup Unit n 1) : middleHom n h = middleBorel (h.2.1 0) :=
  rfl

/-- The matrix `u' = g₂⁻¹ g₃`. -/
def rightTransition (z : (configurationSpace n 3).Point) : Matrix (Fin n) (Fin n) ℂ :=
  ((z.g 1)⁻¹ * z.g 2).val

theorem rightTransition_mem (k l : Fin n) :
    (fun z => rightTransition z k l) ∈ (configurationSpace n 3).leftInvariants := by
  refine BorelSpace.mem_leftInvariants.2 ⟨?_, fun g z => ?_⟩
  · show (fun z : ConfigPoint n 3 => ((z.g 1)⁻¹ * z.g 2).val k l) ∈ configRing n 3
    simp only [Units.val_mul, Matrix.coe_units_inv]
    exact matrixMul_mem
      (fun k l => matrixInv_mem (g_mem_configRing 1) (detInv_mem_configRing 1) k l)
      (g_mem_configRing 2) k l
  · have hg : ∀ m, (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 3) • z).g m = g * z.g m := fun m =>
      (smul_g ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 3) z m).trans (by simp)
    simp [rightTransition, hg, mul_assoc]

/-- The middle copy of `B` multiplies `u'` from the left. -/
theorem rightTransition_middle_smul (b : borelSubgroup n) (z : (configurationSpace n 3).Point) :
    rightTransition (middleBorel b • z) = (b : GL (Fin n) ℂ).val * rightTransition z := by
  have hg : ∀ m, (middleBorel b • z).g m =
      z.g m * ((Pi.mulSingle (M := fun _ : Fin 3 => borelSubgroup n) 1 b m : borelSubgroup n) :
        GL (Fin n) ℂ)⁻¹ := fun m => (smul_g (middleBorel b) z m).trans (by simp [middleBorel])
  simp [rightTransition, hg, mul_assoc]

/-- The middle copy of `B` fixes the image in `𝒳_2`. -/
theorem proj13_middle_smul (b : borelSubgroup n) (z : (configurationSpace n 3).Point) :
    (proj13 n).toMorphism.toFun (middleBorel b • z) = (proj13 n).toMorphism.toFun z := by
  refine ConfigPoint.ext ?_ (funext fun m => ?_) (funext fun m => ?_)
  · exact (smul_X (middleBorel b) z).trans (by simp [middleBorel]; rfl)
  · refine (smul_g (middleBorel b) z ((1 : Fin 3).succAbove m)).trans ?_
    simp [middleBorel, Fin.succAbove_ne]
    rfl
  · refine (smul_Y (middleBorel b) z ((1 : Fin 3).succAbove m)).trans ?_
    simp [middleBorel, Fin.succAbove_ne]
    rfl

variable (j : Fin (n - 1))

/-- The points with `u'` in the parabolic of the two strands and `Y₂ = 0`. -/
def fibreAmbient :
    SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point where
  carrier := {z | (proj23 n).toFun z ∈ parabolicLocus j ∧ ConfigPoint.Y z 1 = 0}
  smul_mem' s z hz := ⟨by
    rw [(proj23 n).map_smul]
    exact (parabolicLocus j).smul_mem _ hz.1, (smul_Y s z 1).trans (by rw [hz.2]; simp)⟩

instance : Fact ((configurationSpace n 3).IsClosedLocus (fibreAmbient j)) :=
  ⟨fun _ h => ⟨fun k l hlk hne => h _ ((proj23 n).regular _ (transition_mem k l).1)
      fun _ hy => hy.1 k l hlk hne,
    Matrix.ext fun k l => h _ (Y_mem_configRing 1 k l) fun _ hy => congrFun₂ hy.2 k l⟩⟩

/-- The entry of the bottom row of the block that is invertible on the chart `c`: `b` for `c = 0`
and `a` for `c = 1`. -/
def chartScalar (c : Fin 2) (z : (configurationSpace n 3).Point) : ℂ :=
  rightTransition z (rightStrand j) (![rightStrand j, leftStrand j] c)

theorem chartScalar_mem (c : Fin 2) :
    chartScalar j c ∈ (configurationSpace n 3).leftInvariants :=
  rightTransition_mem _ _

/-- The coordinate on the chart `c`. -/
def chartRatio (c : Fin 2) (z : (configurationSpace n 3).Point) : ℂ :=
  chartScalar j c.rev z / chartScalar j c z

/-- The representatives on the chart `c` of the points of the projective line. -/
def chartMatrix (c : Fin 2) (x : ℂ) : GL (Fin n) ℂ :=
  have h := (leftStrand_lt_rightStrand j).ne
  if c = 0 then transvectionUnit (rightStrand j) (leftStrand j) h.symm x
  else transvectionUnit (leftStrand j) (rightStrand j) h (-1) *
    transvectionUnit (rightStrand j) (leftStrand j) h.symm 1 *
    transvectionUnit (leftStrand j) (rightStrand j) h (-1) *
    transvectionUnit (leftStrand j) (rightStrand j) h x

/-- The slice of the chart `c`. -/
def chartPoint (c : Fin 2) (w : (configurationSpace n 2).Point) (x : ℂ) :
    (configurationSpace n 3).Point :=
  (⟨w.X, ![w.g 0, w.g 1 * (chartMatrix j c x)⁻¹, w.g 1], ![w.Y 0, 0, w.Y 1], fun k p q h => by
    fin_cases k
    · exact w.Y_strict 0 p q h
    · rfl
    · exact w.Y_strict 1 p q h⟩ : ConfigPoint n 3)

/-- The element of the middle copy that moves the slice to a point. -/
def chartFrame (c : Fin 2) (z : (configurationSpace n 3).Point) : GL (Fin n) ℂ :=
  (z.g 1)⁻¹ * z.g 2 * (chartMatrix j c (chartRatio j c z))⁻¹

variable {j}

theorem mem_fibreAmbient {z : (configurationSpace n 3).Point} :
    z ∈ fibreAmbient j ↔ (∀ k l : Fin n, l < k → (k, l) ≠ (rightStrand j, leftStrand j) →
      rightTransition z k l = 0) ∧ ConfigPoint.Y z 1 = 0 :=
  Iff.rfl

/-- On the bottom row of the block the middle copy acts by a scalar. -/
theorem chartScalar_middle_smul {z : (configurationSpace n 3).Point} (hz : z ∈ fibreAmbient j)
    (b : borelSubgroup n) (c : Fin 2) :
    chartScalar j c (middleBorel b • z) =
      (b : GL (Fin n) ℂ).val (rightStrand j) (rightStrand j) * chartScalar j c z := by
  rw [chartScalar, rightTransition_middle_smul, Matrix.mul_apply]
  refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun k _ hk => ?_
  rcases lt_or_gt_of_ne hk with h | h
  · rw [(borel_apply_eq_zero b).1 _ _ h, zero_mul]
  · refine mul_eq_zero_of_right _ ((mem_fibreAmbient.1 hz).1 _ _ (lt_of_le_of_lt ?_ h)
      fun e => h.ne' (congrArg Prod.fst e))
    fin_cases c
    · exact le_rfl
    · exact (leftStrand_lt_rightStrand j).le

theorem chartRatio_middle_smul {z : (configurationSpace n 3).Point} (hz : z ∈ fibreAmbient j)
    (b : borelSubgroup n) (c : Fin 2) :
    chartRatio j c (middleBorel b • z) = chartRatio j c z := by
  rw [chartRatio, chartScalar_middle_smul hz, chartScalar_middle_smul hz,
    mul_div_mul_left _ _ (left_ne_zero_of_mul_eq_one (borel_diag_mul_inv b _)), chartRatio]

/-- One of the two charts contains every point. -/
theorem exists_chartScalar_ne_zero {z : (configurationSpace n 3).Point} (hz : z ∈ fibreAmbient j) :
    chartScalar j 0 z ≠ 0 ∨ chartScalar j 1 z ≠ 0 := by
  refine or_iff_not_imp_right.2 fun ha hb => ?_
  rw [not_not] at ha
  have hp : (rightTransition z).IsUpperTriangular := fun k l hlk => by
    by_cases he : (k, l) = (rightStrand j, leftStrand j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ha
    · exact (mem_fibreAmbient.1 hz).1 k l hlk he
  have hu : IsUnit (rightTransition z).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 ((z.g 1)⁻¹ * z.g 2).isUnit
  rw [det_of_isUpperTriangular hp] at hu
  exact Finset.prod_ne_zero_iff.1 hu.ne_zero (rightStrand j) (Finset.mem_univ _) hb

/-- The inverses of the representatives act on two columns. -/
theorem mul_chartMatrix_inv_apply (c : Fin 2) (x : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (k l : Fin n) :
    (M * ((chartMatrix j c x)⁻¹).val) k l =
      if l = rightStrand j then M k (![rightStrand j, leftStrand j] c)
      else if l = leftStrand j then
        (if c = 0 then M k (leftStrand j) - x * M k (rightStrand j)
          else x * M k (leftStrand j) - M k (rightStrand j))
      else M k l := by
  have hne := (leftStrand_lt_rightStrand j).ne
  have hne' := hne.symm
  rcases Fin.exists_fin_two.1 ⟨c, rfl⟩ with rfl | rfl
  · rw [chartMatrix, if_pos rfl]
    show (M * transvection (rightStrand j) (leftStrand j) (-x)) k l = _
    by_cases hl : l = leftStrand j
    · subst hl
      simp [mul_transvection_apply_same, hne, sub_eq_add_neg]
    · rw [mul_transvection_apply_of_ne _ _ _ _ hl]
      split_ifs with hr
      · simp [hr]
      · rfl
  · rw [chartMatrix, if_neg one_ne_zero]
    simp only [_root_.mul_inv_rev, Units.val_mul, ← Matrix.mul_assoc]
    show (M * transvection (leftStrand j) (rightStrand j) (-x) *
      transvection (leftStrand j) (rightStrand j) (- -1) *
      transvection (rightStrand j) (leftStrand j) (-1) *
      transvection (leftStrand j) (rightStrand j) (- -1) : Matrix (Fin n) (Fin n) ℂ) k l = _
    by_cases hl : l = rightStrand j
    · subst hl
      simp [mul_transvection_apply_same, mul_transvection_apply_of_ne, hne, hne']
      try ring
    · by_cases hl' : l = leftStrand j
      · subst hl'
        simp [mul_transvection_apply_same, mul_transvection_apply_of_ne, hne]
        ring
      · simp [mul_transvection_apply_of_ne, hl, hl']

/-- The representatives are unimodular. -/
theorem det_chartMatrix_inv (c : Fin 2) (x : ℂ) : ((chartMatrix j c x)⁻¹).val.det = 1 := by
  have h := (leftStrand_lt_rightStrand j).ne
  rcases Fin.exists_fin_two.1 ⟨c, rfl⟩ with rfl | rfl <;>
    simp [chartMatrix, transvectionUnit, det_transvection_of_ne, h, h.symm]

/-- The frame of a chart, entry by entry. -/
theorem chartFrame_apply (c : Fin 2) (z : (configurationSpace n 3).Point) (k l : Fin n) :
    (chartFrame j c z).val k l =
      if l = rightStrand j then rightTransition z k (![rightStrand j, leftStrand j] c)
      else if l = leftStrand j then
        (if c = 0 then
          rightTransition z k (leftStrand j) -
            chartRatio j c z * rightTransition z k (rightStrand j)
          else chartRatio j c z * rightTransition z k (leftStrand j) -
            rightTransition z k (rightStrand j))
      else rightTransition z k l :=
  mul_chartMatrix_inv_apply c _ (rightTransition z) k l

/-- The frame of a chart has the determinant of `u'`. -/
theorem det_chartFrame (c : Fin 2) (z : (configurationSpace n 3).Point) :
    (chartFrame j c z).val.det = (rightTransition z).det := by
  show (rightTransition z * _).det = _
  rw [det_mul, det_chartMatrix_inv, mul_one]

/-- The inverse determinant of `u'` is invariant. -/
theorem detInv_rightTransition_mem :
    (fun z => ((rightTransition z).det)⁻¹) ∈ (configurationSpace n 3).leftInvariants := by
  refine BorelSpace.mem_leftInvariants.2 ⟨?_, fun g z => ?_⟩
  · have he : (fun z : ConfigPoint n 3 => ((((z.g 1)⁻¹ * z.g 2 : GL (Fin n) ℂ)).val.det)⁻¹) =
        fun z : ConfigPoint n 3 => (z.g 1).val.det * ((z.g 2).val.det)⁻¹ := by
      funext z
      simp [Matrix.coe_units_inv, Matrix.det_nonsing_inv, mul_comm]
    show (fun z : ConfigPoint n 3 => ((((z.g 1)⁻¹ * z.g 2 : GL (Fin n) ℂ)).val.det)⁻¹) ∈
      configRing n 3
    rw [he]
    exact mul_mem (matrixDet_mem (g_mem_configRing 1)) (detInv_mem_configRing 2)
  · have hg : ∀ m, (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 3) • z).g m = g * z.g m := fun m =>
      (smul_g ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 3) z m).trans (by simp)
    simp [rightTransition, hg, mul_assoc]

/-- The frame of a chart is upper triangular. -/
theorem chartFrame_mem_borel {c : Fin 2} {z : (configurationSpace n 3).Point}
    (hz : z ∈ fibreAmbient j) (hs : chartScalar j c z ≠ 0) :
    chartFrame j c z ∈ borelSubgroup n := by
  intro k l (hlk : l < k)
  have hp := (mem_fibreAmbient.1 hz).1
  have hne := (leftStrand_lt_rightStrand j).ne
  have hlt := leftStrand_lt_rightStrand j
  rw [chartFrame_apply]
  split_ifs with h₁ h₂ h₃
  · subst h₁
    fin_cases c
    · exact hp _ _ hlk fun e => hne.symm (congrArg Prod.snd e)
    · exact hp _ _ (hlt.trans hlk) fun e => hlk.ne' (congrArg Prod.fst e)
  · subst h₂ h₃
    by_cases hk : k = rightStrand j
    · subst hk
      show rightTransition z _ _ - chartScalar j (Fin.rev 0) z / chartScalar j 0 z * _ = 0
      exact sub_eq_zero.2 (div_mul_cancel₀ _ hs).symm
    · rw [hp _ _ hlk fun e => hk (congrArg Prod.fst e), hp _ _ (lt_of_le_of_ne ?_ (Ne.symm hk))
        fun e => hne.symm (congrArg Prod.snd e), mul_zero, sub_zero]
      exact le_of_not_gt fun h => (leftStrand_covBy_rightStrand j).2 hlk h
  · subst h₂
    obtain rfl : c = 1 := (Fin.exists_fin_two.1 ⟨c, rfl⟩).resolve_left fun e => h₃ e
    by_cases hk : k = rightStrand j
    · subst hk
      show chartScalar j (Fin.rev 1) z / chartScalar j 1 z * chartScalar j 1 z - _ = 0
      rw [div_mul_cancel₀ _ hs]
      exact sub_self _
    · rw [hp _ _ hlk fun e => hk (congrArg Prod.fst e), hp _ _ (lt_of_le_of_ne ?_ (Ne.symm hk))
        fun e => hne.symm (congrArg Prod.snd e), mul_zero, sub_zero]
      exact le_of_not_gt fun h => (leftStrand_covBy_rightStrand j).2 hlk h
  · exact hp _ _ hlk fun e => h₂ (congrArg Prod.snd e)

/-- The frame of a chart as an element of `B`. -/
def chartElement (c : Fin 2) (z : (configurationSpace n 3).Point) (hz : z ∈ fibreAmbient j)
    (hs : chartScalar j c z ≠ 0) : borelSubgroup n :=
  ⟨chartFrame j c z, chartFrame_mem_borel hz hs⟩

/-- **The decomposition along a chart.** -/
theorem eq_smul_chartPoint {c : Fin 2} {z : (configurationSpace n 3).Point}
    (hz : z ∈ fibreAmbient j) (hs : chartScalar j c z ≠ 0) :
    z = middleBorel (chartElement c z hz hs) •
      chartPoint j c ((proj13 n).toMorphism.toFun z) (chartRatio j c z) := by
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · refine ((smul_X _ _).trans ?_).symm
    simp [middleBorel, chartPoint]
    rfl
  · refine ((smul_g _ _ k).trans ?_).symm
    fin_cases k
    · simp [middleBorel, chartPoint]; rfl
    · simp [middleBorel, chartPoint, chartElement, chartFrame, mul_assoc]
      rw [show ((proj13 n).toMorphism.toFun z).g 1 = z.g 2 from rfl, mul_inv_cancel_left]
    · simp [middleBorel, chartPoint]; rfl
  · refine ((smul_Y _ _ k).trans ?_).symm
    fin_cases k
    · simp [middleBorel, chartPoint]; rfl
    · simp [middleBorel, chartPoint, hz.2]
    · simp [middleBorel, chartPoint]; rfl

variable (j) in
theorem rightTransition_chartPoint (c : Fin 2) (w : (configurationSpace n 2).Point) (x : ℂ) :
    rightTransition (chartPoint j c w x) = (chartMatrix j c x).val := by
  show (((w.g 1 * (chartMatrix j c x)⁻¹)⁻¹ * w.g 1 : GL (Fin n) ℂ)).val = _
  simp [mul_assoc]

theorem proj13_chartPoint (c : Fin 2) (w : (configurationSpace n 2).Point) (x : ℂ) :
    (proj13 n).toMorphism.toFun (chartPoint j c w x) = w := by
  refine ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k <;> rfl

/-- On its slice a chart has scalar `1` and coordinate the parameter. -/
theorem chartScalar_chartPoint (c : Fin 2) (w : (configurationSpace n 2).Point) (x : ℂ) :
    chartScalar j c (chartPoint j c w x) = 1 ∧ chartScalar j c.rev (chartPoint j c w x) = x := by
  have hne := (leftStrand_lt_rightStrand j).ne
  have hne' := hne.symm
  rcases Fin.exists_fin_two.1 ⟨c, rfl⟩ with rfl | rfl
  · simp [chartScalar, rightTransition_chartPoint, chartMatrix, transvectionUnit, transvection,
      hne, hne', show (0 : Fin 2).rev = 1 from rfl]
  · have key : ∀ M : Matrix (Fin n) (Fin n) ℂ, (M *
        transvection (leftStrand j) (rightStrand j) x) (rightStrand j) (leftStrand j) =
          M (rightStrand j) (leftStrand j) := fun M =>
      mul_transvection_apply_of_ne _ _ _ _ hne x M
    constructor <;>
      simp [chartScalar, rightTransition_chartPoint, chartMatrix, transvectionUnit,
        mul_transvection_apply_same, mul_transvection_apply_of_ne,
        transvection_mul_apply_of_ne, hne, hne', key, show (1 : Fin 2).rev = 0 from rfl,
        Matrix.mul_assoc] <;>
      simp [transvection, hne, hne']

theorem chartPoint_mem_fibreAmbient (c : Fin 2) (w : (configurationSpace n 2).Point) (x : ℂ) :
    chartPoint j c w x ∈ fibreAmbient j := by
  refine mem_fibreAmbient.2 ⟨fun k l hlk hne => ?_, rfl⟩
  have hT : ∀ (p q : Fin n) (h : p ≠ q), (p = leftStrand j ∧ q = rightStrand j) ∨
      (p = rightStrand j ∧ q = leftStrand j) → ∀ t, BlockTriangular
        (transvectionUnit p q h t).val (pairBlock (leftStrand j) (rightStrand j)) :=
    fun p q h hpq t =>
    blockTriangular_pairBlock (leftStrand_covBy_rightStrand j) fun k l hlk hne => by
      show transvection p q t k l = 0
      rw [transvection, Matrix.add_apply, one_apply_ne hlk.ne', Matrix.single_apply_of_ne,
        add_zero]
      rintro ⟨rfl, rfl⟩
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hlk.not_gt (leftStrand_lt_rightStrand j)
      · exact hne rfl
  rw [rightTransition_chartPoint]
  refine apply_eq_zero_of_pairBlock (leftStrand_covBy_rightStrand j) ?_ hlk hne
  rcases Fin.exists_fin_two.1 ⟨c, rfl⟩ with rfl | rfl
  · rw [chartMatrix, if_pos rfl]
    exact hT _ _ _ (Or.inr ⟨rfl, rfl⟩) x
  · rw [chartMatrix, if_neg one_ne_zero, Units.val_mul, Units.val_mul, Units.val_mul]
    exact (((hT _ _ _ (Or.inl ⟨rfl, rfl⟩) _).mul (hT _ _ _ (Or.inr ⟨rfl, rfl⟩) _)).mul
      (hT _ _ _ (Or.inl ⟨rfl, rfl⟩) _)).mul (hT _ _ _ (Or.inl ⟨rfl, rfl⟩) _)

/-- The diagonal of the frame of a chart. -/
theorem chartFrame_apply_self (c : Fin 2) (z : (configurationSpace n 3).Point)
    (hs : chartScalar j c z ≠ 0) (k : Fin n) :
    (chartFrame j c z).val k k =
      if k = rightStrand j then chartScalar j c z
      else if k = leftStrand j then
        (rightTransition z (leftStrand j) (leftStrand j) *
            rightTransition z (rightStrand j) (rightStrand j) -
          rightTransition z (leftStrand j) (rightStrand j) *
            rightTransition z (rightStrand j) (leftStrand j)) / chartScalar j c z
      else rightTransition z k k := by
  rw [chartFrame_apply]
  split_ifs with h₁ h₂ h₃
  · subst h₁
    rfl
  · subst h₂ h₃
    rw [eq_div_iff hs, chartRatio, sub_mul, mul_right_comm, div_mul_cancel₀ _ hs]
    simp only [chartScalar, show (0 : Fin 2).rev = 1 from rfl, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · subst h₂
    obtain rfl : c = 1 := (Fin.exists_fin_two.1 ⟨c, rfl⟩).resolve_left fun e => h₃ e
    rw [eq_div_iff hs, chartRatio, sub_mul, mul_right_comm, div_mul_cancel₀ _ hs]
    simp only [chartScalar, show (1 : Fin 2).rev = 0 from rfl, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · rfl

/-- The diagonal of the frame of the other chart at a point of a slice. -/
theorem chartFrame_chartPoint_apply_self (w : (configurationSpace n 2).Point) {x : ℂ} (hx : x ≠ 0)
    (k : Fin n) :
    (chartFrame j 1 (chartPoint j 0 w x)).val k k =
      if k = rightStrand j then x else if k = leftStrand j then x⁻¹ else 1 := by
  have hs : chartScalar j 1 (chartPoint j 0 w x) = x := (chartScalar_chartPoint 0 w x).2
  have hne := (leftStrand_lt_rightStrand j).ne
  rw [chartFrame_apply_self 1 _ (hs.symm ▸ hx), hs, rightTransition_chartPoint, chartMatrix,
    if_pos rfl]
  have hkk : transvection (rightStrand j) (leftStrand j) x k k = 1 := by
    rw [transvection, Matrix.add_apply, one_apply_eq, Matrix.single_apply_of_ne, add_zero]
    exact fun e => hne (e.2.trans e.1.symm)
  simp [transvectionUnit, transvection, hne, hne.symm, one_div]
  split_ifs with h₁ h₂
  · rfl
  · rfl
  · simpa [transvection] using hkk

/-! ### Polynomials on the charts -/

/-- A polynomial with invariant coefficients as a function of a point of `𝒳_2` and a parameter. -/
def evalChart (P : Polynomial (configurationSpace n 2).leftInvariants)
    (w : (configurationSpace n 2).Point) (x : ℂ) : ℂ :=
  P.eval₂ ((Pi.evalRingHom (fun _ : (configurationSpace n 2).Point => ℂ) w).comp
    (configurationSpace n 2).leftInvariants.val.toRingHom) x

/-- Composition with a slice gives polynomials in the parameter over the regular functions. -/
theorem comp_chartPoint_mem (c : Fin 2) {a : ConfigPoint n 3 → ℂ} (ha : a ∈ configRing n 3) :
    (fun p : ConfigPoint n 2 × ℂ => a (chartPoint j c p.1 p.2)) ∈
      prodRing (configRing n 2) polyRing := by
  set Q := prodRing (configRing n 2) polyRing
  have hx : (fun p : ConfigPoint n 2 × ℂ => p.2) ∈ Q :=
    snd_mem_prodRing (b := fun x => x) id_mem_polyRing
  have hT : ∀ (p q : Fin n) (h : p ≠ q) (t : ConfigPoint n 2 × ℂ → ℂ), t ∈ Q → ∀ k l,
      (fun v => (transvectionUnit p q h (t v)).val k l) ∈ Q := fun p q h t ht k l => by
    by_cases he : p = k ∧ q = l
    · obtain ⟨rfl, rfl⟩ := he
      convert Subalgebra.add_mem Q
        (Subalgebra.algebraMap_mem Q ((1 : Matrix (Fin n) (Fin n) ℂ) p q)) ht
        using 1
      funext v
      simp [transvectionUnit, transvection, Pi.algebraMap_apply]
    · convert Subalgebra.algebraMap_mem Q ((1 : Matrix (Fin n) (Fin n) ℂ) k l) using 1
      funext v
      simp [transvectionUnit, transvection, Matrix.single_apply_of_ne _ _ _ _ _ he,
        Pi.algebraMap_apply]
  have hc : ∀ t : ℂ, (fun _ : ConfigPoint n 2 × ℂ => t) ∈ Q := fun t =>
    Subalgebra.algebraMap_mem Q t
  have hinv : ∀ k l, (fun v : ConfigPoint n 2 × ℂ => ((chartMatrix j c v.2)⁻¹).val k l) ∈ Q := by
    rcases Fin.exists_fin_two.1 ⟨c, rfl⟩ with rfl | rfl <;> intro k l
    · exact hT (rightStrand j) (leftStrand j) (leftStrand_lt_rightStrand j).ne' _
        (Subalgebra.neg_mem Q hx) k l
    · simp only [chartMatrix, if_neg one_ne_zero, _root_.mul_inv_rev, Units.val_mul]
      have h := (leftStrand_lt_rightStrand j).ne
      exact matrixMul_mem (hT (leftStrand j) (rightStrand j) h _ (Subalgebra.neg_mem Q hx))
        (matrixMul_mem
          (A := fun _ => (transvectionUnit (leftStrand j) (rightStrand j) h (- -1)).val)
          (A' := fun _ => (transvectionUnit (rightStrand j) (leftStrand j) h.symm (-1)).val *
            (transvectionUnit (leftStrand j) (rightStrand j) h (- -1)).val)
          (hT _ _ _ _ (hc _)) (matrixMul_mem
            (A := fun _ => (transvectionUnit (rightStrand j) (leftStrand j) h.symm (-1)).val)
            (A' := fun _ => (transvectionUnit (leftStrand j) (rightStrand j) h (- -1)).val)
            (hT _ _ _ _ (hc _)) (hT _ _ _ _ (hc _)))) k l
  induction ha using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ((⟨p, rfl⟩ | ⟨⟨k, p, q⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, p, q⟩, rfl⟩
    · exact fst_mem_prodRing (X_mem_configRing p.1 p.2)
    · fin_cases k
      · exact fst_mem_prodRing (g_mem_configRing 0 p q)
      · simp only [chartPoint]
        exact matrixMul_mem (fun p q => fst_mem_prodRing (g_mem_configRing 1 p q)) hinv p q
      · exact fst_mem_prodRing (g_mem_configRing 1 p q)
    · fin_cases k
      · exact fst_mem_prodRing (detInv_mem_configRing 0)
      · convert fst_mem_prodRing (R' := polyRing)
          (detInv_mem_configRing (n := n) (ℓ := 2) 1) using 1
        funext v
        show (((v.1.g 1 * (chartMatrix j c v.2)⁻¹ : GL (Fin n) ℂ)).val.det)⁻¹ = _
        rw [Units.val_mul, det_mul, det_chartMatrix_inv, mul_one]
      · exact fst_mem_prodRing (detInv_mem_configRing 1)
    · fin_cases k
      · exact fst_mem_prodRing (Y_mem_configRing 0 p q)
      · exact hc 0
      · exact fst_mem_prodRing (Y_mem_configRing 1 p q)
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add f g _ _ hf hg => exact Subalgebra.add_mem _ hf hg
  | mul f g _ _ hf hg => exact Subalgebra.mul_mem _ hf hg

/-- The slice commutes with `G`. -/
theorem chartPoint_smul_left (c : Fin 2) (g : GL (Fin n) ℂ)
    (w : (configurationSpace n 2).Point) (x : ℂ) :
    chartPoint j c (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • w) x =
      ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 3) • chartPoint j c w x := by
  set s : EquivGroup (GL (Fin n) ℂ) n 2 := (g, 1, 1) with hs
  set t : EquivGroup (GL (Fin n) ℂ) n 3 := (g, 1, 1) with ht
  have hg : ∀ m, (s • w).g m = g * w.g m := fun m => (smul_g s w m).trans (by simp [hs])
  have hY : ∀ m, (s • w).Y m = w.Y m := fun m => (smul_Y s w m).trans (by simp [hs])
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · show (s • w).X = _
    rw [show (t • chartPoint j c w x).X = _ from smul_X t (chartPoint j c w x),
      show (s • w).X = _ from smul_X s w]
    rfl
  · refine Eq.trans ?_ (smul_g t (chartPoint j c w x) k).symm
    fin_cases k <;> simp [chartPoint, hg, ht, mul_assoc]
  · refine Eq.trans ?_ (smul_Y t (chartPoint j c w x) k).symm
    fin_cases k <;> simp [chartPoint, hY, ht]

/-- **Invariant functions restrict to polynomials on a chart.** -/
theorem exists_evalChart_eq (c : Fin 2) {a : (configurationSpace n 3).Point → ℂ}
    (ha : a ∈ (configurationSpace n 3).leftInvariants) :
    ∃ P, ∀ w x, a (chartPoint j c w x) = evalChart P w x := by
  obtain ⟨P, hP⟩ : ∃ P : Polynomial (configurationSpace n 2).ring,
      ∀ (w : (configurationSpace n 2).Point) (x : ℂ),
      a (chartPoint j c w x) =
        P.eval₂ ((Pi.evalRingHom (fun _ : (configurationSpace n 2).Point => ℂ) w).comp
          (configurationSpace n 2).ring.val.toRingHom) x := by
    suffices H : ∀ f ∈ prodRing (configRing n 2) polyRing, ∃ P : Polynomial (configRing n 2),
        ∀ (w : ConfigPoint n 2) (x : ℂ), f (w, x) = P.eval₂ ((Pi.evalRingHom
          (fun _ : ConfigPoint n 2 => ℂ) w).comp (configRing n 2).val.toRingHom) x from
      H _ (comp_chartPoint_mem c (BorelSpace.mem_leftInvariants.1 ha).1)
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · exact ⟨Polynomial.C ⟨b, hb⟩, fun w x => by simp⟩
      · rw [polyRing, Algebra.adjoin_singleton_eq_range_aeval] at hb
        obtain ⟨q, rfl⟩ := hb
        refine ⟨q.map (algebraMap ℂ (configRing n 2)), fun w x => ?_⟩
        rw [Polynomial.eval₂_map]
        show Polynomial.aeval (fun s : ℂ => s) q x = _
        rw [Polynomial.aeval_pi_apply₂]
        rfl
    | algebraMap r => exact ⟨Polynomial.C (algebraMap ℂ (configRing n 2) r), fun w x => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨P, hP⟩ := hf
      obtain ⟨Q, hQ⟩ := hg
      exact ⟨P + Q, fun w x => by simp [hP, hQ]⟩
    | mul f g _ _ hf hg =>
      obtain ⟨P, hP⟩ := hf
      obtain ⟨Q, hQ⟩ := hg
      exact ⟨P * Q, fun w x => by simp [hP, hQ]⟩
  have hinv : ∀ d, (P.coeff d : (configurationSpace n 2).Point → ℂ) ∈
      (configurationSpace n 2).leftInvariants :=
      fun d => BorelSpace.mem_leftInvariants.2 ⟨(P.coeff d).2, fun g w => by
    have h := Polynomial.funext (p := P.map ((Pi.evalRingHom
        (fun _ : (configurationSpace n 2).Point => ℂ)
        (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • w)).comp
          (configurationSpace n 2).ring.val.toRingHom))
      (q := P.map ((Pi.evalRingHom (fun _ : (configurationSpace n 2).Point => ℂ) w).comp
        (configurationSpace n 2).ring.val.toRingHom)) fun x => by
      rw [Polynomial.eval_map, Polynomial.eval_map, ← hP, ← hP, chartPoint_smul_left,
        (BorelSpace.mem_leftInvariants.1 ha).2]
    simpa [Pi.evalRingHom_apply] using congrArg (Polynomial.coeff · d) h⟩
  refine ⟨∑ d ∈ P.support, Polynomial.monomial d ⟨_, hinv d⟩, fun w x => ?_⟩
  rw [hP, evalChart, Polynomial.eval₂_finsetSum, Polynomial.eval₂_eq_sum, Polynomial.sum]
  exact Finset.sum_congr rfl fun d _ => by simp

end OblomkovRozansky
