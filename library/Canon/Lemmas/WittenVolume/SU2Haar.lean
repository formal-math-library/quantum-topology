/-
The Haar measure of SU(2) in exponential coordinates.
-/
import Canon.Lemmas.WittenVolume.TupleChart
import Canon.Lemmas.SU2Rep.Coordinates
import Canon.Lemmas.SU2Rep.SU2
import Canon.SU2Rep.LieAlgebra
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The volume of `SU(2)`

In exponential coordinates that are orthonormal for `-tr (X Y)` the Haar probability measure of
`SU(2)` has the density `1 / (4 √2 π²)` at the identity: the group is the unit sphere of `ℂ²`,
scaled by `√2`.

* `WittenVolume.su2Basis`: the orthonormal basis of `su(2)`.
* `WittenVolume.coordChartConst_su2`: the density at the identity.
-/

open Matrix MeasureTheory Filter Topology NormedSpace
open scoped ENNReal Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace WittenVolume


/-- The coordinates on `su(2)` that are orthonormal for `-tr (X Y)`. -/
def su2CoordEquiv : SU2Rep.su2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun X := ![√2 * (X.1 0 0).im, √2 * (X.1 0 1).re, √2 * (X.1 0 1).im]
  map_add' X Y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r X := by ext i; fin_cases i <;> simp [mul_left_comm]
  invFun w := ⟨SU2Rep.su2Mat (w 0 / √2) (w 1 / √2) (w 2 / √2), SU2Rep.su2Mat_mem _ _ _⟩
  left_inv X := by
    obtain ⟨a, b, c, h⟩ := SU2Rep.mem_su2_iff_exists.1 X.2
    apply Subtype.ext
    simp [h, SU2Rep.su2Mat]
  right_inv w := by
    ext i
    fin_cases i <;> simp [SU2Rep.su2Mat] <;> field_simp

/-- The basis of `su(2)` that is orthonormal for `-tr (X Y)`. -/
def su2Basis : Module.Basis (Fin 3) ℝ SU2Rep.su2 :=
  Module.Basis.ofEquivFun su2CoordEquiv

/-- The element with coordinates `w` in the orthonormal basis. -/
theorem ofCoordCLM_su2Basis (w : Fin 3 → ℝ) :
    ofCoordCLM su2Basis w = SU2Rep.su2Mat (w 0 / √2) (w 1 / √2) (w 2 / √2) := by
  have : su2Basis.equivFun.symm w = su2CoordEquiv.symm w := by
    rw [su2Basis, Module.Basis.equivFun_ofEquivFun]
  show ((su2Basis.equivFun.symm w : SU2Rep.su2) : (Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [this]
  rfl

/-- The basis is orthonormal for `-tr (X Y)`. -/
theorem re_trace_ofCoordCLM_mul (w w' : Fin 3 → ℝ) :
    -((ofCoordCLM su2Basis w * ofCoordCLM su2Basis w').trace).re = ∑ i, w i * w' i := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [ofCoordCLM_su2Basis, ofCoordCLM_su2Basis]
  simp [SU2Rep.su2Mat, Matrix.trace_fin_two, Fin.sum_univ_three]
  field_simp
  linear_combination -(w 0 * w' 0 + w 1 * w' 1 + w 2 * w' 2) * h2

/-- The real coordinates of the first row of a matrix. -/
def firstRow : (Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun A := ![(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im]
  map_add' A B := by ext i; fin_cases i <;> simp
  map_smul' r A := by ext i; fin_cases i <;> simp

/-- The squared length of a vector of `ℝ⁴`. -/
def lengthSq (q : Fin 4 → ℝ) : ℝ := ∑ i, q i ^ 2

/-- The element of `SU(2)` in the direction of a vector of `ℝ⁴`. -/
def direction (q : Fin 4 → ℝ) : (specialUnitaryGroup (Fin 2) ℂ) :=
  if h : lengthSq q = 0 then 1 else
    SU2Rep.su2Mk (⟨q 0 / √(lengthSq q), q 1 / √(lengthSq q)⟩)
      (⟨q 2 / √(lengthSq q), q 3 / √(lengthSq q)⟩) (by
      have hs : √(lengthSq q) * √(lengthSq q) = lengthSq q :=
        Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have hne : √(lengthSq q) ≠ 0 := fun h0 => h (by rw [← hs, h0, mul_zero])
      rw [← Complex.ofReal_add, ← Complex.ofReal_one]
      congr 1
      simp only [Complex.normSq_mk]
      field_simp
      rw [Real.sq_sqrt (show 0 ≤ lengthSq q from Finset.sum_nonneg fun i _ => sq_nonneg (q i)),
        lengthSq,
        Fin.sum_univ_four]
      ring)

/-- The first row of an element of `SU(2)` is a unit vector. -/
theorem lengthSq_firstRow (A : (specialUnitaryGroup (Fin 2) ℂ)) : lengthSq (firstRow A.1) = 1 := by
  obtain ⟨-, -, h⟩ := (SU2Rep.mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  have h' : Complex.normSq (A.1 0 0) + Complex.normSq (A.1 0 1) = 1 := by exact_mod_cast h
  rw [← h', lengthSq, Fin.sum_univ_four, Complex.normSq_apply, Complex.normSq_apply]
  simp [firstRow]
  ring

/-- A nonzero vector is its length times the first row of its direction. -/
theorem sqrt_smul_firstRow_direction {q : Fin 4 → ℝ} (hq : lengthSq q ≠ 0) :
    √(lengthSq q) • firstRow (direction q).1 = q := by
  have hs : √(lengthSq q) ≠ 0 := fun h0 => hq
    ((Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _)).1 h0)
  ext i
  rw [direction, dif_neg hq]
  fin_cases i <;> simp [firstRow, SU2Rep.su2Mk] <;> field_simp

/-- The length of a multiple. -/
theorem lengthSq_smul (t : ℝ) (q : Fin 4 → ℝ) : lengthSq (t • q) = t ^ 2 * lengthSq q := by
  simp [lengthSq, Finset.mul_sum, mul_pow]

/-- The direction of a positive multiple of the first row of an element is the element. -/
theorem direction_smul_firstRow {t : ℝ} (ht : 0 < t) (A : (specialUnitaryGroup (Fin 2) ℂ)) :
    direction (t • firstRow A.1) = A := by
  have hq : lengthSq (t • firstRow A.1) = t ^ 2 := by
    rw [lengthSq_smul, lengthSq_firstRow, mul_one]
  have hne : lengthSq (t • firstRow A.1) ≠ 0 := by rw [hq]; positivity
  have h := sqrt_smul_firstRow_direction hne
  rw [hq, Real.sqrt_sq ht.le] at h
  have h' : firstRow (direction (t • firstRow A.1)).1 = firstRow A.1 :=
    smul_right_injective (Fin 4 → ℝ) ht.ne' h
  exact SU2Rep.su2_ext
    (Complex.ext (by simpa [firstRow] using congrFun h' 0)
      (by simpa [firstRow] using congrFun h' 1))
    (Complex.ext (by simpa [firstRow] using congrFun h' 2)
      (by simpa [firstRow] using congrFun h' 3))

/-- Left multiplication by an element, on first rows of elements of `SU(2)` extended linearly. -/
def rowLeftMul (A : (specialUnitaryGroup (Fin 2) ℂ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun q := firstRow (A.1 * !![(⟨q 0, q 1⟩ : ℂ), ⟨q 2, q 3⟩; ⟨-q 2, q 3⟩, ⟨q 0, -q 1⟩])
  map_add' p q := by
    ext i
    fin_cases i <;> simp [firstRow, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_smul' r q := by
    ext i
    fin_cases i <;> simp [firstRow, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Left multiplication keeps the length. -/
theorem lengthSq_rowLeftMul (A : (specialUnitaryGroup (Fin 2) ℂ)) (q : Fin 4 → ℝ) :
    lengthSq (rowLeftMul A q) = lengthSq q := by
  obtain ⟨-, -, h⟩ := (SU2Rep.mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  have h' : Complex.normSq (A.1 0 0) + Complex.normSq (A.1 0 1) = 1 := by exact_mod_cast h
  rw [Complex.normSq_apply, Complex.normSq_apply] at h'
  simp [lengthSq, rowLeftMul, firstRow, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]
  linear_combination (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) * h'

/-- Left multiplication commutes with taking directions. -/
theorem direction_rowLeftMul (A : (specialUnitaryGroup (Fin 2) ℂ)) {q : Fin 4 → ℝ} (hq : lengthSq q
    ≠ 0) :
    direction (rowLeftMul A q) = A * direction q := by
  have hpos : 0 < √(lengthSq q) := Real.sqrt_pos.2
    (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hq))
  conv_lhs => rw [← sqrt_smul_firstRow_direction hq, map_smul]
  rw [← direction_smul_firstRow hpos (A * direction q)]
  congr 2
  obtain ⟨h11, h10, -⟩ :=
    (SU2Rep.mem_specialUnitaryGroup_fin_two_iff (direction q).1).1 (direction q).2
  show firstRow (A.1 * _) = firstRow (A.1 * (direction q).1)
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [firstRow, h11, h10, Complex.ext_iff]

/-- Left multiplication on first rows keeps the Lebesgue measure. -/
theorem map_rowLeftMul (A : (specialUnitaryGroup (Fin 2) ℂ)) : Measure.map (rowLeftMul A) volume =
    volume := by
  have horth : (LinearMap.toMatrix' (rowLeftMul A))ᵀ * LinearMap.toMatrix' (rowLeftMul A) = 1 := by
    ext i j
    have hpol : ∀ p q : Fin 4 → ℝ, ∑ k, rowLeftMul A p k * rowLeftMul A q k = ∑ k, p k * q k := by
      intro p q
      have h := lengthSq_rowLeftMul A (p + q)
      simp only [map_add, lengthSq, Pi.add_apply, add_sq, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum] at h
      have hp := lengthSq_rowLeftMul A p
      have hq := lengthSq_rowLeftMul A q
      simp only [lengthSq] at hp hq
      linarith
    simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix'_apply, hpol,
      Pi.single_apply, Matrix.one_apply]
    simp [eq_comm]
  have hdet : |LinearMap.det (rowLeftMul A)| = 1 := by
    have h := congrArg Matrix.det horth
    rw [det_mul, det_transpose, det_one, LinearMap.det_toMatrix'] at h
    rcases mul_self_eq_one_iff.1 h with h' | h' <;> simp [h']
  have hne : LinearMap.det (rowLeftMul A) ≠ 0 := fun h0 => by simp [h0] at hdet
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hne, abs_inv, hdet, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- The unit ball of `ℝ⁴` without the origin. -/
def puncturedBall : Set (Fin 4 → ℝ) := {q | lengthSq q < 1 ∧ lengthSq q ≠ 0}

/-- The squared length is continuous. -/
theorem continuous_lengthSq : Continuous lengthSq :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

/-- The punctured ball is measurable. -/
theorem measurableSet_puncturedBall : MeasurableSet puncturedBall :=
  (isOpen_lt continuous_lengthSq continuous_const).measurableSet.inter
    (isOpen_ne_fun continuous_lengthSq continuous_const).measurableSet

/-- The unit ball of `ℝ⁴` has volume `π² / 2`. -/
theorem volume_puncturedBall : volume puncturedBall = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
  have hball : volume {q : Fin 4 → ℝ | lengthSq q < 1} = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
    rw [← (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
      (isOpen_lt continuous_lengthSq continuous_const).measurableSet.nullMeasurableSet]
    have : @WithLp.ofLp 2 (Fin 4 → ℝ) ⁻¹' {q : Fin 4 → ℝ | lengthSq q < 1} =
        Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      ext q
      simp [lengthSq, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
    rw [this, EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    congr 1
    rw [show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      show √Real.pi ^ 4 = (√Real.pi ^ 2) ^ 2 by ring, Real.sq_sqrt Real.pi_pos.le]
    norm_num
  rw [← hball]
  refine measure_congr (Filter.EventuallyEq.symm ?_)
  rw [ae_eq_set]
  refine ⟨measure_mono_null (t := {0}) (fun q hq => ?_) (measure_singleton _),
    measure_mono_null (t := ∅) (fun q hq => absurd hq.1.1 hq.2) measure_empty⟩
  obtain ⟨h1, h2⟩ := hq
  have h0 : lengthSq q = 0 := not_not.1 fun h => h2 ⟨h1, h⟩
  exact funext fun i => pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h0 i (Finset.mem_univ i))

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace
    (specialUnitaryGroup (Fin 2) ℂ)]

/-- Taking directions is measurable. -/
theorem measurable_direction : Measurable direction := by
  classical
  have h : ∀ i : Fin 4, Continuous fun q : {q : Fin 4 → ℝ | lengthSq q ≠ 0} =>
      q.1 i / √(lengthSq q.1) := fun i => by
    refine ((continuous_apply i).comp continuous_subtype_val).div
      (Real.continuous_sqrt.comp (continuous_lengthSq.comp continuous_subtype_val)) fun q h0 => ?_
    exact q.2 ((Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _)).1 h0)
  refine measurable_of_restrict_of_restrict_compl
    (s := {q : Fin 4 → ℝ | lengthSq q ≠ 0})
    (isOpen_ne_fun continuous_lengthSq continuous_const).measurableSet ?_ ?_
  · refine Continuous.measurable ?_
    have hc : ∀ a b : Fin 4, Continuous fun q : {q : Fin 4 → ℝ | lengthSq q ≠ 0} =>
        (⟨q.1 a / √(lengthSq q.1), q.1 b / √(lengthSq q.1)⟩ : ℂ) := fun a b =>
      Complex.equivRealProdCLM.symm.continuous.comp ((h a).prodMk (h b))
    refine continuous_induced_rng.2 (continuous_matrix fun i j => ?_)
    show Continuous fun q : {q : Fin 4 → ℝ | lengthSq q ≠ 0} => (direction q.1).1 i j
    have e : ∀ q : {q : Fin 4 → ℝ | lengthSq q ≠ 0}, (direction q.1).1 i j =
        (!![(⟨q.1 0 / √(lengthSq q.1), q.1 1 / √(lengthSq q.1)⟩ : ℂ),
          ⟨q.1 2 / √(lengthSq q.1), q.1 3 / √(lengthSq q.1)⟩;
          -starRingEnd ℂ ⟨q.1 2 / √(lengthSq q.1), q.1 3 / √(lengthSq q.1)⟩,
          starRingEnd ℂ ⟨q.1 0 / √(lengthSq q.1), q.1 1 / √(lengthSq q.1)⟩] :
              (Matrix (Fin 2) (Fin 2) ℂ)) i j := fun q => by
      rw [direction, dif_neg q.2]
      rfl
    simp only [e]
    fin_cases i <;> fin_cases j <;> simp
    · exact hc 0 1
    · exact hc 2 3
    · exact (Complex.continuous_conj.comp (hc 2 3)).neg
    · exact Complex.continuous_conj.comp (hc 0 1)
  · have e : Set.domRestrict {q : Fin 4 → ℝ | lengthSq q ≠ 0}ᶜ direction = fun _ => 1 :=
      funext fun q => dif_pos (not_not.1 q.2)
    rw [e]
    exact measurable_const

/-- The image of the Lebesgue measure of the punctured ball under taking directions. -/
def directionMeasure : Measure (specialUnitaryGroup (Fin 2) ℂ) :=
  Measure.map direction (volume.restrict puncturedBall)

/-- The direction measure is invariant under left multiplication. -/
theorem isMulLeftInvariant_directionMeasure [ContinuousMul (specialUnitaryGroup (Fin 2) ℂ)] :
    (directionMeasure : Measure (specialUnitaryGroup (Fin 2) ℂ)).IsMulLeftInvariant := by
  refine ⟨fun A => ?_⟩
  have hL : Measurable (rowLeftMul A) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [directionMeasure, Measure.map_map (measurable_const_mul A) measurable_direction]
  have hpre : rowLeftMul A ⁻¹' puncturedBall = puncturedBall := by
    ext q
    simp [puncturedBall, lengthSq_rowLeftMul]
  calc Measure.map ((A * ·) ∘ direction) (volume.restrict puncturedBall)
      = Measure.map (direction ∘ rowLeftMul A) (volume.restrict puncturedBall) := by
        refine Measure.map_congr ?_
        filter_upwards [ae_restrict_mem measurableSet_puncturedBall] with q hq
        exact (direction_rowLeftMul A hq.2).symm
    _ = Measure.map direction (volume.restrict puncturedBall) := by
        rw [← Measure.map_map measurable_direction hL]
        congr 1
        conv_lhs => arg 2; rw [← hpre]
        rw [← Measure.restrict_map hL measurableSet_puncturedBall, map_rowLeftMul]

/-- The chart of the ball by a length and the coordinates of an exponential. -/
def coneChart (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  z 0 • firstRow (exp (ofCoordCLM su2Basis (Fin.tail z)))

/-- The Jacobian of the chart at the length one over the coordinates `w`. -/
def coneJacobian (w : Fin 3 → ℝ) : ℝ :=
  |(fderiv ℝ coneChart (Fin.cons 1 w)).det|

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    in
/-- The chart of the ball is smooth. -/
theorem contDiff_coneChart : ContDiff ℝ ∞ coneChart := by
  have ht : ContDiff ℝ ∞ fun z : Fin 4 → ℝ => Fin.tail z :=
    contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ
  exact (contDiff_apply ℝ ℝ 0).smul
    (firstRow.toContinuousLinearMap.contDiff.comp ((contDiff_exp_ofCoord su2Basis).comp ht))

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    in
/-- The Jacobian of the chart scales with the cube of the length. -/
theorem abs_det_fderiv_coneChart {t : ℝ} (ht : t ≠ 0) (w : Fin 3 → ℝ) :
    |(fderiv ℝ coneChart (Fin.cons t w)).det| = |t| ^ 3 * coneJacobian w := by
  let e : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := LinearMap.toContinuousLinearMap
    (Matrix.toLin' (Matrix.diagonal ![t, 1, 1, 1]))
  have he : ∀ z, e z = ![t * z 0, z 1, z 2, z 3] := fun z => by
    ext i
    fin_cases i <;> simp [e, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hcomp : coneChart ∘ e = fun z => t • coneChart z := by
    funext z
    simp only [Function.comp_apply, coneChart, he, smul_smul]
    congr 3
  have hd : ∀ z, HasFDerivAt coneChart (fderiv ℝ coneChart z) z := fun z =>
    ((contDiff_coneChart.differentiable (by simp)) z).hasFDerivAt
  have hz : e (Fin.cons 1 w) = Fin.cons t w := by
    rw [he]
    ext i
    fin_cases i <;> simp <;> rfl
  have h1 : HasFDerivAt (coneChart ∘ e)
      ((fderiv ℝ coneChart (e (Fin.cons 1 w))).comp e) (Fin.cons 1 w) :=
    (hd _).comp _ e.hasFDerivAt
  rw [hcomp, hz] at h1
  have h2 := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) => |L.det|)
    (h1.unique ((hd (Fin.cons 1 w)).const_smul t))
  have hde : e.det = t := by
    show LinearMap.det (Matrix.toLin' (Matrix.diagonal ![t, 1, 1, 1])) = t
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  have hm : ((fderiv ℝ coneChart (Fin.cons t w)).comp e).det =
      (fderiv ℝ coneChart (Fin.cons t w)).det * t := by
    rw [← hde]
    exact LinearMap.det_comp _ _
  have hs : (t • fderiv ℝ coneChart (Fin.cons 1 w)).det =
      t ^ 4 * (fderiv ℝ coneChart (Fin.cons 1 w)).det := by
    show LinearMap.det (t • (fderiv ℝ coneChart (Fin.cons 1 w) : (Fin 4 → ℝ) →ₗ[ℝ] _)) = _
    rw [LinearMap.det_smul, Module.finrank_fin_fun]
  simp only [hm, hs, abs_mul, abs_pow] at h2
  apply mul_right_cancel₀ (abs_ne_zero.2 ht)
  rw [h2, coneJacobian]
  ring

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    in
/-- The Jacobian of the chart is continuous. -/
theorem continuous_coneJacobian : Continuous coneJacobian :=
  continuous_abs.comp (ContinuousLinearMap.continuous_det.comp
    ((contDiff_coneChart.continuous_fderiv (by simp)).comp
      (continuous_const.finCons continuous_id)))

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    in
/-- The Jacobian of the chart at the identity is `2 ^ (-3/2)`. -/
theorem coneJacobian_zero : coneJacobian 0 = 1 / (2 * √2) := by
  have hexp : HasFDerivAt (fun w => exp (ofCoordCLM su2Basis w)) (ofCoordCLM su2Basis)
      (Fin.tail (Fin.cons (1 : ℝ) (0 : Fin 3 → ℝ) : Fin 4 → ℝ)) := by
    rw [Fin.tail_cons]
    have h := (show HasFDerivAt (exp : (Matrix (Fin 2) (Fin 2) ℂ) → (Matrix (Fin 2) (Fin 2) ℂ)) (1
        : (Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] (Matrix (Fin 2) (Fin 2) ℂ)) (ofCoordCLM su2Basis 0) by
      rw [map_zero]; exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt).comp
      (0 : Fin 3 → ℝ) (ofCoordCLM su2Basis).hasFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun w => rfl)
  let T : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap (LinearMap.funLeft ℝ ℝ Fin.succ)
  let R : (Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] (Fin 4 → ℝ) := firstRow.toContinuousLinearMap
  have h1 : HasFDerivAt coneChart
      ((1 : ℝ) • R.comp ((ofCoordCLM su2Basis).comp T) +
        (ContinuousLinearMap.proj (0 : Fin 4)).smulRight
          (R (exp (ofCoordCLM su2Basis (Fin.tail (Fin.cons (1 : ℝ) (0 : Fin 3 → ℝ) : Fin 4 → ℝ))))))
      (Fin.cons (1 : ℝ) (0 : Fin 3 → ℝ) : Fin 4 → ℝ) :=
    (hasFDerivAt_apply (0 : Fin 4) _).smul
      (R.hasFDerivAt.comp _ (hexp.comp _ T.hasFDerivAt))
  rw [coneJacobian, h1.fderiv]
  set D := (1 : ℝ) • R.comp ((ofCoordCLM su2Basis).comp T) +
    (ContinuousLinearMap.proj (0 : Fin 4)).smulRight
      (R (exp (ofCoordCLM su2Basis (Fin.tail (Fin.cons (1 : ℝ) (0 : Fin 3 → ℝ) : Fin 4 → ℝ)))))
          with hD
  have hdiag : (D : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      Matrix.toLin' (Matrix.diagonal ![1, 1 / √2, 1 / √2, 1 / √2]) := by
    refine LinearMap.ext fun z => ?_
    rw [Matrix.toLin'_apply]
    ext i
    rw [Matrix.mulVec_diagonal]
    simp only [hD, Fin.tail_cons, map_zero, exp_zero]
    have hinv : (√2)⁻¹ = 2⁻¹ * √2 := by
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    fin_cases i <;>
      simp [R, T, firstRow, ofCoordCLM_su2Basis, SU2Rep.su2Mat, LinearMap.funLeft_apply,
        div_eq_inv_mul, hinv]
  show |LinearMap.det (D : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))| = _
  rw [hdiag, LinearMap.det_toLin', Matrix.det_diagonal]
  simp [Fin.prod_univ_four]
  rw [abs_of_pos (by positivity)]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The direction measure of the image of a set of coordinates is a quarter of the integral of
the Jacobian. -/
theorem directionMeasure_image {ec : (Fin 3 → ℝ) → (specialUnitaryGroup (Fin 2) ℂ)}
    (hec : ∀ w, (ec w : (Matrix (Fin 2) (Fin 2) ℂ)) = exp (ofCoordCLM su2Basis w)) {W : Set (Fin 3
        → ℝ)}
    (hW : MeasurableSet W) (hWi : MeasurableSet (ec '' W)) (hinj : Set.InjOn ec W) :
    directionMeasure (ec '' W) =
      ENNReal.ofReal (1 / 4) * ∫⁻ w in W, ENNReal.ofReal (coneJacobian w) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have he : ∀ p : ℝ × (Fin 3 → ℝ), e p = Fin.cons p.1 p.2 := fun p => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  set S : Set (Fin 4 → ℝ) := e '' (Set.Ioo (0 : ℝ) 1 ×ˢ W) with hS
  have hSm : MeasurableSet S := e.measurableEmbedding.measurableSet_image.2
    (measurableSet_Ioo.prod hW)
  have hmemS : ∀ z ∈ S, 0 < z 0 ∧ z 0 < 1 ∧ Fin.tail z ∈ W := by
    rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    rw [he]
    exact ⟨ht.1, ht.2, by rwa [Fin.tail_cons]⟩
  have hval : ∀ z, coneChart z = z 0 • firstRow (ec (Fin.tail z) : (Matrix (Fin 2) (Fin 2) ℂ)) :=
      fun z => by
    rw [coneChart, hec]
  have himage : coneChart '' S = direction ⁻¹' (ec '' W) ∩ puncturedBall := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h0, h1, hw⟩ := hmemS z hz
      have hl : lengthSq (coneChart z) = z 0 ^ 2 := by
        rw [hval, lengthSq_smul, lengthSq_firstRow, mul_one]
      refine ⟨?_, ?_, ?_⟩
      · show direction (coneChart z) ∈ ec '' W
        rw [hval, direction_smul_firstRow h0]
        exact ⟨_, hw, rfl⟩
      · rw [hl]; nlinarith
      · rw [hl]; positivity
    · rintro ⟨⟨w, hw, hwq⟩, hq1, hq0⟩
      have hpos : 0 < √(lengthSq q) := Real.sqrt_pos.2
        (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hq0))
      refine ⟨Fin.cons √(lengthSq q) w, ⟨(√(lengthSq q), w), ⟨⟨hpos, ?_⟩, hw⟩, he _⟩, ?_⟩
      · exact (Real.sqrt_lt' one_pos).2 (by simpa using hq1)
      · rw [hval, Fin.cons_zero, Fin.tail_cons, hwq, sqrt_smul_firstRow_direction hq0]
  have hinjS : Set.InjOn coneChart S := by
    intro z hz z' hz' h
    obtain ⟨h0, -, hw⟩ := hmemS z hz
    obtain ⟨h0', -, hw'⟩ := hmemS z' hz'
    rw [hval, hval] at h
    have hl := congrArg lengthSq h
    rw [lengthSq_smul, lengthSq_smul, lengthSq_firstRow, lengthSq_firstRow, mul_one, mul_one] at hl
    have ht : z 0 = z' 0 := (pow_left_inj₀ h0.le h0'.le two_ne_zero).1 hl
    have hA : ec (Fin.tail z) = ec (Fin.tail z') := by
      rw [← direction_smul_firstRow h0 (ec (Fin.tail z)), h, direction_smul_firstRow h0']
    rw [← Fin.cons_self_tail z, ← Fin.cons_self_tail z', ht, hinj hw hw' hA]
  have hdiff : ∀ z ∈ S, HasFDerivWithinAt coneChart (fderiv ℝ coneChart z) S z := fun z _ =>
    ((contDiff_coneChart.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt
  rw [directionMeasure, Measure.map_apply measurable_direction hWi,
    Measure.restrict_apply (measurable_direction hWi), ← himage]
  have hint := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hSm hdiff hinjS
    (fun _ => 1)
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] at hint
  rw [hint, hS, ← hmp.setLIntegral_comp_emb e.measurableEmbedding _
    (Set.Ioo (0 : ℝ) 1 ×ˢ W), ← Measure.prod_restrict]
  have hcube : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ 3) = ENNReal.ofReal (1 / 4) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow]
      norm_num
    · exact ((continuous_pow 3).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact pow_nonneg ht.1.le 3
  rw [← hcube, ← lintegral_prod_mul (continuous_pow 3).measurable.ennreal_ofReal.aemeasurable
    continuous_coneJacobian.measurable.ennreal_ofReal.aemeasurable]
  refine lintegral_congr_ae ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hW)] with p hp
  rw [he, abs_det_fderiv_coneChart hp.1.1.ne', abs_of_pos hp.1.1,
    ENNReal.ofReal_mul (pow_nonneg hp.1.1.le 3)]

/-- **The density of the Haar probability measure of `SU(2)` at the identity**, in exponential
coordinates orthonormal for `-tr (X Y)`: it is `1 / (4 √2 π²)`. -/
theorem coordChartConst_su2 [IsTopologicalGroup (specialUnitaryGroup (Fin 2) ℂ)] [CompactSpace
    (specialUnitaryGroup (Fin 2) ℂ)]
    [SecondCountableTopology (specialUnitaryGroup (Fin 2) ℂ)] (μ : Measure
        (specialUnitaryGroup (Fin 2) ℂ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {ec : (Fin 3 → ℝ) → (specialUnitaryGroup (Fin 2) ℂ)} (hec : ∀ w, (ec w :
        (Matrix (Fin 2) (Fin 2) ℂ)) = exp (ofCoordCLM su2Basis w))
    {U₀ : Set (Fin 3 → ℝ)} (hU : IsOpen U₀) (h0 : (0 : Fin 3 → ℝ) ∈ U₀)
    (hinj : Set.InjOn ec U₀) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hμ : μ.restrict (ec '' U₀) = c • Measure.map ec ((volume.restrict U₀).withDensity
      fun w => ENNReal.ofReal (coordDensity su2Basis w))) :
    c = ENNReal.ofReal (1 / (4 * √2 * Real.pi ^ 2)) := by
  have hcont : Continuous ec := by
    refine continuous_induced_rng.2 ?_
    exact (contDiff_exp_ofCoord su2Basis).continuous.congr fun w => (hec w).symm
  have : (directionMeasure : Measure (specialUnitaryGroup (Fin 2) ℂ)).IsMulLeftInvariant :=
      isMulLeftInvariant_directionMeasure
  have hfin : IsFiniteMeasure (directionMeasure : Measure (specialUnitaryGroup (Fin 2) ℂ)) := by
    refine ⟨?_⟩
    rw [directionMeasure, Measure.map_apply measurable_direction MeasurableSet.univ]
    simp [volume_puncturedBall]
  have hsmul : (directionMeasure : Measure (specialUnitaryGroup (Fin 2) ℂ)) = ENNReal.ofReal
      (Real.pi ^ 2 / 2) • μ := by
    have h := Measure.isMulLeftInvariant_eq_smul (directionMeasure : Measure
        (specialUnitaryGroup (Fin 2) ℂ)) μ
    have huniv := congrArg (fun m : Measure (specialUnitaryGroup (Fin 2) ℂ) => m Set.univ) h
    simp only [Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
    have hu : (directionMeasure : Measure (specialUnitaryGroup (Fin 2) ℂ)) Set.univ =
        ENNReal.ofReal (Real.pi ^ 2 / 2) := by
      rw [directionMeasure, Measure.map_apply measurable_direction MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply_univ, volume_puncturedBall]
    rw [← hu, huniv]
    exact h
  have key : ∀ W : Set (Fin 3 → ℝ), IsOpen W → W ⊆ U₀ → MeasurableSet (ec '' W) →
      ENNReal.ofReal (Real.pi ^ 2 / 2) * (c * ∫⁻ w in W, ENNReal.ofReal (coordDensity su2Basis w)) =
        ENNReal.ofReal (1 / 4) * ∫⁻ w in W, ENNReal.ofReal (coneJacobian w) := by
    intro W hW hWU hWm
    rw [← directionMeasure_image hec hW.measurableSet hWm (hinj.mono hWU), hsmul,
      Measure.smul_apply, smul_eq_mul]
    congr 1
    have h := congrArg (fun m : Measure (specialUnitaryGroup (Fin 2) ℂ) => m (ec '' W)) hμ
    simp only [Measure.restrict_apply hWm, Set.inter_eq_left.2 (Set.image_mono hWU),
      Measure.smul_apply, smul_eq_mul, Measure.map_apply hcont.measurable hWm,
      withDensity_apply _ (hcont.measurable hWm),
      Measure.restrict_restrict (hcont.measurable hWm)] at h
    rw [h]
    congr 2
    congr 1
    ext w
    refine ⟨fun hw => ⟨⟨w, hw, rfl⟩, hWU hw⟩, fun ⟨⟨w', hw', e⟩, hwU⟩ => ?_⟩
    exact hinj (hWU hw') hwU e ▸ hw'
  obtain ⟨k, rfl⟩ : ∃ k : ℝ, c = ENNReal.ofReal k := ⟨c.toReal, (ENNReal.ofReal_toReal hc).symm⟩
  set a : ℝ := Real.pi ^ 2 / 2 * max k 0 with ha
  have hmain : a = 1 / 4 * coneJacobian 0 := by
    by_contra hne
    let gap : (Fin 3 → ℝ) → ℝ := fun w => a * coordDensity su2Basis w - 1 / 4 * coneJacobian w
    have hg : Continuous gap := (continuous_const.mul (continuous_coordDensity su2Basis)).sub
      (continuous_const.mul continuous_coneJacobian)
    have hg0 : gap 0 ≠ 0 := by simpa [gap, coordDensity_zero, sub_eq_zero] using hne
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1
      ((hU.inter (isOpen_ne_fun hg continuous_const)).inter
        (Metric.isOpen_ball (x := (0 : Fin 3 → ℝ)) (ε := 1))) 0 ⟨⟨h0, hg0⟩, by simp⟩
    set W := Metric.ball (0 : Fin 3 → ℝ) (r / 2) with hW
    have hsub : Metric.closedBall (0 : Fin 3 → ℝ) (r / 2) ⊆ U₀ ∩ {w | gap w ≠ 0} := fun w hw =>
      (hrsub (Metric.closedBall_subset_ball (by linarith) hw)).1
    have hWU : W ⊆ U₀ := fun w hw => (hsub (Metric.ball_subset_closedBall hw)).1
    have hWm : MeasurableSet (ec '' W) := by
      exact (Metric.isOpen_ball.measurableSet.image_of_continuousOn_injOn hcont.continuousOn
        (hinj.mono hWU))
    have hk := key W Metric.isOpen_ball hWU hWm
    have hbd : ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f → IntegrableOn f W := fun f hf =>
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        Metric.ball_subset_closedBall
    rw [← ofReal_integral_eq_lintegral_ofReal (hbd _ (continuous_coordDensity su2Basis))
      (.of_forall fun w => coordDensity_nonneg _ _),
      ← ofReal_integral_eq_lintegral_ofReal (hbd _ continuous_coneJacobian)
      (.of_forall fun w => abs_nonneg _), ← mul_assoc,
      show ENNReal.ofReal k = ENNReal.ofReal (max k 0) by simp,
      ← ENNReal.ofReal_mul (by positivity), ← ha,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)] at hk
    have h2 := congrArg ENNReal.toReal hk
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg fun w =>
        coordDensity_nonneg _ _)),
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (integral_nonneg (f := coneJacobian)
        fun w => abs_nonneg _)),
      ← integral_const_mul, ← integral_const_mul, ← sub_eq_zero,
      ← integral_sub ((hbd _ (continuous_coordDensity su2Basis)).const_mul _)
        ((hbd _ continuous_coneJacobian).const_mul _)] at h2
    have hball : (W : Set (Fin 3 → ℝ)).Nonempty := ⟨0, Metric.mem_ball_self (by linarith)⟩
    have hvol : volume W ≠ 0 := (Metric.isOpen_ball.measure_pos _ hball).ne'
    have hpre : IsPreconnected W := (convex_ball _ _).isPreconnected
    have hsign : (∀ w ∈ W, 0 < gap w) ∨ (∀ w ∈ W, 0 < -gap w) := by
      by_contra! hboth
      obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := hboth
      obtain ⟨w, hw, hw0⟩ := hpre.intermediate_value hu hv hg.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (gap u) (gap v) from ⟨hu', neg_nonpos.1 hv'⟩)
      exact (hsub (Metric.ball_subset_closedBall hw)).2 hw0
    rcases hsign with hs | hs
    · have := (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun w hw => (hs w hw).le)
        (hbd _ hg)).2 (lt_of_lt_of_le (pos_iff_ne_zero.2 hvol)
          (measure_mono fun w hw => ⟨(hs w hw).ne', hw⟩))
      exact absurd h2 this.ne'
    · have := (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun w hw => (hs w hw).le)
        (hbd _ hg.neg)).2 (lt_of_lt_of_le (pos_iff_ne_zero.2 hvol)
          (measure_mono fun w hw => ⟨(hs w hw).ne', hw⟩))
      rw [integral_neg] at this
      linarith
  rw [ha, coneJacobian_zero] at hmain
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hkval : max k 0 = 1 / (4 * √2 * Real.pi ^ 2) := by
    field_simp at hmain ⊢
    linarith
  rw [← hkval]
  simp

end WittenVolume
