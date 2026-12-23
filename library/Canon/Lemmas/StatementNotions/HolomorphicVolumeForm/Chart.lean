import Canon.Lemmas.Geometry.Conifold.HolomorphicVolume
import Canon.Lemmas.Geometry.Conifold.TangentVelocity
import Canon.Lemmas.Geometry.Conifold.LineModel

/-!
# Holomorphic charts of the resolved conifold

For vectors `e, e'` of `ℂ²` with determinant one the point `(z, s, t)` of `ℂ³` is sent to the line
of `e + z e'` with the two vectors `s (e + z e')` and `t (e + z e')` in it.  The chart is complex
linear to first order, reaches every tangent vector, and pulls the standard holomorphic volume form
back to the determinant.
-/

open ConifoldTransition Filter Topology
open scoped Matrix ContDiff

noncomputable section

namespace StatementNotions.HolomorphicVolumeForm

/-- The vector `e + z e'`. -/
def lineVector (e e' : Fin 2 → ℂ) (z : ℂ) (i : Fin 2) : ℂ :=
  e i + z * e' i

/-- The chart `(z, s, t)` of the resolved conifold around the line of `e`. -/
def chart (e e' : Fin 2 → ℂ) (y : Fin 3 → ℂ) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (columnLine fun i _ => lineVector e e' (y 0) i, fun i j => lineVector e e' (y 0) i * ![y 1, y 2] j)

variable {e e' : Fin 2 → ℂ}

theorem lineVector_ne_zero (h : e 0 * e' 1 - e 1 * e' 0 = 1) (z : ℂ) : lineVector e e' z ≠ 0 := by
  intro h0
  have h1 := congrFun h0 0
  have h2 := congrFun h0 1
  simp only [lineVector, Pi.zero_apply] at h1 h2
  exact one_ne_zero (h.symm.trans (by linear_combination e' 1 * h1 - e' 0 * h2))

/-- The sum of squares in the formula for the line is positive. -/
theorem sum_normSq_pos {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    0 < ∑ i : Fin 2, ∑ _j : Fin 2, Complex.normSq (v i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ i, ?_⟩
  simpa using Complex.normSq_pos.2 hi

/-- The line of a nonzero vector is a unit vector whose projection fixes the vector. -/
theorem columnLine_spec {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    (columnLine fun i _ => v i) ⬝ᵥ (columnLine fun i _ => v i) = 1 ∧
      lineProjection (columnLine fun i _ => v i) *ᵥ v = v :=
  (mem_resolvedConifold_column_iff _ v).1
    (columnLine_mem (W := fun i _ => v i) (by ring) (sum_normSq_pos hv).ne')

/-- The chart takes values in the resolved conifold. -/
theorem chart_mem (h : e 0 * e' 1 - e 1 * e' 0 = 1) (y : Fin 3 → ℂ) :
    chart e e' y ∈ resolvedConifold := by
  obtain ⟨h1, h2⟩ := columnLine_spec (lineVector_ne_zero h (y 0))
  refine ⟨h1, Matrix.ext fun i j => ?_⟩
  have := congrFun h2 i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
  simp only [chart, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
  linear_combination ![y 1, y 2] j * this

/-- The chart is smooth. -/
theorem contDiff_chart (h : e 0 * e' 1 - e 1 * e' 0 = 1) : ContDiff ℝ ∞ (chart e e') := by
  have hl : ∀ i, ContDiff ℝ ∞ fun y : Fin 3 → ℂ => lineVector e e' (y 0) i := fun i => by
    unfold lineVector
    fun_prop
  have hn : ∀ i, ContDiff ℝ ∞ fun y : Fin 3 → ℂ => Complex.normSq (lineVector e e' (y 0) i) :=
    fun i => by
      simp only [Complex.normSq_apply]
      exact ((Complex.reCLM.contDiff.comp (hl i)).mul (Complex.reCLM.contDiff.comp (hl i))).add
        ((Complex.imCLM.contDiff.comp (hl i)).mul (Complex.imCLM.contDiff.comp (hl i)))
  have hT : ContDiff ℝ ∞ fun y : Fin 3 → ℂ =>
      ∑ i : Fin 2, ∑ _j : Fin 2, Complex.normSq (lineVector e e' (y 0) i) := by fun_prop
  have hT0 : ∀ y : Fin 3 → ℂ,
      ∑ i : Fin 2, ∑ _j : Fin 2, Complex.normSq (lineVector e e' (y 0) i) ≠ 0 := fun y =>
    (sum_normSq_pos (lineVector_ne_zero h (y 0))).ne'
  have hc : ContDiff ℝ ∞ fun y : Fin 3 → ℂ =>
      ∑ _j : Fin 2, lineVector e e' (y 0) 1 * (starRingEnd ℂ) (lineVector e e' (y 0) 0) :=
    ContDiff.sum fun j _ => (hl 1).mul (Complex.conjCLE.contDiff.comp (hl 0))
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (contDiff_pi.2 fun i => contDiff_pi.2 fun j =>
    (hl i).mul ?_)
  · fin_cases i
    · exact ((contDiff_const.mul (Complex.reCLM.contDiff.comp hc)).div hT hT0)
    · exact ((contDiff_const.mul (Complex.imCLM.contDiff.comp hc)).div hT hT0)
    · exact ((ContDiff.sum fun j _ => hn 0).sub (ContDiff.sum fun j _ => hn 1)).div hT hT0
  · fin_cases j
    · exact contDiff_apply ℝ ℂ (1 : Fin 3)
    · exact contDiff_apply ℝ ℂ (2 : Fin 3)

/-- The matrix part of the differential of the chart. -/
theorem fderiv_chart_snd (h : e 0 * e' 1 - e 1 * e' 0 = 1) (y w : Fin 3 → ℂ) (i j : Fin 2) :
    (fderiv ℝ (chart e e') y w).2 i j =
      w 0 * e' i * ![y 1, y 2] j + lineVector e e' (y 0) i * ![w 1, w 2] j := by
  have hd := ((contDiff_chart h).differentiable (by simp) y).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
    (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0
      (hd.comp_hasDerivAt_of_eq 0 hc (by simp))) i) j
  have hy := fun k => hasDerivAt_pi.1 hc k
  have h2 : HasDerivAt (fun t : ℝ => lineVector e e' ((y + t • w) 0) i * ![(y + t • w) 1, (y + t • w) 2] j)
      (w 0 * e' i * ![y 1, y 2] j + lineVector e e' (y 0) i * ![w 1, w 2] j) 0 := by
    have := (((hy 0).mul_const (e' i)).const_add (e i)).fun_mul
      (c := fun t : ℝ => e i + (y + t • w) 0 * e' i) (d := fun t : ℝ => (y + t • w) (![1, 2] j)) (hy (![1, 2] j))
    fin_cases j <;> simpa [lineVector] using this
  exact h1.unique h2

/-- The line of the chart depends on the first coordinate alone. -/
theorem fderiv_chart_fst_congr (h : e 0 * e' 1 - e 1 * e' 0 = 1) {y y' w w' : Fin 3 → ℂ}
    (hy : y 0 = y' 0) (hw : w 0 = w' 0) :
    (fderiv ℝ (chart e e') y w).1 = (fderiv ℝ (chart e e') y' w').1 := by
  have hd : ∀ y w : Fin 3 → ℂ, HasDerivAt (fun t : ℝ => (chart e e' (y + t • w)).1)
      (fderiv ℝ (chart e e') y w).1 0 := fun y w => by
    have hc : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    exact (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0
      (((contDiff_chart h).differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc
        (by simp))
  refine (hd y w).unique ((hd y' w').congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  simp only [chart, Pi.add_apply, Pi.smul_apply, hy, hw]

/-- The differential of the chart moves the line: the projection turns by the part of `w₀ e'` out
of the line. -/
theorem lineProjectionDeriv_fderiv_chart (h : e 0 * e' 1 - e 1 * e' 0 = 1) (y w : Fin 3 → ℂ) :
    lineProjectionDeriv (fderiv ℝ (chart e e') y w).1 *ᵥ lineVector e e' (y 0) =
      w 0 • (e' - lineProjection (chart e e' y).1 *ᵥ e') := by
  -- the chart with both columns equal to the vector of the line
  have hm := (fderiv_mem_resolvedConifoldTangent
    ((contDiff_chart h).differentiable (by simp) ![y 0, 1, 1])
    (Eventually.of_forall fun y => chart_mem h y) ![w 0, 0, 0]).2.2
  rw [fderiv_chart_fst_congr h (y := ![y 0, 1, 1]) (y' := y) (w := ![w 0, 0, 0]) (w' := w) rfl rfl]
    at hm
  funext i
  have := congrFun (congrFun hm i) 0
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    fderiv_chart_snd h] at this
  simp [chart] at this
  simp [chart, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination this

/-- The projection of a unit vector has its values in the line of any vector that it fixes. -/
theorem exists_mulVec_eq_smul {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {l : Fin 2 → ℂ} (hl : l ≠ 0)
    (hPl : lineProjection n *ᵥ l = l) (a : Fin 2 → ℂ) : ∃ c : ℂ, lineProjection n *ᵥ a = c • l := by
  obtain ⟨f, α, -, hP⟩ := exists_lineProjection_eq hn
  have hv : ∀ (b : Fin 2 → ℂ) i, (lineProjection n *ᵥ b) i = (α 0 * b 0 + α 1 * b 1) * f i :=
    fun b i => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP]
      ring
  have h0 : α 0 * l 0 + α 1 * l 1 ≠ 0 := fun h => hl (funext fun i => by
    rw [← hPl, hv, h, zero_mul]
    rfl)
  refine ⟨(α 0 * a 0 + α 1 * a 1) / (α 0 * l 0 + α 1 * l 1), funext fun i => ?_⟩
  have := congrFun hPl i
  rw [hv] at this
  rw [hv, Pi.smul_apply, smul_eq_mul, ← this]
  field_simp

/-- **The standard holomorphic volume form in the chart** is the determinant. -/
theorem holomorphicVolume_fderiv_chart (h : e 0 * e' 1 - e 1 * e' 0 = 1) (y : Fin 3 → ℂ)
    (w : Fin 3 → Fin 3 → ℂ) :
    holomorphicVolume (chart e e' y) (fun i => fderiv ℝ (chart e e') y (w i)) =
      Matrix.det (Matrix.of w) := by
  obtain ⟨hn, hl⟩ := columnLine_spec (lineVector_ne_zero h (y 0))
  obtain ⟨c, hc⟩ := exists_mulVec_eq_smul hn (lineVector_ne_zero h (y 0)) hl e'
  change lineProjection (chart e e' y).1 *ᵥ lineVector e e' (y 0) = _ at hl
  change lineProjection (chart e e' y).1 *ᵥ e' = _ at hc
  have hcol : ∀ (k : Fin 3) (j : Fin 2), (lineProjection (chart e e' y).1 *ᵥ fun i =>
      (fderiv ℝ (chart e e') y (w k)).2 i j) =
        (w k 0 * ![y 1, y 2] j * c + ![w k 1, w k 2] j) • lineVector e e' (y 0) := fun k j => by
    have : (fun i => (fderiv ℝ (chart e e') y (w k)).2 i j) =
        (w k 0 * ![y 1, y 2] j) • e' + ![w k 1, w k 2] j • lineVector e e' (y 0) :=
      funext fun i => by
        rw [fderiv_chart_snd h, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
    rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hl, hc, smul_smul, add_smul]
  have hdet : lineVector e e' (y 0) 0 * e' 1 - lineVector e e' (y 0) 1 * e' 0 = 1 := by
    simp only [lineVector]
    linear_combination h
  have hmid : ∀ k, lineVector e e' (y 0) ⬝ᵥ ((!![0, 1; -1, 0] *
      lineProjectionDeriv (fderiv ℝ (chart e e') y (w k)).1) *ᵥ lineVector e e' (y 0)) = w k 0 :=
    fun k => by
      rw [← Matrix.mulVec_mulVec, lineProjectionDeriv_fderiv_chart h, hc]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination w k 0 * hdet
  have hterm : ∀ σ : Equiv.Perm (Fin 3),
      ((lineProjection (chart e e' y).1 *ᵥ fun i => (fderiv ℝ (chart e e') y (w (σ 1))).2 i 0) ⬝ᵥ
        ((!![0, 1; -1, 0] * lineProjectionDeriv (fderiv ℝ (chart e e') y (w (σ 0))).1) *ᵥ
          (lineProjection (chart e e' y).1 *ᵥ fun i =>
            (fderiv ℝ (chart e e') y (w (σ 2))).2 i 1))) =
      w (σ 0) 0 * (w (σ 1) 0 * y 1 * c + w (σ 1) 1) * (w (σ 2) 0 * y 2 * c + w (σ 2) 2) :=
    fun σ => by
      rw [hcol, hcol, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hmid]
      simp
      ring
  rw [holomorphicVolume, Finset.sum_congr rfl fun σ _ => by rw [hterm σ],
    sum_perm_fin_three (fun i j k => w i 0 * (w j 0 * y 1 * c + w j 1) *
      (w k 0 * y 2 * c + w k 2)), Matrix.det_fin_three]
  simp
  ring

/-- A motion of the line is determined by how it turns one nonzero vector. -/
theorem eq_of_lineProjectionDeriv_mulVec {a b : Fin 3 → ℝ} {l : Fin 2 → ℂ} (hl : l ≠ 0)
    (h : lineProjectionDeriv a *ᵥ l = lineProjectionDeriv b *ᵥ l) : a = b := by
  have hsub : lineProjectionDeriv (a - b) *ᵥ l = 0 := by
    rw [← sub_eq_zero.2 h, ← Matrix.sub_mulVec]
    congr 1
    ext i k
    fin_cases i <;> fin_cases k <;> simp [lineProjectionDeriv] <;> ring
  have hsq : lineProjectionDeriv (a - b) * lineProjectionDeriv (a - b) =
      ((((a - b) ⬝ᵥ (a - b) : ℝ) : ℂ) / 4) • 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [lineProjectionDeriv, dotProduct, Fin.sum_univ_three, Matrix.mul_apply] <;>
      apply Complex.ext <;> simp <;> ring
  have h1 : ((((a - b) ⬝ᵥ (a - b) : ℝ) : ℂ) / 4) • l = 0 := by
    rw [← Matrix.one_mulVec l, ← Matrix.smul_mulVec, ← hsq, ← Matrix.mulVec_mulVec, hsub,
      Matrix.mulVec_zero]
  have h2 : (a - b) ⬝ᵥ (a - b) = 0 := by
    exact_mod_cast (div_eq_zero_iff.1 ((smul_eq_zero.1 h1).resolve_right hl)).resolve_right
      (by norm_num)
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h2)

/-- The differential of the chart takes tangent vectors as values. -/
theorem fderiv_chart_mem (h : e 0 * e' 1 - e 1 * e' 0 = 1) (y w : Fin 3 → ℂ) :
    fderiv ℝ (chart e e') y w ∈ resolvedConifoldTangent (chart e e' y) :=
  fderiv_mem_resolvedConifoldTangent ((contDiff_chart h).differentiable (by simp) y)
    (Eventually.of_forall fun y => chart_mem h y) w

/-- **The chart is holomorphic**: its differential is complex linear. -/
theorem fderiv_chart_I_smul (h : e 0 * e' 1 - e 1 * e' 0 = 1) (y w : Fin 3 → ℂ) :
    fderiv ℝ (chart e e') y (Complex.I • w) =
      complexStructure (chart e e' y) (fderiv ℝ (chart e e') y w) := by
  obtain ⟨-, hl⟩ := columnLine_spec (lineVector_ne_zero h (y 0))
  change lineProjection (chart e e' y).1 *ᵥ lineVector e e' (y 0) = _ at hl
  refine Prod.ext (eq_of_lineProjectionDeriv_mulVec (lineVector_ne_zero h (y 0)) ?_)
    (funext fun i => funext fun j => ?_)
  · rw [lineProjectionDeriv_fderiv_chart h]
    simp only [complexStructure]
    rw [lineProjectionDeriv_cross (fderiv_chart_mem h y w).2.1, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hl, Matrix.one_mulVec,
      two_smul, add_sub_cancel_right, lineProjectionDeriv_fderiv_chart h, smul_smul,
      Pi.smul_apply, smul_eq_mul]
  · rw [fderiv_chart_snd h]
    simp only [complexStructure, Pi.smul_apply, smul_eq_mul]
    rw [fderiv_chart_snd h]
    fin_cases j <;> simp <;> ring

/-- **The chart reaches every tangent vector.** -/
theorem exists_fderiv_chart_eq (h : e 0 * e' 1 - e 1 * e' 0 = 1) (y : Fin 3 → ℂ)
    {v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hv : v ∈ resolvedConifoldTangent (chart e e' y)) :
    ∃ w, fderiv ℝ (chart e e') y w = v := by
  have hl0 := lineVector_ne_zero h (y 0)
  obtain ⟨hn, hl⟩ := columnLine_spec hl0
  change (chart e e' y).1 ⬝ᵥ (chart e e' y).1 = 1 at hn
  change lineProjection (chart e e' y).1 *ᵥ lineVector e e' (y 0) = _ at hl
  obtain ⟨c, hc⟩ := exists_mulVec_eq_smul hn hl0 hl e'
  have hdet : lineVector e e' (y 0) 0 * e' 1 - lineVector e e' (y 0) 1 * e' 0 = 1 := by
    simp only [lineVector]
    linear_combination h
  have hcol : ∀ j, ∃ a : ℂ, (lineProjection (chart e e' y).1 *ᵥ fun i => v.2 i j) =
      a • lineVector e e' (y 0) := fun j => exists_mulVec_eq_smul hn hl0 hl _
  choose a ha using hcol
  -- the velocity of the line has no part in the line
  obtain ⟨d, hd⟩ : ∃ d, d = lineProjectionDeriv v.1 *ᵥ lineVector e e' (y 0) := ⟨_, rfl⟩
  have hPd : lineProjection (chart e e' y).1 *ᵥ d = 0 := by
    have hu := hv.2.1
    simp only [dotProduct, Fin.sum_univ_three] at hu
    have hP : lineProjectionDeriv v.1 * lineProjection (chart e e' y).1 +
        lineProjection (chart e e' y).1 * lineProjectionDeriv v.1 = lineProjectionDeriv v.1 := by
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [lineProjectionDeriv, lineProjection] <;>
        apply Complex.ext <;> simp <;>
        first | ring1 | linear_combination (1 / 2 : ℝ) * hu
    have h1 := congrArg (· *ᵥ lineVector e e' (y 0)) hP
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hl] at h1
    rw [hd]
    exact left_eq_add.1 h1.symm
  have hsplit : d = (lineVector e e' (y 0) 0 * d 1 - lineVector e e' (y 0) 1 * d 0) • e' +
      (d 0 * e' 1 - d 1 * e' 0) • lineVector e e' (y 0) := by
    funext i
    fin_cases i <;> simp
    · linear_combination -d 0 * hdet
    · linear_combination -d 1 * hdet
  obtain ⟨p, hp⟩ : ∃ p, p = lineVector e e' (y 0) 0 * d 1 - lineVector e e' (y 0) 1 * d 0 := ⟨_, rfl⟩
  have hdp : d = p • (e' - lineProjection (chart e e' y).1 *ᵥ e') := by
    rw [← hp] at hsplit
    have h1 := hPd
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hl] at h1
    rw [smul_sub, sub_eq_add_neg, ← eq_neg_of_add_eq_zero_right h1]
    exact hsplit
  refine ⟨![p, a 0 - p * y 1 * c, a 1 - p * y 2 * c], Prod.ext (eq_of_lineProjectionDeriv_mulVec hl0 ?_)
    (funext fun i => funext fun j => ?_)⟩
  · rw [lineProjectionDeriv_fderiv_chart h, ← hd, hdp]
    rfl
  · rw [fderiv_chart_snd h]
    have h1 := congrFun (congrFun hv.2.2 i) j
    have h2 := congrFun (ha j) i
    have h3 := congrFun (hd.symm.trans hdp) i
    rw [hc] at h3
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.mulVec,
      dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2 h3
    simp only [chart] at h1 h2 h3
    rw [← h1, h2]
    fin_cases j <;> simp
    · linear_combination (-y 1) * h3
    · linear_combination (-y 2) * h3

/-- **Every point lies in a chart**, over the line `z = 0`. -/
theorem exists_chart_eq {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : x ∈ resolvedConifold) :
    ∃ e e' : Fin 2 → ℂ, e 0 * e' 1 - e 1 * e' 0 = 1 ∧ ∃ y, y 0 = 0 ∧ chart e e' y = x := by
  obtain ⟨n, W⟩ := x
  obtain ⟨e, α, hα, hP⟩ := exists_lineProjection_eq hx.1
  have h : e 0 * ![-α 1, α 0] 1 - e 1 * ![-α 1, α 0] 0 = 1 := by
    simp
    linear_combination hα
  have he : lineVector e ![-α 1, α 0] 0 = e := funext fun i => by simp [lineVector]
  refine ⟨e, ![-α 1, α 0], h, ![0, α 0 * W 0 0 + α 1 * W 1 0, α 0 * W 0 1 + α 1 * W 1 1], rfl,
    Prod.ext ?_ (funext fun i => funext fun j => ?_)⟩
  · show columnLine (fun i _ => lineVector e ![-α 1, α 0] 0 i) = n
    have he0 : e ≠ 0 := he ▸ lineVector_ne_zero h 0
    rw [he]
    refine columnLine_eq ((mem_resolvedConifold_column_iff n e).2 ⟨hx.1, funext fun i => ?_⟩)
      fun h0 => he0 (funext fun i => congrFun (congrFun h0 i) 0)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP]
    linear_combination e i * hα
  · show lineVector e ![-α 1, α 0] 0 i * _ = W i j
    have h1 := congrFun (congrFun hx.2 i) j
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, hP] at h1
    rw [he, ← h1]
    fin_cases j <;> simp <;> ring

/-- The coordinates of a point in the chart, where the projection of `e` is not parallel to `e'`. -/
def coordinates (e e' : Fin 2 → ℂ) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : Fin 3 → ℂ :=
  let q := lineProjection x.1 *ᵥ e
  ![(e 0 * q 1 - e 1 * q 0) / (q 0 * e' 1 - q 1 * e' 0), x.2 0 0 * e' 1 - x.2 1 0 * e' 0,
    x.2 0 1 * e' 1 - x.2 1 1 * e' 0]

/-- **The chart inverts the coordinates.** -/
theorem chart_coordinates (h : e 0 * e' 1 - e 1 * e' 0 = 1)
    {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : x ∈ resolvedConifold)
    (hd : (lineProjection x.1 *ᵥ e) 0 * e' 1 - (lineProjection x.1 *ᵥ e) 1 * e' 0 ≠ 0) :
    chart e e' (coordinates e e' x) = x := by
  obtain ⟨q, hq⟩ : ∃ q, q = lineProjection x.1 *ᵥ e := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = coordinates e e' x := ⟨_, rfl⟩
  have hy0 : y 0 = (e 0 * q 1 - e 1 * q 0) / (q 0 * e' 1 - q 1 * e' 0) := by rw [hy, hq]; rfl
  have hyj : ∀ j, ![y 1, y 2] j = x.2 0 j * e' 1 - x.2 1 j * e' 0 := fun j => by
    rw [hy]
    fin_cases j <;> rfl
  rw [← hq] at hd
  rw [← hy]
  have hl : lineVector e e' (y 0) = (q 0 * e' 1 - q 1 * e' 0)⁻¹ • q := by
    funext i
    rw [lineVector, hy0, Pi.smul_apply, smul_eq_mul]
    field_simp
    fin_cases i <;> simp
    · linear_combination q 0 * h
    · linear_combination q 1 * h
  have hl0 := lineVector_ne_zero h (y 0)
  have hP : lineProjection x.1 *ᵥ lineVector e e' (y 0) = lineVector e e' (y 0) := by
    rw [hl, Matrix.mulVec_smul, hq, Matrix.mulVec_mulVec, lineProjection_mul_self hx.1]
  have hn : columnLine (fun i _ => lineVector e e' (y 0) i) = x.1 :=
    columnLine_eq ((mem_resolvedConifold_column_iff _ _).2 ⟨hx.1, hP⟩) fun h0 =>
      hl0 (funext fun i => congrFun (congrFun h0 i) 0)
  refine Prod.ext hn (funext fun i => funext fun j => ?_)
  obtain ⟨c, hc⟩ := exists_mulVec_eq_smul hx.1 hl0 hP fun i => x.2 i j
  have hW : ∀ i, x.2 i j = c * lineVector e e' (y 0) i := fun i => by
    rw [← smul_eq_mul, ← Pi.smul_apply, ← hc]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using (congrFun (congrFun hx.2 i) j).symm
  show lineVector e e' (y 0) i * ![y 1, y 2] j = _
  rw [hyj, hW, hW, hW]
  simp only [lineVector]
  linear_combination c * (e i + y 0 * e' i) * h

end StatementNotions.HolomorphicVolumeForm
