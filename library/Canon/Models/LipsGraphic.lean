import Canon.Geometry.Manifold.GenericMap.SheetData
import Canon.Lemmas.Geometry.Manifold.CuspNormalForm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

open Set Filter GenericMap GenericMap.CuspForm
open scoped Manifold ContDiff Topology

noncomputable section

namespace LipsGraphic

/-- The flag chart `y ↦ (2y₀, 3σ(y₁² - 1), y₂)` at the cusp `(0, σ)` of the lips. -/
def chart (σ : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ := ![2 * y 0, 3 * σ * (y 1 ^ 2 - 1), y 2]

/-- The derivative of the chart along the line `t ↦ b + t • u`. -/
theorem hasDerivAt_chart_line (σ : ℝ) (b u : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => chart σ (b + t • u))
      ![2 * u 0, 3 * σ * (2 * (b 1 + s * u 1) * u 1), u 2] s := by
  have hl : ∀ i, HasDerivAt (fun t : ℝ => b i + t * u i) (u i) s := fun i => by
    simpa using HasDerivAt.const_add (b i) (HasDerivAt.mul_const (hasDerivAt_id s) (u i))
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact HasDerivAt.const_mul 2 (hl 0)
  · show HasDerivAt (fun t : ℝ => 3 * σ * ((b 1 + t * u 1) ^ 2 - 1)) _ s
    have h := HasDerivAt.const_mul (3 * σ)
      (HasDerivAt.sub (HasDerivAt.fun_pow (hl 1) 2) (hasDerivAt_const s (1 : ℝ)))
    refine HasDerivAt.congr_deriv h ?_
    try simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    ring
  · exact hl 2

/-- The chart is smooth. -/
theorem contDiff_chart (σ : ℝ) : ContDiff ℝ ∞ (chart σ) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ (fun y : Fin 3 → ℝ => 2 * y 0)
    fun_prop
  · show ContDiff ℝ ∞ (fun y : Fin 3 → ℝ => 3 * σ * (y 1 ^ 2 - 1))
    fun_prop
  · show ContDiff ℝ ∞ (fun y : Fin 3 → ℝ => y 2)
    fun_prop

/-- The derivative of the chart at `b`. -/
theorem fderiv_chart (σ : ℝ) (b u : Fin 3 → ℝ) :
    fderiv ℝ (chart σ) b u = ![2 * u 0, 6 * σ * b 1 * u 1, u 2] := by
  rw [fderiv_apply_of_line ((contDiff_chart σ).differentiable (by simp) b)
    (hasDerivAt_chart_line σ b u 0)]
  ext i
  fin_cases i
  · rfl
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero]
    ring
  · rfl

/-- The diagonal units `(2, 6, 1)`. -/
def diagUnits : Fin 3 → ℝˣ :=
  ![Units.mk0 2 two_ne_zero, Units.mk0 6 (by norm_num), 1]

/-- At the cusp `(0, σ, 0)` (`σ² = 1`) the derivative of the chart is the invertible diagonal map
`diag(2, 6, 1)`. -/
theorem hasFDerivAt_chart (σ : ℝ) (hσ : σ ^ 2 = 1) :
    HasFDerivAt (chart σ) ((ContinuousLinearEquiv.piCongrRight fun i =>
      ContinuousLinearEquiv.unitsEquivAut ℝ (diagUnits i) :
        (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) ![0, σ, 0] := by
  have h := ((contDiff_chart σ).differentiable (by simp) ![0, σ, 0]).hasFDerivAt
  have heq : fderiv ℝ (chart σ) ![0, σ, 0] = ((ContinuousLinearEquiv.piCongrRight fun i =>
      ContinuousLinearEquiv.unitsEquivAut ℝ (diagUnits i) :
        (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) := by
    refine ContinuousLinearMap.ext fun u => funext fun i => ?_
    rw [fderiv_chart]
    fin_cases i
    · simp [ContinuousLinearEquiv.piCongrRight_apply, diagUnits, mul_comm]
    · simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.piCongrRight_apply,
        ContinuousLinearEquiv.unitsEquivAut_apply]
      simp [diagUnits]
      linear_combination (6 * u 1) * hσ
    · simp [ContinuousLinearEquiv.piCongrRight_apply, diagUnits]
  rwa [heq] at h

/-- The diagonal partials of the chart at the cusp `(0, σ, 0)` (`σ² = 1`) are positive. -/
theorem fderiv_chart_pos (σ : ℝ) (hσ : σ ^ 2 = 1) (i : Fin 3) :
    0 < fderiv ℝ (chart σ) ![0, σ, 0] (Pi.single i 1) i := by
  rw [fderiv_chart]
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.single_eq_same,
      mul_one]
    nlinarith
  · simp

/-- The chart at `(0, σ, 0)` is a flag chart (`σ² = 1`): it is smooth, its derivative there is
`diag(2, 6, 1)`, `ψ₂ = y₂` and `ψ₁` depends on `y₁` alone. -/
theorem isFlagChartAt_chart (σ : ℝ) (hσ : σ ^ 2 = 1) : IsFlagChartAt (chart σ) ![0, σ, 0] :=
  ⟨⟨univ, univ_mem, (contDiff_chart σ).contDiffOn⟩, ⟨_, hasFDerivAt_chart σ hσ⟩,
    fun _ _ h => h, fun y y' h _ => by
      show 3 * σ * (y 1 ^ 2 - 1) = 3 * σ * (y' 1 ^ 2 - 1)
      rw [h], fderiv_chart_pos σ hσ⟩

/-- The chart sends the cusp `(0, σ, 0)` to `0` (`σ² = 1`). -/
theorem chart_cusp (σ : ℝ) (hσ : σ ^ 2 = 1) : chart σ ![0, σ, 0] = 0 := by
  ext i
  fin_cases i
  · simp [chart]
  · simp only [chart, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply]
    linear_combination 3 * σ * hσ
  · simp [chart]

/-- The signed form: `(y, t) = (-s³, s²)` with `0 < es` exactly when `y² = t³` and `0 < -ey`. -/
theorem exists_cube_sign_iff (e y t : ℝ) :
    (∃ s, 0 < e * s ∧ y = -s ^ 3 ∧ t = s ^ 2) ↔ 0 < -e * y ∧ y ^ 2 = t ^ 3 := by
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    refine ⟨?_, by ring⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    have : -e * -s ^ 3 = (e * s) * s ^ 2 := by ring
    rw [this]
    exact mul_pos hs (by positivity)
  · rintro ⟨hy, h⟩
    obtain ⟨s, hs1, hs2⟩ := (exists_cube_iff y t).2 h
    refine ⟨s, ?_, hs1, hs2⟩
    rw [hs1] at hy
    have : -e * -s ^ 3 = (e * s) * s ^ 2 := by ring
    rw [this] at hy
    by_contra hc
    have : e * s * s ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc) (sq_nonneg s)
    linarith

/-- The lips locus `y₀² = (1 - y₁²)³`: two fold arcs and the cusps `(0, ±1)`. -/
def lipsLocus : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 = (1 - y 1 ^ 2) ^ 3}

/-- The fold arc on the side `e` of the lips: the points of the locus with `0 < -e y₀`; `e = -1`
gives the upper arc `y₀ > 0`, `e = 1` the lower arc `y₀ < 0`. -/
def foldArc (e : ℝ) : Set (Fin 2 → ℝ) := {y | 0 < -e * y 0 ∧ y 0 ^ 2 = (1 - y 1 ^ 2) ^ 3}

/-- Through the chart at the cusp `(0, σ)`, the graphic of the cusp normal form pulls back to the
lips locus, at every point. -/
theorem chart_mem_graphic_iff (σ : ℝ) (hσ : σ ^ 2 = 1) (y : Fin 3 → ℝ) :
    chart σ y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (cuspF σ) ↔
      ![y 0, y 1] ∈ lipsLocus := by
  rw [graphic_cuspF σ hσ]
  show (∃ s, 2 * y 0 = -2 * s ^ 3 ∧ 3 * σ * (y 1 ^ 2 - 1) = -3 * σ * s ^ 2) ↔
    y 0 ^ 2 = (1 - y 1 ^ 2) ^ 3
  rw [← exists_cube_iff]
  refine exists_congr fun s => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linear_combination (-σ / 3) * h2 + (y 1 ^ 2 - 1 + s ^ 2) * hσ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linear_combination (-3 * σ) * h2⟩

/-- Through the chart at the cusp `(0, σ)`, the fold graphic of index `ε` of the cusp normal form
pulls back to the fold arc on the side `ε`, at every point. -/
theorem chart_mem_foldGraphic_iff (σ : ℝ) (hσ : σ ^ 2 = 1) (ε : ℤˣ) (y : Fin 3 → ℝ) :
    chart σ y ∈ foldGraphic (cuspF σ) ε ↔ ![y 0, y 1] ∈ foldArc ((ε : ℤ) : ℝ) := by
  rw [foldGraphic_cuspF σ hσ]
  show (∃ s, 0 < ((ε : ℤ) : ℝ) * s ∧ 2 * y 0 = -2 * s ^ 3 ∧
      3 * σ * (y 1 ^ 2 - 1) = -3 * σ * s ^ 2) ↔
    0 < -((ε : ℤ) : ℝ) * y 0 ∧ y 0 ^ 2 = (1 - y 1 ^ 2) ^ 3
  rw [← exists_cube_sign_iff]
  refine exists_congr fun s => ?_
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, by linarith, by linear_combination (-σ / 3) * h2 + (y 1 ^ 2 - 1 + s ^ 2) * hσ⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, by linarith, by linear_combination (-3 * σ) * h2⟩

/-- A fold arc (`e² = 1`) is the graph `y₀ = -e (1 - y₁²)^{3/2}` over `-1 < y₁ < 1`. -/
theorem foldArc_eq (e : ℝ) (he : e ^ 2 = 1) :
    foldArc e = {y | 0 < 1 - y 1 ^ 2 ∧ y 0 = -e * √((1 - y 1 ^ 2) ^ 3)} := by
  ext y
  simp only [foldArc, mem_ofPred_eq]
  constructor
  · rintro ⟨hy, h⟩
    have hy0 : y 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hy
      exact lt_irrefl 0 hy
    have hX : 0 < (1 - y 1 ^ 2) ^ 3 := by
      rw [← h]
      positivity
    have h1 : 0 < 1 - y 1 ^ 2 := by
      by_contra hc
      have : (1 - y 1 ^ 2) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) (le_of_not_gt hc)
      linarith
    refine ⟨h1, ?_⟩
    have hw : √((1 - y 1 ^ 2) ^ 3) = -e * y 0 := by
      rw [← h]
      have : y 0 ^ 2 = (-e * y 0) ^ 2 := by linear_combination (-(y 0) ^ 2) * he
      rw [this, Real.sqrt_sq hy.le]
    rw [hw]
    linear_combination (-(y 0)) * he
  · rintro ⟨h1, h⟩
    have hX : 0 < (1 - y 1 ^ 2) ^ 3 := pow_pos h1 3
    have hs : 0 < √((1 - y 1 ^ 2) ^ 3) := Real.sqrt_pos.2 hX
    constructor
    · rw [h]
      have : -e * (-e * √((1 - y 1 ^ 2) ^ 3)) = e ^ 2 * √((1 - y 1 ^ 2) ^ 3) := by ring
      rw [this, he, one_mul]
      exact hs
    · rw [h]
      have : (-e * √((1 - y 1 ^ 2) ^ 3)) ^ 2 = e ^ 2 * √((1 - y 1 ^ 2) ^ 3) ^ 2 := by ring
      rw [this, he, one_mul, Real.sq_sqrt hX.le]

/-- A fold arc is locally (indeed globally) a smooth graph `y₀ = g(y₁)`. -/
theorem isLocalGraph_foldArc (e : ℝ) (he : e ^ 2 = 1) :
    ∀ p ∈ foldArc e, ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (p 1) ∧
      ∃ U ∈ 𝓝 p, foldArc e ∩ U = {q | q 0 = g (q 1)} ∩ U ∩ univ := by
  intro p hp
  rw [foldArc_eq e he] at hp ⊢
  refine ⟨fun t => -e * √((1 - t ^ 2) ^ 3), ?_, {q | 0 < 1 - q 1 ^ 2}, ?_, ?_⟩
  · exact contDiffAt_const.mul (ContDiffAt.sqrt (by fun_prop) (pow_pos hp.1 3).ne')
  · exact (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp.1
  · ext q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, and_true]
    tauto

/-- A fold arc is preconnected: it is the image of the interval `(-1, 1)`. -/
theorem isPreconnected_foldArc (e : ℝ) (he : e ^ 2 = 1) : IsPreconnected (foldArc e) := by
  have h : foldArc e = (fun t : ℝ => ![-e * √((1 - t ^ 2) ^ 3), t]) '' Ioo (-1) 1 := by
    rw [foldArc_eq e he]
    ext y
    constructor
    · rintro ⟨h1, h⟩
      refine ⟨y 1, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      funext i
      fin_cases i
      · simp [h]
      · simp
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        nlinarith
      · simp
  rw [h]
  refine isPreconnected_Ioo.image _ (Continuous.continuousOn ?_)
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    exact continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact continuous_id

/-- The fold index of the two arcs: `true` (the upper arc) has index `-1`, `false` (the lower arc)
index `1`. -/
def lipsFoldIndex (c : Bool) : ℤˣ := if c then -1 else 1

/-- The two fold arcs of the lips, each on the side of its fold index. -/
def lipsCurve (c : Bool) : Set (Fin 2 → ℝ) := foldArc ((lipsFoldIndex c : ℤ) : ℝ)

open Classical in
/-- The two cusps `(0, -1)` and `(0, 1)` of the lips. -/
def lipsCusps : Finset (Fin 2 → ℝ) := {![0, -1], ![0, 1]}

/-- The cusp index: `-1` at `(0, -1)` (the lips open towards `y₁ > -1`), `1` at `(0, 1)`. -/
def lipsCuspIndex (p : lipsCusps) : ℤˣ := if p.1 1 < 0 then -1 else 1

/-- The points of the two cusps. -/
theorem mem_lipsCusps (y : Fin 2 → ℝ) :
    y ∈ (lipsCusps : Set (Fin 2 → ℝ)) ↔ y = ![0, -1] ∨ y = ![0, 1] := by
  classical
  simp [lipsCusps]

/-- At a cusp `p`, `p₀ = 0` and `p₁` is the cusp index. -/
theorem lipsCusp_spec (p : lipsCusps) : p.1 0 = 0 ∧ p.1 1 = ((lipsCuspIndex p : ℤ) : ℝ) := by
  have hp := (mem_lipsCusps p.1).1 (Finset.mem_coe.2 p.2)
  rcases hp with h | h
  · simp [lipsCuspIndex, h]
  · refine ⟨by simp [h], ?_⟩
    rw [lipsCuspIndex, h]
    norm_num

/-- A point of the locus with `y₀ = 0` is a cusp. -/
theorem mem_lipsCusps_of (y : Fin 2 → ℝ) (h0 : y 0 = 0) (h : y ∈ lipsLocus) :
    y ∈ (lipsCusps : Set (Fin 2 → ℝ)) := by
  rw [mem_lipsCusps]
  have h3 : (1 - y 1 ^ 2) ^ 3 = 0 := by
    have h' : y 0 ^ 2 = (1 - y 1 ^ 2) ^ 3 := h
    rw [← h', h0]
    ring
  have h1 : 1 - y 1 ^ 2 = 0 := pow_eq_zero_iff (by norm_num) |>.1 h3
  have : (y 1 + 1) * (y 1 - 1) = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 this with h | h
  · left
    funext i
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
  · right
    funext i
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith

/-- The fold arc with index `ε`, read as a union over the arcs. -/
theorem foldLocus_lips (ε : ℤˣ) :
    (⋃ (c) (_ : lipsFoldIndex c = ε), lipsCurve c) = foldArc ((ε : ℤ) : ℝ) := by
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨c, rfl, hy⟩
    exact hy
  · intro hy
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨false, rfl, hy⟩
    · exact ⟨true, rfl, hy⟩

/-- The whole graphic of the lips is the locus `y₀² = (1 - y₁²)³`. -/
theorem locus_lips : (⋃ c, lipsCurve c) ∪ ((∅ : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ∪
    (lipsCusps : Set (Fin 2 → ℝ)) = lipsLocus := by
  ext y
  simp only [mem_union, mem_iUnion, Finset.coe_empty, mem_empty_iff_false, or_false]
  constructor
  · rintro (⟨c, hc⟩ | hc)
    · exact hc.2
    · rcases (mem_lipsCusps y).1 hc with rfl | rfl
      · show (0 : ℝ) ^ 2 = (1 - (-1 : ℝ) ^ 2) ^ 3
        norm_num
      · show (0 : ℝ) ^ 2 = (1 - (1 : ℝ) ^ 2) ^ 3
        norm_num
  · intro hy
    rcases lt_trichotomy (y 0) 0 with h | h | h
    · left
      refine ⟨false, ?_, hy⟩
      show 0 < -((1 : ℤˣ) : ℤ) * y 0
      push_cast
      linarith
    · right
      exact mem_lipsCusps_of y h hy
    · left
      refine ⟨true, ?_, hy⟩
      show 0 < -((-1 : ℤˣ) : ℤ) * y 0
      push_cast
      linarith

/-- The closure of a fold arc adds only the cusps. -/
theorem closure_foldArc_subset (e : ℝ) (he : e ^ 2 = 1) :
    closure (foldArc e) ⊆ foldArc e ∪ (lipsCusps : Set (Fin 2 → ℝ)) := by
  intro y hy
  have hcl : closure (foldArc e) ⊆ {y | 0 ≤ -e * y 0} ∩ {y | y 0 ^ 2 = (1 - y 1 ^ 2) ^ 3} :=
    closure_minimal (fun y hy => ⟨hy.1.le, hy.2⟩)
      ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  obtain ⟨h1, h2⟩ := hcl hy
  rcases (show 0 ≤ -e * y 0 from h1).lt_or_eq with h | h
  · exact Or.inl ⟨h, h2⟩
  · right
    refine mem_lipsCusps_of y ?_ h2
    have he0 : e ≠ 0 := by
      rintro rfl
      norm_num at he
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd (neg_eq_zero.1 h') he0
    · exact h'

/-- The lips: the closed 2-dimensional graphic `y₀² = (1 - y₁²)³` in the plane, two fold arcs of
opposite index joined at two cusps, with no 2D Morse point. -/
def lips : Graphic2D (univ : Set (Fin 2 → ℝ)) where
  Curve := Bool
  curve := lipsCurve
  foldIndex := lipsFoldIndex
  morse := ∅
  morseIndex := fun p => absurd p.2 (Finset.notMem_empty _)
  cusp := lipsCusps
  cuspIndex := lipsCuspIndex
  subset := subset_univ _
  isPreconnected := fun c => isPreconnected_foldArc _ (units_sq _)
  isLocalGraph := fun c => isLocalGraph_foldArc _ (units_sq _)
  closure_subset := fun c => by
    intro y hy
    rcases closure_foldArc_subset _ (units_sq (lipsFoldIndex c)) hy.1 with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  disjoint := fun c => by
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    have hc : y ∈ (lipsCusps : Set (Fin 2 → ℝ)) := by simpa using hy'
    have h0 : y 0 = 0 := by
      rcases (mem_lipsCusps y).1 hc with rfl | rfl <;> rfl
    have := hy.1
    rw [h0, mul_zero] at this
    exact lt_irrefl 0 this
  disjoint_morse_cusp := by simp
  transverse := fun c c' hne p hp => by
    exfalso
    obtain ⟨h1, h2⟩ := hp
    have h1' := h1.1
    have h2' := h2.1
    rcases c with _ | _ <;> rcases c' with _ | _
    · exact hne rfl
    · simp only [lipsFoldIndex] at h1' h2'
      push_cast at h1' h2'
      linarith
    · simp only [lipsFoldIndex] at h1' h2'
      push_cast at h1' h2'
      linarith
    · exact hne rfl
  no_triple := fun c p _ => by
    have := Fintype.card_le_of_embedding c
    simp at this
  morse_model := fun p => absurd p.2 (Finset.notMem_empty _)
  cusp_model := fun p => by
    obtain ⟨h0, h1⟩ := lipsCusp_spec p
    have hσ := units_sq (lipsCuspIndex p)
    rw [h0, h1, normalForm_cusp]
    refine ⟨chart _, isFlagChartAt_chart _ hσ, chart_cusp _ hσ, univ, univ_mem, ?_, ?_⟩
    · rw [locus_lips]
      ext y
      simp only [prism, mem_inter_iff, mem_ofPred_eq, mem_univ, and_true, mem_preimage]
      rw [chart_mem_graphic_iff _ hσ]
    · intro ε
      ext y
      simp only [prism, mem_inter_iff, mem_ofPred_eq, mem_univ, and_true, mem_preimage,
        foldLocus_lips]
      rw [chart_mem_foldGraphic_iff _ hσ]

/-- The graphic of the lips, as a set, is the locus `y₀² = (1 - y₁²)³`. -/
theorem lips_locus : lips.locus = lipsLocus := locus_lips

/-- The fold locus of index `ε` of the lips is the fold arc on the side `ε`. -/
theorem lips_foldLocus (ε : ℤˣ) : lips.foldLocus ε = foldArc ((ε : ℤ) : ℝ) := foldLocus_lips ε

/-- No normal-coordinate neighbourhood of cusp type holds both cusps of the lips: the chart `ψ` is
injective on the member, and it must send each cusp to the cusp line `{(0, 0, z)}` of the model
(a point of the model's graphic off that line lies on its fold graphic, whose preimage is the fold
arcs), at the height that `ψ₂` gives to `y₂ = 0`; so the two cusps would have the same image. -/
theorem not_isModelNbhd_cusp {V : Set (Fin 3 → ℝ)} (ha : ![0, -1, 0] ∈ V) (hb : ![0, 1, 0] ∈ V)
    (ε : ℤˣ) :
    ¬ IsModelNbhd (prism lips.locus univ) (fun ε => prism (lips.foldLocus ε) univ) V
      [SingularityType.cusp.normalForm ε] := by
  rintro ⟨p, -, ψ, hψ, -, -, hinj, himg, hfold⟩
  simp only [List.mem_singleton, iUnion_iUnion_eq_left] at himg hfold
  change ψ '' _ = Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
    (cuspF ((ε : ℤ) : ℝ)) ∩ ψ '' V at himg
  change ∀ ε' : ℤˣ, ψ '' _ = foldGraphic (cuspF ((ε : ℤ) : ℝ)) ε' ∩ ψ '' V at hfold
  have hσ := units_sq ε
  have key : ∀ x ∈ V, x 0 = 0 → ![x 0, x 1] ∈ lipsLocus → ψ x 0 = 0 ∧ ψ x 1 = 0 := by
    intro x hxV hx0 hxL
    have hxS : x ∈ prism lips.locus univ ∩ V := by
      refine ⟨⟨?_, mem_univ _⟩, hxV⟩
      rw [lips_locus]
      exact hxL
    have hx : ψ x ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        (cuspF ((ε : ℤ) : ℝ)) ∩ ψ '' V := by
      rw [← himg]
      exact mem_image_of_mem ψ hxS
    obtain ⟨hxg, hxV'⟩ := hx
    rw [graphic_cuspF _ hσ] at hxg
    obtain ⟨s, hs0, hs1⟩ := hxg
    by_cases hs : s = 0
    · subst hs
      constructor
      · rw [hs0]
        ring
      · rw [hs1]
        ring
    · exfalso
      set ε' : ℤˣ := if 0 < s then 1 else -1 with hε'
      have hpos : 0 < ((ε' : ℤ) : ℝ) * s := by
        by_cases h : 0 < s
        · simp only [hε', if_pos h]
          push_cast
          linarith
        · simp only [hε', if_neg h]
          push_cast
          have : s < 0 := lt_of_le_of_ne (le_of_not_gt h) hs
          linarith
      have hxF : ψ x ∈ foldGraphic (cuspF ((ε : ℤ) : ℝ)) ε' ∩ ψ '' V := by
        refine ⟨?_, hxV'⟩
        rw [foldGraphic_cuspF _ hσ]
        exact ⟨s, hpos, hs0, hs1⟩
      rw [← hfold ε'] at hxF
      obtain ⟨y, ⟨hyL, hyV⟩, hyx⟩ := hxF
      have hyx' : y = x := hinj hyV hxV hyx
      subst hyx'
      have hyA : ![y 0, y 1] ∈ foldArc ((ε' : ℤ) : ℝ) := by
        rw [← lips_foldLocus]
        exact hyL.1
      have h1 := hyA.1
      simp only [Matrix.cons_val_zero, hx0, mul_zero] at h1
      exact lt_irrefl 0 h1
  have hA := key _ ha rfl (by show (0 : ℝ) ^ 2 = (1 - (-1 : ℝ) ^ 2) ^ 3; norm_num)
  have hB := key _ hb rfl (by show (0 : ℝ) ^ 2 = (1 - (1 : ℝ) ^ 2) ^ 3; norm_num)
  have hAB : ψ ![0, -1, 0] = ψ ![0, 1, 0] := by
    funext i
    fin_cases i
    · exact hA.1.trans hB.1.symm
    · exact hA.2.trans hB.2.symm
    · exact hψ.comp_two _ _ rfl
  have := congrFun (hinj ha hb hAB) 1
  norm_num at this

end LipsGraphic

end
