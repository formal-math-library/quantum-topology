import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold
import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Chart

/-!
# The toric charts of the resolved conifold

The resolved conifold in coordinates is the toric threefold of the unit square cut along a
diagonal.  Each triangle has a holomorphic chart `ℂ³`, with one coordinate for each vertex, and two
charts are glued by the monomials that express the rays of one triangle by those of the other.

## Main definitions

* `SharedLemmasB.toricChart`: the chart of a triangle.

## Main results

* `SharedLemmasB.iUnion_range_toricChart`: the charts cover the resolved conifold.
* `SharedLemmasB.exists_toricChart_eq_iff`: the gluing of the charts.
* `SharedLemmasB.fderiv_toricChart_I_smul`, `SharedLemmasB.range_fderiv_toricChart`,
  `SharedLemmasB.holomorphicVolume_fderiv_toricChart`: the charts are holomorphic coordinates, in
  which the holomorphic volume form is the standard one.
* `SharedLemmasB.toricChart_mem_zeroSection_iff`: the zero section is the curve of the diagonal.
* `GromovWitten.exists_toricCharts_resolvedConifold`: all this in one theorem.
-/

open ConifoldTransition StatementNotions.HolomorphicVolumeForm
open scoped Matrix ContDiff

noncomputable section

namespace SharedLemmasB

/-- The vector `(1, u)` for the first triangle and `(u, 1)` for the second one. -/
def axisVector (σ : Fin 2) (u : ℂ) (i : Fin 2) : ℂ :=
  if i = σ then 1 else u

/-- The chart of a triangle of the unit square: the coordinate of the vertex off the diagonal is
that of a line in `ℂ²`, the two others are those of two vectors in this line. -/
def toricChart (σ : Fin 2) (x : Fin 3 → ℂ) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (columnLine fun i _ => axisVector σ (x 0) i,
    fun i j => axisVector σ (x 0) i * if j = σ then x 1 else x 2)

/-- The vector that spans the line does not vanish. -/
theorem axisVector_ne_zero (σ : Fin 2) (u : ℂ) : axisVector σ u ≠ 0 := fun h => by
  simpa [axisVector] using congrFun h σ

/-- Two nonzero vectors of `ℂ²` have the same line exactly when they are parallel. -/
theorem columnLine_eq_iff {v w : Fin 2 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    (columnLine fun i _ => v i) = (columnLine fun i _ => w i) ↔ v 0 * w 1 = v 1 * w 0 := by
  obtain ⟨hn, hP⟩ := columnLine_spec hv
  obtain ⟨hn', hP'⟩ := columnLine_spec hw
  constructor
  · intro h
    rw [← h] at hP'
    obtain ⟨c, hc⟩ := exists_mulVec_eq_smul hn hv hP w
    rw [← hP', hc]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    refine (existsUnique_lineProjection_fixed hw).unique ⟨hn, ?_⟩ ⟨hn', hP'⟩
    obtain ⟨c, rfl⟩ : ∃ c : ℂ, w = c • v := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
        refine ⟨w 1 / v 1, funext fun i => ?_⟩
        fin_cases i
        · have : w 0 = 0 := by simpa [h0, h1] using h.symm
          simp [h0, this]
        · simp [h1]
      · refine ⟨w 0 / v 0, funext fun i => ?_⟩
        fin_cases i
        · simp [h0]
        · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination h
    rw [Matrix.mulVec_smul, hP]

/-- Different coordinates in one chart are different points. -/
theorem injective_toricChart (σ : Fin 2) : Function.Injective (toricChart σ) := by
  intro x y h
  rw [toricChart, toricChart, Prod.mk.injEq,
    columnLine_eq_iff (axisVector_ne_zero _ _) (axisVector_ne_zero _ _)] at h
  obtain ⟨h0, hW⟩ := h
  have h1 (j : Fin 2) : (if j = σ then x 1 else x 2) = if j = σ then y 1 else y 2 := by
    simpa [axisVector] using congrFun (congrFun hW σ) j
  funext i
  fin_cases σ <;> fin_cases i
  · simpa [axisVector, eq_comm] using h0
  · simpa using h1 0
  · simpa using h1 1
  · simpa [axisVector, eq_comm] using h0
  · simpa using h1 1
  · simpa using h1 0

/-- The change of coordinates between the two charts. -/
theorem toricChart_zero_eq_one_iff (x y : Fin 3 → ℂ) : toricChart 0 x = toricChart 1 y ↔
    x 0 * y 0 = 1 ∧ y 1 = x 0 * x 2 ∧ y 2 = x 0 * x 1 := by
  rw [toricChart, toricChart, Prod.mk.injEq,
    columnLine_eq_iff (axisVector_ne_zero _ _) (axisVector_ne_zero _ _)]
  constructor
  · rintro ⟨h0, hW⟩
    refine ⟨by simpa [axisVector, eq_comm] using h0, ?_, ?_⟩
    · simpa [axisVector, eq_comm] using congrFun (congrFun hW 1) 1
    · simpa [axisVector, eq_comm] using congrFun (congrFun hW 1) 0
  · rintro ⟨h0, h1, h2⟩
    refine ⟨by simpa [axisVector, eq_comm] using h0, funext fun i => funext fun j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [axisVector, h1, h2]
    · linear_combination (-x 1) * h0
    · linear_combination (-x 2) * h0

/-- **The charts are glued by the fan**: those of two triangles have the points in common at which
no coordinate of a vertex outside the other triangle vanishes, and there the coordinates of one are
the monomials in those of the other whose exponents express the rays of one triangle by those of
the other. -/
theorem exists_toricChart_eq_iff (σ τ : Fin 2) : ∃ e : Fin 3 → Fin 3 → ℤ,
    (∀ i, (GromovWitten.resolvedConifold.vertex σ i, (1 : ℤ)) =
      ∑ j, e j i • (GromovWitten.resolvedConifold.vertex τ j, (1 : ℤ))) ∧
    ∀ x y, toricChart σ x = toricChart τ y ↔
      (∀ i, GromovWitten.resolvedConifold.vertex σ i ∉
        Set.range (GromovWitten.resolvedConifold.vertex τ) → x i ≠ 0) ∧
      ∀ j, y j = ∏ i, x i ^ e j i := by
  by_cases hστ : σ = τ
  · subst hστ
    refine ⟨fun j i => if i = j then 1 else 0, fun i => by simp, fun x y => ?_⟩
    rw [(injective_toricChart σ).eq_iff]
    have h (j : Fin 3) : ∏ i, x i ^ (if i = j then 1 else 0 : ℤ) = x j := by
      rw [Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp
    simp only [h, Set.mem_range_self, not_true_eq_false, false_imp_iff, implies_true, true_and]
    exact eq_comm.trans funext_iff
  · refine ⟨![![-1, 0, 0], ![1, 0, 1], ![1, 1, 0]], ?_, fun x y => ?_⟩
    · revert σ τ
      decide
    have hmem (i : Fin 3) : GromovWitten.resolvedConifold.vertex σ i ∉
        Set.range (GromovWitten.resolvedConifold.vertex τ) ↔ i = 0 := by
      simp only [Set.mem_range]
      revert σ τ i
      decide
    have key : toricChart σ x = toricChart τ y ↔
        x 0 * y 0 = 1 ∧ y 1 = x 0 * x 2 ∧ y 2 = x 0 * x 1 := by
      fin_cases σ <;> fin_cases τ
      · exact absurd rfl hστ
      · exact toricChart_zero_eq_one_iff x y
      · refine eq_comm.trans ((toricChart_zero_eq_one_iff y x).trans ?_)
        constructor
        · rintro ⟨h0, h1, h2⟩
          refine ⟨by rw [mul_comm, h0], ?_, ?_⟩
          · linear_combination (-y 1) * h0 - x 0 * h2
          · linear_combination (-y 2) * h0 - x 0 * h1
        · rintro ⟨h0, h1, h2⟩
          refine ⟨by rw [mul_comm, h0], ?_, ?_⟩
          · linear_combination (-x 1) * h0 - y 0 * h2
          · linear_combination (-x 2) * h0 - y 0 * h1
      · exact absurd rfl hστ
    rw [key]
    simp only [hmem, forall_eq, Fin.forall_fin_succ, Fin.prod_univ_three]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have hx : x 0 ≠ 0 := left_ne_zero_of_mul_eq_one h0
      simp [h1, h2, hx, eq_inv_of_mul_eq_one_right h0]
    · rintro ⟨hx, h0, h1, h2⟩
      simp at h0 h1 h2
      exact ⟨by rw [h0, mul_inv_cancel₀ hx], h1, h2⟩

/-- Up to a linear change of coordinates of determinant one the chart of a triangle is a chart
around a line. -/
theorem exists_toricChart_eq_chart (σ : Fin 2) :
    ∃ (e e' : Fin 2 → ℂ) (L : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ)), e 0 * e' 1 - e 1 * e' 0 = 1 ∧
      (∀ w : Fin 3 → Fin 3 → ℂ, (Matrix.of fun i => L (w i)).det = (Matrix.of w).det) ∧
      toricChart σ = chart e e' ∘ L := by
  fin_cases σ
  · refine ⟨![1, 0], ![0, 1], .refl ℂ _, by simp, fun w => rfl, funext fun x => ?_⟩
    have h : lineVector ![1, 0] ![0, 1] (x 0) = axisVector 0 (x 0) := funext fun i => by
      fin_cases i <;> simp [lineVector, axisVector]
    refine Prod.ext (by simp [toricChart, chart, h]) (funext fun i => funext fun j => ?_)
    fin_cases j <;> simp [toricChart, chart, h]
  · let f : (Fin 3 → ℂ) →L[ℂ] Fin 3 → ℂ := .pi ![-.proj 0, .proj 2, .proj 1]
    have hf : Function.Involutive f := fun x => funext fun i => by fin_cases i <;> simp [f]
    refine ⟨![0, 1], ![-1, 0], .equivOfInverse f f hf hf, by simp, fun w => ?_, funext fun x => ?_⟩
    · change (Matrix.of fun i => ![-w i 0, w i 2, w i 1]).det = _
      simp [Matrix.det_fin_three]
      ring
    have h : lineVector ![0, 1] ![-1, 0] (-x 0) = axisVector 1 (x 0) := funext fun i => by
      fin_cases i <;> simp [lineVector, axisVector]
    change _ = chart ![0, 1] ![-1, 0] ![-x 0, x 2, x 1]
    refine Prod.ext (by simp [toricChart, chart, h]) (funext fun i => funext fun j => ?_)
    fin_cases j <;> simp [toricChart, chart, h]

/-- **The charts cover the resolved conifold.** -/
theorem iUnion_range_toricChart : ⋃ σ, Set.range (toricChart σ) = resolvedConifold := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun σ => ?_) fun p hp => ?_
  · obtain ⟨e, e', L, h, -, hL⟩ := exists_toricChart_eq_chart σ
    rw [hL]
    rintro _ ⟨x, rfl⟩
    exact chart_mem h (L x)
  · obtain ⟨e, e', h, y, hy, rfl⟩ := exists_chart_eq hp
    have he : lineVector e e' (y 0) = e := funext fun i => by simp [lineVector, hy]
    have he0 : e ≠ 0 := he ▸ lineVector_ne_zero h (y 0)
    obtain ⟨σ, hσ⟩ := Function.ne_iff.1 he0
    rw [Pi.zero_apply] at hσ
    refine Set.mem_iUnion.2 ⟨σ, ![e (σ + 1) / e σ, e σ * ![y 1, y 2] σ, e σ * ![y 1, y 2] (σ + 1)],
      Prod.ext ?_ (funext fun i => funext fun j => ?_)⟩
    · simp only [toricChart, chart, he]
      refine (columnLine_eq_iff (axisVector_ne_zero _ _) he0).2 ?_
      fin_cases σ <;> simp_all [axisVector]
    · simp only [toricChart, chart, he]
      fin_cases σ <;> fin_cases i <;> fin_cases j <;> simp_all [axisVector] <;> field_simp

/-- The differential of a chart after a linear change of coordinates. -/
theorem fderiv_chart_comp {e e' : Fin 2 → ℂ} (h : e 0 * e' 1 - e 1 * e' 0 = 1)
    (L : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ)) (x v : Fin 3 → ℂ) :
    fderiv ℝ (chart e e' ∘ L) x v = fderiv ℝ (chart e e') (L x) (L v) := by
  have hL : HasFDerivAt L ((L : (Fin 3 → ℂ) →L[ℂ] Fin 3 → ℂ).restrictScalars ℝ) x :=
    ((L : (Fin 3 → ℂ) →L[ℂ] Fin 3 → ℂ).restrictScalars ℝ).hasFDerivAt
  rw [((((contDiff_chart h).differentiable (by simp)) (L x)).hasFDerivAt.comp x hL).fderiv]
  rfl

/-- **The charts are holomorphic.** -/
theorem fderiv_toricChart_I_smul (σ : Fin 2) (x v : Fin 3 → ℂ) :
    fderiv ℝ (toricChart σ) x (Complex.I • v) =
      complexStructure (toricChart σ x) (fderiv ℝ (toricChart σ) x v) := by
  obtain ⟨e, e', L, h, -, hL⟩ := exists_toricChart_eq_chart σ
  rw [hL, fderiv_chart_comp h, fderiv_chart_comp h, map_smul, fderiv_chart_I_smul h]
  rfl

/-- **The charts are local coordinates**: their differentials are onto the tangent spaces. -/
theorem range_fderiv_toricChart (σ : Fin 2) (x : Fin 3 → ℂ) :
    Set.range (fderiv ℝ (toricChart σ) x) = resolvedConifoldTangent (toricChart σ x) := by
  obtain ⟨e, e', L, h, -, hL⟩ := exists_toricChart_eq_chart σ
  refine Set.Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, rfl⟩
    rw [hL, fderiv_chart_comp h]
    exact fderiv_chart_mem h (L x) (L v)
  · rw [hL] at hv
    obtain ⟨w, rfl⟩ := exists_fderiv_chart_eq h (L x) hv
    exact ⟨L.symm w, by rw [hL, fderiv_chart_comp h, L.apply_symm_apply]⟩

/-- **The holomorphic volume form is the toric one**: in each chart it is the product of the
differentials of the three coordinates, in the counterclockwise order of the vertices. -/
theorem holomorphicVolume_fderiv_toricChart (σ : Fin 2) (x : Fin 3 → ℂ) (w : Fin 3 → Fin 3 → ℂ) :
    holomorphicVolume (toricChart σ x) (fun i => fderiv ℝ (toricChart σ) x (w i)) =
      (Matrix.of w).det := by
  obtain ⟨e, e', L, h, hdet, hL⟩ := exists_toricChart_eq_chart σ
  rw [← hdet, ← holomorphicVolume_fderiv_chart h (L x), hL]
  simp only [fderiv_chart_comp h, Function.comp_apply]

/-- **The zero section is the curve of the diagonal**: the locus where the coordinates of both ends
of the side `GromovWitten.conifoldCurve` vanish. -/
theorem toricChart_mem_zeroSection_iff (σ : Fin 2) (x : Fin 3 → ℂ) :
    toricChart σ x ∈ zeroSection ↔ ∀ i, GromovWitten.resolvedConifold.vertex σ i ∈
      ({GromovWitten.conifoldCurve.start, GromovWitten.conifoldCurve.finish} : Set (ℤ × ℤ)) →
        x i = 0 := by
  have hmem (i : Fin 3) : GromovWitten.resolvedConifold.vertex σ i ∈
      ({GromovWitten.conifoldCurve.start, GromovWitten.conifoldCurve.finish} : Set (ℤ × ℤ)) ↔
        i ≠ 0 := by
    change GromovWitten.conifoldVertex σ i = (1, 0) ∨ GromovWitten.conifoldVertex σ i = (0, 1) ↔ _
    revert σ i
    decide
  have hσ : toricChart σ x ∈ resolvedConifold :=
    iUnion_range_toricChart ▸ Set.mem_iUnion.2 ⟨σ, x, rfl⟩
  have hz : toricChart σ x ∈ zeroSection ↔ x 1 = 0 ∧ x 2 = 0 := by
    refine (and_iff_right hσ).trans ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have h1 (j : Fin 2) : (if j = σ then x 1 else x 2) = 0 := by
        simpa [toricChart, axisVector] using congrFun (congrFun h0 σ) j
      exact ⟨by simpa using h1 σ, by simpa using h1 (σ + 1)⟩
    · funext i j
      simp [toricChart, h0.1, h0.2]
  rw [hz]
  simp [hmem, Fin.forall_fin_succ]

end SharedLemmasB

/-- **The toric threefold of the two triangles is the total space of `O(-1) ⊕ O(-1)` over `ℙ¹`**,
the resolved conifold in coordinates `ConifoldTransition.resolvedConifold`. This space is covered by
two holomorphic charts `ℂ³`, one for each triangle, with one coordinate for each vertex; they are
glued by the monomials that express the rays of one triangle by those of the other; and the zero
section is the locus on which the coordinates of both ends of the diagonal vanish. -/
theorem GromovWitten.exists_toricCharts_resolvedConifold :
    ∃ c : Fin GromovWitten.resolvedConifold.numTriangles → (Fin 3 → ℂ) →
        (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ),
      ⋃ σ, Set.range (c σ) = ConifoldTransition.resolvedConifold ∧
      (∀ σ x, Set.range (fderiv ℝ (c σ) x) = ConifoldTransition.resolvedConifoldTangent (c σ x) ∧
        ∀ v, fderiv ℝ (c σ) x (Complex.I • v) =
          ConifoldTransition.complexStructure (c σ x) (fderiv ℝ (c σ) x v)) ∧
      (∀ σ τ, ∃ e : Fin 3 → Fin 3 → ℤ,
        (∀ i, (GromovWitten.resolvedConifold.vertex σ i, (1 : ℤ)) =
          ∑ j, e j i • (GromovWitten.resolvedConifold.vertex τ j, (1 : ℤ))) ∧
        ∀ x y, c σ x = c τ y ↔
          (∀ i, GromovWitten.resolvedConifold.vertex σ i ∉
            Set.range (GromovWitten.resolvedConifold.vertex τ) → x i ≠ 0) ∧
              ∀ j, y j = ∏ i, x i ^ e j i) ∧
      ∀ σ x, c σ x ∈ ConifoldTransition.zeroSection ↔
        ∀ i, GromovWitten.resolvedConifold.vertex σ i ∈
          ({GromovWitten.conifoldCurve.start, GromovWitten.conifoldCurve.finish} : Set (ℤ × ℤ)) →
            x i = 0 :=
  ⟨SharedLemmasB.toricChart, SharedLemmasB.iUnion_range_toricChart,
    fun σ x => ⟨SharedLemmasB.range_fderiv_toricChart σ x, SharedLemmasB.fderiv_toricChart_I_smul σ x⟩,
    SharedLemmasB.exists_toricChart_eq_iff, SharedLemmasB.toricChart_mem_zeroSection_iff⟩
