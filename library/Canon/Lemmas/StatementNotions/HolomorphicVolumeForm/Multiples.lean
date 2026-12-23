import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Coordinates

/-!
# Multiples of the standard holomorphic volume form

On tangent vectors of the resolved conifold the standard form is complex linear and nowhere zero,
its product with a holomorphic function is closed, and so is its complex conjugate.
-/

open ConifoldTransition
open scoped ContDiff

noncomputable section

namespace StatementNotions.HolomorphicVolumeForm

/-- The standard form on three tangent vectors of a chart. -/
theorem standardVolume_fderiv_chart {e e' : Fin 2 → ℂ} (h : e 0 * e' 1 - e 1 * e' 0 = 1)
    (y a b c : Fin 3 → ℂ) :
    standardVolume (chart e e' y) ![fderiv ℝ (chart e e') y a, fderiv ℝ (chart e e') y b,
      fderiv ℝ (chart e e') y c] = Matrix.det (Matrix.of ![a, b, c]) := by
  rw [standardVolume_apply, ← holomorphicVolume_fderiv_chart h y]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- The standard form is complex linear on tangent vectors. -/
theorem standardVolume_complexStructure {x u v w : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hu : u ∈ resolvedConifoldTangent x) (hv : v ∈ resolvedConifoldTangent x)
    (hw : w ∈ resolvedConifoldTangent x) :
    standardVolume x ![complexStructure x u, v, w] = Complex.I * standardVolume x ![u, v, w] := by
  obtain ⟨e, e', h, y, -, rfl⟩ := exists_chart_eq hu.1
  obtain ⟨a, rfl⟩ := exists_fderiv_chart_eq h y hu
  obtain ⟨b, rfl⟩ := exists_fderiv_chart_eq h y hv
  obtain ⟨c, rfl⟩ := exists_fderiv_chart_eq h y hw
  rw [← fderiv_chart_I_smul h, standardVolume_fderiv_chart h, standardVolume_fderiv_chart h,
    Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  ring

/-- The standard form is nowhere zero on tangent vectors. -/
theorem exists_standardVolume_ne_zero {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hx : x ∈ resolvedConifold) :
    ∃ u ∈ resolvedConifoldTangent x, ∃ v ∈ resolvedConifoldTangent x,
      ∃ w ∈ resolvedConifoldTangent x, standardVolume x ![u, v, w] ≠ 0 := by
  obtain ⟨e, e', h, y, -, rfl⟩ := exists_chart_eq hx
  refine ⟨_, fderiv_chart_mem h y (Pi.single 0 1), _, fderiv_chart_mem h y (Pi.single 1 1), _,
    fderiv_chart_mem h y (Pi.single 2 1), ?_⟩
  rw [standardVolume_fderiv_chart h]
  simp [Matrix.det_fin_three]

/-- The product of the standard form with a holomorphic function is closed on tangent vectors. -/
theorem extDeriv_smul_standardVolume_eq_zero {k : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) → ℂ}
    (hk : ContDiff ℝ ∞ k) (hJ : ∀ x, ∀ v ∈ resolvedConifoldTangent x,
      fderiv ℝ k x (complexStructure x v) = Complex.I * fderiv ℝ k x v)
    {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : x ∈ resolvedConifold)
    {v : Fin 4 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hv : ∀ i, v i ∈ resolvedConifoldTangent x) :
    extDeriv (fun x => k x • standardVolume x) x v = 0 := by
  obtain ⟨e, e', h, y, -, rfl⟩ := exists_chart_eq hx
  choose w hw using fun i => exists_fderiv_chart_eq h y (hv i)
  have hs : ContDiff ℝ ∞ fun x => k x • standardVolume x := hk.smul contDiff_standardVolume
  have hdet : ∀ y w, (k (chart e e' y) • standardVolume (chart e e' y))
      (fun i => fderiv ℝ (chart e e') y (w i)) = k (chart e e' y) * Matrix.det (Matrix.of w) :=
    fun y w => by
      rw [ContinuousAlternatingMap.smul_apply, standardVolume_apply, holomorphicVolume_fderiv_chart h,
        smul_eq_mul]
  have hcoef : coefficient (fun x => k x • standardVolume x) e e' = k ∘ chart e e' :=
    funext fun y => (hdet y _).trans (by
      rw [show Matrix.of (fun i => Pi.single i (1 : ℂ)) = (1 : Matrix (Fin 3) (Fin 3) ℂ) from
        Matrix.ext fun i j => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], Matrix.det_one,
        mul_one]
      rfl)
  rw [← funext hw, extDeriv_chart h hs fun y w => (hdet y w).trans (by rw [hcoef]; rfl)]
  refine (sum_mul_det_eq_zero_iff _).2 (fun a => ?_) w
  rw [hcoef, fderiv_comp y (hk.differentiable (by simp) _) ((contDiff_chart h).differentiable (by simp) y),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, fderiv_chart_I_smul h]
  exact hJ _ _ (fderiv_chart_mem h y a)

/-- The complex conjugate of the standard form, a form of type `(0, 3)`. -/
def conjVolume (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 3]→L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (standardVolume x)

theorem conjVolume_apply (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    conjVolume x v = starRingEnd ℂ (standardVolume x v) := rfl

theorem contDiff_conjVolume : ContDiff ℝ ∞ conjVolume :=
  contDiff_of_apply fun v => Complex.conjCLE.contDiff.comp
    ((ContinuousAlternatingMap.apply ℝ _ ℂ v).contDiff.comp contDiff_standardVolume)

/-- The complex conjugate of the standard form is closed on tangent vectors. -/
theorem extDeriv_conjVolume_eq_zero {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hx : x ∈ resolvedConifold) {v : Fin 4 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hv : ∀ i, v i ∈ resolvedConifoldTangent x) : extDeriv conjVolume x v = 0 := by
  have h0 : extDeriv standardVolume x v = 0 := by
    simpa using extDeriv_smul_standardVolume_eq_zero (k := fun _ => 1) contDiff_const
      (fun x v _ => by simp) hx hv
  rw [extDeriv_apply (contDiff_standardVolume.differentiable (by simp) x)] at h0
  rw [extDeriv_apply (contDiff_conjVolume.differentiable (by simp) x), ← map_zero (starRingEnd ℂ), ← h0,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fun y => standardVolume y (i.removeNth v)) x :=
    ((ContinuousAlternatingMap.apply ℝ _ ℂ (i.removeNth v)).contDiff.comp
      contDiff_standardVolume).differentiable (by simp) x
  have hc := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => conjVolume y (i.removeNth v)) x = _ at hc
  rw [hc]
  simp

/-- The point over the north pole with the vectors `(w, 0)` and `0`. -/
theorem northPoint_mem (w : ℂ) :
    ((![0, 0, 1], ![![w, 0], 0]) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∈ resolvedConifold := by
  constructor
  · simp [dotProduct, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lineProjection, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Changing the first vector is a tangent vector. -/
theorem northPoint_tangent (w v : ℂ) : ((0, ![![v, 0], 0]) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∈
    resolvedConifoldTangent (![0, 0, 1], ![![w, 0], 0]) := by
  have h0 : lineProjectionDeriv 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lineProjectionDeriv]
  refine ⟨northPoint_mem w, by simp, ?_⟩
  rw [h0, zero_mul, zero_add]
  exact (northPoint_mem v).2

/-- The first entry of the matrix of a point. -/
def entry : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ)))

/-- The derivative of the first entry. -/
theorem fderiv_entry (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    fderiv ℝ (fun x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) => x.2 0 0) x = entry :=
  entry.fderiv

end StatementNotions.HolomorphicVolumeForm
