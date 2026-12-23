/-
Cayley coordinates on powers of SL₂(ℂ).
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.LocalRigidity
import Mathlib.Analysis.Analytic.Constructions

/-!
# Cayley coordinates

Near a tuple of matrices of determinant one the tuples of determinant one are parametrised
holomorphically by tuples of traceless matrices through `V ↦ (1 - V) (1 + V)⁻¹`, translated.

## Main results

* `FarTopology.SkeinFloer.cayley_cayley`, `FarTopology.SkeinFloer.det_cayley`,
  `FarTopology.SkeinFloer.trace_cayley`: the properties of the transform.
* `FarTopology.SkeinFloer.exists_cayleyChart`: the chart, with the properties that
  `FarTopology.SkeinFloer.exists_orbit_germ` asks for.
-/

open Matrix Filter Topology

namespace FarTopology.SkeinFloer

/-- The Cayley transform of a `2 × 2` matrix. -/
noncomputable def cayley (V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 - V) * Ring.inverse (1 + V)

/-- The Cayley transform is an involution where it is defined. -/
theorem cayley_cayley {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : (1 + V).det ≠ 0) :
    cayley (cayley V) = V := by
  have hu : IsUnit (1 + V) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hV)
  set J := Ring.inverse (1 + V) with hJ
  have hJ1 : (1 + V) * J = 1 := Ring.mul_inverse_cancel _ hu
  have hJ2 : J * (1 + V) = 1 := Ring.inverse_mul_cancel _ hu
  have hplus : 1 + cayley V = (2 : ℂ) • J := by
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) + cayley V = (1 + V) * J + (1 - V) * J by
      rw [hJ1]; rfl, ← add_mul, add_add_sub_cancel, two_smul ℂ, add_mul, one_mul]
  have hminus : 1 - cayley V = ((2 : ℂ) • V) * J := by
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) - cayley V = (1 + V) * J - (1 - V) * J by
      rw [hJ1]; rfl, ← sub_mul, add_sub_sub_cancel, two_smul ℂ]
  let U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨(2 : ℂ) • J, (2 : ℂ)⁻¹ • (1 + V),
      by rw [Matrix.smul_mul, Matrix.mul_smul, hJ2, smul_smul]; norm_num,
      by rw [Matrix.smul_mul, Matrix.mul_smul, hJ1, smul_smul]; norm_num⟩
  calc cayley (cayley V) = (1 - cayley V) * Ring.inverse (1 + cayley V) := rfl
    _ = (((2 : ℂ) • V) * J) * ((2 : ℂ)⁻¹ • (1 + V)) := by
      rw [hminus, hplus]
      congr 1
      exact Ring.inverse_unit U
    _ = V := by
      rw [mul_assoc, Matrix.mul_smul, hJ2]
      simp [smul_smul]

/-- The Cayley transform of a traceless matrix has determinant one. -/
theorem det_cayley {V : Matrix (Fin 2) (Fin 2) ℂ} (htr : V.trace = 0) (hV : (1 + V).det ≠ 0) :
    (cayley V).det = 1 := by
  have hu : IsUnit (1 + V) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hV)
  have h : (1 - V).det = (1 + V).det := by
    have h2 : V 0 0 + V 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    linear_combination (-2 : ℂ) * h2
  have hJ : (1 + V).det * (Ring.inverse (1 + V)).det = 1 := by
    rw [← Matrix.det_mul, Ring.mul_inverse_cancel _ hu, Matrix.det_one]
  rw [cayley, Matrix.det_mul, h, hJ]

/-- The Cayley transform of a matrix of determinant one is traceless. -/
theorem trace_cayley {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1) :
    (cayley M).trace = 0 := by
  rw [cayley, ← Matrix.nonsing_inv_eq_ringInverse, Matrix.inv_def, Matrix.mul_smul,
    Matrix.trace_smul]
  have h2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rwa [Matrix.det_fin_two] at hM
  have h : ((1 - M) * (1 + M).adjugate).trace = 0 := by
    simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-2 : ℂ) * h2
  rw [h, smul_zero]

open scoped Matrix.Norms.Operator in
/-- The Cayley transform is analytic where it is defined. -/
theorem analyticAt_cayley {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : (1 + V).det ≠ 0) :
    AnalyticAt ℂ cayley V := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hV)
  exact (analyticAt_const.sub analyticAt_id).mul
    (AnalyticAt.comp_of_eq (g := (Ring.inverse : Matrix (Fin 2) (Fin 2) ℂ → _))
      (analyticAt_inverse (𝕜 := ℂ) u) (analyticAt_const.add analyticAt_id) hu.symm)

open scoped Matrix.Norms.Operator in
/-- **Cayley coordinates** at a tuple of matrices of determinant one. -/
theorem exists_cayleyChart {ι : Type*} [Fintype ι] (x₀ : ι → SpecialLinearGroup (Fin 2) ℂ) :
    ∃ (φ : (ι → Fin 3 → ℂ) → ι → Matrix (Fin 2) (Fin 2) ℂ)
      (π : (ι → Matrix (Fin 2) (Fin 2) ℂ) → ι → Fin 3 → ℂ),
      φ 0 = (fun i => (x₀ i).1) ∧ π (fun i => (x₀ i).1) = 0 ∧
      AnalyticAt ℂ φ 0 ∧ AnalyticAt ℂ π (fun i => (x₀ i).1) ∧
      Function.Injective (fderiv ℂ φ 0) ∧ (∀ᶠ q in 𝓝 0, ∀ i, (φ q i).det = 1) ∧
      (∀ᶠ q in 𝓝 0, π (φ q) = q) ∧
      ∀ᶠ x in 𝓝 (fun i => (x₀ i).1), (∀ i, (x i).det = 1) → φ (π x) = x := by
  let T : (Fin 3 → ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun v => !![v 0, v 1; v 2, -v 0]
      map_add' := fun v w => by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
      map_smul' := fun c v => by ext i j; fin_cases i <;> fin_cases j <;> simp }
  let K : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] (Fin 3 → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun M => ![M 0 0, M 0 1, M 1 0]
      map_add' := fun M N => by ext i; fin_cases i <;> simp
      map_smul' := fun c M => by ext i; fin_cases i <;> simp }
  have hKT : ∀ v, K (T v) = v := fun v => by ext i; fin_cases i <;> simp [K, T]
  have hTK : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.trace = 0 → T (K M) = M := fun M hM => by
    have h : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right (by
      simpa [Matrix.trace_fin_two] using hM)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, T, h]
  have hTtr : ∀ v, (T v).trace = 0 := fun v => by simp [T, Matrix.trace_fin_two]
  let φ : (ι → Fin 3 → ℂ) → ι → Matrix (Fin 2) (Fin 2) ℂ := fun q i =>
    cayley (T (q i)) * (x₀ i).1
  let π : (ι → Matrix (Fin 2) (Fin 2) ℂ) → ι → Fin 3 → ℂ := fun x i =>
    K (cayley (x i * (x₀ i).1.adjugate))
  have hadj : ∀ i, (x₀ i).1 * (x₀ i).1.adjugate = 1 := fun i => by
    rw [Matrix.mul_adjugate, (x₀ i).2, one_smul]
  have hadj' : ∀ i, (x₀ i).1.adjugate * (x₀ i).1 = 1 := fun i => by
    rw [Matrix.adjugate_mul, (x₀ i).2, one_smul]
  have hc0 : cayley (0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by simp [cayley]
  have hc1 : cayley (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by simp [cayley]
  have h11 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + 1).det ≠ 0 := by
    rw [← two_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), Matrix.det_smul, Matrix.det_one, mul_one]
    norm_num
  have hφa : AnalyticAt ℂ φ 0 := analyticAt_pi_iff.2 fun i =>
    ((AnalyticAt.comp_of_eq (analyticAt_cayley (V := 0) (by simp))
      ((T.analyticAt _).comp ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : ι => Fin 3 → ℂ) i).analyticAt 0)) (map_zero T)).mul analyticAt_const)
  have hπa : AnalyticAt ℂ π (fun i => (x₀ i).1) := analyticAt_pi_iff.2 fun i => by
    refine (K.analyticAt _).comp (AnalyticAt.comp_of_eq (analyticAt_cayley h11)
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => Matrix (Fin 2) (Fin 2) ℂ)
        i).analyticAt _).mul analyticAt_const) ?_)
    simp [hadj i]
  have hTne : ∀ᶠ q : ι → Fin 3 → ℂ in 𝓝 0, ∀ i, (1 + T (q i)).det ≠ 0 :=
    eventually_all.2 fun i => (((continuous_const.add (T.continuous.comp
      (continuous_apply i)))).matrix_det.continuousAt).eventually_ne (by simp)
  have hxne : ∀ᶠ x in 𝓝 (fun i => (x₀ i).1), ∀ i, (1 + x i * (x₀ i).1.adjugate).det ≠ 0 :=
    eventually_all.2 fun i => ((continuous_const.add ((continuous_apply i).matrix_mul
      continuous_const)).matrix_det.continuousAt).eventually_ne (by simpa [hadj i] using h11)
  have hleft : ∀ᶠ q in 𝓝 0, π (φ q) = q := by
    filter_upwards [hTne] with q hq
    funext i
    change K (cayley (cayley (T (q i)) * (x₀ i).1 * (x₀ i).1.adjugate)) = q i
    rw [mul_assoc, hadj, mul_one, cayley_cayley (hq i), hKT]
  refine ⟨φ, π, funext fun i => by simp [φ, map_zero T, hc0],
    funext fun i => by simp [π, hadj, hc1],
    hφa, hπa, ?_, ?_, hleft, ?_⟩
  · have hd : HasFDerivAt (π ∘ φ) ((fderiv ℂ π (φ 0)).comp (fderiv ℂ φ 0)) 0 := by
      refine HasFDerivAt.comp (g := π) 0 ?_ hφa.differentiableAt.hasFDerivAt
      rw [show φ 0 = fun i => (x₀ i).1 from funext fun i => by simp [φ, hc0]]
      exact hπa.differentiableAt.hasFDerivAt
    have h := hd.unique ((hasFDerivAt_id (0 : ι → Fin 3 → ℂ)).congr_of_eventuallyEq hleft)
    exact Function.LeftInverse.injective (g := fderiv ℂ π (φ 0)) fun v => DFunLike.congr_fun h v
  · filter_upwards [hTne] with q hq i
    simp only [φ, Matrix.det_mul, det_cayley (hTtr _) (hq i), (x₀ i).2, mul_one]
  · filter_upwards [hxne] with x hx hdet
    funext i
    have hM : (x i * (x₀ i).1.adjugate).det = 1 := by
      rw [Matrix.det_mul, hdet i, Matrix.det_adjugate, (x₀ i).2]
      simp
    change cayley (T (K (cayley (x i * (x₀ i).1.adjugate)))) * (x₀ i).1 = x i
    rw [hTK _ (trace_cayley hM), cayley_cayley (hx i), mul_assoc, hadj', mul_one]

end FarTopology.SkeinFloer
