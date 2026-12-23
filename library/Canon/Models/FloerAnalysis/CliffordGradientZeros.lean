/-
The standard zeros of the gradient-like field of the Clifford torus.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.Models.FloerAnalysis.CliffordGradientField

/-!
# The zeros of the Clifford gradient-like field

About a point `(± 1, 0, 0, 0)` the quotients `x₂ / √P`, `x₃ / √P` and twice the tangent of half
the angle from the point are coordinates of the sphere in which the field is linear with
eigenvalues `± 1`; about `(0, 0, ± 1, 0)` the same after exchanging the two planes.

## Main results

* `FloerAnalysis.CliffordGradient.hasStandardZero_fst`,
  `FloerAnalysis.CliffordGradient.hasStandardZero_snd`: the four standard zeros.
-/

open scoped Manifold ContDiff Topology
open Set Metric Real Module

noncomputable section

namespace FloerAnalysis.CliffordGradient

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The coordinates about `(s, 0, 0, 0)`. -/
def axisCoord (s : ℝ) (x : E4) : E3 :=
  !₂[x 2 / √(normFst x), x 3 / √(normFst x), 2 * x 1 / (√(normFst x) + s * x 0)]

/-- The inverse of the coordinates about `(s, 0, 0, 0)`. -/
def axisInv (s : ℝ) (z : E3) : E4 :=
  (√(1 + z 0 ^ 2 + z 1 ^ 2))⁻¹ •
    !₂[s * (4 - z 2 ^ 2) / (4 + z 2 ^ 2), 4 * z 2 / (4 + z 2 ^ 2), z 0, z 1]

/-- The domain of the coordinates about `(s, 0, 0, 0)`. -/
def axisDomain (s : ℝ) : Set E4 :=
  {x | 3 / 4 < normFst x ∧ 0 < √(normFst x) + s * x 0}

theorem isOpen_axisDomain (s : ℝ) : IsOpen (axisDomain s) := by
  have := contDiff_normFst.continuous
  have h : Continuous fun x : E4 => √(normFst x) + s * x 0 := by fun_prop
  exact (isOpen_lt continuous_const this).inter (isOpen_lt continuous_const h)

theorem contDiffOn_axisCoord (s : ℝ) : ContDiffOn ℝ ∞ (axisCoord s) (axisDomain s) := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  have hP : (0 : ℝ) < normFst x := lt_trans (by norm_num) hx.1
  have h1 : ContDiffAt ℝ ∞ (fun x : E4 => √(normFst x)) x :=
    contDiff_normFst.contDiffAt.sqrt hP.ne'
  have h1' : √(normFst x) ≠ 0 := sqrt_ne_zero'.2 hP
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun y : E4 => y i) x := fun i => contDiffAt_piLp_apply 2
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact (hc 2).div h1 h1'
  · exact (hc 3).div h1 h1'
  · exact (contDiffAt_const.mul (hc 1)).div (h1.add (contDiffAt_const.mul (hc 0))) hx.2.ne'

theorem contDiff_axisInv (s : ℝ) : ContDiff ℝ ∞ (axisInv s) := by
  have h0 : ∀ z : E3, (4 : ℝ) + z 2 ^ 2 ≠ 0 := fun z => by positivity
  have hc : ∀ i, ContDiff ℝ ∞ fun z : E3 => z i := fun i => contDiff_piLp_apply 2
  refine ((contDiff_const.add ((hc 0).pow 2)).add ((hc 1).pow 2)).sqrt (fun z => by positivity)
    |>.inv (fun z => (sqrt_pos.2 (by positivity)).ne') |>.smul (contDiff_piLp' 2 fun i => ?_)
  fin_cases i
  · exact (contDiff_const.mul (contDiff_const.sub ((hc 2).pow 2))).div
      (contDiff_const.add ((hc 2).pow 2)) h0
  · exact (contDiff_const.mul (hc 2)).div (contDiff_const.add ((hc 2).pow 2)) h0
  · exact hc 0
  · exact hc 1

variable {s : ℝ} (hs : s * s = 1)

include hs

theorem sum_sq_axisInv (z : E3) :
    axisInv s z 0 ^ 2 + axisInv s z 1 ^ 2 + axisInv s z 2 ^ 2 + axisInv s z 3 ^ 2 = 1 := by
  have h0 : (4 : ℝ) + z 2 ^ 2 ≠ 0 := by positivity
  have hN : (0 : ℝ) < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
  have hN' := (sqrt_pos.2 hN).ne'
  have hsq := sq_sqrt hN.le
  simp only [axisInv, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp
  linear_combination (4 - z 2 ^ 2) ^ 2 * hs - (4 + z 2 ^ 2) ^ 2 * hsq

theorem normFst_axisInv (z : E3) : normFst (axisInv s z) = (1 + z 0 ^ 2 + z 1 ^ 2)⁻¹ := by
  have h0 : (4 : ℝ) + z 2 ^ 2 ≠ 0 := by positivity
  have hN : (0 : ℝ) < 1 + z 0 ^ 2 + z 1 ^ 2 := by positivity
  have hsq := sq_sqrt hN.le
  simp only [normFst, axisInv, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_pow, inv_pow, hsq, ← mul_add]
  field_simp
  linear_combination (4 - z 2 ^ 2) ^ 2 * hs

theorem sqrt_add_axisInv (z : E3) : √(normFst (axisInv s z)) + s * axisInv s z 0 =
    (√(1 + z 0 ^ 2 + z 1 ^ 2))⁻¹ * (8 / (4 + z 2 ^ 2)) := by
  have h0 : (4 : ℝ) + z 2 ^ 2 ≠ 0 := by positivity
  rw [normFst_axisInv hs, sqrt_inv]
  simp only [axisInv, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  field_simp
  linear_combination (4 - z 2 ^ 2) * hs

theorem mem_axisDomain_axisInv {z : E3} (hz : z 0 ^ 2 + z 1 ^ 2 < 1 / 3) :
    axisInv s z ∈ axisDomain s := by
  refine ⟨?_, ?_⟩
  · rw [normFst_axisInv hs, lt_inv_comm₀ (by norm_num) (by positivity)]
    linarith
  · rw [sqrt_add_axisInv hs]
    positivity

theorem axisCoord_axisInv (z : E3) : axisCoord s (axisInv s z) = z := by
  have h0 : (4 : ℝ) + z 2 ^ 2 ≠ 0 := by positivity
  have hN := (sqrt_pos.2 (show (0 : ℝ) < 1 + z 0 ^ 2 + z 1 ^ 2 by positivity)).ne'
  ext i
  fin_cases i
  · simp only [axisCoord, normFst_axisInv hs, sqrt_inv]
    simp [axisInv]
    field_simp
  · simp only [axisCoord, normFst_axisInv hs, sqrt_inv]
    simp [axisInv]
    field_simp
  · simp only [axisCoord, sqrt_add_axisInv hs]
    simp [axisInv]
    field_simp
    ring

theorem axisInv_axisCoord {x : E4} (hx : x ∈ axisDomain s)
    (hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) : axisInv s (axisCoord s x) = x := by
  obtain ⟨hP, hd⟩ := hx
  have hP0 : (0 : ℝ) < normFst x := lt_trans (by norm_num) hP
  have hR := (sqrt_pos.2 hP0).ne'
  have hsq := sq_sqrt hP0.le
  have hPdef : normFst x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have hN : √(1 + axisCoord s x 0 ^ 2 + axisCoord s x 1 ^ 2) = (√(normFst x))⁻¹ := by
    rw [← sqrt_inv]
    congr 1
    simp only [axisCoord, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, hsq]
    field_simp
    rw [normFst]
    linarith
  have hu : 4 + axisCoord s x 2 ^ 2 =
      8 * √(normFst x) / (√(normFst x) + s * x 0) := by
    simp only [axisCoord, Matrix.cons_val, div_pow]
    field_simp
    linear_combination (-4) * hPdef - 4 * hsq + (4 * x 0 ^ 2) * hs
  ext i
  simp only [axisInv, hN, inv_inv, hu]
  fin_cases i
  · simp [axisCoord, div_pow]
    field_simp
    linear_combination (4 * s) * hPdef + (4 * s) * hsq +
      (4 * s * x 0 ^ 2 + 8 * √(normFst x) * x 0) * hs
  · simp [axisCoord]
    field_simp
    ring
  · simp [axisCoord]
    field_simp
  · simp [axisCoord]
    field_simp

/-- The derivative of the coordinates along a vector `W` that raises `log (P / Q)` at the speed
`2 τ` and turns the angle at the speed `μ`. -/
theorem fderiv_axisCoord {τ μ : ℝ} {x W : E4} (hx : x ∈ axisDomain s)
    (hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1)
    (h0 : s * W 0 = τ * normSnd x * (s * x 0) + μ * x 1 ^ 2 / √(normFst x))
    (h1 : W 1 = τ * normSnd x * x 1 - μ * (s * x 0) * x 1 / √(normFst x))
    (h2 : W 2 = -τ * normFst x * x 2) (h3 : W 3 = -τ * normFst x * x 3) (i : Fin 3) :
    fderiv ℝ (axisCoord s) x W i = (![-τ, -τ, -μ] : Fin 3 → ℝ) i * axisCoord s x i := by
  obtain ⟨hP, hd⟩ := hx
  have hP0 : (0 : ℝ) < normFst x := lt_trans (by norm_num) hP
  have hR := (sqrt_pos.2 hP0).ne'
  have hsq := (sq_sqrt hP0.le).trans (rfl : normFst x = x 0 ^ 2 + x 1 ^ 2)
  have hQ : normSnd x + normFst x = 1 := by rw [normFst, normSnd]; linarith
  have hl : ∀ k : Fin 4, HasDerivAt (fun t : ℝ => x k + t * W k) (W k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (W k)).const_add (x k)
  have hsum' : x 0 * W 0 + x 1 * W 1 = τ * normSnd x * normFst x := by
    rw [h1]
    simp only [normFst] at h0 ⊢
    linear_combination (s * x 0) * h0 - (x 0 * W 0 - τ * normSnd x * x 0 ^ 2) * hs
  have hS : HasDerivAt (fun t : ℝ => √((x 0 + t * W 0) ^ 2 + (x 1 + t * W 1) ^ 2))
      (τ * normSnd x * √(normFst x)) 0 := by
    refine ((((hl 0).pow 2).add ((hl 1).pow 2)).sqrt ?_).congr_deriv ?_
    · simpa [normFst] using hP0.ne'
    · simp only [Pi.add_apply, Pi.pow_apply, zero_mul, add_zero, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one, normFst] at *
      field_simp
      linear_combination hsum' - (τ * normSnd x) * hsq
  have hS0 : √((x 0 + 0 * W 0) ^ 2 + (x 1 + 0 * W 1) ^ 2) = √(normFst x) := by simp [normFst]
  have hD := hS.add ((hl 0).const_mul s)
  have hdiv : ∀ k : Fin 4,
      HasDerivAt (fun t : ℝ => (x k + t * W k) / √((x 0 + t * W 0) ^ 2 + (x 1 + t * W 1) ^ 2))
        ((W k * √(normFst x) - x k * (τ * normSnd x * √(normFst x))) / √(normFst x) ^ 2) 0 :=
    fun k => ((hl k).div hS (by rw [hS0]; exact hR)).congr_deriv (by simp [normFst])
  have hu : HasDerivAt (fun t : ℝ => 2 * (x 1 + t * W 1) /
      (√((x 0 + t * W 0) ^ 2 + (x 1 + t * W 1) ^ 2) + s * (x 0 + t * W 0)))
      (-μ * (2 * x 1 / (√(normFst x) + s * x 0))) 0 := by
    refine (((hl 1).const_mul 2).div hD (by simpa [normFst] using hd.ne')).congr_deriv ?_
    simp only [Pi.add_apply, zero_mul, add_zero]
    rw [h0, h1]
    simp only [normFst] at hd hsq hR ⊢
    field_simp
    linear_combination (μ * x 1) * hsq - (μ * x 1 * x 0 ^ 2) * hs
  have hline : HasDerivAt (fun t : ℝ => x + t • W) W 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add x
  have hF : HasDerivAt (fun t : ℝ => axisCoord s (x + t • W) i)
      (fderiv ℝ (axisCoord s) x W i) 0 :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt 0
      (((contDiffOn_axisCoord s).contDiffAt
        ((isOpen_axisDomain s).mem_nhds ⟨hP, hd⟩) |>.differentiableAt (by simp)).hasFDerivAt
          |>.comp_hasDerivAt_of_eq 0 hline (by simp)))
  fin_cases i
  · refine hF.unique ((hdiv 2).congr_deriv ?_ |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [axisCoord, normFst]))
    simp [axisCoord, h2]
    field_simp
    linear_combination (-τ * x 2) * hQ
  · refine hF.unique ((hdiv 3).congr_deriv ?_ |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [axisCoord, normFst]))
    simp [axisCoord, h3]
    field_simp
    linear_combination (-τ * x 3) * hQ
  · refine hF.unique (hu.congr_deriv ?_ |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [axisCoord, normFst]))
    simp [axisCoord]

/-- A linear symmetry of the sphere and an order of the coordinates give a standard zero. -/
theorem hasStandardZero_aux {τ μ : ℝ} {p : S3} {k : ℕ} (L : E4 →L[ℝ] E4)
    (hL : ∀ x, L (L x) = x)
    (hLs : ∀ x, L x 0 ^ 2 + L x 1 ^ 2 + L x 2 ^ 2 + L x 3 ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
    (σ : Equiv.Perm (Fin 3)) (hp : L p = !₂[s, 0, 0, 0])
    (hk : ∀ i : Fin 3, (if (i : ℕ) < k then (-1 : ℝ) else 1) =
      (![-τ, -τ, -μ] : Fin 3 → ℝ) (σ i))
    (hW : ∀ q : S3, L q ∈ axisDomain s →
      s * L (V q) 0 = τ * normSnd (L q) * (s * L q 0) + μ * L q 1 ^ 2 / √(normFst (L q)) ∧
      L (V q) 1 = τ * normSnd (L q) * L q 1 - μ * (s * L q 0) * L q 1 / √(normFst (L q)) ∧
      L (V q) 2 = -τ * normFst (L q) * L q 2 ∧ L (V q) 3 = -τ * normFst (L q) * L q 3) :
    HeegaardFloer.IsGeneratorSpinClass.HasStandardZero (SphereVectorField.field V) p k := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let π₁ : E3 → E3 := fun z => WithLp.toLp 2 fun i => z (σ i)
  let π₂ : E3 → E3 := fun z => WithLp.toLp 2 fun i => z (σ.symm i)
  have hπ₁ : ContDiff ℝ ∞ π₁ := contDiff_piLp' 2 fun i => contDiff_piLp_apply 2
  have hπ₂ : ContDiff ℝ ∞ π₂ := contDiff_piLp' 2 fun i => contDiff_piLp_apply 2
  have h12 : ∀ z, π₁ (π₂ z) = z := fun z => by ext i; simp [π₁, π₂]
  have h21 : ∀ z, π₂ (π₁ z) = z := fun z => by ext i; simp [π₁, π₂]
  have hinv : ∀ z : E3, L (axisInv s z) ∈ sphere (0 : E4) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
    simp only [norm_eq_abs, sq_abs, Fin.sum_univ_four]
    rw [hLs, sum_sq_axisInv hs]
  let e : OpenPartialHomeomorph S3 E3 :=
    { toFun := fun q => π₁ (axisCoord s (L q))
      invFun := fun z => ⟨L (axisInv s (π₂ z)), hinv _⟩
      source := {q | L q ∈ axisDomain s}
      target := {z | π₂ z 0 ^ 2 + π₂ z 1 ^ 2 < 1 / 3}
      map_source' := fun q hq => by
        show π₂ (π₁ _) 0 ^ 2 + π₂ (π₁ _) 1 ^ 2 < 1 / 3
        rw [h21]
        obtain ⟨hP, -⟩ := hq
        have hsum := (hLs q).trans (Manifold.sum_sq_of_mem_sphere_fin_four q)
        simp only [axisCoord, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow,
          sq_sqrt (le_of_lt (lt_trans (by norm_num) hP))]
        rw [← add_div, div_lt_iff₀ (lt_trans (by norm_num) hP)]
        rw [normFst] at hP ⊢
        linarith
      map_target' := fun z hz => by
        show L (L _) ∈ axisDomain s
        rw [hL]
        exact mem_axisDomain_axisInv hs hz
      left_inv' := fun q hq => Subtype.ext (by
        show L (axisInv s (π₂ (π₁ _))) = _
        rw [h21, axisInv_axisCoord hs hq
          ((hLs q).trans (Manifold.sum_sq_of_mem_sphere_fin_four q)), hL])
      right_inv' := fun z _ => by
        show π₁ (axisCoord s (L (L _))) = z
        rw [hL, axisCoord_axisInv hs, h12]
      open_source := (isOpen_axisDomain s).preimage (L.continuous.comp continuous_subtype_val)
      open_target := isOpen_lt (by
        have := hπ₂.continuous
        fun_prop) continuous_const
      continuousOn_toFun := hπ₁.continuous.comp_continuousOn
        ((contDiffOn_axisCoord s).continuousOn.comp
          (L.continuous.comp continuous_subtype_val).continuousOn fun q hq => hq)
      continuousOn_invFun := ((L.continuous.comp
        ((contDiff_axisInv s).continuous.comp hπ₂.continuous)).subtype_mk _).continuousOn }
  have hmem : L (p : E4) ∈ axisDomain s := by
    rw [hp]
    refine ⟨?_, ?_⟩ <;> simp [normFst, pow_two, hs]
    norm_num
  refine ⟨e, e.mem_maximalAtlas_of_contMDiffOn ?_ ?_, hmem, ?_, fun q hq => ?_⟩
  · intro q hq
    exact (((hπ₁.contDiffAt.comp _
      ((contDiffOn_axisCoord s).contDiffAt ((isOpen_axisDomain s).mem_nhds hq))).comp _
        L.contDiff.contDiffAt).contMDiffAt.comp q (contMDiff_coe_sphere q)).contMDiffWithinAt
  · exact (((L.contDiff.comp ((contDiff_axisInv s).comp hπ₂)).contMDiff.codRestrict_sphere
      fun z => hinv _)).contMDiffOn
  · show π₁ (axisCoord s (L p)) = 0
    rw [hp]
    ext i
    have : ∀ j : Fin 3, axisCoord s !₂[s, 0, 0, 0] j = 0 := fun j => by
      fin_cases j <;> simp [axisCoord]
    simpa [π₁] using this (σ i)
  · have hd : DifferentiableAt ℝ (fun x => π₁ (axisCoord s (L x))) (q : E4) :=
      ((hπ₁.contDiffAt.comp _
        ((contDiffOn_axisCoord s).contDiffAt ((isOpen_axisDomain s).mem_nhds hq))).comp _
          L.contDiff.contDiffAt).differentiableAt (by simp)
    rw [show (e : S3 → E3) = (fun x => π₁ (axisCoord s (L x))) ∘ Subtype.val from rfl,
      SphereVectorField.mfderiv_comp_field inner_V q hd]
    obtain ⟨w0, w1, w2, w3⟩ := hW q hq
    have hF := ((contDiffOn_axisCoord s).contDiffAt
      ((isOpen_axisDomain s).mem_nhds hq)).differentiableAt (by simp)
    ext i
    have hi : HasFDerivAt (fun x => π₁ (axisCoord s (L x)) i)
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) (σ i)).comp
          ((fderiv ℝ (axisCoord s) (L q)).comp L)) (q : E4) := by
      exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (σ i)).hasFDerivAt.comp _
        (hF.hasFDerivAt.comp _ L.hasFDerivAt)
    have hh := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp _ hd.hasFDerivAt
    have h1 := congrArg (fun T : E4 →L[ℝ] ℝ => T (V q)) (hh.unique hi)
    simp only [ContinuousLinearMap.comp_apply] at h1
    refine Eq.trans h1 ?_
    have hf := fderiv_axisCoord hs hq
      ((hLs q).trans (Manifold.sum_sq_of_mem_sphere_fin_four q)) w0 w1 w2 w3 (σ i)
    simpa [hk i, π₁] using hf

omit hs

/-- The sink and the upper saddle. -/
theorem hasStandardZero_fst {s : ℝ} (hs : s = 1 ∨ s = -1) {p : S3}
    (hp : (p : E4) = !₂[s, 0, 0, 0]) {k : ℕ} (hk : s = 1 ∧ k = 3 ∨ s = -1 ∧ k = 2) :
    HeegaardFloer.IsGeneratorSpinClass.HasStandardZero (SphereVectorField.field V) p k := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine hasStandardZero_aux hs2 (τ := 1) (μ := s) (ContinuousLinearMap.id ℝ E4) (fun x => rfl)
    (fun x => rfl) (Equiv.refl _) hp (fun i => ?_) fun q hq => ?_
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp
  · obtain ⟨hP, hd⟩ := hq
    simp only [ContinuousLinearMap.id_apply] at hP hd ⊢
    have hQ : speed (normSnd q) = 0 :=
      speed_eq_zero (by linarith [normFst_add_normSnd q])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [V_apply_zero, speed_eq_inv_sqrt hP.le]
      ring
    · rw [V_apply_one, speed_eq_inv_sqrt hP.le, show s * (s * (q : E4) 0) = (q : E4) 0 by
        rw [← mul_assoc, hs2, one_mul]]
      ring
    · rw [V_apply_two, hQ]
      ring
    · rw [V_apply_three, hQ]
      ring

/-- The exchange of the two planes. -/
def exchange : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 2, x 3, x 0, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

theorem exchange_apply (x : E4) : exchange x = !₂[x 2, x 3, x 0, x 1] := rfl

/-- The source and the lower saddle. -/
theorem hasStandardZero_snd {s : ℝ} (hs : s = 1 ∨ s = -1) {p : S3}
    (hp : (p : E4) = !₂[0, 0, s, 0]) {k : ℕ} (hk : s = 1 ∧ k = 0 ∨ s = -1 ∧ k = 1) :
    HeegaardFloer.IsGeneratorSpinClass.HasStandardZero (SphereVectorField.field V) p k := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let σ : Equiv.Perm (Fin 3) := finRotate 3 * finRotate 3
  refine hasStandardZero_aux hs2 (τ := -1) (μ := -s) exchange
    (fun x => by ext i; fin_cases i <;> simp [exchange_apply])
    (fun x => by simp [exchange_apply]; ring) σ
    (by rw [exchange_apply, hp]; ext i; fin_cases i <;> simp) (fun i => ?_) fun q hq => ?_
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;>
      simp [σ, finRotate_apply]
  · obtain ⟨hP, hd⟩ := hq
    have e1 : normFst (exchange q) = normSnd q := by simp [normFst, normSnd, exchange_apply]
    have e2 : normSnd (exchange q) = normFst q := by simp [normFst, normSnd, exchange_apply]
    rw [e1] at hP
    have hQ : speed (normFst q) = 0 :=
      speed_eq_zero (by linarith [normFst_add_normSnd q])
    rw [e1, e2]
    simp only [exchange_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [V_apply_two, speed_eq_inv_sqrt hP.le]
      ring
    · rw [V_apply_three, speed_eq_inv_sqrt hP.le, show -s * (s * (q : E4) 2) = -(q : E4) 2 by
        rw [← mul_assoc, neg_mul, hs2, neg_one_mul]]
      ring
    · rw [V_apply_zero, hQ]
      ring
    · rw [V_apply_one, hQ]
      ring

end FloerAnalysis.CliffordGradient
