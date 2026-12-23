/-
The model quadrant `ℝ^n_+` as a manifold with corners: inward tangent cones, critical points and
derivatives of restrictions of functions on `ℝ^n`.
-/
import Canon.Geometry.Manifold.Corners.CriticalPoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Critical points on the model quadrant

For the quadrant `ℝ^n_+` with its identity chart:

* `Manifold.QuadrantModel.inwardTangentCone_quadrant_subset`,
  `Manifold.QuadrantModel.mem_inwardTangentCone_quadrant`: the inward tangent cone at `p` is the
  set of vectors `v` with `v_i ≥ 0` along the coordinates that vanish at `p`.
* `Manifold.QuadrantModel.isConeCriticalPoint_comp_val_iff`: critical points of the restriction
  of a differentiable function on `ℝ^n`, in terms of partial derivatives.
* `Manifold.QuadrantModel.fderivWithin_model`,
  `Manifold.QuadrantModel.fderivWithin_fderivWithin_model`: derivatives of the chart expression.
* `Manifold.QuadrantModel.quad`: quadratic polynomials on `ℝ²` and their derivatives.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.QuadrantModel

variable {n : ℕ}

/-- The `i`-th coordinate of a vector of `ℝ^n`. -/
def crd (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) : ℝ := v i

/-- At a point `p` of `ℝ^n_+` every inward tangent vector has `v_i ≥ 0` along the coordinates
that vanish at `p`. -/
theorem inwardTangentCone_quadrant_subset (p : EuclideanQuadrant n) :
    ∀ v ∈ inwardTangentCone (modelWithCornersEuclideanQuadrant n) p,
      ∀ i, p.1 i = 0 → 0 ≤ crd i v := by
  set I := modelWithCornersEuclideanQuadrant n
  rintro v ⟨ε, hε, γ, hγ0, hγ, rfl⟩ i hi
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc 0 ε) 0 :=
    hγ.mdifferentiableOn (by simp) 0 ⟨le_rfl, hε.le⟩
  have h : HasFDerivWithinAt (fun t => I (γ t))
      (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 ε) 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n))
      (Icc 0 ε) 0 :=
    HasFDerivWithinAt.mono hd.hasMFDerivWithinAt.2 (fun t ht => ⟨ht, mem_range_self t⟩)
  have h2 := HasFDerivWithinAt.hasDerivWithinAt
    (HasFDerivAt.comp_hasFDerivWithinAt (0 : ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt h)
  have hmin : IsLocalMinOn ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fun t => I (γ t))
      (Icc 0 ε) 0 := by
    refine IsMinOn.localize (isMinOn_iff.2 fun t _ => ?_)
    show crd i (I (γ 0)) ≤ crd i (I (γ t))
    rw [hγ0]
    exact hi.trans_le ((γ t).2 i)
  have hy : ε ∈ posTangentConeAt (Icc 0 ε) (0 : ℝ) :=
    mem_posTangentConeAt_of_segment_subset (by simp only [zero_add, segment_eq_Icc hε.le,
      subset_refl])
  have key : 0 ≤ ε * crd i (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 ε) 0 (1 : ℝ)) :=
    IsLocalMinOn.hasFDerivWithinAt_nonneg hmin (HasDerivWithinAt.hasFDerivWithinAt h2) hy
  exact nonneg_of_mul_nonneg_right key hε

/-- A vector with `v_i ≥ 0` along the coordinates vanishing at `p` is an inward tangent vector at
`p ∈ ℝ^n_+`: it is the one-sided velocity of the straight path `t ↦ p + t v`. -/
theorem mem_inwardTangentCone_quadrant (p : EuclideanQuadrant n) (v : EuclideanSpace ℝ (Fin n))
    (hv : ∀ i, p.1 i = 0 → 0 ≤ v i) :
    v ∈ inwardTangentCone (modelWithCornersEuclideanQuadrant n) p := by
  set I := modelWithCornersEuclideanQuadrant n
  have hex : ∀ i : Fin n, ∃ e > (0 : ℝ), ∀ t, 0 ≤ t → t ≤ e → 0 ≤ p.1 i + t * v i := by
    intro i
    by_cases h0 : p.1 i = 0
    · exact ⟨1, one_pos, fun t ht _ => by rw [h0, zero_add]; exact mul_nonneg ht (hv i h0)⟩
    · have hp : 0 < p.1 i := lt_of_le_of_ne (p.2 i) (Ne.symm h0)
      refine ⟨p.1 i / (|v i| + 1), by positivity, fun t ht hte => ?_⟩
      have h1 : t * (|v i| + 1) ≤ p.1 i := by rwa [le_div_iff₀ (by positivity)] at hte
      have h2 : -|v i| ≤ v i := neg_abs_le _
      nlinarith [abs_nonneg (v i)]
  choose e he0 he using hex
  have hne : (Finset.univ.image e ∪ {1}).Nonempty := ⟨1, by simp⟩
  set ε : ℝ := (Finset.univ.image e ∪ {1}).min' hne with hεdef
  have hε : 0 < ε := by
    rw [hεdef, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact he0 i
    · rw [Finset.mem_singleton.1 hy]; exact one_pos
  have hεe : ∀ i, ε ≤ e i := fun i =>
    Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hrange : ∀ t ∈ Icc (0 : ℝ) ε, p.1 + t • v ∈ range I := fun t ht =>
    ⟨⟨p.1 + t • v, fun i => by
      simpa using he i t ht.1 (ht.2.trans (hεe i))⟩, rfl⟩
  refine ⟨ε, hε, fun t => I.symm (p.1 + t • v), ?_, ?_, ?_⟩
  · simp only [zero_smul, add_zero]
    exact I.left_inv p
  · exact ContMDiffOn.comp (t := range I) I.contMDiffOn_symm
      (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => p.1 + t • v)).contMDiffOn
      (fun t ht => hrange t ht)
  · have h1 : HasFDerivWithinAt (fun t : ℝ => I (I.symm (p.1 + t • v)))
        (ContinuousLinearMap.toSpanSingleton ℝ v) (Icc 0 ε) 0 :=
      HasFDerivWithinAt.congr' (f := fun t : ℝ => p.1 + t • v)
        (HasFDerivAt.hasFDerivWithinAt
          ((ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.const_add p.1))
        (fun t ht => I.right_inv (hrange t ht)) ⟨le_rfl, hε.le⟩
    have hD : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun t : ℝ => I.symm (p.1 + t • v))
        (Icc 0 ε) 0 (ContinuousLinearMap.toSpanSingleton ℝ v) :=
      ⟨(I.continuous_symm.comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousWithinAt,
        HasFDerivWithinAt.mono h1 fun _ ht => ht.1⟩
    rw [HasMFDerivWithinAt.mfderivWithin hD ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).2
      (uniqueDiffOn_Icc hε 0 ⟨le_rfl, hε.le⟩))]
    exact one_smul ℝ v

/-- A function on `ℝ^n_+` that is the restriction of `F : ℝ^n → ℝ` has the derivative of `F` as
its derivative. -/
theorem hasMFDerivAt_comp_val {F : EuclideanSpace ℝ (Fin n) → ℝ} (p : EuclideanQuadrant n)
    (hF : DifferentiableAt ℝ F p.1) :
    HasMFDerivAt (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, ℝ)
      (fun q : EuclideanQuadrant n => F q.1) p (fderiv ℝ F p.1) := by
  set I := modelWithCornersEuclideanQuadrant n
  refine ⟨hF.continuousAt.comp continuous_subtype_val.continuousAt, ?_⟩
  refine HasFDerivWithinAt.congr' hF.hasFDerivAt.hasFDerivWithinAt (fun y hy => ?_)
    (mem_range_self p)
  show F (I (I.symm y)) = F y
  rw [I.right_inv hy]

/-- The derivative of a function on `ℝ^n_+` that is the restriction of `F : ℝ^n → ℝ` is the
derivative of `F`. -/
theorem mfderiv_comp_val {F : EuclideanSpace ℝ (Fin n) → ℝ} (p : EuclideanQuadrant n)
    (hF : DifferentiableAt ℝ F p.1) :
    mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, ℝ)
      (fun q : EuclideanQuadrant n => F q.1) p = fderiv ℝ F p.1 :=
  (hasMFDerivAt_comp_val p hF).mfderiv

/-- A linear functional on `ℝ^n` is the sum of its partial values `v_i ℓ(e_i)`. -/
theorem clm_apply_eq_sum (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ℓ v = ∑ i, v i * ℓ (EuclideanSpace.single i 1) := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum]

/-- A function on `ℝ^n_+` restricted from a differentiable `F : ℝ^n → ℝ` has a critical point at
`p` exactly when the partial derivatives of `F` along the coordinates that do not vanish at `p`
are zero and those along the vanishing coordinates all have one sign: `∂_i g(φ(p)) = 0` whenever
`φ_i(p) > 0`, as the source records. -/
theorem isConeCriticalPoint_comp_val_iff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (p : EuclideanQuadrant n) (hF : DifferentiableAt ℝ F p.1) :
    IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n)
        (fun q : EuclideanQuadrant n => F q.1) p ↔
      (∀ i, p.1 i ≠ 0 → fderiv ℝ F p.1 (EuclideanSpace.single i 1) = 0) ∧
        ((∀ i, p.1 i = 0 → 0 ≤ fderiv ℝ F p.1 (EuclideanSpace.single i 1)) ∨
          ∀ i, p.1 i = 0 → fderiv ℝ F p.1 (EuclideanSpace.single i 1) ≤ 0) := by
  have hm : ∀ v : EuclideanSpace ℝ (Fin n),
      @Eq ℝ (mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, ℝ)
          (fun q : EuclideanQuadrant n => F q.1) p v)
        (fderiv ℝ F p.1 v) := fun v =>
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) (mfderiv_comp_val p hF)
  generalize fderiv ℝ F p.1 = ℓ at hm ⊢
  constructor
  · intro hc
    by_contra hcon
    apply hc
    intro r
    rw [not_and_or] at hcon
    rcases hcon with h | h
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      refine ⟨(r / ℓ (EuclideanSpace.single i 1)) • EuclideanSpace.single i (1 : ℝ),
        mem_inwardTangentCone_quadrant p _ (fun j hj => ?_), ?_⟩
      · have hji : j ≠ i := fun hji => hi (hji ▸ hj)
        simp [hji]
      · rw [hm, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
    · push Not at h
      obtain ⟨⟨i, hi, hineg⟩, ⟨j, hj, hjpos⟩⟩ := h
      rcases le_or_gt 0 r with hr | hr
      · refine ⟨(r / ℓ (EuclideanSpace.single j 1)) • EuclideanSpace.single j (1 : ℝ),
          mem_inwardTangentCone_quadrant p _ (fun k hk => ?_), ?_⟩
        · by_cases hkj : k = j <;> simp [hkj, div_nonneg hr hjpos.le]
        · rw [hm, map_smul, smul_eq_mul, div_mul_cancel₀ _ hjpos.ne']
      · refine ⟨(r / ℓ (EuclideanSpace.single i 1)) • EuclideanSpace.single i (1 : ℝ),
          mem_inwardTangentCone_quadrant p _ (fun k hk => ?_), ?_⟩
        · by_cases hki : k = i <;> simp [hki, div_nonneg_of_nonpos hr.le hineg.le]
        · rw [hm, map_smul, smul_eq_mul, div_mul_cancel₀ _ hineg.ne]
  · rintro ⟨hint, hsign⟩ hsurj
    rcases hsign with hs | hs
    · obtain ⟨v, hv, hv'⟩ := hsurj (-1)
      have hcone := inwardTangentCone_quadrant_subset p v hv
      have : 0 ≤ ∑ i, crd i v * ℓ (EuclideanSpace.single i 1) := Finset.sum_nonneg fun i _ => by
        by_cases hi : p.1 i = 0
        · exact mul_nonneg (hcone i hi) (hs i hi)
        · rw [hint i hi, mul_zero]
      have h2 : ∑ i, crd i v * ℓ (EuclideanSpace.single i 1) = -1 :=
        (clm_apply_eq_sum ℓ v).symm.trans ((hm v).symm.trans hv')
      linarith
    · obtain ⟨v, hv, hv'⟩ := hsurj 1
      have hcone := inwardTangentCone_quadrant_subset p v hv
      have : ∑ i, crd i v * ℓ (EuclideanSpace.single i 1) ≤ 0 := Finset.sum_nonpos fun i _ => by
        by_cases hi : p.1 i = 0
        · exact mul_nonpos_of_nonneg_of_nonpos (hcone i hi) (hs i hi)
        · rw [hint i hi, mul_zero]
      have h2 : ∑ i, crd i v * ℓ (EuclideanSpace.single i 1) = 1 :=
        (clm_apply_eq_sum ℓ v).symm.trans ((hm v).symm.trans hv')
      linarith

/-- On `ℝ^n_+` with its identity chart, the chart expression of the restriction of a
differentiable `F` has the derivative of `F` as its derivative within the quadrant. -/
theorem fderivWithin_model {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Differentiable ℝ F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ range (modelWithCornersEuclideanQuadrant n)) :
    fderivWithin ℝ (fun z => F ((modelWithCornersEuclideanQuadrant n).symm z).1)
      (range (modelWithCornersEuclideanQuadrant n)) y = fderiv ℝ F y := by
  set I := modelWithCornersEuclideanQuadrant n
  have hcongr : ∀ z ∈ range I, F (I.symm z).1 = F z := fun z hz => by
    show F (I (I.symm z)) = F z
    rw [I.right_inv hz]
  rw [fderivWithin_congr hcongr (hcongr y hy)]
  exact (hF y).fderivWithin (I.uniqueDiffOn y hy)

/-- Likewise for the second derivative within the quadrant. -/
theorem fderivWithin_fderivWithin_model {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Differentiable ℝ F) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ range (modelWithCornersEuclideanQuadrant n))
    (hF2 : DifferentiableAt ℝ (fderiv ℝ F) x) :
    fderivWithin ℝ (fderivWithin ℝ (fun z => F ((modelWithCornersEuclideanQuadrant n).symm z).1)
        (range (modelWithCornersEuclideanQuadrant n)))
      (range (modelWithCornersEuclideanQuadrant n)) x = fderiv ℝ (fderiv ℝ F) x := by
  rw [fderivWithin_congr (fun y hy => fderivWithin_model hF hy) (fderivWithin_model hF hx)]
  exact hF2.fderivWithin ((modelWithCornersEuclideanQuadrant n).uniqueDiffOn x hx)

/-- The quadratic polynomial `a x₀ + b x₁ + c x₀² + d x₀ x₁ + e x₁²` on `ℝ²`. -/
def quad (a b c d e : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a * x 0 + b * x 1 + c * x 0 ^ 2 + d * (x 0 * x 1) + e * x 1 ^ 2

/-- The derivative of `quad a b c d e` at `x` is
`(a + 2c x₀ + d x₁) dx₀ + (b + d x₀ + 2e x₁) dx₁`. -/
theorem hasFDerivAt_quad (a b c d e : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (quad a b c d e)
      ((a + 2 * c * x 0 + d * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (b + d * x 0 + 2 * e * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have h := ((((h0.const_mul a).add (h1.const_mul b)).add ((h0.pow 2).const_mul c)).add
    ((h0.mul h1).const_mul d)).add ((h1.pow 2).const_mul e)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  ring

/-- The derivative of `quad a b c d e`, as a function of the point. -/
theorem fderiv_quad (a b c d e : ℝ) :
    fderiv ℝ (quad a b c d e) = fun x =>
      (a + 2 * c * x 0 + d * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (b + d * x 0 + 2 * e * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
  funext fun x => (hasFDerivAt_quad a b c d e x).fderiv

/-- The second derivative of `quad a b c d e` is the constant bilinear form
`(2c v₀ + d v₁) w₀ + (d v₀ + 2e v₁) w₁`. -/
theorem hasFDerivAt_fderiv_quad (a b c d e : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fderiv ℝ (quad a b c d e))
      (((2 * c) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          d • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (d • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (2 * e) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
  rw [fderiv_quad]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have hA : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => a + 2 * c * y 0 + d * y 1)
      ((2 * c) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        d • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    ((h0.const_mul (2 * c)).const_add a).add (h1.const_mul d)
  have hB : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => b + d * y 0 + 2 * e * y 1)
      (d • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * e) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    ((h0.const_mul d).const_add b).add (h1.const_mul (2 * e))
  exact (hA.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).add
    (hB.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))

/-- `quad a b c d e` is differentiable. -/
theorem differentiable_quad (a b c d e : ℝ) : Differentiable ℝ (quad a b c d e) := fun x =>
  (hasFDerivAt_quad a b c d e x).differentiableAt

/-- The partial derivatives of `quad a b c d e` at `x`. -/
theorem fderiv_quad_single (a b c d e : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (quad a b c d e) x (EuclideanSpace.single 0 1) = a + 2 * c * x 0 + d * x 1 ∧
      fderiv ℝ (quad a b c d e) x (EuclideanSpace.single 1 1) = b + d * x 0 + 2 * e * x 1 := by
  rw [fderiv_quad]
  constructor <;> simp

/-- The Hessian of `quad a b c d e` on two vectors. -/
theorem fderiv_fderiv_quad_apply (a b c d e : ℝ) (x v w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (quad a b c d e)) x v w =
      (2 * c * v 0 + d * v 1) * w 0 + (d * v 0 + 2 * e * v 1) * w 1 := by
  rw [(hasFDerivAt_fderiv_quad a b c d e x).fderiv]
  simp

/-- At the corner `0` of `ℝ²_+` the polynomial `a x + b y + …` has a critical point exactly when
`a` and `b` do not have opposite signs (`df_0(C_0) = {a s + b t : s, t ≥ 0} ≠ ℝ`). -/
theorem isConeCriticalPoint_quad_zero_iff (a b c d e : ℝ) :
    IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2)
        (fun q : EuclideanQuadrant 2 => quad a b c d e q.1) 0 ↔
      (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
  have h := isConeCriticalPoint_comp_val_iff (F := quad a b c d e) (0 : EuclideanQuadrant 2)
    (differentiable_quad a b c d e _)
  have h0 : ∀ i : Fin 2, (0 : EuclideanQuadrant 2).1 i = 0 := fun i => rfl
  have hs := fderiv_quad_single a b c d e (0 : EuclideanQuadrant 2).1
  rw [h]
  simp only [h0, ne_eq, not_true_eq_false, false_imp_iff, implies_true, true_and,
    forall_true_left, Fin.forall_fin_two, hs.1, hs.2, mul_zero, add_zero]

/-- On `ℝ^n_+` with its identity chart the Hessian (`Manifold.hessian`) of the restriction of
`F` is the second derivative of `F`. -/
theorem hessian_comp_val {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Differentiable ℝ F)
    (p : EuclideanQuadrant n) (hF2 : DifferentiableAt ℝ (fderiv ℝ F) p.1) :
    hessian (modelWithCornersEuclideanQuadrant n) (fun q : EuclideanQuadrant n => F q.1) p =
      fderiv ℝ (fderiv ℝ F) p.1 :=
  fderivWithin_fderivWithin_model hF (mem_range_self p) hF2

/-- The restriction to `ker df_p` of Lauda–Pfeiffer's print (`HasNondegenerateKernelHessianAt`),
for the restriction of `F` to `ℝ^n_+`. -/
theorem isNondegenerateCone_comp_val_iff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Differentiable ℝ F) (p : EuclideanQuadrant n)
    (hF2 : DifferentiableAt ℝ (fderiv ℝ F) p.1) :
    HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant n)
        (fun q : EuclideanQuadrant n => F q.1) p ↔
      IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n)
          (fun q : EuclideanQuadrant n => F q.1) p ∧
        ∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ F p.1 v = 0 →
          (∀ w : EuclideanSpace ℝ (Fin n), fderiv ℝ F p.1 w = 0 →
            fderiv ℝ (fderiv ℝ F) p.1 v w = 0) → v = 0 := by
  unfold HasNondegenerateKernelHessianAt
  rw [hessian_comp_val hF p hF2, mfderiv_comp_val p (hF p.1)]
  exact Iff.rfl

end Manifold.QuadrantModel
