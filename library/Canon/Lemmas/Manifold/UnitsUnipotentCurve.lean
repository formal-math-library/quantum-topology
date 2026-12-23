import Canon.Lemmas.Manifold.UnitsCurve

/-!
# Curves through unipotent units of a real normed algebra

In the group of units `Rˣ` of a complete normed algebra `R` over `ℝ`:

* `Units.apply_eq_exp_mul_of_isMIntegralCurveOn`: along an integral curve, a continuous linear
  form whose value on the vector field is `c` times its value at the point grows exponentially.
* `Units.unipotent`: the unit `1 + s N` for `N` of square zero.
* `LieGroup.rMatrixVectorField_units`: the dressing vector field of `ξ` for `r ∈ R ⊗ R` is
  `g ↦ (ξ ⊗ id)(r) g + g (id ⊗ ξ)(r)`.
* `LieGroup.isMIntegralCurveOn_unipotent_mul`, `LieGroup.isMIntegralCurveOn_mul_unipotent`: the
  curves `s ↦ (1 + s N) g` and `s ↦ g (1 + s N)` are integral curves of the dressing vector field
  of `ξ` when `((ξ ⊗ id)(r), (id ⊗ ξ)(r))` is `(N, 0)`, respectively `(0, N)`.
-/

open scoped Manifold TensorProduct

namespace Units

variable {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]

/-- Along an integral curve on `[0, T]` in the units, a continuous linear form `φ` whose value on
the vector field is `c` times its value at the point grows by the factor `exp (c T)`. -/
theorem apply_eq_exp_mul_of_isMIntegralCurveOn {γ : ℝ → Rˣ}
    {v : (x : Rˣ) → TangentSpace 𝓘(ℝ, R) x} {T : ℝ} (hT : 0 ≤ T)
    (hγ : IsMIntegralCurveOn γ v (Set.Icc 0 T)) (φ : R →L[ℝ] ℝ) (c : ℝ)
    (hv : ∀ s ∈ Set.Icc 0 T, φ (v (γ s) : R) = c * φ ((γ s : Rˣ) : R)) :
    φ ((γ T : Rˣ) : R) = Real.exp (c * T) * φ ((γ 0 : Rˣ) : R) := by
  have hy : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (fun u : ℝ => φ ((γ u : Rˣ) : R))
      (c * φ ((γ s : Rˣ) : R)) (Set.Icc 0 T) s := by
    intro s hs
    have h : HasFDerivWithinAt (fun u : ℝ => ((γ u : Rˣ) : R))
        (ContinuousLinearMap.toSpanSingleton ℝ (v (γ s) : R)) (Set.Icc 0 T) s :=
      (hasMFDerivWithinAt_curve_iff.1 (hγ s hs)).2
    have h2 : HasDerivWithinAt (fun u : ℝ => ((γ u : Rˣ) : R)) (v (γ s) : R) (Set.Icc 0 T) s :=
      hasDerivWithinAt_iff_hasFDerivWithinAt.2 h
    have h3 := φ.hasFDerivAt.comp_hasDerivWithinAt s h2
    rw [hv s hs] at h3
    exact h3
  have hz : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt
      (fun u : ℝ => Real.exp (-c * u) * φ ((γ u : Rˣ) : R)) 0 (Set.Icc 0 T) s := by
    intro s hs
    have he : HasDerivWithinAt (fun u : ℝ => Real.exp (-c * u)) (Real.exp (-c * s) * (-c * 1))
        (Set.Icc 0 T) s :=
      ((Real.hasDerivAt_exp (-c * s)).comp s ((hasDerivAt_id s).const_mul (-c))).hasDerivWithinAt
    have h := he.mul (hy s hs)
    have e : Real.exp (-c * s) * (-c * 1) * φ ((γ s : Rˣ) : R) +
        Real.exp (-c * s) * (c * φ ((γ s : Rˣ) : R)) = 0 := by ring
    rw [e] at h
    exact h
  have hc : ContinuousOn (fun u : ℝ => Real.exp (-c * u) * φ ((γ u : Rˣ) : R)) (Set.Icc 0 T) :=
    fun s hs => (hz s hs).continuousWithinAt
  have key := constant_of_has_deriv_right_zero hc (fun s hs =>
    (hz s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) T ⟨hT, le_rfl⟩
  simp only [mul_zero, Real.exp_zero, one_mul] at key
  rw [← key, ← mul_assoc, ← Real.exp_add]
  simp

/-- The unit `1 + s N` for an element `N` of square zero, with inverse `1 - s N`. -/
def unipotent (N : R) (hN : N * N = 0) (s : ℝ) : Rˣ where
  val := 1 + s • N
  inv := 1 - s • N
  val_inv := by
    rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_smul_comm, hN, smul_zero, add_zero,
      add_sub_cancel_right]
  inv_val := by
    rw [mul_add, mul_one, sub_mul, one_mul, smul_mul_smul_comm, hN, smul_zero, sub_zero,
      sub_add_cancel]

omit [CompleteSpace R] in
/-- At time `0` the unit `1 + s N` is the identity. -/
theorem unipotent_zero (N : R) (hN : N * N = 0) : unipotent N hN 0 = 1 := by
  ext
  show 1 + (0 : ℝ) • N = 1
  rw [zero_smul, add_zero]

/-- The unit `1 + s N` depends continuously on `s`. -/
theorem continuous_unipotent (N : R) (hN : N * N = 0) : Continuous (unipotent N hN) := by
  refine Units.isOpenEmbedding_val.isInducing.continuous_iff.2 ?_
  exact continuous_const.add (continuous_id.smul continuous_const)

end Units

namespace LieGroup

variable {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]

/-- In the units of a complete normed algebra the dressing vector field of `ξ` is
`g ↦ r₊(ξ) g - g r₋(ξ)` with `r₊(ξ) = (ξ ⊗ id)(r)` and `r₋(ξ) = -(id ⊗ ξ)(r)`. -/
theorem rMatrixVectorField_units (r : R ⊗[ℝ] R) (ξ : Module.Dual ℝ R) (g : Rˣ) :
    (rMatrixVectorField (I := 𝓘(ℝ, R)) (G := Rˣ) r ξ g : R) =
      TensorProduct.lid ℝ R (ξ.rTensor R r) * (g : R) -
        (g : R) * -TensorProduct.rid ℝ R (ξ.lTensor R r) :=
  congrArg₂ (fun u v : R => u - v) (Units.mfderiv_mul_right_apply g 1 _)
    (Units.mfderiv_mul_left_apply g 1 _)

/-- If `r₊(ξ) = N` has square zero and `r₋(ξ) = 0`, the curve `s ↦ (1 + s N) g` is an integral
curve of the dressing vector field of `ξ`. -/
theorem isMIntegralCurveOn_unipotent_mul (r : R ⊗[ℝ] R) (ξ : Module.Dual ℝ R) (N : R)
    (hN : N * N = 0) (hp : TensorProduct.lid ℝ R (ξ.rTensor R r) = N)
    (hm : TensorProduct.rid ℝ R (ξ.lTensor R r) = 0) (g : Rˣ) (s : Set ℝ) :
    IsMIntegralCurveOn (fun u : ℝ => Units.unipotent N hN u * g)
      (rMatrixVectorField (I := 𝓘(ℝ, R)) (G := Rˣ) r ξ) s := by
  intro τ _
  refine Units.hasMFDerivWithinAt_curve_iff.2
    ⟨((Units.continuous_unipotent N hN).mul continuous_const).continuousWithinAt, ?_⟩
  have hd : HasDerivAt (fun u : ℝ => (1 + u • N) * (g : R)) (N * (g : R)) τ := by
    have h1 : HasDerivAt (fun u : ℝ => 1 + u • N) ((1 : ℝ) • N) τ :=
      ((hasDerivAt_id τ).smul_const N).const_add 1
    rw [one_smul] at h1
    exact h1.mul_const (g : R)
  have e : (rMatrixVectorField (I := 𝓘(ℝ, R)) (G := Rˣ) r ξ (Units.unipotent N hN τ * g) : R) =
      N * (g : R) := by
    rw [rMatrixVectorField_units, hp, hm, neg_zero, mul_zero, sub_zero, Units.val_mul,
      ← mul_assoc]
    show N * (1 + τ • N) * (g : R) = N * (g : R)
    rw [mul_add, mul_one, mul_smul_comm, hN, smul_zero, add_zero]
  have h : HasFDerivWithinAt (fun u : ℝ => (1 + u • N) * (g : R))
      (ContinuousLinearMap.toSpanSingleton ℝ (N * (g : R))) s τ := hd.hasDerivWithinAt (s := s)
  exact (congrArg (fun z : R => HasFDerivWithinAt (fun u : ℝ => (1 + u • N) * (g : R))
    (ContinuousLinearMap.toSpanSingleton ℝ z) s τ) e.symm).mp h

/-- If `r₊(ξ) = 0` and `-r₋(ξ) = N` has square zero, the curve `s ↦ g (1 + s N)` is an integral
curve of the dressing vector field of `ξ`. -/
theorem isMIntegralCurveOn_mul_unipotent (r : R ⊗[ℝ] R) (ξ : Module.Dual ℝ R) (N : R)
    (hN : N * N = 0) (hp : TensorProduct.lid ℝ R (ξ.rTensor R r) = 0)
    (hm : TensorProduct.rid ℝ R (ξ.lTensor R r) = N) (g : Rˣ) (s : Set ℝ) :
    IsMIntegralCurveOn (fun u : ℝ => g * Units.unipotent N hN u)
      (rMatrixVectorField (I := 𝓘(ℝ, R)) (G := Rˣ) r ξ) s := by
  intro τ _
  refine Units.hasMFDerivWithinAt_curve_iff.2
    ⟨(continuous_const.mul (Units.continuous_unipotent N hN)).continuousWithinAt, ?_⟩
  have hd : HasDerivAt (fun u : ℝ => (g : R) * (1 + u • N)) ((g : R) * N) τ := by
    have h1 : HasDerivAt (fun u : ℝ => 1 + u • N) ((1 : ℝ) • N) τ :=
      ((hasDerivAt_id τ).smul_const N).const_add 1
    rw [one_smul] at h1
    exact h1.const_mul (g : R)
  have e : (rMatrixVectorField (I := 𝓘(ℝ, R)) (G := Rˣ) r ξ (g * Units.unipotent N hN τ) : R) =
      (g : R) * N := by
    rw [rMatrixVectorField_units, hp, hm, zero_mul, zero_sub, mul_neg, neg_neg, Units.val_mul,
      mul_assoc]
    show (g : R) * ((1 + τ • N) * N) = (g : R) * N
    rw [add_mul, one_mul, smul_mul_assoc, hN, smul_zero, add_zero]
  have h : HasFDerivWithinAt (fun u : ℝ => (g : R) * (1 + u • N))
      (ContinuousLinearMap.toSpanSingleton ℝ ((g : R) * N)) s τ := hd.hasDerivWithinAt (s := s)
  exact (congrArg (fun z : R => HasFDerivWithinAt (fun u : ℝ => (g : R) * (1 + u • N))
    (ContinuousLinearMap.toSpanSingleton ℝ z) s τ) e.symm).mp h

end LieGroup
