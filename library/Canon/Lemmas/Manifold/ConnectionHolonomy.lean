/-
Lemmas and examples for the holonomy of an algebra-valued connection along a path: velocities of
paths of a normed space, uniqueness of the solutions of `h' = c * h` in a normed algebra, and the
one-forms, paths and algebras of the tests.
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Lemmas for the holonomy of an algebra-valued connection

* `Manifold.mfderivWithin_Icc_one`: the velocity within `[a, b]` of a path of a normed space is
  its derivative within `[a, b]`.
* `Manifold.eqOn_Icc_of_hasDerivWithinAt_mul`: in a normed algebra two solutions of
  `h' = c * h` on `[a, b]` with the same value at `a` agree on `[a, b]`, when `c` is bounded.
* `Manifold.dtForm c`, `Manifold.fdzForm f`: the one-forms `c dt` on the real line and `f dz` on
  the complex plane.
* `Manifold.IndiscreteReal`: the real numbers with the indiscrete topology, a topological
  algebra in which every map has every derivative.
* `Manifold.quatCoeff`, `Manifold.quatHol`: a quaternion-valued coefficient and the solution of
  `h' = c * h` for it, which does not solve `h' = h * c`.
* `Manifold.hopPath`: a path of the real line with a jump, also used as a coefficient that is not
  continuous, for which `h' = c * h` has no solution.
* `Manifold.hasDerivAt_cexp_mul_I`, `Manifold.hasDerivAt_cexp_circle`: the velocity of the unit
  circle of the complex plane, and the derivative of `t ↦ exp ((exp (t i) ^ 2 - 1) / 2)`.
-/

open scoped Manifold Topology ContDiff Quaternion

open Set Filter

namespace Manifold

/-! ### Velocities of paths of a normed space -/

section Velocity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The velocity within `[a, b]` of a path of a normed space is its derivative within
`[a, b]`. -/
theorem mfderivWithin_Icc_one {B : ℝ → F} {w : F} {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hB : HasDerivWithinAt B w (Icc a b) t) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, F) B (Icc a b) t (1 : ℝ) = w := by
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, F) B (Icc a b) t = fderivWithin ℝ B (Icc a b) t :=
    mfderivWithin_eq_fderivWithin
  have h2 : fderivWithin ℝ B (Icc a b) t (1 : ℝ) = w := by
    rw [hB.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab t ht)]
    simp
  exact (congrArg (fun L : ℝ →L[ℝ] F => L (1 : ℝ)) h1).trans h2

end Velocity

/-! ### Uniqueness in a normed algebra -/

section Uniqueness

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- In a normed algebra, two solutions of `h' = c * h` on `[a, b]` with the same value at `a`
agree on `[a, b]`, when the coefficient `c` is bounded on `[a, b]`. -/
theorem eqOn_Icc_of_hasDerivWithinAt_mul {c g h : ℝ → A} {a b K : ℝ}
    (hc : ∀ t ∈ Icc a b, ‖c t‖ ≤ K)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (c t * g t) (Icc a b) t)
    (hh : ∀ t ∈ Icc a b, HasDerivWithinAt h (c t * h t) (Icc a b) t) (hgh : g a = h a) :
    EqOn g h (Icc a b) := by
  have key : ∀ t ∈ Icc a b, (g - h) t = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
      (f' := fun t => c t * g t - c t * h t) ?_ ?_ ?_ ?_
    · exact fun t ht => ((hg t ht).sub (hh t ht)).continuousWithinAt
    · intro t ht
      have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
      exact ((hg t ht').sub (hh t ht')).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)
    · simp [hgh]
    · intro t ht
      have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
      calc ‖c t * g t - c t * h t‖ = ‖c t * (g - h) t‖ := by simp [mul_sub]
        _ ≤ ‖c t‖ * ‖(g - h) t‖ := norm_mul_le _ _
        _ ≤ K * ‖(g - h) t‖ := mul_le_mul_of_nonneg_right (hc t ht') (norm_nonneg _)
  exact fun t ht => sub_eq_zero.1 (key t ht)

end Uniqueness

/-! ### One-forms on the real line and on the complex plane -/

section Forms

variable {A : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [ContinuousSMul ℝ A]

/-- The one-form `c dt` on the real line with values in `A`, for a coefficient `c : ℝ → A`: at
the point `x` it sends the tangent vector `v` to `v • c x`. -/
def dtForm (c : ℝ → A) (x : ℝ) : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] A :=
  ContinuousLinearMap.toSpanSingleton ℝ (c x)

/-- The one-form `dtForm c` sends the tangent vector `v` at the point `x` to `v • c x`. -/
theorem dtForm_apply (c : ℝ → A) (x v : ℝ) : dtForm c x v = v • c x := rfl

/-- Along the path `t ↦ t` of `[a, b]` the one-form `c dt` has the coefficient `c t`. -/
theorem dtForm_mfderivWithin_id (c : ℝ → A) {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    dtForm c (id t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (Icc a b) t (1 : ℝ)) = c t := by
  have h := congrArg (dtForm c (id t))
    (mfderivWithin_Icc_one hab ht (hasDerivAt_id t).hasDerivWithinAt)
  rw [h, dtForm_apply, one_smul]
  rfl

/-- The two-sided velocity of the path `t ↦ |t|` at the time `0` is the default value `0`. -/
theorem mfderiv_abs_zero :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => |t|) 0 (1 : ℝ) = (0 : ℝ) := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => |t|) 0 = 0 :=
    mfderiv_zero_of_not_mdifferentiableAt fun h =>
      not_differentiableAt_abs_zero (mdifferentiableAt_iff_differentiableAt.1 h)
  exact congrArg (fun L : ℝ →L[ℝ] ℝ => L (1 : ℝ)) h

/-- The one-form `f dz` on the complex plane with complex values, for a coefficient
`f : ℂ → ℂ`: at the point `z` it sends the tangent vector `v` to `f z * v`. -/
noncomputable def fdzForm (f : ℂ → ℂ) (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ (f z)

/-- The one-form `fdzForm f` sends the tangent vector `v` at the point `z` to `f z * v`. -/
theorem fdzForm_apply (f : ℂ → ℂ) (z v : ℂ) : fdzForm f z v = f z * v := rfl

end Forms

/-! ### An algebra with the indiscrete topology -/

/-- The real numbers with the indiscrete topology: a topological algebra over the real numbers
that is not Hausdorff, in which every map of a real variable has every derivative. -/
def IndiscreteReal : Type := ℝ

namespace IndiscreteReal

/-- The ring structure of `IndiscreteReal` is that of the real numbers. -/
noncomputable instance : CommRing IndiscreteReal := inferInstanceAs (CommRing ℝ)

/-- The real algebra structure of `IndiscreteReal` is that of the real numbers. -/
noncomputable instance : Algebra ℝ IndiscreteReal := inferInstanceAs (Algebra ℝ ℝ)

/-- The topology of `IndiscreteReal` is the indiscrete one: only the empty set and the whole space
are open. -/
instance : TopologicalSpace IndiscreteReal := ⊤

/-- Addition, multiplication and negation of `IndiscreteReal` are continuous. -/
instance : IsTopologicalRing IndiscreteReal where
  continuous_add := continuous_top
  continuous_mul := continuous_top
  continuous_neg := continuous_top

/-- The scalar multiplication of the real numbers on `IndiscreteReal` is continuous. -/
instance : ContinuousSMul ℝ IndiscreteReal := ⟨continuous_top⟩

/-- In `IndiscreteReal` the elements `0` and `1` are different. -/
theorem zero_ne_one : (0 : IndiscreteReal) ≠ 1 := _root_.zero_ne_one (α := ℝ)

/-- For the indiscrete topology every map has every derivative. -/
theorem hasDerivWithinAt (f : ℝ → IndiscreteReal) (w : IndiscreteReal) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt f w s t := by
  refine .of_isLittleOTVS ⟨fun U hU => ⟨univ, univ_mem, fun ε _ => Eventually.of_forall fun p => ?_⟩⟩
  rw [nhds_top] at hU
  have h0 : egauge ℝ U (f p.1 - f p.2 - ContinuousLinearMap.toSpanSingleton ℝ w (p.1 - p.2)) = 0 := by
    rw [mem_top.1 hU, egauge_univ]
  exact h0.trans_le zero_le

end IndiscreteReal

/-! ### A quaternion-valued coefficient -/

/-- The coefficient `i + cos (2 t) j + sin (2 t) k` with values in the quaternions. -/
noncomputable def quatCoeff (t : ℝ) : ℍ[ℝ] := ⟨0, 1, Real.cos (2 * t), Real.sin (2 * t)⟩

/-- The map `t ↦ (cos t + sin t i) (cos t + sin t j)` with values in the quaternions. -/
noncomputable def quatHol (t : ℝ) : ℍ[ℝ] :=
  ⟨Real.cos t ^ 2, Real.sin t * Real.cos t, Real.sin t * Real.cos t, Real.sin t ^ 2⟩

/-- The map `quatHol` takes the value `1` at the time `0`. -/
theorem quatHol_zero : quatHol 0 = 1 := by
  ext <;> simp [quatHol]

/-- The norm of the coefficient `quatCoeff t` is at most `2`. -/
theorem norm_quatCoeff_le (t : ℝ) : ‖quatCoeff t‖ ≤ 2 := by
  have h : ‖quatCoeff t‖ * ‖quatCoeff t‖ = 2 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [quatCoeff]
    nlinarith [Real.sin_sq_add_cos_sq (2 * t)]
  nlinarith [norm_nonneg (quatCoeff t)]

/-- The map `quatHol` solves `h' = c * h` for the coefficient `quatCoeff`. -/
theorem hasDerivAt_quatHol (t : ℝ) : HasDerivAt quatHol (quatCoeff t * quatHol t) t := by
  obtain ⟨qi, hi0, hi1, hi2, hi3⟩ :
      ∃ q : ℍ[ℝ], q.re = 0 ∧ q.imI = 1 ∧ q.imJ = 0 ∧ q.imK = 0 := ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨qj, hj0, hj1, hj2, hj3⟩ :
      ∃ q : ℍ[ℝ], q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 1 ∧ q.imK = 0 := ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have hp : HasDerivAt (fun s : ℝ => Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • qi)
      (-Real.sin t • (1 : ℍ[ℝ]) + Real.cos t • qi) t :=
    ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)
  have hq : HasDerivAt (fun s : ℝ => Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • qj)
      (-Real.sin t • (1 : ℍ[ℝ]) + Real.cos t • qj) t :=
    ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)
  have h := hp.mul hq
  have hfun : quatHol = fun s : ℝ => (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • qi) *
      (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • qj) := by
    funext s
    ext <;> simp [quatHol, Quaternion.re_smul, hi0, hi1, hi2, hi3, hj0, hj1, hj2, hj3] <;> ring
  have hval : quatCoeff t * ((Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • qi) *
      (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • qj)) =
      (-Real.sin t • (1 : ℍ[ℝ]) + Real.cos t • qi) * (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • qj) +
        (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • qi) *
          (-Real.sin t • (1 : ℍ[ℝ]) + Real.cos t • qj) := by
    have h1 := Real.sin_sq_add_cos_sq t
    have c0 : (quatCoeff t).re = 0 := rfl
    have c1 : (quatCoeff t).imI = 1 := rfl
    have c2 : (quatCoeff t).imJ = Real.cos (2 * t) := rfl
    have c3 : (quatCoeff t).imK = Real.sin (2 * t) := rfl
    ext <;> simp [c0, c1, c2, c3, Quaternion.re_smul, hi0, hi1, hi2, hi3, hj0, hj1, hj2, hj3,
      Real.cos_two_mul, Real.sin_two_mul]
    · linear_combination (-2 * Real.sin t * Real.cos t) * h1
    · ring
    · linear_combination (2 * Real.cos t ^ 2) * h1
    · ring
  rw [hfun]
  show HasDerivAt _ (quatCoeff t * ((Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • qi) *
      (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • qj))) t
  rw [hval]
  exact h

/-- At the time `π / 2` the coefficient `quatCoeff` and the map `quatHol` do not commute. -/
theorem quatCoeff_mul_quatHol_ne :
    quatCoeff (Real.pi / 2) * quatHol (Real.pi / 2) ≠
      quatHol (Real.pi / 2) * quatCoeff (Real.pi / 2) := by
  intro h
  have c0 : (quatCoeff (Real.pi / 2)).re = 0 := rfl
  have c1 : (quatCoeff (Real.pi / 2)).imI = 1 := rfl
  have c2 : (quatCoeff (Real.pi / 2)).imJ = -1 := by
    show Real.cos (2 * (Real.pi / 2)) = -1
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_pi]
  have c3 : (quatCoeff (Real.pi / 2)).imK = 0 := by
    show Real.sin (2 * (Real.pi / 2)) = 0
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_pi]
  have h0 : (quatHol (Real.pi / 2)).re = 0 := by
    show Real.cos (Real.pi / 2) ^ 2 = 0
    simp
  have h1 : (quatHol (Real.pi / 2)).imI = 0 := by
    show Real.sin (Real.pi / 2) * Real.cos (Real.pi / 2) = 0
    simp
  have h2 : (quatHol (Real.pi / 2)).imJ = 0 := h1
  have h3 : (quatHol (Real.pi / 2)).imK = 1 := by
    show Real.sin (Real.pi / 2) ^ 2 = 1
    simp
  have h4 := congrArg (fun q : ℍ[ℝ] => q.imI) h
  simp [c0, c1, c2, c3, h0, h1, h2, h3] at h4
  norm_num at h4

/-! ### Paths -/

/-- A path of the real line with a jump at the time `1 / 2`. -/
noncomputable def hopPath (t : ℝ) : ℝ := if t = 1 / 2 then 1 else 0

/-- The path `hopPath` is not continuous on the interval `[0, 1]`. -/
theorem not_continuousOn_hopPath : ¬ContinuousOn hopPath (Icc 0 1) := by
  intro hc
  have h1 : Icc (hopPath 0) (hopPath (1 / 2)) ⊆ hopPath '' Icc 0 (1 / 2) :=
    intermediate_value_Icc (by norm_num) (hc.mono (Icc_subset_Icc_right (by norm_num)))
  have h2 : (1 / 2 : ℝ) ∈ Icc (hopPath 0) (hopPath (1 / 2)) := by
    simp only [hopPath]
    norm_num
  obtain ⟨t, -, ht⟩ := h1 h2
  simp only [hopPath] at ht
  split_ifs at ht <;> norm_num at ht

/-- Away from the time `1 / 2` the path `hopPath` has the derivative `0`. -/
theorem hasDerivWithinAt_hopPath {t : ℝ} (ht : t ≠ 1 / 2) (s : Set ℝ) :
    HasDerivWithinAt hopPath 0 s t := by
  refine (hasDerivWithinAt_const t s (0 : ℝ)).congr_of_eventuallyEq ?_ (if_neg ht)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds ht)] with x hx
  exact if_neg hx

/-- The velocity within `[0, 1]` of the path `hopPath` is `0` at every time: the derivative of
the path is `0` away from `1 / 2`, and at `1 / 2`, where the path is not continuous, the velocity
has the default value `0`. -/
theorem mfderivWithin_hopPath {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) hopPath (Icc 0 1) t (1 : ℝ) = (0 : ℝ) := by
  by_cases h : t = 1 / 2
  · have h1 : ¬MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) hopPath (Icc 0 1) t := fun hd =>
      not_continuousOn_hopPath fun x hx => by
        by_cases hx' : x = 1 / 2
        · rw [hx', ← h]
          exact hd.continuousWithinAt
        · exact (hasDerivWithinAt_hopPath hx' _).continuousWithinAt
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L (1 : ℝ))
      (mfderivWithin_zero_of_not_mdifferentiableWithinAt h1)
  · exact mfderivWithin_Icc_one zero_lt_one ht (hasDerivWithinAt_hopPath h _)

/-- The equation `g' = c * g` with the coefficient `c = hopPath`, which is not continuous, has
no solution on `[0, 1]` with the value `1` at `0`: such a solution would be constant on
`[0, 1 / 2]`, with the derivative `1` at `1 / 2`. -/
theorem not_hasDerivWithinAt_hopPath_mul (g : ℝ → ℝ) (h0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (hopPath t * g t) (Icc 0 1) t) : False := by
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hc : ContinuousOn g (Icc 0 (1 / 2)) := fun t ht =>
    ((hg t (hsub ht)).mono hsub).continuousWithinAt
  have hconst : ∀ t ∈ Icc (0 : ℝ) (1 / 2), g t = g 0 := by
    refine constant_of_has_deriv_right_zero hc fun t ht => ?_
    have ht1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have h1 := hg t ⟨ht1.1, ht1.2.le⟩
    rw [hopPath, if_neg ht.2.ne, zero_mul] at h1
    exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht1)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := right_mem_Icc.2 (by norm_num)
  have h1 := (hg (1 / 2) (hsub hhalf)).mono hsub
  rw [hopPath, if_pos rfl, one_mul, hconst _ hhalf, h0] at h1
  have h2 : HasDerivWithinAt g 0 (Icc 0 (1 / 2)) (1 / 2) :=
    (hasDerivWithinAt_const (1 / 2 : ℝ) (Icc 0 (1 / 2)) (1 : ℝ)).congr
      (fun t ht => (hconst t ht).trans h0) ((hconst _ hhalf).trans h0)
  exact one_ne_zero ((uniqueDiffOn_Icc (by norm_num) _ hhalf).eq_deriv _ h1 h2)

/-- The unit circle of the complex plane, as a path: `t ↦ exp (t i)`. -/
theorem hasDerivAt_cexp_mul_I (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
      (Complex.I * Complex.exp (t * Complex.I)) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp
  simp only [id, Complex.ofReal_one, one_mul] at h
  rw [mul_comm]
  exact h

/-- The derivative of the map `t ↦ exp ((exp (t i) ^ 2 - 1) / 2)`. -/
theorem hasDerivAt_cexp_circle (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((Complex.exp (s * Complex.I) ^ 2 - 1) / 2))
      (Complex.exp (t * Complex.I) * (Complex.I * Complex.exp (t * Complex.I)) *
        Complex.exp ((Complex.exp (t * Complex.I) ^ 2 - 1) / 2)) t := by
  have h1 := ((((hasDerivAt_cexp_mul_I t).pow 2).sub_const 1).div_const 2).cexp
  have h2 : Complex.exp (t * Complex.I) * (Complex.I * Complex.exp (t * Complex.I)) *
        Complex.exp ((Complex.exp (t * Complex.I) ^ 2 - 1) / 2) =
      Complex.exp ((Complex.exp (t * Complex.I) ^ 2 - 1) / 2) *
        (2 * Complex.exp (t * Complex.I) ^ (2 - 1) *
          (Complex.I * Complex.exp (t * Complex.I)) / 2) := by
    ring
  rw [h2]
  exact h1

/-- The map `s ↦ exp (s i)` of a real variable is smooth. -/
theorem contDiff_cexp_mul_I : ContDiff ℝ ∞ (fun s : ℝ => Complex.exp (s * Complex.I)) :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

end Manifold
