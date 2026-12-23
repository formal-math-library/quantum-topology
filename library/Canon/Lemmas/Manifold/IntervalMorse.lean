/-
Critical points, regular values and Hessians of functions on a compact interval.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.MorseScalar
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Functions on a compact interval

The compact interval `[x, y]` is a manifold with boundary of dimension one.  A function on it of
the form `z ↦ g z`, for a function `g` of one real variable, is studied through the derivatives
of `g`: its critical points are the zeros of `g'`, they are non-degenerate where `g''` does not
vanish, and a value is regular when `g'` does not vanish on its level set.

## Main results

* `Manifold.surjective_mfderiv_subtypeVal_Icc`: the differential of the inclusion of the interval
  into the line is surjective; it is injective by `Manifold.injective_mfderiv_subtypeVal_Icc` of
  `Canon/Lemmas/Manifold/IccCurve.lean`.
* `Manifold.contMDiff_comp_subtypeVal_Icc_iff`: the restriction of `g` is of class `C^n` on the
  manifold exactly when `g` is of class `C^n` on the interval.
* `Manifold.isCriticalPoint_comp_subtypeVal_Icc_iff`: critical points are the zeros of `g'`.
* `Manifold.isRegularValue_comp_subtypeVal_Icc_iff`: regular values.
* `Manifold.isNondegenerateCriticalPoint_comp_subtypeVal_Icc_iff`: non-degenerate critical
  points in the interior of the interval are the zeros of `g'` that are not zeros of `g''`.
* `Manifold.injective_mfderiv_of_fin_zero`: every linear map out of the tangent space of a
  manifold of dimension zero is injective.
-/

open scoped Manifold ContDiff
open Set

namespace Manifold

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of a real function at a point is surjective exactly when it is not zero. -/
theorem surjective_mfderiv_real_iff {f : M → ℝ} {p : M} :
    Function.Surjective (mfderiv I 𝓘(ℝ, ℝ) f p) ↔ mfderiv I 𝓘(ℝ, ℝ) f p ≠ 0 := by
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] ℝ, L = mfderiv I 𝓘(ℝ, ℝ) f p := ⟨_, rfl⟩
  rw [← hL]
  have key := LinearMap.surjective_iff_ne_zero (f := L.toLinearMap)
  constructor
  · intro hs h0
    exact (key.1 hs) (by rw [h0]; rfl)
  · intro hne
    refine key.2 fun h0 => hne ?_
    ext v
    exact DFunLike.congr_fun h0 v

/-- A value `t` is a regular value of a real function `f` exactly when `f` is differentiable at
every point of the level set of `t` and none of these points is a critical point. -/
theorem isRegularValue_real_iff {f : M → ℝ} {t : ℝ} :
    IsRegularValue I 𝓘(ℝ, ℝ) f t ↔
      ∀ p, f p = t → MDifferentiableAt I 𝓘(ℝ, ℝ) f p ∧ ¬ IsCriticalPoint I f p := by
  refine forall_congr' fun p => imp_congr_right fun _ => and_congr_right fun hd => ?_
  rw [surjective_mfderiv_real_iff, IsCriticalPoint]
  exact ⟨fun h hc => h hc.2, fun h h0 => h ⟨hd, h0⟩⟩

end Real

variable {x y : ℝ} [h : Fact (x < y)]

/-- The differential of the inclusion of a compact interval into the real line is surjective. -/
theorem surjective_mfderiv_subtypeVal_Icc (z : Icc x y) :
    Function.Surjective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc x y → ℝ) z) := by
  refine surjective_mfderiv_real_iff.2 fun h0 => ?_
  have h1 := mfderiv_subtypeVal_Icc_one z
  rw [h0] at h1
  have h2 : (0 : ℝ) = 1 := h1
  exact zero_ne_one h2

/-- A function of one real variable of class `C^n` restricts to a function of class `C^n` on a
compact interval. -/
theorem contMDiff_comp_subtypeVal_Icc_of_contDiff {g : ℝ → ℝ} {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) n (g ∘ (Subtype.val : Icc x y → ℝ)) :=
  hg.contMDiff.comp contMDiff_subtypeVal_Icc

/-- The restriction of `g` to a compact interval is of class `C^n`, as a function on the
manifold with boundary, exactly when `g` is of class `C^n` on the interval. -/
theorem contMDiff_comp_subtypeVal_Icc_iff {g : ℝ → ℝ} {n : WithTop ℕ∞} :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) n (g ∘ (Subtype.val : Icc x y → ℝ)) ↔
      ContDiffOn ℝ n g (Icc x y) := by
  rw [← contMDiffOn_comp_projIcc_iff, ← contMDiffOn_iff_contDiffOn]
  have key : ∀ t ∈ Icc x y,
      ((g ∘ (Subtype.val : Icc x y → ℝ)) ∘ projIcc x y h.out.le) t = g t :=
    fun t ht => by simp [projIcc_of_mem h.out.le ht]
  exact ⟨fun hf => hf.congr fun t ht => (key t ht).symm, fun hf => hf.congr key⟩

/-- The critical points of the restriction of `g` to a compact interval are the zeros of the
derivative of `g`. -/
theorem isCriticalPoint_comp_subtypeVal_Icc_iff {g : ℝ → ℝ} {z : Icc x y}
    (hg : DifferentiableAt ℝ g z) :
    IsCriticalPoint (𝓡∂ 1) (g ∘ (Subtype.val : Icc x y → ℝ)) z ↔ deriv g z = 0 := by
  rw [isCriticalPoint_comp_iff
    ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero)
    (surjective_mfderiv_subtypeVal_Icc z) hg]
  constructor
  · intro h0
    rw [← fderiv_apply_one_eq_deriv, h0]
    rfl
  · intro h0
    ext
    rw [fderiv_eq_smul_deriv, h0]
    simp

/-- A value `t` is a regular value of the restriction of a differentiable function `g` to a
compact interval exactly when the derivative of `g` does not vanish at the points of the interval
where `g` takes the value `t`. -/
theorem isRegularValue_comp_subtypeVal_Icc_iff {g : ℝ → ℝ} (hg : Differentiable ℝ g) (t : ℝ) :
    IsRegularValue (𝓡∂ 1) 𝓘(ℝ, ℝ) (g ∘ (Subtype.val : Icc x y → ℝ)) t ↔
      ∀ z : Icc x y, g z = t → deriv g z ≠ 0 := by
  rw [isRegularValue_real_iff]
  refine forall_congr' fun z => imp_congr_right fun _ => ?_
  rw [isCriticalPoint_comp_subtypeVal_Icc_iff (hg z)]
  exact and_iff_right ((hg z).mdifferentiableAt.comp z
    ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero))

/-- The non-degenerate critical points of the restriction of `g` to a compact interval that are
interior points of the interval are the zeros of the derivative of `g` at which the second
derivative does not vanish. -/
theorem isNondegenerateCriticalPoint_comp_subtypeVal_Icc_iff {g : ℝ → ℝ} {z : Icc x y}
    (hz : (𝓡∂ 1).IsInteriorPoint z) (hg : ContDiffAt ℝ 2 g z) :
    IsNondegenerateCriticalPointB (𝓡∂ 1) (g ∘ (Subtype.val : Icc x y → ℝ)) z ↔
      deriv g z = 0 ∧ deriv (deriv g) z ≠ 0 := by
  have hval : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, ℝ) 2 (Subtype.val : Icc x y → ℝ) z :=
    (contMDiff_subtypeVal_Icc (n := 2)).contMDiffAt
  rw [isNondegenerateCriticalPoint_iff_of_isInteriorPoint hz,
    isCriticalPoint_comp_subtypeVal_Icc_iff (hg.differentiableAt (by norm_num))]
  refine and_congr_right fun h0 => ?_
  have hH := fun u v => chartHessian_comp_apply (I := 𝓡∂ 1) hval hg h0 rfl u v
  constructor
  · intro hnd h2
    obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
    obtain ⟨v, hv⟩ := hnd u hu
    rw [hH u v, h2, zero_mul] at hv
    exact hv rfl
  · intro h2 u hu
    refine ⟨u, ?_⟩
    rw [hH u u]
    have hau : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc x y → ℝ) z u ≠ 0 := fun h =>
      hu (injective_mfderiv_subtypeVal_Icc z (h.trans (map_zero _).symm))
    exact mul_ne_zero h2 (mul_ne_zero hau hau)

/-- A manifold modelled on the Euclidean space of dimension zero has trivial tangent spaces, so
every map out of it has injective differential at every point. -/
theorem injective_mfderiv_of_fin_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) P]
    (θ : P → M) (p : P) : Function.Injective (mfderiv (𝓡 0) I θ p) := by
  intro u v _
  have hu : ∀ w : EuclideanSpace ℝ (Fin 0), w = 0 := fun w => by ext i; exact i.elim0
  exact (hu u).trans (hu v).symm

end Manifold
