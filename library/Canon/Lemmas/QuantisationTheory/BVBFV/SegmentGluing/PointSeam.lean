/-
Configuration integrals over finitely many points and over a seam of one point.
-/
import Canon.FieldTheory.BVBFV.SeamPairing
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral

/-!
# Configurations of finitely many points

On a finite boundary of dimension zero the integral over configurations without bulk points is the
sum over tuples of distinct points of the values with the signs of the points.  A seam of one point
therefore sees at most one field, with the sign of the point.

## Main results

* `QuantisationTheory.BVBFV.SegmentGluing.configurationIntegral_tuples`
* `QuantisationTheory.BVBFV.SegmentGluing.configurationIntegral_point_eq_zero`
* `QuantisationTheory.BVBFV.SegmentGluing.kernelProduct_constantKernel`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SegmentGluing

section Points

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M) (oN : Manifold.Orientation (𝓡 0) N)

open Classical in
/-- **Without bulk points the integral is the signed sum over tuples of distinct points.** -/
theorem configurationIntegral_tuples [Fintype N] {m : ℕ}
    (F : (Fin 0 → M) → (Fin m → N) →
      (Fin (0 * (0 + 1) + m * 0) → ConfigurationVector 0 0 m) → ℂ) :
    configurationIntegral oM oN F = ∑ e : Fin m → N,
      if Function.Injective e then ((∏ v, pointSign oN (e v) : ℝ) : ℂ) * F Fin.elim0 e 0
      else 0 := by
  let F' : (Fin 0 → M) → (Fin m → N) →
      (Fin (0 * (0 + 1) + m * 0) → ConfigurationVector 0 0 m) → ℂ :=
    fun x y w => if Function.Injective y then F x y w else 0
  have hsymm : ∀ (c : N) (z : EuclideanSpace ℝ (Fin 0)), (extChartAt (𝓡 0) c).symm z = c :=
    fun c z => by
      rw [Subsingleton.elim z (extChartAt (𝓡 0) c c)]
      exact (extChartAt (𝓡 0) c).left_inv (mem_extChartAt_source c)
  have hE : IsEmpty (Fin (0 * (0 + 1) + m * 0)) := ⟨fun i => absurd i.isLt (by simp)⟩
  have hint : IsConfigurationIntegrable oM oN F :=
    ⟨fun x y _ _ _ => ⟨(ContinuousAlternatingMap.constOfIsEmpty ℝ (ConfigurationVector 0 0 m)
        (Fin (0 * (0 + 1) + m * 0)) (F x y 0)).toAlternatingMap,
        fun w => congrArg (F x y) (Subsingleton.elim w 0)⟩,
      fun _ _ => Integrable.integrableOn Integrable.of_finite⟩
  rw [configurationIntegral, if_pos hint]
  refine Eq.trans ?_ ((finsum_setIntegral_powers_of_dim_zero oM oN F').trans
    (Finset.sum_congr rfl fun e _ => ?_))
  · refine finsum_congr fun ce => ?_
    by_cases h : Function.Injective ce.2
    · refine (setIntegral_congr_set (Filter.EventuallyEq.of_eq ?_)).trans
        (congrArg _ (funext fun u => ?_))
      · ext u
        refine ⟨fun hu => hu.2.1, fun hu => ⟨fun v => v.elim0, hu, fun v => v.elim0, ?_⟩⟩
        simpa only [hsymm] using h
      · simp only [configurationIntegrand, F', hsymm, if_pos h]
    · have ht : configurationTarget (n := 0) ce.1 ce.2 = ∅ :=
        eq_empty_of_forall_notMem fun u hu => h (by simpa only [hsymm] using hu.2.2.2)
      have hz : ∀ u, configurationIntegrand oM oN F' ce.1 ce.2 u = 0 := fun u => by
        simp only [configurationIntegrand, F', hsymm, if_neg h, mul_zero]
      simp [ht, hz]
  · by_cases h : Function.Injective e <;> simp [F', h]

variable [Subsingleton N]

/-- One point admits no two distinct points. -/
theorem configurationIntegral_point_eq_zero {k : ℕ} (hk : 2 ≤ k)
    (F : (Fin 0 → M) → (Fin k → N) →
      (Fin (0 * (0 + 1) + k * 0) → ConfigurationVector 0 0 k) → ℂ) :
    configurationIntegral oM oN F = 0 := by
  classical
  have : Fintype N := Fintype.ofFinite N
  rw [configurationIntegral_tuples]
  exact Finset.sum_eq_zero fun e _ => if_neg fun h => absurd
    (congrArg Fin.val (h (Subsingleton.elim (e ⟨0, by omega⟩) (e ⟨1, hk⟩)))) Nat.zero_ne_one

/-- At most one point of one point: the value times the sign of the point. -/
theorem configurationIntegral_point_of_le_one {k : ℕ} (hk : k ≤ 1) (y : N)
    (F : (Fin 0 → M) → (Fin k → N) →
      (Fin (0 * (0 + 1) + k * 0) → ConfigurationVector 0 0 k) → ℂ) :
    configurationIntegral oM oN F =
      (pointSign oN y : ℂ) ^ k * F Fin.elim0 (fun _ => y) 0 := by
  classical
  have : Fintype N := Fintype.ofFinite N
  rw [configurationIntegral_tuples, Fintype.sum_subsingleton _ (fun _ => y),
    if_pos (show Function.Injective fun _ : Fin k => y from fun a b _ => Fin.ext (by omega))]
  simp

end Points

section Seam

variable {P₁ P₂ P : PolarisedManifold 0} (G : BoundaryGluing P₁ P₂ P) {k : ℕ}

/-- The kernel with a constant complex value. -/
def constantKernel (c : ℂ) : SeamKernel G k :=
  ⟨0, fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c.re,
    fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c.im⟩

/-- A constant kernel has degree zero at every point. -/
theorem isBlockHomogeneous_constantKernel (c : ℂ) {deg : Fin k → ℕ} (h : ∀ r, deg r = 0) :
    IsBlockHomogeneous G (constantKernel G c) deg := fun y a w => by
  simp only [h, pow_zero, Finset.prod_const_one, one_mul]
  exact ⟨congrArg _ (Subsingleton.elim _ _), congrArg _ (Subsingleton.elim _ _)⟩

/-- The empty product on no vectors is one. -/
theorem wedgeValue_empty {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ}
    (hN : N = 0) (w : Fin N → V) : wedgeValue ([] : List (HomForm V)) w = 1 := by
  subst hN
  rfl

/-- Without seam fields a constant kernel is its value. -/
theorem kernelIntegrand_constantKernel_zero (c : ℂ)
    (fs : (Fin 0 → G.S) → List (HomForm (PowerVector 0 0))) (hfs : ∀ y, fs y = []) {x y w} :
    kernelIntegrand G fs (constantKernel G c) x y w = c := by
  simp only [kernelIntegrand, hfs, List.nil_append, constantKernel, wedgeValue_cons_scalar,
    ContinuousAlternatingMap.constOfIsEmpty_apply]
  rw [wedgeValue_empty (by omega), mul_one, mul_one, mul_comm Complex.I]
  exact Complex.re_add_im c

/-- One seam field multiplies a constant kernel by its value. -/
theorem kernelIntegrand_constantKernel_one
    (η : (s : G.S) → TangentSpace (𝓡 0) s [⋀^Fin 0]→L[ℝ] ℝ) (c : ℂ) {x y w} :
    kernelIntegrand G (fun y => [seamFactor G η (0 : Fin 1) y]) (constantKernel G c) x y w =
      (η (y 0) ![] : ℂ) * c := by
  simp only [kernelIntegrand, List.cons_append, List.nil_append, seamFactor, constantKernel,
    wedgeValue_cons_scalar]
  rw [wedgeValue_empty (by omega), mul_one, mul_one]
  have e : ∀ ζ : EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ,
      (ζ.compContinuousLinearMap (ContinuousLinearMap.proj (0 : Fin 1)) :
        PowerVector 0 1 [⋀^Fin 0]→L[ℝ] ℝ) ![] = ζ ![] :=
    fun ζ => congrArg ζ (Subsingleton.elim _ _)
  erw [e]
  simp only [ContinuousAlternatingMap.constOfIsEmpty_apply]
  have key : ∀ A B C : ℝ, ((A * B : ℝ) : ℂ) + Complex.I * ((A * C : ℝ) : ℂ) =
      (A : ℂ) * ((B : ℂ) + (C : ℂ) * Complex.I) := fun A B C => by push_cast; ring
  exact (key _ _ _).trans (congrArg (_ * ·) (Complex.re_add_im c))

/-- Two constant kernels multiply to the product of their values. -/
theorem kernelProduct_constantKernel (c c' : ℂ) {x y w} :
    kernelProduct G (k := k) (constantKernel G c) (constantKernel G c') x y w = c * c' := by
  simp only [kernelProduct, kernelIntegrand, constantKernel, List.cons_append, List.nil_append,
    wedgeValue_cons_scalar, ContinuousAlternatingMap.constOfIsEmpty_apply]
  rw [wedgeValue_empty (by omega)]
  conv_rhs => rw [← Complex.re_add_im c, ← Complex.re_add_im c']
  push_cast
  ring

end Seam

end QuantisationTheory.BVBFV.SegmentGluing

end
