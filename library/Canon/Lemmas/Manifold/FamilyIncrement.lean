/-
Hadamard's lemma for smooth families with several parameters.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Quotient
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Increments of smooth families

Let `f (t, x)` be smooth for `t` in a Euclidean space and `x` in a manifold.  Its increments
`f (t + h, x) - f (t, x)` are combinations, with the coordinates of `h` as coefficients, of families
that are smooth in `h` and `x`.

## Main results

* `Manifold.exists_increments`: Hadamard's lemma with several parameters.
-/

open Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [I.Boundaryless] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V] {m : ℕ}

/-- **Hadamard's lemma** with several parameters: the increments of a smooth family are combinations
of smooth families, which vanish wherever the family does. -/
theorem exists_increments {f : EuclideanSpace ℝ (Fin m) × X → V}
    (hf : ContMDiff ((𝓡 m).prod I) 𝓘(ℝ, V) ∞ f) (t : EuclideanSpace ℝ (Fin m)) :
    ∃ Q : Fin m → EuclideanSpace ℝ (Fin m) × X → V,
      (∀ i, ContMDiff ((𝓡 m).prod I) 𝓘(ℝ, V) ∞ (Q i)) ∧
      (∀ h x, f (t + h, x) = f (t, x) + ∑ i, h i • Q i (h, x)) ∧
      (∀ i x, Q i (0, x) = fderiv ℝ (fun p => f (p, x)) t (EuclideanSpace.single i 1)) ∧
      ∀ x, (∀ p, f (p, x) = 0) → ∀ i h, Q i (h, x) = 0 := by
  let d : EuclideanSpace ℝ (Fin m) × X → EuclideanSpace ℝ (Fin m) →L[ℝ] V :=
    fun q => fderiv ℝ (fun p => f (p, q.2)) q.1
  have hd : ContMDiff ((𝓡 m).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin m) →L[ℝ] V) ∞ d := by
    have h := ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ
      (hf.contMDiffOn (s := univ ×ˢ univ))
    rwa [univ_prod_univ, contMDiffOn_univ] at h
  have hm : ContMDiff (((𝓡 m).prod I).prod 𝓘(ℝ)) ((𝓡 m).prod I) ∞
      fun q : (EuclideanSpace ℝ (Fin m) × X) × ℝ => (t + q.2 • q.1.1, q.1.2) :=
    (contMDiff_const.add (contMDiff_snd.smul (contMDiff_fst.comp contMDiff_fst))).prodMk
      (contMDiff_snd.comp contMDiff_fst)
  refine ⟨fun i q => ∫ s in (0 : ℝ)..1, d (t + s • q.1, q.2) (EuclideanSpace.single i 1),
    fun i => FurtherProofs.MonopoleKnot.contMDiff_integral
      ((hd.comp hm).clm_apply contMDiff_const), fun h x => ?_, fun i x => ?_, fun x hx i h => ?_⟩
  · have hx : ContDiff ℝ ∞ fun p => f (p, x) :=
      (hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    have hc : Continuous fun s : ℝ => d (t + s • h, x) := hd.continuous.comp (by fun_prop)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun s : ℝ => f (t + s • h, x)) (f' := fun s => d (t + s • h, x) h)
      (fun s _ => by
        have h2 : HasDerivAt (fun s : ℝ => t + s • h) h s := by
          simpa using ((hasDerivAt_id s).smul_const h).const_add t
        exact ((hx.differentiable (by simp) (t + s • h)).hasFDerivAt).comp_hasDerivAt s h2)
      ((hc.clm_apply continuous_const).intervalIntegrable _ _)
    simp only [one_smul, zero_smul, add_zero] at h1
    rw [← sub_eq_iff_eq_add', ← h1]
    have h3 (A : EuclideanSpace ℝ (Fin m) →L[ℝ] V) :
        A h = ∑ i, h i • A (EuclideanSpace.single i 1) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr h]
      simp
    have h4 (i : Fin m) : IntervalIntegrable
        (fun s : ℝ => h i • d (t + s • h, x) (EuclideanSpace.single i 1)) volume 0 1 :=
      ((hc.clm_apply continuous_const).const_smul (h i)).intervalIntegrable _ _
    simp only [fun s : ℝ => h3 (d (t + s • h, x)),
      intervalIntegral.integral_finsetSum fun i _ => h4 i, intervalIntegral.integral_smul]
  · simp [d]
  · have h0 (p : EuclideanSpace ℝ (Fin m)) : d (p, x) = 0 := by
      show fderiv ℝ (fun p => f (p, x)) p = 0
      simp only [hx]
      exact fderiv_const_apply _
    simp [h0]

end Manifold
