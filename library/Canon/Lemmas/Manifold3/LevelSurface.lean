/-
A regular level set in three-space is a smooth surface.
-/
import Canon.TopManifold.Submanifold
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Regular level sets

Near a zero of a smooth function with non-zero differential, two coordinates and the function
itself form a chart of three-space, in which the zero set is a coordinate plane.

## Main results

* `Manifold3.exists_flat_chart_zeroSet`: a regular zero set is flat in smooth charts of space.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.LevelSurface

/-- The first and the second coordinate not equal to `i`, and the function. -/
def chartMap (F : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => if j = 2 then F q else q (Equiv.swap i 2 j)

/-- The chart map is smooth. -/
theorem contDiff_chartMap {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContDiff ℝ ∞ F) (i : Fin 3) :
    ContDiff ℝ ∞ (chartMap F i) := by
  rw [contDiff_euclidean]
  intro j
  by_cases hj : j = 2
  · simpa [chartMap, hj] using hF
  · simpa [chartMap, hj] using
      (EuclideanSpace.proj (𝕜 := ℝ) (Equiv.swap i 2 j : Fin 3)).contDiff

/-- Where the `i`-th partial derivative does not vanish the chart map has an invertible
differential. -/
theorem injective_fderiv_chartMap {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContDiff ℝ ∞ F)
    {i : Fin 3} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : fderiv ℝ F q (EuclideanSpace.single i 1) ≠ 0) :
    Function.Injective (fderiv ℝ (chartMap F i) q) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hd := ((contDiff_chartMap hF i).differentiable (by simp) q).hasFDerivAt
  have hcoord : ∀ j, fderiv ℝ (chartMap F i) q w j =
      if j = 2 then fderiv ℝ F q w else w (Equiv.swap i 2 j) := by
    intro j
    have h1 : HasFDerivAt (fun p => chartMap F i p j)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ (chartMap F i) q)) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp q hd
    by_cases hj : j = 2
    · have h2 : HasFDerivAt (fun p => chartMap F i p j) (fderiv ℝ F q) q := by
        simpa [chartMap, hj] using (hF.differentiable (by simp) q).hasFDerivAt
      simpa [hj] using congrArg (fun L => L w) (h1.unique h2)
    · have h2 : HasFDerivAt (fun p => chartMap F i p j)
          (EuclideanSpace.proj (𝕜 := ℝ) (Equiv.swap i 2 j : Fin 3)) q := by
        simpa [chartMap, hj] using (EuclideanSpace.proj (𝕜 := ℝ)
          (Equiv.swap i 2 j : Fin 3)).hasFDerivAt (x := q)
      simpa [hj] using congrArg (fun L => L w) (h1.unique h2)
  have h0 : ∀ j, (if j = (2 : Fin 3) then fderiv ℝ F q w else w (Equiv.swap i 2 j)) = 0 := by
    intro j
    rw [← hcoord, hw]
    rfl
  have hoff : ∀ k, k ≠ i → w k = 0 := by
    intro k hk
    have hj : Equiv.swap i 2 k ≠ 2 := fun h => hk (by
      have := congrArg (Equiv.swap i 2) h
      simpa using this)
    simpa [hj] using h0 (Equiv.swap i 2 k)
  have hwi : w = w i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    by_cases hk : k = i <;> simp [hk, hoff]
  have h2 := h0 2
  simp only [if_pos] at h2
  rw [hwi, map_smul, smul_eq_mul, mul_eq_zero] at h2
  rw [hwi, h2.resolve_right hq, zero_smul]

end Manifold3.LevelSurface

namespace Manifold3

open LevelSurface

/-- Around each point of the zero set of a smooth function whose differential vanishes at none of
its zeros there is a smooth chart of space in which the set is a coordinate plane. -/
theorem exists_flat_chart_zeroSet {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hreg : ∀ q, F q = 0 → fderiv ℝ F q ≠ 0) :
    ∀ x ∈ {q | F q = 0}, ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) ∞,
      x ∈ Φ.source ∧ Φ '' (Φ.source ∩ {q | F q = 0}) = Φ.target ∩ TopManifold.coordPlane 3 2 := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, fderiv ℝ F x (EuclideanSpace.single i 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hreg x hx (ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => by simpa using hall i))
  have hΦ := contDiff_chartMap hF i
  set L := fderiv ℝ (chartMap F i) x
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap
      (injective_fderiv_chartMap hF hi)).toContinuousLinearEquiv
  have he : HasFDerivAt (chartMap F i)
      (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x := by
    have : (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = L := by
      ext w : 1
      rfl
    rw [this]
    exact (hΦ.differentiable (by simp) x).hasFDerivAt
  let P := hΦ.contDiffAt.toOpenPartialHomeomorph (chartMap F i) he (by simp)
  have hP : (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = chartMap F i :=
    hΦ.contDiffAt.toOpenPartialHomeomorph_coe he (by simp)
  have hopen : IsOpen {q | fderiv ℝ F q (EuclideanSpace.single i 1) ≠ 0} :=
    isOpen_ne_fun ((hF.continuous_fderiv (by simp)).clm_apply continuous_const) continuous_const
  let Q := P.restrOpen _ hopen
  have hQ : (Q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = chartMap F i := hP
  refine ⟨⟨Q.toPartialEquiv, Q.open_source, Q.open_target, ?_, ?_⟩, ⟨?_, hi⟩, ?_⟩
  · exact (hQ ▸ hΦ.contMDiff.contMDiffOn :)
  · intro y hy
    have hs := Q.map_target hy
    have hinj := injective_fderiv_chartMap hF hs.2
    refine ((Q.contDiffAt_symm (f₀' := (LinearEquiv.ofInjectiveEndo
      (fderiv ℝ (chartMap F i) (Q.symm y)).toLinearMap hinj).toContinuousLinearEquiv) hy ?_ ?_)
      |>.contMDiffAt.contMDiffWithinAt)
    · rw [hQ]
      convert (hΦ.differentiable (by simp) (Q.symm y)).hasFDerivAt using 1
      ext w : 1
      rfl
    · rw [hQ]
      exact hΦ.contDiffAt
  · exact hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source he (by simp)
  · have hplane : ∀ q, chartMap F i q ∈ TopManifold.coordPlane 3 2 ↔ F q = 0 := by
      intro q
      refine ⟨fun h => by simpa [chartMap] using h 2 le_rfl, fun h j hj => ?_⟩
      have : j = 2 := Fin.ext (by have := j.2; simp only [Fin.val_two]; omega)
      simpa [chartMap, this] using h
    ext y
    constructor
    · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
      refine ⟨Q.map_source hq, ?_⟩
      show (Q q) ∈ _
      rw [hQ]
      exact (hplane q).2 hq0
    · rintro ⟨hy, hyp⟩
      refine ⟨Q.symm y, ⟨Q.map_target hy, ?_⟩, Q.right_inv hy⟩
      rw [← Q.right_inv hy, hQ] at hyp
      exact (hplane _).1 hyp

end Manifold3
