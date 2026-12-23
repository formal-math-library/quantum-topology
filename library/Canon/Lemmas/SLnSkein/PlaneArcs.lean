/-
Quadratic framed arcs in the thickened plane.
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Quadratic arcs in the thickened plane

The arc `t ↦ (p + t v + (t - t²) w, r (t - t²))` in `ℂ × ℝ` with upward framing is smooth, its
framing is continuous, and its velocity is `(v + (1 - 2 t) w, r (1 - 2 t))`.  It is stated without
reference to webs.
-/

open scoped Manifold ContDiff
open Set Bundle

noncomputable section

namespace Skein.WebPicture

/-- The arc `t ↦ (p + t v + (t - t²) w, r (t - t²))`, framed upwards. -/
def planeArc (p v w : ℂ) (r : ℝ) :
    ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) (ℂ × ℝ) :=
  fun t => ⟨(p + t • v + (t - t ^ 2) • w, r * (t - t ^ 2)), ((0 : ℂ), (1 : ℝ))⟩

/-- The arc is smooth with continuous framing. -/
theorem planeArc_smooth (p v w : ℂ) (r : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) ∞
        (fun t => (planeArc p v w r t).proj) ∧
      Continuous (planeArc p v w r) := by
  have hz : ContDiff ℝ ∞ fun t : ℝ => p + t • v + (t - t ^ 2) • w := by fun_prop
  have hh : ContDiff ℝ ∞ fun t : ℝ => r * (t - t ^ 2) := by fun_prop
  refine ⟨hz.contMDiff.prodMk hh.contMDiff, ?_⟩
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ, ℂ)) (M := ℂ) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).continuous.comp
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
          (hz.continuous.prodMk (continuous_const (y := (0 : ℂ))))).prodMk
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
          (hh.continuous.prodMk (continuous_const (y := (1 : ℝ))))))

/-- The real and imaginary parts of a point of the arc, and its height. -/
theorem planeArc_coords (p v w : ℂ) (r t : ℝ) :
    (planeArc p v w r t).proj.1.re = p.re + t * v.re + (t - t ^ 2) * w.re ∧
      (planeArc p v w r t).proj.1.im = p.im + t * v.im + (t - t ^ 2) * w.im ∧
      (planeArc p v w r t).proj.2 = r * (t - t ^ 2) := by
  simp [planeArc, sq]

/-- The velocity of the arc on the unit interval. -/
theorem planeArc_deriv (p v w : ℂ) (r : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ))
        (fun t => (planeArc p v w r t).proj) (Icc 0 1) t (1 : ℝ) : ℂ × ℝ) =
      (v + (1 - 2 * t) • w, r * (1 - 2 * t)) := by
  have hq : HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * t) t := by
    simpa using (hasDerivAt_id' t).fun_sub (hasDerivAt_pow 2 t)
  have hz : HasDerivAt (fun t : ℝ => p + t • v + (t - t ^ 2) • w) (v + (1 - 2 * t) • w) t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add p).fun_add (hq.smul_const w)
  have h := (((hasMFDerivAt_iff_hasFDerivAt).2 hz.hasFDerivAt).prodMk
    ((hasMFDerivAt_iff_hasFDerivAt).2 (hq.const_mul r).hasFDerivAt)).hasMFDerivWithinAt
    (s := Icc (0 : ℝ) 1)
  refine (congrArg (fun L => L (1 : ℝ))
    (h.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht).uniqueMDiffWithinAt)).trans ?_
  exact Prod.ext (one_smul ℝ _) (one_smul ℝ _)

/-- A vector with a non-zero planar part and the upward framing are independent. -/
theorem planeArc_independent {x : ℂ × ℝ} (hx : x.1 ≠ 0) :
    LinearIndependent ℝ ![x, ((0 : ℂ), (1 : ℝ))] :=
  LinearIndependent.pair_iff.2 fun a b hab => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hab
    simp [hx] at h₁
    subst h₁
    simpa using h₂

end Skein.WebPicture

end
