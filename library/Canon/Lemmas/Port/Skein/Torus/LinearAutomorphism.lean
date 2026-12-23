import Mathlib.LinearAlgebra.Matrix.ToLin
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Skein.FramedLinkIsotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Notions.Skein.Interval
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Diffeomorph
import Canon.Lemmas.Port.Notions.Skein.SkeinModule.Map
import Canon.Lemmas.Port.Notions.Skein.Thickening
import Canon.Lemmas.Port.Notions.Skein.Curves
import Canon.Lemmas.Port.Notions.Skein.Torus.Orientation

/-!
# Linear automorphisms of the torus

An integral matrix of determinant one acts on the torus preserving orientation, and the induced
automorphism of the skein algebra moves the curve classes by the matrix.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Module

namespace Port.Skein.Torus

/-- The map of the torus given by the integral matrix `!![a, b; c, d]`. -/
def linearMap (a b c d : ℤ) (z : Torus) : Torus := (z.1 ^ a * z.2 ^ b, z.1 ^ c * z.2 ^ d)

/-- The same matrix acting on angle coordinates. -/
def angleLinear (a b c d : ℤ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  ((a : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (b : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((c : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

variable {a b c d : ℤ}

lemma contMDiff_linearMap : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (linearMap a b c d) :=
    by
  have hz : ∀ n : ℤ, ContMDiff (𝓡 1) (𝓡 1) ∞ fun x : Circle => x ^ n := fun n => by
    cases n with
    | ofNat m => simpa using contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) m
    | negSucc m => simpa using (contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) (m + 1)).inv
  exact (((hz a).comp contMDiff_fst).mul ((hz b).comp contMDiff_snd)).prodMk
    (((hz c).comp contMDiff_fst).mul ((hz d).comp contMDiff_snd))

end Port.Skein.Torus
