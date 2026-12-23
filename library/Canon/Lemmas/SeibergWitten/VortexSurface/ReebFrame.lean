/-
Contact forms in orthonormal frames.
-/
import Canon.EmbeddedContact.Current
import Canon.Lemmas.SeibergWitten.FrameRotation.Quaternion
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Contact forms in orthonormal frames

Let `α` be a contact form on a three-manifold and `v` its Reeb field. In a metric for which `v` is a
unit field and `dα` the area form of the planes orthogonal to it, the field `v` has no divergence. The
planes need not be the kernel of `α`: near finitely many closed orbits we take planes and coordinates
for which the flow and the equations of the holomorphic curves are linear.

## Main definitions

* `SeibergWitten.VortexSurface.IsReebFrame`: these metrics.
* `SeibergWitten.VortexSurface.IsFlatBelow`: the metric is flat in this sense near all closed orbits of
  period less than `L`.
* `SeibergWitten.VortexSurface.leftMul`: the almost complex structure on the product with the line.
* `SeibergWitten.VortexSurface.turnedFrame g e`: the frame turned by unit quaternions.
-/

open Manifold Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- In the positive orthonormal frame `e` the Reeb field `v` of the contact form `α` has length one, and
`dα` is the area form of the planes orthogonal to it. -/
structure IsReebFrame (o : Manifold.Orientation (𝓡 3) Y)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (v : Y → Fin 3 → ℝ) : Prop where
  orientation (y : Y) : ((he.toBasisAt (mem_univ y)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y
  isSmoothForm : Manifold.IsSmoothForm (𝓡 3) α
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v
  dotProduct_self (y : Y) : v y ⬝ᵥ v y = 1
  form_apply (y : Y) : α y (fun _ => ∑ k, v y k • e k y) = 1
  extDeriv_apply (y : Y) (a b : Fin 3 → ℝ) : Manifold.extDeriv (𝓡 3) α y
    ![∑ k, a k • e k y, ∑ k, b k • e k y] = v y ⬝ᵥ (a ⨯₃ b)

/-- The tubes `T` are disjoint, `v` is the first field of the frame in them, its flow in each is a
rotation or a hyperbolic flow in normal form, and all closed orbits of `v` of period less than `L` are
their cores. -/
structure IsFlatBelow (v : Y → Fin 3 → ℝ) (L : ℝ) {ι : Type*} (T : ι → LinearTube e) : Prop where
  field_eq (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) : v (T i p) = ![1, 0, 0]
  disjoint : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius)
  isNondegenerate (i : ι) (k : ℕ) (hk : 0 < k) (w : ℝ → ℂ)
    (hw : ∀ t, HasDerivAt w (flow ((T i).rotation t) ((T i).shear t) (w t)) t)
    (hp : ∀ t, w (t + k * (T i).period) = w t) : w = 0
  normalForm (i : ι) : (∃ ν : ℝ, ∀ t, (T i).rotation t = ν ∧ (T i).shear t = 0) ∨
    ∃ k c : ℝ, 0 < c ∧ Complex.exp (2 * Complex.I * k * (T i).period) = 1 ∧
      ∀ t, (T i).rotation t = k ∧ (T i).shear t = c * Complex.exp (2 * Complex.I * k * t)
  exists_eq (γ : ℝ → Y) (hγ : IsMIntegralCurve γ fun y => ∑ k, v y k • e k y) (τ : ℝ)
    (hτ : τ ∈ Ioo 0 L) (h : γ τ = γ 0) : ∃ i t, γ 0 = T i (t, 0)

/-- The almost complex structure on `ℝ × Y` that is left multiplication by `v` in the frame. -/
def leftMul (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (v : Y → Fin 3 → ℝ)
    (y : Y) : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  let c := (he.toBasisAt (mem_univ y)).equivFun.toLinearMap ∘ₗ
    LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  LinearMap.toContinuousLinearMap
    ((-(dotProductBilin ℝ ℝ (v y)) ∘ₗ c).prod
      ((he.toBasisAt (mem_univ y)).equivFun.symm.toLinearMap ∘ₗ
        ((LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).smulRight (v y) + crossProduct (v y) ∘ₗ c)))

theorem leftMul_apply (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (v : Y → Fin 3 → ℝ) (y : Y) (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    let c : Fin 3 → ℝ := (he.toBasisAt (mem_univ y)).repr w.2
    leftMul he v y w = (-(v y ⬝ᵥ c), ∑ k, (w.1 * v y k + (v y ⨯₃ c) k) • e k y) := by
  refine Prod.ext rfl (((he.toBasisAt (mem_univ y)).equivFun_symm_apply _).trans ?_)
  exact Finset.sum_congr rfl fun k _ => congrArg _ (he.toBasisAt_coe (mem_univ y) k)

/-- The frame `e` turned by the unit quaternions `g`.  The imaginary quaternion of a vector in the new
frame is conjugated by `g` to that in the old one. -/
def turnedFrame (g : Y → ℍ[ℝ]) (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (k : Fin 3) (y : Y) :
    TangentSpace (𝓡 3) y :=
  ∑ j, imVec (g y * imQ (Pi.single k 1) * star (g y)) j • e j y

end SeibergWitten.VortexSurface
