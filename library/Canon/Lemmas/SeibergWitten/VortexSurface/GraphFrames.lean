/-
Surfaces near holomorphic curves in terms of their planes.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphSmooth
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphBorder

/-!
# The planes of surfaces

At each point of a surface that is a graph over a holomorphic curve, the tangent vectors of the
product are sums of tangent vectors of the surface and vectors of the normal disc.

## Main results

* `EmbeddedContact.NormalGraph.isInvertible_normalDeriv`,
  `EmbeddedContact.NormalGraph.curveDeriv_mul`,
  `EmbeddedContact.NormalGraph.graphQuotient_normalDeriv`: the planes of the surface.
* `SeibergWitten.VortexSurface.components_tangentVector`,
  `SeibergWitten.VortexSurface.tangentVector_components`: tangent vectors as quaternions.
-/

open Complex EmbeddedContact FarFloer.Taubes Manifold MonopoleFloer Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace EmbeddedContact.NormalGraph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) M → M}
  (C : NormalGraph α J X E) {z : C.curve.Domain}

/-- The derivative of the function in the direction of multiples of the vector field. -/
theorem mfderiv_function_mul (c : ℂ) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.function z) (C.field z * c) =
      c.re • (fieldJet C.field C.function z).2.1 + c.im • (fieldJet C.field C.function z).2.2 := by
  have h (L : ℂ →L[ℝ] ℂ) (y : ℂ) : L (y * c) = c.re • L y + c.im • L (I * y) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  exact h _ _

variable (hz : z ∈ C.curve.interior)
include hz

theorem norm_function_lt : ‖C.function z‖ < C.radius := by
  obtain ⟨r, hr, h⟩ := C.exists_lt
  exact ((norm_fst_le (fieldJet C.field C.function z)).trans (h z hz)).trans_lt hr

/-- The vectors along the surface and its discs span the tangent space. -/
theorem isInvertible_normalDeriv :
    (normalDeriv α J E C.curve C.frame C.field z (C.function z)).IsInvertible := by
  obtain ⟨n, x₀, κ, Ω, hbox, hcover⟩ := C.exists_isNormalBox
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
  exact (hbox j).isInvertible_normalDeriv hζ (C.norm_function_lt hz)

/-- The derivative of the surface. -/
theorem curveDeriv_mul (c : ℂ) : let j := fieldJet C.field C.function z
    curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z
      (C.field z * c) = normalDeriv α J E C.curve C.frame C.field z (C.function z)
        (c, c.re • j.2.1 + c.im • j.2.2) := by
  have := C.t2Space
  obtain ⟨n, x₀, κ, Ω, hbox, hcover⟩ := C.exists_isNormalBox
  exact (curveDeriv_moved_mul hbox hcover C.isFramedCurve.isCurve.2.2.2.2.1 C.contMDiffOn
    (fun z hz => C.norm_function_lt hz) hz c).trans (by rw [C.mfderiv_function_mul])

/-- The vectors modulo tangent vectors of the surface. -/
theorem graphQuotient_normalDeriv (a b : ℂ) : let j := fieldJet C.field C.function z
    graphQuotient α J E C.curve C.frame C.field C.function z
      (normalDeriv α J E C.curve C.frame C.field z (C.function z) (a, b)) =
        b - (a.re • j.2.1 + a.im • j.2.2) := by
  simp only [graphQuotient, ContinuousLinearMap.comp_apply]
  rw [(C.isInvertible_normalDeriv hz).inverse_apply_self]
  exact congrArg (b - ·) (C.mfderiv_function_mul a)

end EmbeddedContact.NormalGraph

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (p : ℝ × Y)

theorem components_tangentVector (q : ℍ[ℝ]) : components he p.2 (tangentVector e p q) = q := by
  have h : (tangentVector e p q).2 =
      (he.toBasisAt (mem_univ p.2)).equivFun.symm ![q.imI, q.imJ, q.imK] := by
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
    simp only [he.toBasisAt_coe]
    rfl
  have h' := congrArg (he.toBasisAt (mem_univ p.2)).equivFun h
  rw [LinearEquiv.apply_symm_apply] at h'
  refine (congrArg (fun c => ((tangentVector e p q).1 : ℍ[ℝ]) + imQ c) h').trans ?_
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, tangentVector]

theorem tangentVector_components (w : ℝ × Space) :
    tangentVector e p (components he p.2 w) = w := by
  have h := (he.toBasisAt (mem_univ p.2)).sum_equivFun w.2
  rw [Fin.sum_univ_three] at h
  simp only [he.toBasisAt_coe] at h
  refine Prod.ext (by simp [tangentVector, components, imQ_re]) (Eq.trans ?_ h)
  simp only [tangentVector, components, Quaternion.imI_add, Quaternion.imI_coe, imQ_imI,
    Quaternion.imJ_add, Quaternion.imJ_coe, imQ_imJ, Quaternion.imK_add, Quaternion.imK_coe,
    imQ_imK, zero_add]
  rfl

end SeibergWitten.VortexSurface
