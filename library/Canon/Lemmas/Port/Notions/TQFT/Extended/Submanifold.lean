import Canon.Lemmas.Port.Notions.TQFT.Extended.SubmanifoldChart
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Smooth submanifolds of normed spaces and signs on their tangent frames

The calculus of charts and tangent frames of submanifolds, and submanifolds with signs on their
tangent frames.

A signed submanifold carries a sign in a type `ε` with an involutive negation on each tangent
frame, locally constant and changed by the negation under changes of frame of negative
determinant. For `ε = ℤˣ` these are oriented submanifolds, for a one-point `ε` submanifolds
without further structure.

## Main definitions

* `SignedSubmanifold ε d V`: submanifolds with signs on their tangent frames.
* `SignedSubmanifold.map`: the image under a smooth map with a smooth left inverse.
-/

open Set Filter Topology Module
open scoped ContDiff Matrix

namespace Port

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {d : ℕ} {S T : Set V}

/-- The family of linear combinations of `v` by the rows of the matrix `A`. -/
def frameComb (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → V) : Fin d → V :=
  fun i ↦ ∑ j, A i j • v j

namespace SubmanifoldChart

variable (c : SubmanifoldChart d S) {p : V}

theorem differentiableAt_param {x : Fin d → ℝ} (hx : x ∈ c.domain) :
    DifferentiableAt ℝ c.param x :=
  ((c.contDiffOn_param.differentiableOn (by simp)) x hx).differentiableAt
    (c.isOpen_domain.mem_nhds hx)

theorem differentiableAt_coord (hp : p ∈ c.source) : DifferentiableAt ℝ c.coord p :=
  ((c.contDiffOn_coord.differentiableOn (by simp)) p hp).differentiableAt
    (c.isOpen_source.mem_nhds hp)

theorem fderiv_coord_param {x : Fin d → ℝ} (hx : x ∈ c.domain) (a : Fin d → ℝ) :
    fderiv ℝ c.coord (c.param x) (fderiv ℝ c.param x a) = a := by
  have h : HasFDerivAt (c.coord ∘ c.param)
      ((fderiv ℝ c.coord (c.param x)).comp (fderiv ℝ c.param x)) x :=
    (c.differentiableAt_coord (c.param_mem x hx).2).hasFDerivAt.comp x
      (c.differentiableAt_param hx).hasFDerivAt
  have h' : HasFDerivAt (c.coord ∘ c.param) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (eventuallyEq_of_mem (c.isOpen_domain.mem_nhds hx) c.coord_param)
  exact DFunLike.congr_fun (h.unique h') a

/-- The tangent frame at a point of `S` given by the coordinate directions of a chart. -/
noncomputable def frame (p : V) : Fin d → V :=
  fun j ↦ fderiv ℝ c.param (c.coord p) (Pi.single j 1)

/-- The matrix writing `w` in the frame of a chart. -/
noncomputable def coordMatrix (p : V) (w : Fin d → V) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ c.coord p (w i) j

end SubmanifoldChart

variable {ε : Type*} [InvolutiveNeg ε]

namespace SignedSubmanifold

variable {U U' : Set V} {p : V} {v : Fin d → V} {a b : ε}

variable (G : Retractable V V')

theorem Retractable.hasFDerivAt {x : V} (hx : x ∈ G.source) :
    HasFDerivAt G.toFun (fderiv ℝ G.toFun x) x :=
  (((G.contDiffOn_toFun.differentiableOn (by simp)) x hx).differentiableAt
    (G.isOpen_source.mem_nhds hx)).hasFDerivAt

/-- The chart of the image given by a chart of a set. -/
noncomputable def Retractable.chart (hS : S ⊆ G.source) (c : SubmanifoldChart d S) :
    SubmanifoldChart d (G.toFun '' S) where
  domain := c.domain
  source := G.target ∩ G.invFun ⁻¹' c.source
  param := G.toFun ∘ c.param
  coord := c.coord ∘ G.invFun
  isOpen_domain := c.isOpen_domain
  isOpen_source := G.contDiffOn_invFun.continuousOn.isOpen_inter_preimage G.isOpen_target
    c.isOpen_source
  contDiffOn_param := G.contDiffOn_toFun.comp c.contDiffOn_param
    fun x hx ↦ hS (c.param_mem x hx).1
  contDiffOn_coord := c.contDiffOn_coord.comp (G.contDiffOn_invFun.mono inter_subset_left)
    fun _ hq ↦ hq.2
  param_mem x hx := by
    refine ⟨mem_image_of_mem _ (c.param_mem x hx).1, G.map_source _ (hS (c.param_mem x hx).1), ?_⟩
    simp [G.left_inv _ (hS (c.param_mem x hx).1), (c.param_mem x hx).2]
  coord_mem q hq := c.coord_mem _ hq.2
  coord_param x hx := by
    simp [G.left_inv _ (hS (c.param_mem x hx).1), c.coord_param x hx]
  param_coord := by
    rintro _ ⟨⟨p, hp, rfl⟩, -, hq⟩
    simp only [mem_preimage, G.left_inv p (hS hp)] at hq
    simp [G.left_inv p (hS hp), c.param_coord p ⟨hp, hq⟩]

end SignedSubmanifold

end Port
