import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Ring.Periodic

/-!
# Simple closed curves and simple diagrams on a surface

A simple closed curve is given by a parameter `γ : ℝ → F` of period one. A simple diagram is a
finite family of pairwise disjoint simple closed curves, none of which bounds a disc. Its isotopy
class is a multicurve; these index the usual basis of the Kauffman bracket skein module of the
thickened surface.

All notions are stated for a manifold `F` with a model with corners `I`; they are meant for
surfaces.
-/

open scoped Manifold ContDiff

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A simple closed curve in `F`, as a smooth embedding of the circle: a smooth immersion `ℝ → F`
of period `1` which is injective modulo the period. The point set of the curve is its range.

-/
structure SimpleClosedCurve (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H F] where
  /-- The parameter. -/
  toFun : ℝ → F
  /-- The parameter is smooth. -/
  contMDiff_toFun : ContMDiff 𝓘(ℝ, ℝ) I ∞ toFun
  /-- The parameter has period one. -/
  periodic : Function.Periodic toFun 1
  /-- Two parameters with the same image differ by an integer. -/
  injective_mod : ∀ s t, toFun s = toFun t → ∃ n : ℤ, t = s + n
  /-- The velocity vanishes nowhere. -/
  immersion : ∀ t, mfderiv 𝓘(ℝ, ℝ) I toFun t (1 : ℝ) ≠ 0

namespace SimpleClosedCurve

variable {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A simple closed curve is used as the function parametrising it. -/
instance : CoeFun (SimpleClosedCurve I F) fun _ => ℝ → F := ⟨toFun⟩

/-- The set of points on the curve. -/
def range (γ : SimpleClosedCurve I F) : Set F := Set.range γ.toFun

/-- The velocity of the curve at the parameter `t`, as a vector of the model space. -/
noncomputable def velocity (γ : SimpleClosedCurve I F) (t : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) I γ.toFun t (1 : ℝ)

/-- Two curves are transverse: at every common point their velocities span the tangent space. On
a surface this says that they are linearly independent; in higher dimensions it says that the
curves are disjoint.

-/
def IsTransverse (γ δ : SimpleClosedCurve I F) : Prop :=
  ∀ s t, γ s = δ t → Submodule.span ℝ {γ.velocity s, δ.velocity t} = ⊤

end SimpleClosedCurve

end Port
