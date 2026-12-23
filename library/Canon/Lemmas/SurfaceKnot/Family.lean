/-
Families of embedded surfaces in four-space and their projection to three-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Families of surfaces in four-space

The setting for the invariance of state sums of surface-knots: a surface `M` with an atlas of
positively compatible charts, a smooth one-parameter family of embeddings of `M` in `ℝ⁴`, and the
differential data of its projection to `ℝ³`, which forgets the last coordinate.

## Main definitions

* `SurfaceKnot.proj`, `SurfaceKnot.lastCoord`, `SurfaceKnot.lift`: coordinates on `ℝ⁴ = ℝ³ × ℝ`.
* `SurfaceKnot.cross₄`: the vector of the determinant with three given vectors.
* `SurfaceKnot.Atlas`: charts of a surface with positive changes of coordinates.
* `SurfaceKnot.Family`: a smooth family of embeddings.
* `SurfaceKnot.Family.normal`: the normal of the projection, zero where it is no immersion.
-/

noncomputable section

open scoped ContDiff
open Set

namespace SurfaceKnot

/-- The plane, in which the charts of surfaces take their values. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space, the target of the projection. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space, in which the surfaces lie. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The projection of four-space to three-space that forgets the last coordinate. -/
def proj : E4 →L[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : Fin 3 => EuclideanSpace.proj i.castSucc

/-- The last coordinate of a point of four-space. -/
def lastCoord : E4 →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 4)

/-- The point of four-space over `x` at height `h`. -/
def lift (x : E3) (h : ℝ) : E4 := !₂[x 0, x 1, x 2, h]

@[simp] theorem proj_apply (y : E4) (i : Fin 3) : proj y i = y i.castSucc := rfl

@[simp] theorem lastCoord_apply (y : E4) : lastCoord y = y 3 := rfl

@[simp] theorem proj_lift (x : E3) (h : ℝ) : proj (lift x h) = x := by
  ext i; fin_cases i <;> simp [lift]

@[simp] theorem lastCoord_lift (x : E3) (h : ℝ) : lastCoord (lift x h) = h := by simp [lift]

theorem lift_proj_lastCoord (y : E4) : lift (proj y) (lastCoord y) = y := by
  ext i; fin_cases i <;> simp [lift]

/-- A point of four-space is given by its projection and its height. -/
theorem eq_of_proj_lastCoord {y z : E4} (h₁ : proj y = proj z) (h₂ : lastCoord y = lastCoord z) : y = z := by
  rw [← lift_proj_lastCoord y, h₁, h₂, lift_proj_lastCoord]

@[fun_prop]
theorem continuous_lift : Continuous fun p : E3 × ℝ => lift p.1 p.2 := by
  unfold lift
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The last basis vector of four-space. -/
def up : E4 := EuclideanSpace.single 3 1

/-- The cross product in three-space. -/
def cross₃ (a b : E3) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (crossProduct (⇑a) (⇑b))

/-- The vector whose inner product with `y` is the determinant of `a`, `b`, `c`, `y`. -/
def cross₄ (a b c : E4) : E4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm fun i =>
    (Matrix.of ![⇑a, ⇑b, ⇑c, ⇑(EuclideanSpace.single i (1 : ℝ) : E4)]).det

/-- The determinant of three vectors of three-space, taken as rows. -/
def det₃ (a b c : E3) : ℝ := (Matrix.of ![⇑a, ⇑b, ⇑c]).det

/-- Charts of a surface, one around each point, whose changes of coordinates are smooth with
positive Jacobian determinant. -/
structure Atlas (M : Type*) [TopologicalSpace M] where
  /-- The chart around a point. -/
  chart : M → OpenPartialHomeomorph M E2
  /-- A point lies in its chart. -/
  mem_source : ∀ a, a ∈ (chart a).source
  /-- The changes of coordinates are smooth. -/
  smooth_change : ∀ a b, ContDiffOn ℝ ∞ (chart b ∘ (chart a).symm)
    ((chart a).target ∩ (chart a).symm ⁻¹' (chart b).source)
  /-- The changes of coordinates preserve the orientation. -/
  det_change_pos : ∀ a b, ∀ x ∈ (chart a).target ∩ (chart a).symm ⁻¹' (chart b).source,
    0 < (fderiv ℝ (chart b ∘ (chart a).symm) x).det

variable {M : Type*} [TopologicalSpace M]

/-- The coordinate tangent vectors of a map of a surface into four-space, in the chart around the
point. -/
def Atlas.tangent (A : Atlas M) (f : M → E4) (a : M) (i : Fin 2) : E4 :=
  fderiv ℝ (f ∘ (A.chart a).symm) (A.chart a a) (EuclideanSpace.single i 1)

/-- A family of embeddings of a surface in four-space, smooth in the time and the point together.
-/
structure Family (A : Atlas M) where
  /-- The embedding at a time. -/
  toFun : ℝ → M → E4
  /-- The family is continuous. -/
  continuous_uncurry : Continuous fun p : ℝ × M => toFun p.1 p.2
  /-- Each member is injective. -/
  injective : ∀ t, Function.Injective (toFun t)
  /-- The family is smooth in the charts. -/
  contDiffOn : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × E2 => toFun p.1 ((A.chart a).symm p.2))
    (univ ×ˢ (A.chart a).target)
  /-- Each member is an immersion. -/
  immersion : ∀ t a, LinearIndependent ℝ (A.tangent (toFun t) a)

namespace Family

variable {A : Atlas M} (e : Family A)

/-- The surface at a time, as a subset of four-space. -/
def surface (t : ℝ) : Set E4 := range (e.toFun t)

/-- The projection of a point of the surface. -/
def shadow (t : ℝ) (a : M) : E3 := proj (e.toFun t a)

/-- The height of a point of the surface. -/
def level (t : ℝ) (a : M) : ℝ := lastCoord (e.toFun t a)

/-- The projected coordinate tangent vectors at a point. -/
def shadowTangent (t : ℝ) (a : M) (i : Fin 2) : E3 := proj (A.tangent (e.toFun t) a i)

/-- The normal of the projected surface at a point, positive for the orientation of the surface
and of three-space; it is zero where the projection is no immersion. -/
def normal (t : ℝ) (a : M) : E3 := cross₃ (e.shadowTangent t a 0) (e.shadowTangent t a 1)

/-- The points of the surface over the same point of three-space and higher. -/
def above (t : ℝ) (a : M) : Set M :=
  {d | e.shadow t d = e.shadow t a ∧ e.level t a < e.level t d}

theorem continuous_toFun (t : ℝ) : Continuous (e.toFun t) :=
  e.continuous_uncurry.comp (continuous_const.prodMk continuous_id)

theorem continuous_shadow : Continuous fun p : ℝ × M => e.shadow p.1 p.2 :=
  proj.continuous.comp e.continuous_uncurry

theorem continuous_level : Continuous fun p : ℝ × M => e.level p.1 p.2 :=
  lastCoord.continuous.comp e.continuous_uncurry

/-- Points with the same projection and height are equal. -/
theorem eq_of_shadow_level {t : ℝ} {a b : M} (h₁ : e.shadow t a = e.shadow t b)
    (h₂ : e.level t a = e.level t b) : a = b :=
  e.injective t (eq_of_proj_lastCoord h₁ h₂)

/-- Different points over one point of three-space have different heights. -/
theorem level_ne {t : ℝ} {a b : M} (h : a ≠ b) (h₁ : e.shadow t a = e.shadow t b) :
    e.level t a ≠ e.level t b :=
  fun h₂ => h (e.eq_of_shadow_level h₁ h₂)

end Family

end SurfaceKnot
