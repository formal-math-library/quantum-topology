/-
A surface of finite type with a primitive diagram: the open half-plane without a point and the
circle about that point.
-/
import Canon.Lemmas.Skein.ThreadedDiagramExamples
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.FiniteType

/-!
# A primitive diagram on a surface of finite type

The open half-plane without the point `(2, 0)` is an open subset of the half-plane which does
not meet the boundary.  The logarithm of the first coordinate identifies it with the plane
without a point, so it is a sphere without two points, an open annulus: a surface of finite
type.  The round circle about the removed point is a smooth simple closed curve of this surface
that bounds no smooth disc, the core of the annulus, and so a primitive diagram with one curve.

## Main definitions and results

* `Surface.IsOfType.isFiniteType`: a closed orientable surface with finitely many points removed
  is of finite type.
* `Skein.SurfaceDiagram.OpenPuncturedPlane.surface`: the open half-plane without `(2, 0)`.
* `Skein.SurfaceDiagram.OpenPuncturedPlane.isOfType_surface`, `isFiniteType_surface`: it is a
  sphere without two points, a surface of finite type.
* `Skein.ThreadedDiagram.exists_openPuncturedPlane_core`: the circle about the removed point,
  with any integer, is a diagram.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

/-- A closed orientable surface with finitely many points removed is a surface of finite
type. -/
theorem IsOfType.isFiniteType {X : Type*} [TopologicalSpace X] {g p : ℕ}
    (h : IsOfType X g 0 p) : IsFiniteType X := by
  have : ConnectedSpace X := h.connectedSpace
  refine ⟨Finite.of_subsingleton, fun x => ⟨g, p, ?_⟩⟩
  have hx : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  exact h.of_homeomorph ((Homeomorph.setCongr hx).trans (Homeomorph.Set.univ _)).symm

end Surface

namespace Skein.SurfaceDiagram

namespace OpenPuncturedPlane

/-- The open half-plane without the point `(2, 0)`: an open subset of the half-plane that does
not meet its boundary, a surface without boundary which is an open annulus. -/
def surface : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{z | 0 < z.1 0 ∧ z ≠ PuncturedPlane.centre}, by
    have := PuncturedPlane.t2Space_halfSpace
    refine IsOpen.inter ?_ isOpen_ne
    have h0 : Continuous fun z : EuclideanHalfSpace 2 => z.1 0 :=
      (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    exact isOpen_lt continuous_const h0⟩

/-- The open half-plane without a point is a Hausdorff space. -/
instance : T2Space surface :=
  haveI := PuncturedPlane.t2Space_halfSpace
  inferInstance

/-- The circle about the removed point lies in the open half-plane without that point. -/
theorem circle_subset_surface : Circle.circle 0 ⊆ (surface : Set (EuclideanHalfSpace 2)) := by
  intro z hz
  refine ⟨lt_of_lt_of_le one_pos (Circle.one_le_of_mem_circle hz), ?_⟩
  rintro rfl
  have h := Circle.mem_circle_iff.1 hz
  simp [PuncturedPlane.centre] at h

/-- No point of the open half-plane without `(2, 0)` has the coordinates `(2, 0)`. -/
theorem apply_one_ne_zero (x : surface) (h : x.1.1 0 = 2) : x.1.1 1 ≠ 0 := by
  intro h1
  apply x.2.2
  apply Subtype.ext
  ext i
  fin_cases i
  · simpa [PuncturedPlane.centre] using h
  · simpa [PuncturedPlane.centre] using h1

/-- The point `(log 2, 0)` of the plane, the image of the removed point under the logarithm of
the first coordinate. -/
def logCentre : EuclideanSpace ℝ (Fin 2) := !₂[Real.log 2, 0]

open scoped Classical in
/-- The open half-plane without the point `(2, 0)` is homeomorphic to the plane without the
point `(log 2, 0)`, by the logarithm of the first coordinate. -/
def homeomorphPlane :
    surface ≃ₜ {y : EuclideanSpace ℝ (Fin 2) // y ∉ ({logCentre} : Finset _)} where
  toFun z := ⟨!₂[Real.log (z.1.1 0), z.1.1 1], by
    rw [Finset.mem_singleton]
    intro h
    have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp) h) 0
    have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp) h) 1
    simp only [logCentre] at h0 h1
    have h0' : Real.log (z.1.1 0) = Real.log 2 := by simpa using h0
    have h1' : z.1.1 1 = 0 := by simpa using h1
    exact apply_one_ne_zero z (Real.log_injOn_pos z.2.1 (by norm_num : (0 : ℝ) < 2) h0') h1'⟩
  invFun y := ⟨⟨!₂[Real.exp (y.1 0), y.1 1], by simpa using (Real.exp_pos (y.1 0)).le⟩, by
    refine ⟨by simpa using Real.exp_pos (y.1 0), fun h => y.2 ?_⟩
    rw [Finset.mem_singleton]
    have h0 := congrFun (congrArg (fun v : EuclideanHalfSpace 2 => v.1.ofLp) h) 0
    have h1 := congrFun (congrArg (fun v : EuclideanHalfSpace 2 => v.1.ofLp) h) 1
    have h0' : Real.exp (y.1 0) = 2 := by simpa [PuncturedPlane.centre] using h0
    have h1' : y.1 1 = 0 := by simpa [PuncturedPlane.centre] using h1
    ext i
    fin_cases i
    · have h2 : y.1 0 = Real.log 2 := by rw [← h0', Real.log_exp]
      simpa [logCentre] using h2
    · simpa [logCentre] using h1'⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i
    · simpa using Real.exp_log z.2.1
    · simp
  right_inv y := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h0 : Continuous fun z : surface => z.1.1 0 :=
      (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp continuous_subtype_val))
    have h1 : Continuous fun z : surface => z.1.1 1 :=
      (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp continuous_subtype_val))
    fin_cases i
    · exact h0.log fun z => z.2.1.ne'
    · exact h1
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h0 : Continuous fun y : {y : EuclideanSpace ℝ (Fin 2) // y ∉ ({logCentre} : Finset _)} =>
        y.1 0 :=
      (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    have h1 : Continuous fun y : {y : EuclideanSpace ℝ (Fin 2) // y ∉ ({logCentre} : Finset _)} =>
        y.1 1 :=
      (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    fin_cases i
    · exact Real.continuous_exp.comp h0
    · exact h1

/-- The open half-plane without a point is a surface of genus zero with two punctures and no
boundary circle: a sphere without two points. -/
theorem isOfType_surface : Surface.IsOfType surface 0 0 2 := by
  classical
  have h := Surface.isOfType_plane.compl_finset {logCentre}
  rw [Finset.card_singleton] at h
  exact h.of_homeomorph homeomorphPlane.symm

/-- The open half-plane without a point is a surface of finite type. -/
theorem isFiniteType_surface : Surface.IsFiniteType surface :=
  isOfType_surface.isFiniteType

end OpenPuncturedPlane

end Skein.SurfaceDiagram

namespace Skein.ThreadedDiagram

open Skein.SurfaceDiagram

/-- On the open half-plane without the point `(2, 0)`, a surface of finite type, the circle about
the removed point with any integer is a diagram with one curve. -/
theorem exists_openPuncturedPlane_core (k : ℕ) :
    ∃ w : ThreadedDiagram OpenPuncturedPlane.surface, w.n = 1 ∧
      w.curves.carrier = Subtype.val ⁻¹' Circle.circle 0 ∧ ∀ i, w.colour i = k :=
  exists_of_curve
    (Surface.isSmoothSimpleClosedCurve_preimage_circle OpenPuncturedPlane.circle_subset_surface)
    (Surface.not_boundsSmoothDisk_preimage_circle OpenPuncturedPlane.circle_subset_surface
      OpenPuncturedPlane.apply_one_ne_zero) k

end Skein.ThreadedDiagram
