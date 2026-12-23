/-
Plane charts of a surface: coordinates, the chart onto the plane, and the fibre chart of the
thickened surface.
-/
import Canon.Lemmas.Skein.FiniteGeneration.CutSystem
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Skein.WideStrip.Basic

/-!
# Plane charts and fibre charts

A plane chart `ε : ℝ × ℝ → F` of a surface (`Skein.IsPlaneChart`) is an open embedding of the
plane.  This file gives its coordinates `Skein.planeCoord ε : F → ℝ × ℝ`, smooth on the image of
`ε`, the chart of `F` onto the plane which they define, and the fibre chart of the thickened
surface `F × ℝ` over it, in the sense of `Skein.Fibred.IsFibreChart`.  If the plane chart reverses
the orientation of the surface, the fibre chart lies over the chart with the first coordinate
reversed; the second coordinate is that of the plane chart in both cases.

## Main definitions

* `Skein.planeCoord ε`: the coordinates of a plane chart.
* `Skein.IsPlaneChart.toChart`: the chart of the surface onto the plane.

## Main results

* `Skein.IsPlaneChart.contMDiffAt_planeCoord`: the coordinates are smooth on the image.
* `Skein.IsPlaneChart.exists_isFibreChart`: the fibre chart of the thickened surface over a plane
  chart, or over its mirror image.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The coordinates of a plane chart `ε`: the point of the plane which `ε` sends to a given point
of its image.  (Outside the image the value is not used.) -/
def planeCoord (ε : ℝ × ℝ → F) : F → ℝ × ℝ :=
  invFunOn ε univ

namespace IsPlaneChart

variable {ε : ℝ × ℝ → F}

/-- A plane chart is injective. -/
theorem injective (h : IsPlaneChart I ε) : Injective ε :=
  h.1

/-- A plane chart is smooth. -/
theorem contMDiff (h : IsPlaneChart I ε) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ε :=
  h.2.contMDiff

/-- A plane chart is an open embedding. -/
theorem isOpenEmbedding (h : IsPlaneChart I ε) : Topology.IsOpenEmbedding ε :=
  h.2.isLocalHomeomorph.isOpenEmbedding_of_injective h.1

/-- The image of a plane chart is open. -/
theorem isOpen_range (h : IsPlaneChart I ε) : IsOpen (range ε) :=
  h.isOpenEmbedding.isOpen_range

/-- The points of the image of a plane chart are interior points of the surface. -/
theorem isInteriorPoint (h : IsPlaneChart I ε) (q : ℝ × ℝ) : I.IsInteriorPoint (ε q) :=
  ((h.2 q).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint

/-- The coordinates of the image of a point of the plane are this point. -/
theorem planeCoord_apply (h : IsPlaneChart I ε) (q : ℝ × ℝ) : planeCoord ε (ε q) = q :=
  h.1.injOn.leftInvOn_invFunOn (mem_univ q)

/-- A point of the image of a plane chart is the image of its coordinates. -/
theorem apply_planeCoord (h : IsPlaneChart I ε) {x : F} (hx : x ∈ range ε) :
    ε (planeCoord ε x) = x := by
  obtain ⟨q, rfl⟩ := hx
  rw [h.planeCoord_apply]

/-- The coordinates of a plane chart are smooth at the points of its image. -/
theorem contMDiffAt_planeCoord (h : IsPlaneChart I ε) {x : F} (hx : x ∈ range ε) :
    ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (planeCoord ε) x := by
  obtain ⟨q, rfl⟩ := hx
  exact contMDiffAt_invFunOn isOpen_univ h.1.injOn (mem_univ q) (h.2 q)

/-- The coordinates of a plane chart are continuous on its image. -/
theorem continuousOn_planeCoord (h : IsPlaneChart I ε) : ContinuousOn (planeCoord ε) (range ε) :=
  fun _ hx => (h.contMDiffAt_planeCoord hx).continuousAt.continuousWithinAt

/-- The chart of the surface onto the plane defined by a plane chart: its domain is the image of
the plane chart, and it sends a point to its coordinates. -/
def toChart (h : IsPlaneChart I ε) : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) where
  toFun x := !₂[(planeCoord ε x).1, (planeCoord ε x).2]
  invFun v := ε (v 0, v 1)
  source := range ε
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_range_self _
  left_inv' := by
    rintro _ ⟨q, rfl⟩
    rw [h.planeCoord_apply]
    simp
  right_inv' v _ := by
    rw [h.planeCoord_apply]
    ext i
    fin_cases i <;> simp
  open_source := h.isOpen_range
  open_target := isOpen_univ
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun x => (planeCoord ε x).1) (range ε) :=
      continuous_fst.comp_continuousOn h.continuousOn_planeCoord
    have h2 : ContinuousOn (fun x => (planeCoord ε x).2) (range ε) :=
      continuous_snd.comp_continuousOn h.continuousOn_planeCoord
    have h3 : ContinuousOn (fun x => ![(planeCoord ε x).1, (planeCoord ε x).2]) (range ε) := by
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact h1
      · exact h2
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn h3
  continuousOn_invFun :=
    (h.contMDiff.continuous.comp (by fun_prop)).continuousOn

/-- The chart defined by a plane chart sends a point to its coordinates. -/
theorem toChart_apply (h : IsPlaneChart I ε) (x : F) :
    h.toChart x = !₂[(planeCoord ε x).1, (planeCoord ε x).2] :=
  rfl

/-- The chart defined by a plane chart is onto the plane. -/
theorem toChart_target (h : IsPlaneChart I ε) : h.toChart.target = univ :=
  rfl

/-- The chart defined by a plane chart is smooth on its domain. -/
theorem contMDiffOn_toChart (h : IsPlaneChart I ε) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ h.toChart (range ε) := by
  intro x hx
  have h0 := h.contMDiffAt_planeCoord hx
  have hL : ContDiff ℝ ∞ fun q : ℝ × ℝ => (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) := by
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ![q.1, q.2] := by
      refine contDiff_pi.2 fun i => ?_
      fin_cases i
      · exact contDiff_fst
      · exact contDiff_snd
    exact (PiLp.contDiff_toLp (p := 2)).comp h3
  exact (hL.contMDiff.contMDiffAt.comp x h0).contMDiffWithinAt

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- **The fibre chart over a plane chart.**  Let `ε` be a plane chart of the oriented surface
`F`.  There are a chart `e` of `F` onto the plane, with the image of `ε` as its domain, and a
fibre chart `ψ` of the thickened surface `F × ℝ` over it, with `ψ (x, y, z) = (e⁻¹ (x, y), z)`.
The second coordinate of `e` is the second coordinate of the plane chart; the first coordinate
of `e` is the first coordinate of the plane chart, or its negative, according as the plane chart
preserves or reverses the orientation. -/
theorem exists_isFibreChart (h : IsPlaneChart I ε) (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → F × ℝ),
      Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ ∧ e.source = range ε ∧
        (∀ q, ψ q = (e.symm !₂[q 0, q 1], q 2)) ∧ (∀ x, e x 1 = (planeCoord ε x).2) ∧
        ((∀ x, e x 0 = (planeCoord ε x).1) ∨ ∀ x, e x 0 = -(planeCoord ε x).1) := by
  have hesymm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ h.toChart.symm := by
    have h3 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.prodMk
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    exact h.contMDiff.comp h3.contMDiff
  have hint : ∀ y ∈ h.toChart.source, I.IsInteriorPoint y := by
    rintro _ ⟨q, rfl⟩
    exact h.isInteriorPoint q
  rcases Fibred.isFibreChart_fst_or_isFibreChart_mirror hE o h.toChart_target
    h.contMDiffOn_toChart hesymm hint with h0 | h0
  · exact ⟨_, _, h0, rfl, fun q => rfl, fun x => by simp [h.toChart_apply],
      Or.inl fun x => by simp [h.toChart_apply]⟩
  · refine ⟨_, _, h0, rfl, fun q => ?_, fun x => ?_, Or.inr fun x => ?_⟩
    · change (h.toChart.symm !₂[(crossingMirror q) 0, (crossingMirror q) 1], (crossingMirror q) 2)
        = (h.toChart.symm (Fibred.planeMirror.symm !₂[q 0, q 1]), q 2)
      rw [crossingMirror_apply, Fibred.planeMirror_symm_apply]
      simp
    · change Fibred.planeMirror (h.toChart x) 1 = _
      rw [h.toChart_apply]
      simp [Fibred.planeMirror]
    · change Fibred.planeMirror (h.toChart x) 0 = _
      rw [h.toChart_apply]
      simp [Fibred.planeMirror]

end IsPlaneChart

end Skein
