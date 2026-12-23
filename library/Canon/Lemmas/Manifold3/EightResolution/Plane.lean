/-
The complex plane `ℂ²` as a four-manifold modelled on the half-space.
-/
import Canon.Lemmas.Manifold.HalfSpaceEmbedding
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Pullback
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The chart space of the resolution

The four-manifolds glued from copies of `ℂ²` that are used for the example of an integral
homology sphere with Rokhlin invariant one are modelled on the half-space `ℝ⁴₊`, as bordisms are.
A copy of `ℂ²` is the type `Manifold3.EightResolution.Plane`: its one chart is the coordinate
map `(a, b) ↦ (Re a, Im a, Re b, Im b)` followed by the embedding of `ℝ⁴` as the open half-space.

## Main definitions and results

* `Manifold3.EightResolution.Plane`, with `Plane.coe` and `Plane.mk`: `ℂ²` with this atlas.
* `Manifold3.EightResolution.Plane.contMDiff_coe`, `Plane.contMDiff_mk`: both maps are smooth.
* `Manifold3.EightResolution.Plane.orientation`: the orientation of the complex coordinates.
* `Manifold3.EightResolution.Plane.preservesAt_of_det_pos`: a map of `ℂ²` with positive real
  Jacobian preserves it.
-/

open Module Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- The real coordinates `(Re a, Im a, Re b, Im b)` of a point `(a, b)` of `ℂ²`. -/
def coordinates : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1.re, p.1.im, p.2.re, p.2.im]
      invFun := fun v => (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }

/-- The coordinates of a point of `ℂ²`. -/
theorem coordinates_apply (p : ℂ × ℂ) : coordinates p = !₂[p.1.re, p.1.im, p.2.re, p.2.im] := rfl

/-- The complex plane `ℂ²`, to be charted on the half-space of dimension four. -/
def Plane : Type := ℂ × ℂ

namespace Plane

/-- The pair of complex coordinates of a point. -/
def coe : Plane ≃ ℂ × ℂ := Equiv.refl _

/-- The point with given complex coordinates. -/
def mk : ℂ × ℂ → Plane := coe.symm

instance : TopologicalSpace Plane := inferInstanceAs (TopologicalSpace (ℂ × ℂ))

instance : T2Space Plane := inferInstanceAs (T2Space (ℂ × ℂ))

instance : SecondCountableTopology Plane := inferInstanceAs (SecondCountableTopology (ℂ × ℂ))

instance : PathConnectedSpace Plane := inferInstanceAs (PathConnectedSpace (ℂ × ℂ))

instance : LocallyCompactSpace Plane := inferInstanceAs (LocallyCompactSpace (ℂ × ℂ))

instance : Nonempty Plane := ⟨mk 0⟩

/-- The coordinate map is continuous. -/
theorem continuous_coe : Continuous (coe : Plane → ℂ × ℂ) := continuous_id

/-- The map from coordinates to points is continuous. -/
theorem continuous_mk : Continuous mk := continuous_id

/-- The coordinates of the point with given coordinates. -/
@[simp]
theorem coe_mk (p : ℂ × ℂ) : coe (mk p) = p := rfl

/-- The point with the coordinates of a point. -/
@[simp]
theorem mk_coe (x : Plane) : mk (coe x) = x := rfl

/-- The chart of the plane: the real coordinates, followed by the open half-space embedding. -/
def chart : OpenPartialHomeomorph Plane (EuclideanHalfSpace 4) :=
  ((Homeomorph.mk coe continuous_coe continuous_mk).trans
    coordinates.toHomeomorph).toOpenPartialHomeomorph.trans (EuclideanHalfSpace.expChart 4)

/-- The chart is defined everywhere. -/
theorem chart_source : chart.source = univ := by
  simp [chart]

/-- The atlas of the plane has the one chart. -/
instance : ChartedSpace (EuclideanHalfSpace 4) Plane :=
  chart.singletonChartedSpace chart_source

/-- The plane is a smooth manifold. -/
instance : IsManifold (𝓡∂ 4) ∞ Plane :=
  chart.isManifold_singleton chart_source (I := 𝓡∂ 4)

/-- The chart at every point is the one chart. -/
theorem chartAt_eq (x : Plane) : chartAt (EuclideanHalfSpace 4) x = chart := rfl

/-- The extended chart in real coordinates. -/
theorem extChartAt_apply (x y : Plane) :
    extChartAt (𝓡∂ 4) x y = (EuclideanHalfSpace.expChart 4 (coordinates (coe y))).1 := rfl

/-- Every point of the plane is an interior point. -/
theorem isInteriorPoint (x : Plane) : (𝓡∂ 4).IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff, extChartAt, OpenPartialHomeomorph.extend]
  simp only [PartialEquiv.trans_target, chartAt_eq]
  rw [mem_interior_iff_mem_nhds]
  have h : (𝓡∂ 4) (chart x) ∈ interior (range (𝓡∂ 4)) :=
    EuclideanHalfSpace.expChart_mem_interior 4 (coordinates (coe x))
  refine Filter.inter_mem ?_ ?_
  · have h1 : (𝓡∂ 4).target = range (𝓡∂ 4) := (𝓡∂ 4).target_eq
    rw [h1]
    exact mem_interior_iff_mem_nhds.1 h
  · refine (𝓡∂ 4).continuous_symm.continuousAt.preimage_mem_nhds ?_
    change chart.target ∈ 𝓝 ((𝓡∂ 4).symm ((𝓡∂ 4) (chart x)))
    rw [(𝓡∂ 4).left_inv]
    exact chart.open_target.mem_nhds (chart.map_source (chart_source ▸ mem_univ x))

/-- The plane has no boundary. -/
theorem boundary_eq : (𝓡∂ 4).boundary Plane = ∅ :=
  eq_empty_of_forall_notMem fun x hx =>
    Set.disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4)) (isInteriorPoint x)
      hx

/-- The coordinate map is smooth. -/
theorem contMDiff_coe : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (coe : Plane → ℂ × ℂ) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_coe.continuousAt, ?_⟩
  have h : ∀ z ∈ range (𝓡∂ 4), (extChartAt 𝓘(ℝ, ℂ × ℂ) (coe x) ∘ coe ∘
      (extChartAt (𝓡∂ 4) x).symm) z =
      coordinates.symm ((EuclideanHalfSpace.expChart 4).symm ((𝓡∂ 4).symm z)) := fun z _ => rfl
  have h1 : ContDiffWithinAt ℝ ∞
      ((𝓡 4) ∘ (EuclideanHalfSpace.expChart 4).symm ∘ (𝓡∂ 4).symm) (range (𝓡∂ 4))
      (extChartAt (𝓡∂ 4) x x) := by
    have h2 := EuclideanHalfSpace.contDiffOn_expChart_symm 4 ∞
    have hx : (𝓡∂ 4) (chart x) ∈ interior (range (𝓡∂ 4)) :=
      EuclideanHalfSpace.expChart_mem_interior 4 (coordinates (coe x))
    have hmem : (𝓡∂ 4).symm ((𝓡∂ 4) (chart x)) ∈ (EuclideanHalfSpace.expChart 4).target := by
      rw [(𝓡∂ 4).left_inv]
      exact (EuclideanHalfSpace.expChart 4).map_source (mem_univ _)
    refine (h2 ((𝓡∂ 4) (chart x)) ⟨hmem, interior_subset hx⟩).mono_of_mem_nhdsWithin ?_
    exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
      ((𝓡∂ 4).continuous_symm.continuousAt.preimage_mem_nhds
        ((EuclideanHalfSpace.expChart 4).open_target.mem_nhds hmem))) self_mem_nhdsWithin
  refine ((coordinates.symm.contDiff.contDiffAt.comp_contDiffWithinAt _ h1)).congr h ?_
  exact h _ (mem_range_self _)

/-- The map from coordinates to points is smooth. -/
theorem contMDiff_mk : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ mk := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_mk.continuousAt, ?_⟩
  have h1 : ContDiff ℝ ∞ ((𝓡∂ 4) ∘ EuclideanHalfSpace.expChart 4 ∘ (𝓡 4).symm) :=
    contDiffOn_univ.1 (by
      have := EuclideanHalfSpace.contDiffOn_expChart 4 ∞
      simpa using this)
  simp only [modelWithCornersSelf_coe, range_id]
  exact (h1.comp coordinates.contDiff).contDiffAt.contDiffWithinAt

/-- The coordinate map is a local diffeomorphism: a diffeomorphism onto `ℂ²`. -/
def diffeomorph : Plane ≃ₘ^∞⟮𝓡∂ 4, 𝓘(ℝ, ℂ × ℂ)⟯ ℂ × ℂ where
  toEquiv := coe
  contMDiff_toFun := contMDiff_coe
  contMDiff_invFun := contMDiff_mk

/-- A map into the plane is smooth at a point when its coordinates are. -/
theorem contMDiffAt_of_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → Plane} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞ (fun y => coe (f y)) x) : ContMDiffAt I (𝓡∂ 4) ∞ f x :=
  (contMDiff_mk.contMDiffAt).comp x hf

/-- A map of the plane given in coordinates is smooth where the coordinate map is. -/
theorem contMDiffAt_of_contDiffAt {f : ℂ × ℂ → ℂ × ℂ} {x : Plane}
    (hf : ContDiffAt ℝ ∞ f (coe x)) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun y => mk (f (coe y))) x :=
  contMDiff_mk.contMDiffAt.comp x (hf.contMDiffAt.comp x contMDiff_coe.contMDiffAt)

/-- The four real dimensions of `ℂ²`. -/
theorem finrank_eq : finrank ℝ (ℂ × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 4)) :=
  coordinates.toLinearEquiv.finrank_eq

/-- The orientation of `ℂ²` in which `1, i` of the first and of the second factor is positive. -/
def standard : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ))) :=
  (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map coordinates.symm.toLinearEquiv).reindex
    (finCongr (by rw [finrank_eq, finrank_euclideanSpace_fin]))).orientation

/-- The complex orientation of the plane. -/
def orientation : Manifold.Orientation (𝓡∂ 4) Plane :=
  (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) standard).comap coe
    (contMDiff_coe.of_le (by simp))
    fun x => (diffeomorph.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- The coordinate map preserves orientation. -/
theorem preserves_coe :
    orientation.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) standard) coe :=
  Manifold.Orientation.preserves_comap _ _ _ _

/-- A map of the plane whose real Jacobian in coordinates has positive determinant at a point
preserves the complex orientation there. -/
theorem preservesAt_of_det_pos {f : ℂ × ℂ → ℂ × ℂ} {x : Plane}
    (hf : ContDiffAt ℝ ∞ f (coe x)) (hdet : 0 < (fderiv ℝ f (coe x)).det) :
    orientation.PreservesAt orientation (fun y => mk (f (coe y))) x := by
  have h1 := Manifold.Orientation.preservesAt_ofModel_of_det_pos standard hdet
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) f (coe x) :=
    (hf.differentiableAt (by simp)).mdifferentiableAt
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := coe) (preserves_coe _) ?_
    ((contMDiff_coe _).mdifferentiableAt (by simp))
    ((contMDiffAt_of_contDiffAt hf).mdifferentiableAt (by simp))
  exact h1.comp (preserves_coe x) hfd ((contMDiff_coe x).mdifferentiableAt (by simp))

end Plane

end EightResolution

end Manifold3
