/-
Coordinates on the tetrahedra of a quasi-regular triangulation by a numbering of the vertices.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.Sides
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Coordinates of a tetrahedron by a numbering of its vertices

A numbering `π` of the vertices of a tetrahedron reads the last three barycentric coordinates as
a chart of the tetrahedron by `ℝ³`. A change of numbering, like every change of barycentric
coordinates by a matrix whose columns add up to one, is affine in these charts, and its linear
part is a three by three matrix read off from the four by four one.

## Main definitions

* `SpineCalculus.positionCoords`, `SpineCalculus.tetCoords`, `SpineCalculus.tetPoint`.
* `SpineCalculus.reducedMatrix`, `SpineCalculus.affineChange`.

## Main results

* `SpineCalculus.positionCoords_affineChange`.
* `SpineCalculus.continuousOn_tetPoint`, `SpineCalculus.injOn_tetPoint`.
* `SpineCalculus.hasLocalSign_affineChange`: the sign is multiplied by the determinant.
-/

open TuraevViro Module
open scoped Manifold

noncomputable section

namespace SpineCalculus

/-- The barycentric coordinates, by position, of a point of `ℝ³`. -/
def positionCoords (y : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  Fin.cons (1 - ∑ i, y i) fun i => y i

/-- The coordinate at a later position. -/
@[simp] theorem positionCoords_succ (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    positionCoords y i.succ = y i :=
  Fin.cons_succ ..

/-- The barycentric coordinates add up to one. -/
theorem sum_positionCoords (y : EuclideanSpace ℝ (Fin 3)) : ∑ l, positionCoords y l = 1 := by
  simp [Fin.sum_univ_succ, positionCoords]

/-- The barycentric coordinates are continuous. -/
theorem continuous_positionCoords : Continuous positionCoords := by
  refine continuous_pi fun l => ?_
  cases l using Fin.cases <;>
    simp only [positionCoords, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

/-- The barycentric coordinates are affine. -/
theorem positionCoords_combo {a b : ℝ} (h : a + b = 1) (y y' : EuclideanSpace ℝ (Fin 3))
    (l : Fin 4) :
    positionCoords (a • y + b • y') l = a * positionCoords y l + b * positionCoords y' l := by
  cases l using Fin.cases with
  | zero =>
    simp [positionCoords, Fin.sum_univ_three]
    linear_combination -h
  | succ i => simp

/-- Barycentric coordinates determine the point. -/
theorem positionCoords_injective : Function.Injective positionCoords := fun y y' h => by
  ext i
  simpa using congrFun h i.succ

/-- The barycentric coordinates of the vertices under the numbering `π`. -/
def tetCoords (π : Equiv.Perm (Fin 4)) (y : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  positionCoords y ∘ π.symm

/-- The barycentre in the coordinates of any numbering. -/
def barycentre : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun _ => 1 / 4

/-- All coordinates of the barycentre are a quarter. -/
@[simp] theorem positionCoords_barycentre (l : Fin 4) : positionCoords barycentre l = 1 / 4 := by
  cases l using Fin.cases <;> norm_num [positionCoords, barycentre]

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- The point of the tetrahedron `t` with the given coordinates under the numbering `π`; outside
the tetrahedron a vertex. -/
def tetPoint (hT : T.IsQuasiRegular) (t : T.Tet) (π : Equiv.Perm (Fin 4))
    (y : EuclideanSpace ℝ (Fin 3)) : M :=
  if h : tetCoords π y ∈ stdSimplex ℝ (Fin 4) then T.tetrahedronMap t (simplexPoint hT t ⟨_, h⟩)
  else T.tetrahedronMap t (simplexPoint hT t ⟨_, single_mem_stdSimplex ℝ 0⟩)

/-- A point with non-negative coordinates lies in the tetrahedron. -/
theorem tetCoords_mem {π : Equiv.Perm (Fin 4)} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ l, 0 ≤ positionCoords y l) : tetCoords π y ∈ stdSimplex ℝ (Fin 4) :=
  ⟨fun _ => hy _, (Equiv.sum_comp π.symm (positionCoords y)).trans (sum_positionCoords y)⟩

/-- The point of the tetrahedron with given coordinates. -/
theorem tetPoint_eq (hT : T.IsQuasiRegular) (t : T.Tet) {π : Equiv.Perm (Fin 4)}
    {y : EuclideanSpace ℝ (Fin 3)} (hy : ∀ l, 0 ≤ positionCoords y l) :
    tetPoint hT t π y = T.tetrahedronMap t (simplexPoint hT t ⟨_, tetCoords_mem (π := π) hy⟩) :=
  dif_pos (tetCoords_mem hy)

/-- The chart of a tetrahedron is continuous on it. -/
theorem continuousOn_tetPoint (hT : T.IsQuasiRegular) (t : T.Tet) (π : Equiv.Perm (Fin 4)) :
    ContinuousOn (tetPoint hT t π) {y | ∀ l, 0 ≤ positionCoords y l} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.congr ?_ fun y => (tetPoint_eq hT t (π := π) y.2).symm
  refine T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
    (Continuous.subtype_mk ?_ _)))
  exact (continuous_pi fun b => (continuous_apply _).comp continuous_positionCoords).comp
    continuous_subtype_val

/-- The chart of a tetrahedron is injective on it. -/
theorem injOn_tetPoint (hT : T.IsQuasiRegular) (t : T.Tet) (π : Equiv.Perm (Fin 4)) :
    Set.InjOn (tetPoint hT t π) {y | ∀ l, 0 ≤ positionCoords y l} := by
  intro y hy y' hy' h
  rw [tetPoint_eq hT t hy, tetPoint_eq hT t hy'] at h
  refine positionCoords_injective (funext fun l => ?_)
  have h' : tetCoords π y (π l) = tetCoords π y' (π l) := congrArg
    (fun w : TuraevViro.truncatedTetrahedron (T.ideal t) => (w : Fin 4 → ℝ) (π l)) (hT.2 t h)
  simpa [tetCoords] using h'

/-- The interior of the simplex is open. -/
theorem isOpen_openSimplex :
    IsOpen {y : EuclideanSpace ℝ (Fin 3) | ∀ l, 0 < positionCoords y l} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun l =>
    isOpen_lt continuous_const ((continuous_apply l).comp continuous_positionCoords)

/-- The barycentre lies in the interior of the simplex. -/
theorem barycentre_mem : barycentre ∈ {y | ∀ l, 0 < positionCoords y l} :=
  fun l => by norm_num

/-- A change of barycentric coordinates read on the last three of them: the linear part. -/
def reducedMatrix (W : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i l => W i.succ l.succ - W i.succ 0

/-- The linear part as a map of `ℝ³`. -/
def changeLinear (W : Matrix (Fin 4) (Fin 4) ℤ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin ((reducedMatrix W).map (Int.castRingHom ℝ))

/-- A change of barycentric coordinates read on the last three of them. -/
def affineChange (W : Matrix (Fin 4) (Fin 4) ℤ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  changeLinear W y + WithLp.toLp 2 fun i => (W i.succ 0 : ℝ)

/-- An affine change of coordinates is continuous. -/
theorem continuous_affineChange (W : Matrix (Fin 4) (Fin 4) ℤ) : Continuous (affineChange W) :=
  (changeLinear W).continuous_of_finiteDimensional.add continuous_const

/-- An affine change of coordinates multiplies the barycentric coordinates by the matrix. -/
theorem positionCoords_affineChange {W : Matrix (Fin 4) (Fin 4) ℤ} (hW : ∀ l, ∑ i, W i l = 1)
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 4) :
    positionCoords (affineChange W y) i = ∑ l, (W i l : ℝ) * positionCoords y l := by
  have hs : ∀ i : Fin 3, positionCoords (affineChange W y) i.succ =
      ∑ l, (W i.succ l : ℝ) * positionCoords y l := fun i => by
    simp [affineChange, changeLinear, reducedMatrix, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, positionCoords, Fin.sum_univ_succ]
    ring
  cases i using Fin.cases with
  | succ i => exact hs i
  | zero =>
    have hcol : ∑ i : Fin 4, ∑ l, (W i l : ℝ) * positionCoords y l = 1 := by
      have hW' : ∀ l : Fin 4, ∑ i, (W i l : ℝ) = 1 := fun l => by exact_mod_cast hW l
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun l _ => ?_).trans (sum_positionCoords y)
      rw [← Finset.sum_mul, hW' l, one_mul]
    have hone := sum_positionCoords (affineChange W y)
    rw [Fin.sum_univ_succ] at hone hcol
    simp only [hs] at hone
    linarith

/-- The determinant of the linear part of a change of coordinates. -/
theorem det_changeLinear (W : Matrix (Fin 4) (Fin 4) ℤ) :
    LinearMap.det (changeLinear W) = ((reducedMatrix W).det : ℝ) := by
  unfold changeLinear Matrix.toEuclideanLin
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- An affine change of coordinates of determinant `±1` multiplies the local sign by it. -/
theorem hasLocalSign_affineChange {W : Matrix (Fin 4) (Fin 4) ℤ} {d s : ℤ}
    (hd : (reducedMatrix W).det = d) (hd' : d = 1 ∨ d = -1) {f : EuclideanSpace ℝ (Fin 3) → M}
    {y : EuclideanSpace ℝ (Fin 3)} (h : o.HasLocalSign f (affineChange W y) s) :
    o.HasLocalSign (f ∘ affineChange W) y (d * s) := by
  have hdet : (changeLinear W).toContinuousLinearMap.det = (d : ℝ) := by
    simpa [ContinuousLinearMap.det, hd] using det_changeLinear W
  have hne : (changeLinear W).toContinuousLinearMap.det ≠ 0 := by
    rcases hd' with rfl | rfl <;> norm_num [hdet]
  let L := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ hne
  refine Manifold.Orientation.HasLocalSign.comp_linear_add L
    (WithLp.toLp 2 fun i => (W i.succ 0 : ℝ)) ?_ h
  have hL : LinearMap.det L.toLinearEquiv.toLinearMap = (d : ℝ) := by
    rw [← hdet]
    rfl
  rcases hd' with rfl | rfl <;> simp [hL]

end SpineCalculus

end
