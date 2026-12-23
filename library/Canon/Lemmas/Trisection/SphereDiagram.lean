/-
The trisection diagram of genus zero.
-/
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Trisection.TorusDiagram
import Canon.Manifold.Orientation.Sphere

/-!
# The trisection diagram of genus zero

The 2-sphere without curves is a trisection diagram with parameters `(0; 0, 0, 0)`: the equator
splits the 3-sphere into two balls.

* `Trisection.SphereDiagram.diagram`: the diagram.
* `Trisection.SphereDiagram.code`: its datum, which has no crossing.
-/

open Set Metric
open scoped Manifold RealInnerProductSpace

noncomputable section

namespace Trisection.SphereDiagram

/-- The map `(a, b, c) ↦ (0, a, b, c)` of the 2-sphere onto the equator of the 3-sphere. -/
def equator (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[0, (x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1,
    (x : EuclideanSpace ℝ (Fin 3)) 2], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    have h := x.2
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simpa using h⟩

theorem range_equator : range equator =
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫} ∩
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫ ≤ 0} := by
  ext x
  simp only [mem_range, mem_inter_iff, mem_ofPred_eq, EuclideanSpace.inner_single_right, one_mul,
    conj_trivial]
  constructor
  · rintro ⟨y, rfl⟩
    simp [equator]
  · intro ⟨h, h'⟩
    have h0 : (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := le_antisymm h' h
    refine ⟨⟨!₂[(x : EuclideanSpace ℝ (Fin 4)) 1, (x : EuclideanSpace ℝ (Fin 4)) 2,
      (x : EuclideanSpace ℝ (Fin 4)) 3], ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
      have hx := x.2
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hx
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa [h0] using hx
    · refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [equator, h0]

theorem continuous_equator : Continuous equator := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem injective_equator : Function.Injective equator := by
  intro x y h
  refine Subtype.ext (PiLp.ext fun i => ?_)
  have h' := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (z : EuclideanSpace ℝ (Fin 4)) i.succ) h
  fin_cases i <;> simpa [equator] using h'

/-- The three empty systems of curves. -/
def curves : Fin 3 → Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun _ => Fin.elim0

theorem areDiagramCurves_curves : AreDiagramCurves 0 (fun _ => 0) curves where
  isSmoothEmbedding _ i := i.elim0
  transverse _ _ _ i := i.elim0
  noTriple i := i.elim0
  heegaard _ := isDiagramOfSums_of_eq TorusDiagram.frontier_model_zero
    ⟨equator, _, _, (continuous_equator.isClosedEmbedding injective_equator).isEmbedding,
      range_equator,
      (Manifold3.isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
        (EuclideanSpace.single 0 1) (by simp)).isHeegaardDiagram_zero _ _⟩

/-- The trisection diagram of genus zero. -/
def diagram : Diagram :=
  .ofCurves
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := Manifold.sphereOrientation 2 } areDiagramCurves_curves

/-- The datum without crossings. -/
def code : Code 0 where
  numAB := 0
  numBC := 0
  numCA := 0
  curveA := Fin.elim0
  curveB := Fin.elim0
  curveC := Fin.elim0
  signAB := Fin.elim0
  signBC := Fin.elim0
  signCA := Fin.elim0
  curveA_once := ⟨by simp, by rintro (x | x) <;> exact x.elim0⟩
  curveB_once := ⟨by simp, by rintro (x | x) <;> exact x.elim0⟩
  curveC_once := ⟨by simp, by rintro (x | x) <;> exact x.elim0⟩

theorem isCode_code : IsCode diagram code := by
  refine ⟨Sum.elim Fin.elim0 Fin.elim0, Sum.elim Fin.elim0 Fin.elim0,
    Sum.elim Fin.elim0 Fin.elim0, ?_, ?_, ?_, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, ⟨fun i => i.elim0, fun i => i.elim0⟩,
    ⟨fun i => i.elim0, fun i => i.elim0⟩⟩ <;>
  rintro (x | x) <;> exact x.elim0

end Trisection.SphereDiagram

end
