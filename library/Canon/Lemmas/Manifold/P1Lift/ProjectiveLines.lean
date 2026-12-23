/-
The oriented planes given by the complex lines of ℂ³.
-/
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.Manifold.P1Lift.FramedPlane

/-!
# The planes of the complex lines

A complex line of `ℂ³` with one more real direction is an oriented plane of dimension three of
`ℝ × ℂ³ = ℝ⁷`.  This gives a map from the complex projective plane to `BSO(3)`, which classifies the
sum of the trivial line bundle and the tautological bundle.

## Main definitions

* `Manifold.P1Fibre.lineFramed`: the plane of a vector with a complex frame.
* `Manifold.P1Fibre.lines`: the map to `BSO(3)`.
* `Manifold.P1Fibre.twist`: a frame in which the multiplication with a complex number is diagonal.
-/

open Kirby Module TopCat
open scoped ComplexConjugate

noncomputable section

namespace Manifold.P1Fibre

/-- The real coordinates of a vector of `ℂ³` as the last six coordinates of a vector of `ℝ⁷`. -/
def realCoords : (Fin 3 → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 7) where
  toFun v := !₂[0, (v 0).re, (v 0).im, (v 1).re, (v 1).im, (v 2).re, (v 2).im]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- The first vector of `ℝ⁷`, a vector of `ℂ³` and its product with `i`. -/
def lineFrame (v : Fin 3 → ℂ) : Fin 3 → EuclideanSpace ℝ (Fin 7) :=
  ![EuclideanSpace.single 0 1, realCoords v, realCoords (Complex.I • v)]

theorem continuous_lineFrame : Continuous lineFrame := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact realCoords.continuous_of_finiteDimensional
  · exact realCoords.continuous_of_finiteDimensional.comp (continuous_const_smul Complex.I)

/-- The matrix of the multiplication with a complex number, next to a one. -/
def scaleMatrix (a : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, a.re, -a.im; 0, a.im, a.re]

theorem det_scaleMatrix (a : ℂ) : (scaleMatrix a).det = Complex.normSq a := by
  simp [scaleMatrix, Matrix.det_fin_three, Complex.normSq_apply]

/-- The frame of a multiple of a vector. -/
theorem lineFrame_smul (a : ℂ) (v : Fin 3 → ℂ) (j : Fin 3) :
    lineFrame (a • v) j = ∑ i, scaleMatrix a i j • lineFrame v i := by
  have h : ∀ b : ℂ, realCoords (b • v) =
      b.re • realCoords v + b.im • realCoords (Complex.I • v) := fun b => by
    rw [← map_smul, ← map_smul, ← map_add]
    refine congrArg _ (funext fun k => ?_)
    apply Complex.ext
    · simp
      ring
    · simp
  rw [Fin.sum_univ_three]
  fin_cases j
  · simp [lineFrame, scaleMatrix]
  · simpa [lineFrame, scaleMatrix] using h a
  · simpa [lineFrame, scaleMatrix, smul_smul] using h (Complex.I * a)

/-- The frame of a vector other than zero is independent. -/
theorem linearIndependent_lineFrame {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    LinearIndependent ℝ (lineFrame v) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  rw [Fin.sum_univ_three] at hg
  have h0 : g 0 = 0 := by
    simpa [lineFrame, realCoords] using congrArg (fun x : EuclideanSpace ℝ (Fin 7) => x 0) hg
  have hz : realCoords ((⟨g 1, g 2⟩ : ℂ) • v) = 0 := by
    have h := lineFrame_smul ⟨g 1, g 2⟩ v 1
    rw [Fin.sum_univ_three] at h
    rw [h0, zero_smul] at hg
    simpa [lineFrame, scaleMatrix] using h.trans (by simpa [scaleMatrix] using hg)
  have hv0 : (⟨g 1, g 2⟩ : ℂ) • v = 0 := by
    refine funext fun k => ?_
    have h := fun i : Fin 7 => congrArg (fun x : EuclideanSpace ℝ (Fin 7) => x i) hz
    fin_cases k
    · exact Complex.ext (h 1) (h 2)
    · exact Complex.ext (h 3) (h 4)
    · exact Complex.ext (h 5) (h 6)
  have hg12 := (smul_eq_zero.1 hv0).resolve_right hv
  intro i
  fin_cases i
  exacts [h0, congrArg Complex.re hg12, congrArg Complex.im hg12]

/-- The plane of a vector of `ℂ³`, with the map which has a given matrix in the frame of the
vector. -/
def lineFramed (v : Fin 3 → ℂ) (hv : v ≠ 0) (A : positiveMatrices) : FramedPlane :=
  framed (fun i => finiteCoordinates 7 (lineFrame v i))
    (independent_finiteCoordinates (linearIndependent_lineFrame hv)) A

/-- The plane of a vector with a matrix depends continuously on them. -/
theorem continuous_lineFramed {T : Type*} [TopologicalSpace T] {v : T → Fin 3 → ℂ}
    (hv : Continuous v) (h0 : ∀ t, v t ≠ 0) {A : T → positiveMatrices} (hA : Continuous A) :
    Continuous fun t => lineFramed (v t) (h0 t) (A t) :=
  continuous_framed (continuous_lineFrame.comp hv)
    (fun t => linearIndependent_lineFrame (h0 t)) hA

/-- A multiple of the vector gives the same point when the matrix changes accordingly. -/
theorem lineFramed_smul {v : Fin 3 → ℂ} (hv : v ≠ 0) {a : ℂ} (hav : a • v ≠ 0)
    {A A' : positiveMatrices} (hA : A'.1 = A.1 * (scaleMatrix a).map (↑)) :
    lineFramed v hv A = lineFramed (a • v) hav A' := by
  have ha : a ≠ 0 := fun h => hav (by rw [h, zero_smul])
  refine framed_eq_framed_iff.2 ⟨scaleMatrix a, ?_, fun j => ?_, hA⟩
  · rw [det_scaleMatrix]
    exact Complex.normSq_pos.2 ha
  · rw [lineFrame_smul, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

/-- The unit matrix has positive determinant. -/
theorem one_mem_positiveMatrices : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ positiveMatrices :=
  ⟨1, one_pos, by simp⟩

/-- Proportional vectors have the same plane. -/
theorem plane_lineFramed_smul {v w : Fin 3 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) {a : ℂ} (h : a • v = w)
    (A B : positiveMatrices) : (lineFramed v hv A).plane = (lineFramed w hw B).plane := by
  subst h
  have ha : a ≠ 0 := fun h => hw (by rw [h, zero_smul])
  have hd : 0 < (scaleMatrix a).det := by
    rw [det_scaleMatrix]
    exact Complex.normSq_pos.2 ha
  have h := congrArg FramedPlane.plane (lineFramed_smul hv hw (A := ⟨1, one_mem_positiveMatrices⟩)
    (A' := ⟨_, mul_map_mem one_mem_positiveMatrices hd⟩) rfl)
  exact h

/-- The matrix that carries the frames `(v, i v)` of the complex lines to a frame in which the
multiplication with a complex number `a` is the diagonal matrix of `a` and its conjugate. -/
def twist : positiveMatrices :=
  ⟨!![1, 0, 0; 0, 1 + Complex.I, -1 + Complex.I; 0, 1 + Complex.I, 1 - Complex.I], 4, four_pos, by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val]
    push_cast
    linear_combination (-2 : ℂ) * Complex.I_sq⟩

/-- The multiplication with a complex number in the frame. -/
theorem diagonal_mul_twist (a : ℂ) :
    Matrix.diagonal ![1, a, conj a] * twist.1 = twist.1 * (scaleMatrix a).map (↑) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [twist, scaleMatrix] <;> ring

/-- **The planes of the complex lines**: a point of the complex projective plane goes to the sum of
its line and one more real direction. -/
def lines : C(ProjectivePlane, infiniteOrientedGrassmannian 3) where
  toFun := Projectivization.lift
    (fun v : {v : Fin 3 → ℂ // v ≠ 0} => (lineFramed v.1 v.2 ⟨1, one_mem_positiveMatrices⟩).plane)
    fun a b _ h => (plane_lineFramed_smul b.2 a.2 h.symm _ _).symm
  continuous_toFun := continuous_coinduced_dom.2 (continuous_plane.comp
    (continuous_lineFramed continuous_subtype_val (fun v => v.2) continuous_const))

/-- The plane of a vector is the plane of its line. -/
theorem plane_lineFramed {v : Fin 3 → ℂ} (hv : v ≠ 0) (A : positiveMatrices) :
    (lineFramed v hv A).plane = lines (ProjectivePlane.mk ⟨v, hv⟩) :=
  rfl

end Manifold.P1Fibre
