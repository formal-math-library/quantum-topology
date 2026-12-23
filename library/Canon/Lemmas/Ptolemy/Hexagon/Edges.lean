/-
The six edges of the model of a decorated triangle.
-/
import Canon.Lemmas.Ptolemy.Hexagon.Segments

/-!
# The edges of a decorated triangle

The model of a decorated triangle has six edges: the long edge opposite each vertex, between
the frames at its ends, and the short edge at each vertex, between its two frames. With their
signs they go once round the hexagon. Each is a base frame times a path starting at the identity,
smooth in the logarithms and in the parameter. The edges of the four faces of a tetrahedron
cancel along the long edges and leave, at each vertex, the boundary of a triangle.

## Main definitions

* `Ptolemy.Edge`: the six edges, with `Edge.sign`, `Edge.tail` and `Edge.head`.
* `Ptolemy.edgeBase`, `Ptolemy.edgeFactor`, `Ptolemy.edgeMat`.

## Main results

* `Ptolemy.Edge.sum_sign_smul_sub`: the edges close up.
* `Ptolemy.Edge.sum_faces`: the edges of the four faces.
* `Ptolemy.contDiff_edgeMat`: smoothness.
-/

noncomputable section

open Matrix Finset
open scoped ContDiff Matrix.Norms.L2Operator

namespace Ptolemy

/-- The six edges of the hexagon: `(k, true)` is the long edge opposite the vertex `k` and
`(k, false)` the short edge at it. -/
abbrev Edge : Type := Fin 3 × Bool

namespace Edge

/-- The sign of an edge in the boundary of the triangle. -/
def sign : Edge → ℤ
  | (k, true) => (-1) ^ (k : ℕ)
  | (k, false) => -(-1) ^ (k : ℕ)

/-- The vertex and the direction of the frame at which an edge begins. -/
def tail : Edge → Fin 3 × Fin 3
  | (k, true) => (k.succAbove (0 : Fin 2), k.succAbove (1 : Fin 2))
  | (k, false) => (k, k.succAbove (0 : Fin 2))

/-- The vertex and the direction of the frame at which an edge ends. -/
def head : Edge → Fin 3 × Fin 3
  | (k, true) => (k.succAbove (1 : Fin 2), k.succAbove (0 : Fin 2))
  | (k, false) => (k, k.succAbove (1 : Fin 2))

lemma tail_ne (e : Edge) : e.tail.1 ≠ e.tail.2 := by
  obtain ⟨k, b⟩ := e
  fin_cases k <;> cases b <;> decide

lemma head_ne (e : Edge) : e.head.1 ≠ e.head.2 := by
  obtain ⟨k, b⟩ := e
  fin_cases k <;> cases b <;> decide

/-- The edges close up. -/
theorem sum_sign_smul_sub {M : Type*} [AddCommGroup M] (Φ : Fin 3 × Fin 3 → M) :
    ∑ e : Edge, e.sign • (Φ e.head - Φ e.tail) = 0 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, sign, head, tail,
    show (0 : Fin 3).succAbove (0 : Fin 2) = 1 from rfl,
    show (0 : Fin 3).succAbove (1 : Fin 2) = 2 from rfl,
    show (1 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
    show (1 : Fin 3).succAbove (1 : Fin 2) = 2 from rfl,
    show (2 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
    show (2 : Fin 3).succAbove (1 : Fin 2) = 1 from rfl]
  norm_num
  abel

/-- A value attached to the edge `e` of the face opposite `a`: of a long edge through its two
ends in the tetrahedron, of a short one through its vertex and the ends of the edge. -/
def inFace {M : Type*} (L : Fin 4 → Fin 4 → M) (S : Fin 4 → Fin 4 → Fin 4 → M) (a : Fin 4) :
    Edge → M
  | (k, true) => L (a.succAbove (k.succAbove (0 : Fin 2))) (a.succAbove (k.succAbove (1 : Fin 2)))
  | (k, false) => S (a.succAbove k) (a.succAbove (k.succAbove (0 : Fin 2)))
      (a.succAbove (k.succAbove (1 : Fin 2)))

/-- **The edges of the four faces of a tetrahedron**: the long ones cancel and the short ones at
each vertex bound a triangle. -/
theorem sum_faces {M : Type*} [AddCommGroup M] (L : Fin 4 → Fin 4 → M)
    (S : Fin 4 → Fin 4 → Fin 4 → M) :
    ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • ∑ e : Edge, e.sign • inFace L S a e =
      ∑ v : Fin 4, (-1 : ℤ) ^ (v : ℕ) •
        (S v (v.succAbove 1) (v.succAbove 2) - S v (v.succAbove 0) (v.succAbove 2) +
          S v (v.succAbove 0) (v.succAbove 1)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_three, sign,
    inFace,
    show (0 : Fin 3).succAbove (0 : Fin 2) = 1 from rfl,
    show (0 : Fin 3).succAbove (1 : Fin 2) = 2 from rfl,
    show (1 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
    show (1 : Fin 3).succAbove (1 : Fin 2) = 2 from rfl,
    show (2 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
    show (2 : Fin 3).succAbove (1 : Fin 2) = 1 from rfl,
    show (0 : Fin 4).succAbove (0 : Fin 3) = 1 from rfl,
    show (0 : Fin 4).succAbove (1 : Fin 3) = 2 from rfl,
    show (0 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (1 : Fin 4).succAbove (0 : Fin 3) = 0 from rfl,
    show (1 : Fin 4).succAbove (1 : Fin 3) = 2 from rfl,
    show (1 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (2 : Fin 4).succAbove (0 : Fin 3) = 0 from rfl,
    show (2 : Fin 4).succAbove (1 : Fin 3) = 1 from rfl,
    show (2 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (3 : Fin 4).succAbove (0 : Fin 3) = 0 from rfl,
    show (3 : Fin 4).succAbove (1 : Fin 3) = 1 from rfl,
    show (3 : Fin 4).succAbove (2 : Fin 3) = 2 from rfl]
  norm_num
  abel

end Edge

variable {n : ℕ}

/-- The frame at which an edge begins. -/
def edgeBase (l : FaceIndex n → ℂ) (e : Edge) : Matrix (Fin n) (Fin n) ℂ :=
  faceFrame l e.tail.1 e.tail.2

/-- The path of an edge from the identity. -/
def edgeFactor (l : FaceIndex n → ℂ) : Edge → ℝ → Matrix (Fin n) (Fin n) ℂ
  | (k, true), t => longSeg n (sideLog l (k.succAbove (0 : Fin 2)) (k.succAbove (1 : Fin 2))) t
  | (k, false), t => (faceFrame l k (k.succAbove (0 : Fin 2)))⁻¹ *
      straightSeg (faceFrame l k (k.succAbove (0 : Fin 2)))
        (faceFrame l k (k.succAbove (1 : Fin 2))) t

/-- An edge. -/
def edgeMat (l : FaceIndex n → ℂ) (e : Edge) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  edgeBase l e * edgeFactor l e t

lemma det_edgeBase (l : FaceIndex n → ℂ) (e : Edge) : (edgeBase l e).det = 1 :=
  det_faceFrame _ _ _

lemma isUnit_det_faceFrame (l : FaceIndex n → ℂ) (i j : Fin 3) : IsUnit (faceFrame l i j).det := by
  rw [det_faceFrame]
  exact isUnit_one

lemma edgeMat_short (l : FaceIndex n → ℂ) (k : Fin 3) (t : ℝ) :
    edgeMat l (k, false) t = straightSeg (faceFrame l k (k.succAbove (0 : Fin 2)))
      (faceFrame l k (k.succAbove (1 : Fin 2))) t :=
  mul_nonsing_inv_cancel_left _ _ (isUnit_det_faceFrame l _ _)

lemma isUnitriangular_edgeFactor_short (l : FaceIndex n → ℂ) (k : Fin 3) (t : ℝ) :
    Jet.IsUnitriangular (edgeFactor l (k, false) t) :=
  isUnitriangular_inv_mul_straightSeg (isUnit_det_faceFrame l _ _) (sameCoset_faceFrame l _ _ _) t

lemma det_edgeFactor (l : FaceIndex n → ℂ) (e : Edge) (t : ℝ) : (edgeFactor l e t).det = 1 := by
  obtain ⟨k, _ | _⟩ := e
  · exact (isUnitriangular_edgeFactor_short l k t).det_eq_one
  · exact det_longSeg _ (sum_sideLog _ _ _) t

lemma det_edgeMat (l : FaceIndex n → ℂ) (e : Edge) (t : ℝ) : (edgeMat l e t).det = 1 := by
  rw [edgeMat, det_mul, det_edgeBase, det_edgeFactor, one_mul]

lemma edgeFactor_zero (l : FaceIndex n → ℂ) (e : Edge) : edgeFactor l e 0 = 1 := by
  obtain ⟨k, _ | _⟩ := e
  · simp [edgeFactor, straightSeg_zero, nonsing_inv_mul _ (isUnit_det_faceFrame l _ _)]
  · exact longSeg_zero _

/-- An edge begins at its tail. -/
theorem edgeMat_zero (l : FaceIndex n → ℂ) (e : Edge) :
    edgeMat l e 0 = faceFrame l e.tail.1 e.tail.2 := by
  rw [edgeMat, edgeFactor_zero, Matrix.mul_one, edgeBase]

/-- An edge ends at its head. -/
theorem edgeMat_one (l : FaceIndex n → ℂ) (e : Edge) :
    edgeMat l e 1 = faceFrame l e.head.1 e.head.2 := by
  obtain ⟨k, _ | _⟩ := e
  · rw [edgeMat_short, straightSeg_one]
    rfl
  · have h : k.succAbove (0 : Fin 2) < k.succAbove (1 : Fin 2) :=
      Fin.strictMono_succAbove k (by decide)
    show faceFrame l _ _ * longSeg n _ 1 = _
    rw [longSeg_one]
    exact (faceFrame_swap l h).symm

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E → FaceIndex n → ℂ}
  {T : E → ℝ}

lemma contDiff_faceFrame_comp (hL : ContDiff ℝ ∞ L) {i j : Fin 3} (hij : i ≠ j) :
    ContDiff ℝ ∞ fun x => faceFrame (L x) i j :=
  Family.contDiff_of_entries fun r c => (contDiff_faceFrame hij r c).comp hL

theorem contDiff_edgeBase (hL : ContDiff ℝ ∞ L) (e : Edge) :
    ContDiff ℝ ∞ fun x => edgeBase (L x) e :=
  contDiff_faceFrame_comp hL e.tail_ne

/-- The inverse of a smooth family of matrices of determinant one is smooth. -/
lemma contDiff_inv_of_det_eq_one {A : E → Matrix (Fin n) (Fin n) ℂ} (hA : ContDiff ℝ ∞ A)
    (hdet : ∀ x, (A x).det = 1) : ContDiff ℝ ∞ fun x => (A x)⁻¹ := by
  have he : ∀ i j, ContDiff ℝ ∞ fun x => A x i j := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.comp hA
  refine Family.contDiff_of_entries fun i j => ?_
  simp only [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, adjugate_apply]
  refine contDiff_det fun r c => ?_
  simp only [updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact he r c

theorem contDiff_edgeFactor (hL : ContDiff ℝ ∞ L) (hT : ContDiff ℝ ∞ T) (e : Edge) :
    ContDiff ℝ ∞ fun x => edgeFactor (L x) e (T x) := by
  obtain ⟨k, _ | _⟩ := e
  · have h₀ := contDiff_faceFrame_comp hL (Fin.ne_succAbove k (0 : Fin 2))
    exact (contDiff_inv_of_det_eq_one h₀ fun x => det_faceFrame _ _ _).mul
      (contDiff_straightSeg h₀ (contDiff_faceFrame_comp hL (Fin.ne_succAbove k (1 : Fin 2))) hT)
  · exact Family.contDiff_of_entries
      (contDiff_longSeg ((contDiff_sideLog _ _).comp hL) hT)

theorem contDiff_edgeMat (hL : ContDiff ℝ ∞ L) (hT : ContDiff ℝ ∞ T) (e : Edge) :
    ContDiff ℝ ∞ fun x => edgeMat (L x) e (T x) :=
  (contDiff_edgeBase hL e).mul (contDiff_edgeFactor hL hT e)

end Smooth

end Ptolemy

end
