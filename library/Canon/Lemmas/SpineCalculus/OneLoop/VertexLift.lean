/-
Lifts of the ideal vertices of a developed triangulation to `ℂ²`.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.CuspPotential
import Canon.Lemmas.SpineCalculus.OneLoop.NullVectors
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# Lifts of vertices

A developed ideal triangulation whose cusps have parabolic holonomy gives every vertex of every
tetrahedron a vector of `ℂ²`, up to sign, that the matrices of the faces carry to the vector of
the vertex glued to it.  This file has the structure, the coefficients of the axis of an edge in
the frame of a face at it, and their difference between the two faces of a tetrahedron at the
edge, which is a multiple of the relation between the four null vectors.
-/

noncomputable section

open Finset Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- A lift of the developed ideal vertices to `ℂ²`, equivariant up to sign across the faces. -/
structure VertexLift where
  /-- The vector at a vertex of a tetrahedron. -/
  vec : T.Tet → Fin 4 → Fin 2 → ℂ
  /-- The matrix that carries positions at the first side of a face to the second. -/
  mat : T.Face → SL(2, ℂ)
  /-- Two vertices of a tetrahedron are distinct points. -/
  brk_ne_zero : ∀ t a b, a ≠ b → brk (vec t a) (vec t b) ≠ 0
  /-- The matrix of a face carries the vector of a vertex to that of the glued vertex. -/
  mat_vec : ∀ f b, b ≠ (T.side (f, false)).2 →
    (mat f : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ vec (T.side (f, false)).1 b =
        vec (T.side (f, true)).1 (T.perm f b) ∨
      (mat f : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ vec (T.side (f, false)).1 b =
        -vec (T.side (f, true)).1 (T.perm f b)

variable {T}

namespace VertexLift

variable (V : VertexLift T)

/-- The products of the brackets of the three pairs of opposite edges, in cyclic orientations:
their sum is zero. -/
def pairProd (t : T.Tet) : Fin 3 → ℂ :=
  ![brk (V.vec t 0) (V.vec t 1) * brk (V.vec t 2) (V.vec t 3),
    brk (V.vec t 0) (V.vec t 2) * brk (V.vec t 3) (V.vec t 1),
    brk (V.vec t 0) (V.vec t 3) * brk (V.vec t 1) (V.vec t 2)]

/-- The lifts have the shapes `z`. -/
def HasShape (z : T.Tet → ℂ) : Prop :=
  ∀ t j, V.pairProd t j * (1 - z t) = V.pairProd t 0 * sideVector (z t) j

/-- The pair products do not vanish. -/
theorem pairProd_ne_zero (t : T.Tet) (j : Fin 3) : V.pairProd t j ≠ 0 := by
  fin_cases j <;>
    exact mul_ne_zero (V.brk_ne_zero t _ _ (by decide)) (V.brk_ne_zero t _ _ (by decide))

/-- The product of the brackets of an ordering, by its parity. -/
theorem brk_mul_brk (t : T.Tet) (π : Perm (Fin 4)) :
    brk (V.vec t (π 0)) (V.vec t (π 1)) * brk (V.vec t (π 2)) (V.vec t (π 3)) =
      ((Perm.sign π : ℤ) : ℂ) * V.pairProd t (leadingEdge π).parameterIndex := by
  let s : Fin 4 → Fin 4 → ℤ := fun a b => if a ≤ b then 1 else -1
  have hu (a b : Fin 4) : brk (V.vec t a) (V.vec t b) =
      (s a b : ℂ) * brk (V.vec t (min a b)) (V.vec t (max a b)) := by
    rcases le_or_gt a b with h | h
    · simp [s, h]
    · simp [s, not_le.2 h, min_eq_right h.le, max_eq_left h.le, ← brk_swap]
  let c : Fin 3 → ℤ := ![1, -1, 1]
  let p : Fin 3 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3)]
  let q : Fin 3 → Fin 4 × Fin 4 := ![(2, 3), (1, 3), (1, 2)]
  have key : ∀ π : Perm (Fin 4),
      (Perm.sign π : ℤ) * c (leadingEdge π).parameterIndex = s (π 0) (π 1) * s (π 2) (π 3) ∧
      ((min (π 0) (π 1), max (π 0) (π 1)) = p (leadingEdge π).parameterIndex ∧
          (min (π 2) (π 3), max (π 2) (π 3)) = q (leadingEdge π).parameterIndex ∨
        (min (π 0) (π 1), max (π 0) (π 1)) = q (leadingEdge π).parameterIndex ∧
          (min (π 2) (π 3), max (π 2) (π 3)) = p (leadingEdge π).parameterIndex) := by
    decide +kernel
  have hc (j : Fin 3) : (c j : ℂ) * (brk (V.vec t (p j).1) (V.vec t (p j).2) *
      brk (V.vec t (q j).1) (V.vec t (q j).2)) = V.pairProd t j := by
    fin_cases j <;> simp [c, p, q, pairProd, brk_swap (V.vec t 3) (V.vec t 1)]
  obtain ⟨hs, hpq⟩ := key π
  rw [hu (π 0), hu (π 2), ← hc, ← mul_assoc ((Perm.sign π : ℤ) : ℂ), ← Int.cast_mul, hs,
    Int.cast_mul]
  rcases hpq with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [← h, ← h'] <;> ring

/-- The matrix that carries positions at the side opposite to `b` in `t` to the glued side. -/
def sideMat (t : T.Tet) (b : Fin 4) : SL(2, ℂ) :=
  if (T.side.symm (t, b)).2 then (V.mat (T.side.symm (t, b)).1)⁻¹
  else V.mat (T.side.symm (t, b)).1

/-- The matrix of the first side of a face. -/
theorem sideMat_side_false (f : T.Face) :
    V.sideMat (T.side (f, false)).1 (T.side (f, false)).2 = V.mat f := by
  simp [sideMat]

/-- The matrix of the second side of a face. -/
theorem sideMat_side_true (f : T.Face) :
    V.sideMat (T.side (f, true)).1 (T.side (f, true)).2 = (V.mat f)⁻¹ := by
  simp [sideMat]

/-- Across any side the vectors of the glued vertices correspond under its matrix up to sign. -/
theorem sideMat_vec {t : T.Tet} {b a : Fin 4} (ha : a ≠ b) :
    V.vec (T.neighbourSide t b).1 (T.gluingPerm t b a) =
        (V.sideMat t b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ V.vec t a ∨
      V.vec (T.neighbourSide t b).1 (T.gluingPerm t b a) =
        -((V.sideMat t b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ V.vec t a) := by
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
  cases i
  · rw [T.neighbourSide_side_false, T.gluingPerm_side_false, V.sideMat_side_false]
    exact (V.mat_vec f a ha).imp (fun e => e.symm) fun e => by rw [e, neg_neg]
  · rw [T.neighbourSide_side_true, T.gluingPerm_side_true, V.sideMat_side_true]
    have ha' : (T.perm f).symm a ≠ (T.side (f, false)).2 := fun e =>
      ha (by rw [← T.perm_apex, ← e, Equiv.apply_symm_apply])
    have hg : ((V.mat f)⁻¹ : SL(2, ℂ)).1 * (V.mat f).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rcases V.mat_vec f _ ha' with e | e <;> rw [Equiv.apply_symm_apply] at e
    · exact .inl (by rw [← e, Matrix.mulVec_mulVec, hg, Matrix.one_mulVec])
    · refine .inr ?_
      rw [← neg_eq_iff_eq_neg.2 e, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hg, Matrix.one_mulVec,
        neg_neg]

/-- Side vectors agree on the two sides of a face. -/
theorem sideVec_neighbour {t : T.Tet} {b a c d : Fin 4} (ha : a ≠ b) (hc : c ≠ b) (hd : d ≠ b) :
    sideVec (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b a))
        (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b c))
        (V.vec (T.neighbourSide t b).1 (T.gluingPerm t b d)) =
      sideVec (V.vec t a) (V.vec t c) (V.vec t d) := by
  rcases V.sideMat_vec (t := t) ha with e | e <;> rcases V.sideMat_vec (t := t) hc with e' | e' <;>
    rcases V.sideMat_vec (t := t) hd with e'' | e'' <;>
    simp [e, e', e'', sideVec_mulVec]

/-- The coefficients of the axis of the edge from `a` to `b` in the frame of the face through
`a`, `b` and `d`. -/
def axisCoeff (t : T.Tet) (a b d : Fin 4) : Fin 4 → ℂ :=
  Pi.single a (sideVec (V.vec t a) (V.vec t b) (V.vec t d)) -
      Pi.single b (sideVec (V.vec t b) (V.vec t a) (V.vec t d)) -
    Pi.single d (sideVec (V.vec t d) (V.vec t a) (V.vec t b))

/-- The coefficients give the axis. -/
theorem sum_axisCoeff_smul_nullVec {t : T.Tet} {a b d : Fin 4} (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) :
    ∑ i, V.axisCoeff t a b d i • nullVec (V.vec t i) = axisVec (V.vec t a) (V.vec t b) := by
  rw [axisVec_eq_expansion (V.brk_ne_zero t a b hab) (V.brk_ne_zero t a d had)
    (V.brk_ne_zero t b d hbd)]
  simp [axisCoeff, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul]

/-- The coefficients across a face. -/
theorem axisCoeff_neighbour {t : T.Tet} {s a b d : Fin 4} (ha : a ≠ s) (hb : b ≠ s) (hd : d ≠ s) :
    V.axisCoeff (T.neighbourSide t s).1 (T.gluingPerm t s a) (T.gluingPerm t s b)
        (T.gluingPerm t s d) = V.axisCoeff t a b d ∘ (T.gluingPerm t s).symm := by
  funext i
  simp only [axisCoeff, Function.comp_apply, Pi.sub_apply, Pi.single_apply, Equiv.symm_apply_eq,
    V.sideVec_neighbour ha hb hd, V.sideVec_neighbour hb ha hd, V.sideVec_neighbour hd ha hb]

/-- The axis of an edge in the frames of the two faces of a tetrahedron at it: the coefficients
differ by a multiple of Lagrange's relation. -/
theorem axisCoeff_sub_axisCoeff (t : T.Tet) (π : Perm (Fin 4)) :
    V.axisCoeff t (π 0) (π 1) (π 3) - V.axisCoeff t (π 0) (π 1) (π 2) =
      (((Perm.sign π : ℤ) : ℂ) * V.pairProd t (leadingEdge π).parameterIndex) •
        lagrangeCoeff (V.vec t) := by
  rw [← brk_mul_brk]
  funext i
  obtain ⟨i, rfl⟩ := π.surjective i
  rw [Pi.smul_apply, smul_eq_mul, lagrangeCoeff_perm]
  simp only [lagrangeCoeff, Function.comp_apply]
  have h (i j : Fin 4) (hij : i ≠ j) := V.brk_ne_zero t (π i) (π j) (π.injective.ne hij)
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  have p := brk_plucker (V.vec t (π 0)) (V.vec t (π 1)) (V.vec t (π 2)) (V.vec t (π 3))
  fin_cases i <;>
    simp [axisCoeff, sideVec, e0, e1, e2, e3, brk_swap (V.vec t (π 1)) (V.vec t (π 0)),
      brk_swap (V.vec t (π 2)) (V.vec t (π 0)), brk_swap (V.vec t (π 3)) (V.vec t (π 0)),
      brk_swap (V.vec t (π 2)) (V.vec t (π 1)), brk_swap (V.vec t (π 3)) (V.vec t (π 1)),
      brk_swap (V.vec t (π 3)) (V.vec t (π 2))] at p ⊢ <;>
    field_simp <;> first | linear_combination p | linear_combination -p

end VertexLift

end SpineCalculus.OneLoop

end
