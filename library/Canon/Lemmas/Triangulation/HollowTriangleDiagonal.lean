/-
The torsion of the boundary of a triangle for a diagonal representation of rank two.
-/
import Canon.Lemmas.Triangulation.TwistedDiagonal
import Canon.Lemmas.Triangulation.HollowTriangle
import Canon.Lemmas.Torsion.MatrixComplex
import Mathlib.Algebra.Group.Pi.Units

/-!
# The torsion of a circle for a diagonal representation of rank two

The boundary of a triangle is a circle.  For the character that takes the value `t` on the loop
running once around, the lifts along the two edges at the vertex `0` and the order of the
enumeration, its torsion is `(1 - t)⁻¹`.  For the diagonal representation of rank two in which
that loop acts by `diag(t, s)` the torsion is, up to the sign, the product
`(1 - t)⁻¹ (1 - s)⁻¹` of the torsions of the two characters.

* `AbstractSimplicialComplex.hollowTriangleDiagRep t s`: the representation by the diagonal
  matrices `diag(t ^ m, s ^ m)`.
* `TriangulationB.twistedTorsion_hollowTriangle`: the torsion `(1 - t)⁻¹`.
* `TriangulationB.twistedTorsion_hollowTriangle_diagonal`: the torsion `± ((1 - t) (1 - s))⁻¹`.
-/

namespace AbstractSimplicialComplex

/-- The representation of rank two of the fundamental group of the boundary of a triangle in
which a loop of winding number `m` acts by the diagonal matrix `diag(t ^ m, s ^ m)`. -/
noncomputable def hollowTriangleDiagRep {F : Type*} [Field F] (t s : Fˣ) :
    FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0) →*
      Matrix.GeneralLinearGroup (Fin 2) F :=
  ((Units.map (Matrix.diagonalRingHom (Fin 2) F).toMonoidHom).comp
    ((MulEquiv.piUnits (ι := Fin 2) (M := fun _ => F)).symm.toMonoidHom.comp
      (zpowersHom (Fin 2 → Fˣ) ![t, s]))).comp hollowTriangleWinding

/-- The matrices of the diagonal representation: the diagonal entries are the values of the
characters of `t` and of `s`. -/
theorem hollowTriangleDiagRep_apply {F : Type*} [Field F] (t s : Fˣ)
    (g : FundamentalGroup hollowTriangle.stdRealization (hollowTriangle.vertex 0)) :
    (hollowTriangleDiagRep t s g : Matrix (Fin 2) (Fin 2) F) =
      Matrix.diagonal ![(hollowTriangleRep 1 t g : Matrix (Fin 1) (Fin 1) F) 0 0,
        (hollowTriangleRep 1 s g : Matrix (Fin 1) (Fin 1) F) 0 0] := by
  rw [hollowTriangleRep_apply, hollowTriangleRep_apply, if_pos rfl, if_pos rfl]
  have h : (hollowTriangleDiagRep t s g : Matrix (Fin 2) (Fin 2) F) =
      Matrix.diagonal (fun i => (((![t, s] : Fin 2 → Fˣ) ^
        Multiplicative.toAdd (hollowTriangleWinding g)) i : F)) := rfl
  rw [h]
  congr 1
  funext i
  fin_cases i
  · simp
  · simp

end AbstractSimplicialComplex

namespace TriangulationB

open AbstractSimplicialComplex

/-- For a triangulation without simplices of dimension two or more, with as many vertices as
edges, the torsion is the inverse of the determinant of the twisted boundary matrix from edges
to vertices, with rows and columns in the order of the basis. -/
theorem twistedTorsion_eq_inv_det {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {N : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) (hN : ∀ i, 2 ≤ i → N i = 0) (h01 : N 0 = N 1) :
    T.twistedTorsion ρ γ e =
      ((T.twistedBoundary ρ γ 0).submatrix (e 0).symm
        (fun j => (e 1).symm (Fin.cast h01 j))).det⁻¹ :=
  Torsion.acyclicTorsion_matrixComplex (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ) e hN h01

/-- For a given triangulation and given lifts, another order of the basis of lifted simplices
changes the torsion at most by the sign. -/
theorem twistedTorsion_reorder {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {N N' : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) (e' : ∀ n, T.Simplex n × Fin k ≃ Fin (N' n)) :
    T.twistedTorsion ρ γ e' = T.twistedTorsion ρ γ e ∨
      T.twistedTorsion ρ γ e' = -T.twistedTorsion ρ γ e :=
  Torsion.acyclicTorsion_matrixComplex_reorder (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ) e e' T.numVertices (T.eq_zero_of_numVertices_lt e)

/-- The torsion of the boundary of a triangle for the character that takes the value `t` on the
loop running once around, the lifts along the two edges at the vertex `0` and the order of the
enumeration: it is `(1 - t)⁻¹`. -/
theorem twistedTorsion_hollowTriangle {F : Type*} [Field F] (t : Fˣ) :
    hollowTriangle.toTriangulationB.twistedTorsion (hollowTriangleRep 1 t) hollowTriangleSection
      hollowTriangleOrder = (1 - (t : F))⁻¹ := by
  have hdet : ((hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleRep 1 t)
      hollowTriangleSection 0).submatrix (hollowTriangleOrder 0).symm
        (fun j => (hollowTriangleOrder 1).symm (Fin.cast rfl j))).det = 1 - (t : F) :=
    det_twistedBoundary_hollowTriangle t
  rw [twistedTorsion_eq_inv_det _ _ _ hollowTriangleOrder
      (fun i hi => match i, hi with
        | i + 2, _ => rfl) rfl,
    hdet]

/-- The torsion of the boundary of a triangle for the diagonal representation of rank two in
which the loop running once around acts by `diag(t, s)`, the lifts along the two edges at the
vertex `0` and any order of the basis: it is, up to the sign, the product
`(1 - t)⁻¹ (1 - s)⁻¹` of the torsions of the two characters. -/
theorem twistedTorsion_hollowTriangle_diagonal {F : Type} [Field F] (t s : Fˣ) {N : ℕ → ℕ}
    (e : ∀ n, hollowTriangle.toTriangulationB.Simplex n × Fin 2 ≃ Fin (N n)) :
    hollowTriangle.toTriangulationB.twistedTorsion (hollowTriangleDiagRep t s)
        hollowTriangleSection e = ((1 - (t : F)) * (1 - (s : F)))⁻¹ ∨
      hollowTriangle.toTriangulationB.twistedTorsion (hollowTriangleDiagRep t s)
        hollowTriangleSection e = -((1 - (t : F)) * (1 - (s : F)))⁻¹ := by
  have h := (hollowTriangle.toTriangulationB.twistedTorsion_of_diagonal (hollowTriangleDiagRep t s)
    (hollowTriangleRep 1 t) (hollowTriangleRep 1 s) (hollowTriangleDiagRep_apply t s)
    hollowTriangleSection).2 e hollowTriangleOrder hollowTriangleOrder
  rwa [twistedTorsion_hollowTriangle, twistedTorsion_hollowTriangle, ← mul_inv] at h

end TriangulationB
