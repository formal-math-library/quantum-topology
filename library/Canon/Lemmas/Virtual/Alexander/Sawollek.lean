/-
Sawollek's matrix and the determinant of the classical Gauss code.
-/
import Canon.Lemmas.Virtual.Alexander.Bridge
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sawollek's matrix

With `x = (s t)⁻¹` and `y = -t⁻¹` each block of Sawollek's matrix is the inverse of the crossing
matrix of the code, read at the half-edges on the left and on the right.  So the determinant of
`M - P` differs from that of the code by a unit.

## Main results

* `Virtual.Alexander.associated_det_blockMatrix_sub_joinMatrix`: the two determinants.
-/

open Matrix Diagram Reidemeister

namespace Virtual.Alexander

variable {R : Type*} [CommRing R]

variable (X : OrientedDiagram)

/-- The half-edges of Sawollek on the left and on the right as passages. -/
theorem halfEdge_eq (c : X.code.Crossing) (l : Bool) :
    X.halfEdge c false l =
        pdInDart X.code X.orientation (c, l != (gaussOfPD X.code X.orientation).sgn c) ∧
      X.halfEdge c true l =
        pdOutDart X.code X.orientation (c, l == (gaussOfPD X.code X.orientation).sgn c) := by
  obtain ⟨x₀, x₁, hloc⟩ : ∃ x₀ x₁, ∀ i, X.orientation.out (c, i) = localOut x₀ x₁ i :=
    ⟨_, _, out_eq_localOut X.code X.orientation c⟩
  simp only [OrientedDiagram.halfEdge, pdInDart, pdOutDart, gaussOfPD_sgn, strandSlot, hloc]
  cases X.code.oddOver c <;> cases x₀ <;> cases x₁ <;> cases l <;>
    simp [localOut, show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide,
      show ((1 : ZMod 4) + 2) = 3 from rfl]

/-- The passage of an arriving half-edge, left or right. -/
noncomputable def inSide : Equiv.Perm X.Passage :=
  Function.Involutive.toPerm (fun p => (p.1, p.2 != (Arrow.diagramCode X).sgn p.1)) fun p => by
    rcases p with ⟨c, _ | _⟩ <;> cases h : (Arrow.diagramCode X).sgn c <;> simp [h]

/-- The passage of a leaving half-edge, left or right. -/
noncomputable def outSide : Equiv.Perm X.Passage :=
  Function.Involutive.toPerm (fun p => (p.1, p.2 == (Arrow.diagramCode X).sgn p.1)) fun p => by
    rcases p with ⟨c, _ | _⟩ <;> cases h : (Arrow.diagramCode X).sgn c <;> simp [h]

/-- The value of `inSide`. -/
@[simp] theorem inSide_apply (p : X.Passage) :
    inSide X p = (p.1, p.2 != (Arrow.diagramCode X).sgn p.1) := rfl

/-- The value of `outSide`. -/
@[simp] theorem outSide_apply (p : X.Passage) :
    outSide X p = (p.1, p.2 == (Arrow.diagramCode X).sgn p.1) := rfl

/-- With `x = (s t)⁻¹`, `y = -t⁻¹` the determinant of `M - P` is that of the code up to a
unit. -/
theorem associated_det_blockMatrix_sub_joinMatrix (s t : Rˣ) :
    Associated (X.blockMatrix (s * t)⁻¹ (-t⁻¹) - X.joinMatrix (R := R)).det
      (transferDet (Arrow.diagramCode X).nxt
        (GaussCode.crossingBlocks s t (Arrow.diagramCode X).sgn)) := by
  set G := Arrow.diagramCode X
  set e : X.ClassicalCrossing → Matrix Bool Bool R := fun c => Matrix.of fun α β =>
    if α then (if β then GaussCode.signUnit s (!G.sgn c) else 0)
    else if β then -((1 - GaussCode.signUnit s (G.sgn c) * GaussCode.signUnit t (G.sgn c)) *
      (GaussCode.signUnit s (!G.sgn c) * GaussCode.signUnit t (!G.sgn c)))
    else GaussCode.signUnit t (!G.sgn c) with he
  refine (associated_det_submatrix (inSide X) (outSide X) _).symm.trans ?_
  have hrow : (X.blockMatrix (s * t)⁻¹ (-t⁻¹) - X.joinMatrix (R := R)).submatrix (inSide X)
      (outSide X) = Matrix.of fun p k =>
      ∑ β, e p.1 p.2 β * (1 - (GaussCode.crossingBlocks s t G.sgn).submatrix id G.nxt) (p.1, β) k
      := by
    ext ⟨c, α⟩ ⟨d, γ⟩
    have hjoin : X.joinMatrix (R := R) (inSide X (c, α)) (outSide X (d, γ)) =
        if G.nxt (d, γ) = (c, α) then 1 else 0 := by
      refine if_congr ?_ rfl rfl
      rw [← joinedTo_iff, OrientedDiagram.JoinedTo]
      have h1 := (halfEdge_eq X d.1 (γ == G.sgn d)).2
      have h2 := (halfEdge_eq X c.1 (α != G.sgn c)).1
      have e1 : ((γ == G.sgn d) == (gaussOfPD X.code X.orientation).sgn d.1) = γ := by
        show ((γ == G.sgn d) == G.sgn d) = γ
        cases γ <;> cases G.sgn d <;> rfl
      have e2 : ((α != G.sgn c) != (gaussOfPD X.code X.orientation).sgn c.1) = α := by
        show ((α != G.sgn c) != G.sgn c) = α
        cases α <;> cases G.sgn c <;> rfl
      rw [e1] at h1
      rw [e2] at h2
      show X.code.straightened X.virtualCrossings (X.halfEdge d.1 true (γ == G.sgn d)) =
        X.halfEdge c.1 false (α != G.sgn c) ↔ _
      rw [h1, h2]
    have hsum : ∀ k, ∑ β, e c α β * GaussCode.crossingBlocks s t G.sgn (c, β) k =
        if k = (c, α) then 1 else 0 := by
      intro k
      obtain ⟨c', β'⟩ := k
      by_cases hc : c = c'
      · subst hc
        cases hs : G.sgn c <;> cases α <;> cases β' <;>
          simp [he, GaussCode.crossingBlocks, GaussCode.signUnit, hs] <;>
          grind [Units.mul_inv, Units.inv_mul]
      · simp [GaussCode.crossingBlocks, hc, Ne.symm hc]
    have hblock : X.blockMatrix (s * t)⁻¹ (-t⁻¹) (inSide X (c, α)) (outSide X (d, γ)) =
        if c = d then e c α γ else 0 := by
      show (if c = d then _ else 0) = _
      by_cases hcd : c = d
      · subst hcd
        simp only [if_pos, sign_eq_one_iff, inSide_apply, outSide_apply]
        cases hs : G.sgn c <;> cases α <;> cases γ <;>
          simp [he, hs, GaussCode.signUnit, mul_comm] <;>
          grind [Units.mul_inv, Units.inv_mul]
      · rw [if_neg hcd, if_neg hcd]
    rw [Matrix.submatrix_apply, Matrix.sub_apply, hblock, hjoin, of_apply]
    simp only [Matrix.sub_apply, submatrix_apply, id_eq, mul_sub, Finset.sum_sub_distrib, hsum]
    congr 1
    · by_cases hcd : c = d
      · subst hcd; simp [one_apply, mul_ite]
      · simp [one_apply, hcd]
  rw [hrow, det_crossingwise_mul]
  refine associated_unit_mul_left _ _ (IsUnit.prod_univ_iff.2 fun c => ?_)
  rw [← det_submatrix_equiv_self finTwoEquiv, det_fin_two]
  simp only [he, submatrix_apply, of_apply, show finTwoEquiv 0 = false from rfl,
    show finTwoEquiv 1 = true from rfl, Bool.false_eq_true, if_false, if_true, mul_zero, sub_zero]
  cases G.sgn c <;> simp [GaussCode.signUnit]

end Virtual.Alexander
