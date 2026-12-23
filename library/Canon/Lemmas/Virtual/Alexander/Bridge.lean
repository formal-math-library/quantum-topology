/-
The crossing relations of a diagram and the determinant of its classical Gauss code.
-/
import Canon.Lemmas.Virtual.Alexander.CodeDet
import Canon.Lemmas.Virtual.Arrow.MoveSum
import Canon.Lemmas.Virtual.Arrow.PDGauss
import Canon.Virtual.GeneralizedAlexander
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The relations of a diagram on its classical code

The semi-arcs of a diagram that leave its classical passages follow each other as in its classical
code, and its components without classical crossings are the components without crossings of that
code.  Up to the numbering of the columns the matrix `M - P` at `s`, `t` is the system of that
code at `s⁻¹`, `t⁻¹`.

## Main results

* `Virtual.Alexander.numCrossingFreeComponents_eq`, `Virtual.Alexander.joinedTo_iff`: the code.
* `Virtual.Alexander.associated_det_squareMatrix`: the determinant of the relations.
-/

open Matrix Diagram Reidemeister

namespace Virtual.Alexander

variable {R : Type*} [CommRing R]

/-- Replacing the two rows of each crossing by combinations of them multiplies the determinant by
the product of the determinants of the combinations. -/
theorem det_crossingwise_mul {C : Type*} [Fintype C] [DecidableEq C] (e : C → Matrix Bool Bool R)
    (M : Matrix (C × Bool) (C × Bool) R) :
    (Matrix.of fun p k => ∑ β, e p.1 p.2 β * M (p.1, β) k).det = (∏ c, (e c).det) * M.det := by
  have h : (Matrix.of fun p k => ∑ β, e p.1 p.2 β * M (p.1, β) k) =
      (blockDiagonal e).submatrix (Equiv.prodComm C Bool) (Equiv.prodComm C Bool) * M := by
    ext p k
    rw [of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single p.1]
    · simp [blockDiagonal_apply]
    · intro c _ hc
      simp [blockDiagonal_apply, Ne.symm hc]
    · simp
  rw [h, det_mul, det_submatrix_equiv_self, det_blockDiagonal]

/-- Renumbering the rows and the columns apart changes a determinant by a unit. -/
theorem associated_det_submatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e₁ e₂ : m ≃ n) (A : Matrix n n R) :
    Associated (A.submatrix e₁ e₂).det A.det := by
  have h : A.submatrix e₁ e₂ = (A.submatrix e₁ e₁).submatrix id (e₂.trans e₁.symm) := by
    ext i j; simp
  rw [h, det_permute', det_submatrix_equiv_self]
  exact associated_unit_mul_left _ _
    ((Equiv.Perm.sign (e₂.trans e₁.symm)).isUnit.map (Int.castRingHom R))

variable (X : OrientedDiagram)

/-- The two lists of virtual crossings remove the same crossings. -/
theorem killList_virtualCrossings :
    (gaussOfPD X.code X.orientation).killList X.virtualCrossings =
      (gaussOfPD X.code X.orientation).killList (GaussCode.virtualList X.isVirtual) := by
  classical
  have hnd : X.virtualCrossings.Nodup := (List.nodup_finRange _).filter _
  refine GaussCode.killList_perm _ ((List.perm_ext_iff_of_nodup hnd
    (Finset.nodup_toList _)).2 fun c => ?_) hnd
  simp [OrientedDiagram.virtualCrossings]

/-- The components without classical crossings are those without crossings of the code. -/
theorem numCrossingFreeComponents_eq :
    X.numCrossingFreeComponents = (Arrow.diagramCode X).loops := by
  rw [OrientedDiagram.numCrossingFreeComponents, loops_add_closedStrands X.code X.orientation,
    killList_virtualCrossings]
  exact ((GaussCode.classicalCode_embeds _ _).2.2.2).symm

/-- The semi-arc that leaves `q` arrives at `p` when `p` follows `q` in the code. -/
theorem joinedTo_iff (q p : X.Passage) :
    X.JoinedTo q p ↔ (Arrow.diagramCode X).nxt q = p := by
  set G := gaussOfPD X.code X.orientation with hG
  set o := X.orientation
  set d := pdOutDart X.code o (q.1.1, q.2) with hd
  set cs := X.virtualCrossings with hcs
  have h1 := killList_nxt_pdPassage X.code o cs d (out_pdOutDart _ _ _)
  rw [hd, pdPassage_pdOutDart] at h1
  have h2 := (GaussCode.classicalCode_embeds G X.isVirtual).2.1 q
  rw [← killList_virtualCrossings X, h1] at h2
  have hout : o.out (X.code.straightened cs d) = false := by
    have hs : (G.killList cs).outDart (pdPassage X.code d) = shiftDart X.code o d := by
      rw [shiftDart_eq, if_pos (out_pdOutDart _ _ _)]
      simp only [GaussCode.outDart, GaussCode.killList_sgn, hG, o]
    have h := shiftDart_straightened X.code o cs d
    rw [← hs, GaussCode.edge_outDart] at h
    have h' := congrArg (G.killList cs).dartOut h
    rw [GaussCode.dartOut_inDart, GaussCode.dartOut, GaussCode.killList_sgn] at h'
    exact (dartOut_gaussOfPD X.code o _).symm.trans h'.symm
  change X.code.straightened cs d = pdInDart X.code o (p.1.1, p.2) ↔
    (Arrow.diagramCode X).nxt q = p
  constructor
  · intro h
    rw [← hd, h, pdPassage_pdInDart] at h2
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h2).symm) (congrArg Prod.snd h2 :).symm
  · intro h
    change pdPassage X.code (X.code.straightened cs d) =
      (((Arrow.diagramCode X).nxt q).1.1, ((Arrow.diagramCode X).nxt q).2) at h2
    rw [h] at h2
    rw [← h2, pdInDart_pdPassage _ _ _ hout]

/-- A crossing is positive when its sign in the code is `+`. -/
theorem sign_eq_one_iff (c : X.ClassicalCrossing) :
    X.code.sign X.orientation c.1 = 1 ↔ (Arrow.diagramCode X).sgn c = true := by
  show _ ↔ (gaussOfPD X.code X.orientation).sgn c.1 = true
  rw [gaussOfPD_sgn, PD.sign]
  split_ifs with h <;> simp [h]

/-- With the columns renumbered by the successor of a short arc, `M - P` at `s`, `t` is minus the
system of the code at `s⁻¹`, `t⁻¹`. -/
theorem squareMatrix_submatrix_nxt (s t : Rˣ) :
    (X.squareMatrix s t).submatrix id (Arrow.diagramCode X).nxt =
      -(1 - (GaussCode.crossingBlocks s⁻¹ t⁻¹ (Arrow.diagramCode X).sgn).submatrix id
        (Arrow.diagramCode X).nxt) := by
  set G := Arrow.diagramCode X
  ext p q
  have hj : (if X.JoinedTo p (G.nxt q) then (1 : R) else 0) = if p = q then 1 else 0 :=
    if_congr ((joinedTo_iff X _ _).trans G.nxt.injective.eq_iff) rfl rfl
  rw [neg_sub, Matrix.sub_apply, submatrix_apply, submatrix_apply, one_apply, ← hj]
  simp only [OrientedDiagram.squareMatrix, submatrix_apply, id_eq,
    OrientedDiagram.relationMatrix, sign_eq_one_iff, GaussCode.crossingBlocks, of_apply]
  congr 1
  obtain ⟨c, α⟩ := p
  generalize G.nxt q = r
  obtain ⟨c', β⟩ := r
  by_cases hc : c = c'
  · subst hc
    cases hs : G.sgn c <;> cases α <;> cases β <;>
      simp [GaussCode.signUnit, mul_comm]
  · simp [hc]

/-- The determinant of `M - P` at `s`, `t` is that of the code at `s⁻¹`, `t⁻¹` up to a unit. -/
theorem associated_det_squareMatrix (s t : Rˣ) :
    Associated (X.squareMatrix s t).det
      (transferDet (Arrow.diagramCode X).nxt
        (GaussCode.crossingBlocks s⁻¹ t⁻¹ (Arrow.diagramCode X).sgn)) := by
  refine (associated_det_submatrix (Equiv.refl _) (Arrow.diagramCode X).nxt _).symm.trans ?_
  show Associated ((X.squareMatrix s t).submatrix id (Arrow.diagramCode X).nxt).det _
  rw [squareMatrix_submatrix_nxt, det_neg]
  exact associated_unit_mul_left _ _ (isUnit_one.neg.pow _)

end Virtual.Alexander
