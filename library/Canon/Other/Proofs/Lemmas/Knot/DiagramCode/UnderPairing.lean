import Canon.Other.Proofs.Knot.LinkingNumber.DiagramMatrix
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.EulerFormula
import Canon.Other.Proofs.Lemmas.Knot.Cable.Faces

/-!
# The passages under a component of a planar diagram

Weights of the visits that do not change on the way round the link make a circulation, so in a
planar diagram the signed products of the lower weight of one with the upper weight of the other
sum to a symmetric form. So the linking numbers may be counted at the passages under one of the
components.
-/

noncomputable section

open Finset

namespace Canon.LinkDiagram

variable (D : LinkDiagram)

/-- The linking matrix counted at the passages of the first component under the second. -/
def underMatrix : Matrix D.Component D.Component ℤ := fun x y =>
  ∑ c, if D.componentAt (c, false) = x ∧ D.componentAt (c, true) = y then D.sign c else 0

/-- The passages under and over a component make the doubled linking matrix. -/
theorem underMatrix_add_transpose (x y : D.Component) :
    D.underMatrix x y + D.underMatrix y x = D.doubledLinkingMatrix x y := by
  simp only [underMatrix, doubledLinkingMatrix, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_add, mul_ite, mul_ite, mul_one, mul_zero, add_comm]
  simp only [and_comm]

variable {D}

/-- In a planar diagram weights of the visits that do not change on the way round the link have
a potential on the faces: it jumps by the weight across each edge, from its right to its left. -/
theorem exists_potential (hD : D.IsPlanar) {z : Fin D.numCrossings × Bool → ℤ}
    (hz : ∀ v, z (D.nextVisit v) = z v) :
    ∃ ψ : Fin D.numCrossings × Fin 4 → ℝ, (∀ x, ψ (D.turn (D.edge x)) = ψ x) ∧
      ∀ x, ψ (D.turn x) = ψ x +
        if D.isOutgoing x then (z (D.visitOfSlot x) : ℝ) else -(z (D.visitOfSlot x) : ℝ) := by
  classical
  let f : Fin D.numCrossings × Fin 4 → ℝ := fun x =>
    if D.isOutgoing x then (z (D.visitOfSlot x) : ℝ) else -(z (D.visitOfSlot x) : ℝ)
  have hedge : ∀ x, f (D.edge x) = -f x := by
    intro x
    have key : ∀ w, D.isOutgoing w = true →
        z (D.visitOfSlot (D.edge w)) = z (D.visitOfSlot w) := fun w hw => by
      have he : D.nextVisit (D.visitOfSlot w) = D.visitOfSlot (D.edge w) :=
        congrArg (fun s => D.visitOfSlot (D.edge s)) (D.outSlot_visitOfSlot hw)
      rw [← he, hz]
    simp only [f, D.isOutgoing_edge]
    cases h : D.isOutgoing x
    · have := key (D.edge x) (by rw [D.isOutgoing_edge, h]; rfl)
      rw [D.edge_edge] at this
      simp [this]
    · simp [key x h]
  have hsum : ∀ c, ∑ s, f (c, s) = 0 := fun c => by
    cases h : D.isPositive c <;>
      simp [f, Fin.sum_univ_four, isOutgoing, visitOfSlot, h]
  have heq : LinearMap.range D.faceDifference = D.circulations := by
    refine Submodule.eq_of_le_of_finrank_le
      (fun w ⟨g, hg⟩ => hg ▸ D.faceDifference_mem_circulations g) ?_
    have h1 := D.finrank_range_faceDifference
    have h2 := D.finrank_circulations
    have h3 : D.numFaces = D.numCrossings + 2 * numClassesUnder D.edge D.turn := hD
    omega
  obtain ⟨g, hg⟩ : f ∈ LinearMap.range D.faceDifference :=
    heq ▸ UnorientedDiagram.mem_circulations_iff.2 ⟨hedge, hsum⟩
  let ψ : Fin D.numCrossings × Fin 4 → ℝ := fun x => g (Quotient.mk'' x)
  have hψ : ∀ x, ψ (D.edge x) - ψ x = f x := fun x => congrFun hg x
  have hface : ∀ x, ψ (D.turn (D.edge x)) = ψ x := fun x =>
    congrArg g (Quotient.sound (Relation.EqvGen.rel x (D.turn (D.edge x))
      (Or.inl rfl : (fun y => D.turn (D.edge y)) x = _ ∨ _))).symm
  have hstep : ∀ x, ψ (D.turn x) = ψ x + f x := fun x => by
    have := hface (D.edge x)
    rw [D.edge_edge] at this
    rw [this, ← hψ x]; ring
  exact ⟨ψ, hface, hstep⟩

/-- In a planar diagram the potential on the left of the way round changes at a crossing by the
weight of the strand crossed, and is the same on both strands that enter where both weights
vanish. -/
theorem exists_leftPotential (hD : D.IsPlanar) {z : Fin D.numCrossings × Bool → ℤ}
    (hz : ∀ v, z (D.nextVisit v) = z v) :
    ∃ left : Fin D.numCrossings × Bool → ℝ, ∀ c,
      left (D.nextVisit (c, false)) = left (c, false) + D.sign c * z (c, true) ∧
      left (D.nextVisit (c, true)) = left (c, true) - D.sign c * z (c, false) ∧
      (z (c, false) = 0 → z (c, true) = 0 → left (c, true) = left (c, false)) := by
  classical
  obtain ⟨ψ, hface, hstep⟩ := exists_potential hD hz
  -- the potential on the left of the way round
  let left : Fin D.numCrossings × Bool → ℝ := fun v => ψ (v.1, D.inSlot v.1 v.2)
  have hleft : ∀ v, left (D.nextVisit v) = ψ (D.turn (v.1, D.outSlot v.1 v.2)) := fun v => by
    have h : ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) =
        D.edge (v.1, D.outSlot v.1 v.2) := (D.edge_outSlot v.1 v.2).symm
    show ψ _ = _
    rw [h, ← hface, D.edge_edge]
  refine ⟨left, fun c => ?_⟩
  have h0 := hstep (c, 0)
  have h1 := hstep (c, 1)
  have h2 := hstep (c, 2)
  have h3 := hstep (c, 3)
  rw [hleft, hleft]
  cases h : D.isPositive c <;>
    simp [left, inSlot, outSlot, isOutgoing, visitOfSlot, UnorientedDiagram.turn, sign, h]
      at h0 h1 h2 h3 ⊢ <;>
    refine ⟨by linarith, by linarith, fun e e' => ?_⟩ <;> simp [e, e'] at h0 h1 h2 h3 <;> linarith

/-- In a planar diagram every pairing of lower with upper weights that are constant along the
components is symmetric. -/
theorem sum_sign_mul_comm (hD : D.IsPlanar) {y z : Fin D.numCrossings × Bool → ℤ}
    (hy : ∀ v, y (D.nextVisit v) = y v) (hz : ∀ v, z (D.nextVisit v) = z v) :
    ∑ c, D.sign c * (y (c, false) * z (c, true)) = ∑ c, D.sign c * (z (c, false) * y (c, true)) := by
  classical
  obtain ⟨left, hleft⟩ := exists_leftPotential hD hz
  have hdiff : ∀ c,
      left (D.nextVisit (c, false)) = left (c, false) + D.sign c * z (c, true) ∧
      left (D.nextVisit (c, true)) = left (c, true) - D.sign c * z (c, false) :=
    fun c => ⟨(hleft c).1, (hleft c).2.1⟩
  have htot : ∑ v, (y v : ℝ) * (left (D.nextVisit v) - left v) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Equiv.sum_comp D.nextVisit fun v => (y v : ℝ) * left v)
    exact sum_congr rfl fun v _ => by rw [hy]
  rw [Fintype.sum_prod_type] at htot
  simp only [Fintype.sum_bool, hdiff, add_sub_cancel_left, sub_sub_cancel_left] at htot
  have h := htot
  rw [sum_add_distrib] at h
  have hR : ((∑ c, D.sign c * (y (c, false) * z (c, true)) : ℤ) : ℝ) =
      ((∑ c, D.sign c * (z (c, false) * y (c, true)) : ℤ) : ℝ) := by
    push_cast
    have e1 : ∑ c, (y (c, true) : ℝ) * -((D.sign c : ℝ) * z (c, false)) =
        -∑ c, (D.sign c : ℝ) * ((z (c, false) : ℝ) * y (c, true)) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun c _ => by ring
    have e2 : ∑ c, (y (c, false) : ℝ) * ((D.sign c : ℝ) * z (c, true)) =
        ∑ c, (D.sign c : ℝ) * ((y (c, false) : ℝ) * z (c, true)) :=
      sum_congr rfl fun c _ => by ring
    rw [e1, e2] at h
    linarith
  exact_mod_cast hR

/-- In a planar diagram the linking numbers counted at the passages under are symmetric. -/
theorem underMatrix_isSymm (hD : D.IsPlanar) : D.underMatrix.IsSymm := by
  refine Matrix.IsSymm.ext fun x y => ?_
  have h := sum_sign_mul_comm hD (y := fun v => if D.componentAt v = x then (1 : ℤ) else 0)
    (z := fun v => if D.componentAt v = y then (1 : ℤ) else 0)
    (fun v => by rw [D.componentAt_nextVisit]) (fun v => by rw [D.componentAt_nextVisit])
  simp only [mul_ite, mul_one, mul_zero, ← ite_and] at h
  simpa [underMatrix, and_comm] using h.symm

/-- The doubled linking matrix of a planar diagram is twice that of the passages under. -/
theorem doubledLinkingMatrix_eq_two_smul (hD : D.IsPlanar) :
    D.doubledLinkingMatrix = (2 : ℤ) • D.underMatrix := by
  ext x y
  rw [← underMatrix_add_transpose, (underMatrix_isSymm hD).apply x y, Matrix.smul_apply, smul_eq_mul]
  ring

end Canon.LinkDiagram
