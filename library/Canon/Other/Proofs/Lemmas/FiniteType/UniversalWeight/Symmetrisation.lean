import Canon.Other.Proofs.FiniteType.Jacobi.MapSkeleton
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Attach
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.MapSkeleton
import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.Linear
import Canon.Other.Proofs.Lemmas.FiniteType.Weil.SymBijective

/-!
# The universal weight system and symmetrisation

The legs of one colour put on an interval in all orders have as total value, up to the number of
orders, the symmetrised polynomial value of the open diagram.

## Main definitions

* `Canon.FiniteType.JacobiDiagram.intervalAttach`: the legs of one colour put on an interval.

## Main results

* `Canon.FiniteType.UniversalWeight.sum_evalInterval_intervalAttach`: the comparison.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

variable {C C' : Type*}

namespace JacobiDiagram

/-- The legs whose colour `f` sends to `none` put on an interval in the order `o`: they are
attached to a circle and that circle is cut before the first of them. -/
def intervalAttach (D : JacobiDiagram (Skeleton.circles 0) C) (f : C → Option C')
    (o : Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour) :
    JacobiDiagram Skeleton.interval C' :=
  (D.attachLegs f o).mapSkeleton intervalToCircle.symm

variable (D : JacobiDiagram (Skeleton.circles 0) C) (f : C → Option C')
  (o : Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour)

/-- The ends after the legs are put on the interval. -/
def intervalAttachEquiv : D.Ends ≃ (D.intervalAttach f o).Ends :=
  (Equiv.ofBijective _ (Function.bijective_id.sumMap
    (attachEnd_bijective D.numPoints f D.colour o))).trans
    (Equiv.ofBijective _ (Function.bijective_id.sumMap
      (mapSkeletonEnd_bijective (D.attachLegs f o).numPoints intervalToCircle.symm)))

/-- It commutes with the edges. -/
theorem mate_intervalAttachEquiv (a : D.Ends) :
    (D.intervalAttach f o).mate (D.intervalAttachEquiv f o a) =
      D.intervalAttachEquiv f o (D.mate a) :=
  ((D.attachLegs f o).mate_mapSkeleton intervalToCircle.symm _).trans
    (congrArg _ (D.mate_attachLegs f o a))

/-- Ends at internal vertices stay. -/
theorem intervalAttachEquiv_vertexEnd (w : Fin D.numVertices) (i : Fin 3) :
    D.intervalAttachEquiv f o (vertexEnd w i) = vertexEnd w i := rfl

/-- The attached legs become the points in their order. -/
theorem intervalAttachEquiv_attached (p : Fin ((D.intervalAttach f o).numPoints (.inr 0))) :
    D.intervalAttachEquiv f o (legEnd (o (Fin.cast (by rfl) p)).1) = pointEnd (.inr 0) p := by
  apply endVal_injective
  simp [intervalAttachEquiv, attachEnd, mapSkeletonEnd, endVal, intervalToCircle]
  rfl

/-- The kept legs keep their order. -/
theorem intervalAttachEquiv_kept (q : Fin (D.intervalAttach f o).numLegs) :
    D.intervalAttachEquiv f o
      (legEnd (Finset.orderIsoOfFin (keptLegs f D.colour) rfl q).1) = legEnd q := by
  set j := Finset.orderIsoOfFin (keptLegs f D.colour) rfl q
  have hj : (j : Fin D.numLegs) ∉ attachedLegs f D.colour := fun h => by
    have h' := (Finset.mem_filter.1 j.2).2
    simp only [attachedLegs, Finset.mem_filter_univ] at h
    cases hc : f (D.colour j) <;> simp [hc] at h h'
  simp only [intervalAttachEquiv, Equiv.trans_apply, Equiv.ofBijective_apply, Sum.map_inr,
    attachEnd, dif_neg hj]
  show Sum.inr (Sum.inr _) = _
  refine congrArg (Sum.inr ∘ Sum.inr) ?_
  exact OrderIso.symm_apply_apply _ q

end JacobiDiagram

namespace Weil.MetrisedConstants

variable {R β : Type*} [CommRing R] [Algebra ℚ R] [Fintype β] [DecidableEq β]
  (g : MetrisedConstants R β)

open MvPolynomial in
/-- A multiple of a product of variables, times the number of orders, symmetrises to that
multiple of the products of generators in all orders. -/
theorem sym_factorial_smul_smul_prod_X (c : R) {k : ℕ} (a : Fin k → β) :
    g.sym ((k.factorial : R) • c • ∏ i, X (a i)) =
      ∑ σ : Equiv.Perm (Fin k), c • (List.ofFn fun p => g.gen (a (σ p))).prod := by
  rw [smul_comm, map_smul, map_smul, g.factorial_nsmul_sym_prod_X, Finset.smul_sum]

omit [DecidableEq β] in
/-- Dividing by the number of orders. -/
theorem inv_factorial_smul_factorial_smul (k : ℕ) (x : g.Env) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) • (k.factorial : R) • x = x := by
  rw [smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul, one_div_mul_cancel (by positivity),
    map_one, one_smul]

end Weil.MetrisedConstants

namespace UniversalWeight

variable {R : Type*} [CommRing R] {β : Type*} [Fintype β]

open scoped Classical in
/-- The value on the interval of the legs attached in one order, labelling by labelling. -/
theorem evalInterval_intervalAttach (f : C → Option C')
    (D : JacobiDiagram (Skeleton.circles 0) C)
    (o : Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour) :
    evalInterval R β (D.intervalAttach f o) = ∑ ℓ : Labelling D β,
      (vertexTerm R (C' := C') D ℓ.1 * ∏ q, legVar (keptColour f D.colour q)
        (ℓ.1 (legEnd (Finset.orderIsoOfFin (keptLegs f D.colour) rfl q).1))) •
      (List.ofFn fun p => (constants R C' β).gen (ℓ.1 (legEnd (o (Fin.rev p)).1))).prod := by
  rw [evalInterval, ← (labellingEquiv (D.intervalAttachEquiv f o)
    (D.mate_intervalAttachEquiv f o)).sum_comp]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hL : ∀ {a b}, D.intervalAttachEquiv f o a = b →
      ((labellingEquiv (D.intervalAttachEquiv f o) (D.mate_intervalAttachEquiv f o)) ℓ).1 b =
        ℓ.1 a := by
    rintro a _ rfl
    simp [labellingEquiv]
  refine congrArg₂ (· • ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => ?_)
    (Finset.prod_congr rfl fun q _ => ?_)) ?_
  · have h := fun i => hL (D.intervalAttachEquiv_vertexEnd f o w i)
    exact (congrArg₂ (fun r s => (constants R C' β).f r s _) (h 0) (h 1)).trans
      (congrArg _ (h 2))
  · rw [hL (D.intervalAttachEquiv_kept f o q)]
    rfl
  · simp only [hL (D.intervalAttachEquiv_attached f o _)]
    refine congrArg List.prod (List.ext_getElem (by simp; rfl) fun i hi hi' => ?_)
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
    refine congrArg (fun p => (constants R C' β).gen (ℓ.1 (legEnd (o p).1))) (Fin.ext ?_)
    simp only [List.length_ofFn, Fin.val_rev] at hi' ⊢
    show (D.intervalAttach f o).numPoints (.inr 0) - 1 - i = _
    rw [show (D.intervalAttach f o).numPoints (.inr 0) = (attachedLegs f D.colour).card from rfl]
    omega

variable [Algebra ℚ R] [DecidableEq β]

/-- The symmetrised polynomial value times the number of orders is the total value of the attached
diagrams. -/
theorem sum_evalInterval_intervalAttach (f : C → Option C')
    (D : JacobiDiagram (Skeleton.circles 0) C) :
    ∑ o, evalInterval R β (D.intervalAttach f o) =
      ((attachedLegs f D.colour).card.factorial : Coeff R C' β) •
        (constants R C' β).sym (evalPoly R β f D) := by
  classical
  simp only [evalInterval_intervalAttach]
  rw [Finset.sum_comm, ← map_smul, evalPoly, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  let o₀ := (attachedLegs f D.colour).equivFin.symm
  have hterm : polyTerm R f D ℓ.1 = (vertexTerm R (C' := C') D ℓ.1 * ∏ q, legVar
      (keptColour f D.colour q)
        (ℓ.1 (legEnd (Finset.orderIsoOfFin (keptLegs f D.colour) rfl q).1))) •
        ∏ p, MvPolynomial.X (ℓ.1 (legEnd (o₀ p).1)) := by
    rw [polyTerm, MvPolynomial.smul_eq_C_mul, map_mul, map_prod, mul_assoc]
    refine congrArg _ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j => (f (D.colour j)).isNone), mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · have hs : Finset.univ.filter (fun j => ¬(f (D.colour j)).isNone = true) =
          keptLegs f D.colour :=
        Finset.filter_congr fun j _ => by cases f (D.colour j) <;> simp
      rw [hs, ← Finset.prod_coe_sort, ← (Finset.orderIsoOfFin _ rfl).toEquiv.prod_comp]
      refine Finset.prod_congr rfl fun q _ => ?_
      have h := (Finset.mem_filter.1 (Finset.orderIsoOfFin (keptLegs f D.colour) rfl q).2).2
      exact congrArg (fun c => legPoly R c _) (Option.some_get h).symm
    · show ∏ j ∈ attachedLegs f D.colour, _ = _
      rw [← Finset.prod_coe_sort, ← o₀.prod_comp]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Option.isNone_iff_eq_none.1 (Finset.mem_filter.1 (o₀ p).2).2]
      rfl
  rw [hterm, (constants R C' β).sym_factorial_smul_smul_prod_X]
  let e : Equiv.Perm (Fin (attachedLegs f D.colour).card) ≃
      (Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour) :=
    { toFun := fun σ => (Fin.revPerm.trans σ).trans o₀
      invFun := fun o => Fin.revPerm.trans (o.trans o₀.symm)
      left_inv := fun σ => by ext; simp
      right_inv := fun o => by ext; simp }
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun σ _ => by simp [e, Equiv.trans_apply]

/-- The mean over all orders of the values of the attached diagrams is the symmetrised polynomial
value. -/
theorem smul_sum_evalInterval_intervalAttach (f : C → Option C')
    (D : JacobiDiagram (Skeleton.circles 0) C) :
    algebraMap ℚ (Coeff R C' β) (1 / ((attachedLegs f D.colour).card.factorial : ℚ)) •
        ∑ o, evalInterval R β (D.intervalAttach f o) =
      (constants R C' β).sym (evalPoly R β f D) := by
  rw [sum_evalInterval_intervalAttach]
  exact Weil.MetrisedConstants.inv_factorial_smul_factorial_smul _ _ _

end UniversalWeight

end Canon.FiniteType
