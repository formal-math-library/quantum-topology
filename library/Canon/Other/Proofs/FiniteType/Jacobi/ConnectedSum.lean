import Canon.Other.Proofs.FiniteType.Jacobi.Closure
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Widen

/-!
# Connected sum of Jacobi diagrams on a circle

Diagrams on a circle are cut open, stacked and closed again.

## Main definitions

* `Canon.FiniteType.connectedSum`: the product `#` on closed diagrams on a circle.
* `Canon.FiniteType.connectedSumAction`: the action of closed diagrams on a circle on mixed
  diagrams with that circle as skeleton.
-/

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

noncomputable section

variable (R : Type*) [CommRing R] {X : Skeleton} {C : Type*}

namespace JacobiSpace

theorem linearCombination_cls_widen (r : JacobiDiagram X Empty →₀ R)
    (hr : r ∈ jacobiRelations R) :
    Finsupp.linearCombination R (fun D => cls R (D.widen C)) r = 0 := by
  rcases hr with ((⟨D, D', ⟨i⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, a, w, b, huw, h, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩ <;>
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
  · rw [cls_eq_of_iso (R := R) (i.widen (C := C)), sub_self]
  · exact (congrArg (cls R (D.widen C) + ·) (cls_flipVertex (D.widen C) w)).trans
      (add_neg_cancel _)
  · exact cls_ihx (D.widen C) huw h
  · rw [T.widen_mergePoints x p hp]
    erw [cls_stu]
    exact by
      show cls R (T.widen C) - cls R ((T.widen C).swapPoints x p hp) - cls R (T.widen C) +
        cls R ((T.widen C).swapPoints x p hp) = 0
      abel

/-- A closed diagram read as a mixed one without legs. -/
def widen : ClosedJacobiSpace R X →ₗ[R] StarredSpace R X C :=
  JacobiModule.lift (fun D => cls R (D.1.widen C)) fun r hr =>
    (Finsupp.linearCombination_mapDomain (v' := fun D => cls R (JacobiDiagram.widen D C)) R
      Subtype.val r).symm.trans (linearCombination_cls_widen R _ hr)

theorem widen_mk (D : JacobiDiagram X Empty) (h : D.HasNoClosedComponent) :
    widen R (C := C) (JacobiModule.mk D h) = cls R (D.widen C) :=
  JacobiModule.lift_mk _ _ D h

theorem stackProduct_widen_mem_linkRelations [DecidableEq C] {m : ℕ}
    (a : ClosedJacobiSpace R (Skeleton.strands m)) {v : StarredSpace R (Skeleton.strands m) C}
    (hv : v ∈ linkRelations R) : stackProduct (widen R a) v ∈ linkRelations R := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  | mem u hu =>
    obtain ⟨E, l, y, h, hE, rfl⟩ := hu
    suffices hzero : (linkRelations R).mkQ ∘ₗ (stackProduct.flip
        (∑ b : {b : Fin E.numLegs // b ≠ l ∧ E.colour b = y},
          JacobiModule.mk (E.graft l b b.2.1) (h b))) ∘ₗ widen R = 0 from
      (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hzero a)
    refine JacobiModule.linearMap_ext fun D hD => (Submodule.Quotient.mk_eq_zero _).2 ?_
    have hD' : (D.widen C).HasNoClosedComponent := hD
    rw [LinearMap.comp_apply, LinearMap.flip_apply, widen_mk, cls_of hD', map_sum]
    let l' : Fin ((D.widen C).stack E).numLegs := l.natAdd _
    refine Submodule.subset_span ⟨(D.widen C).stack E, l', y,
      fun b => (((D.widen C).stack E).hasNoClosedComponent_graft _ _ _).2 (hD'.stack hE),
      hD'.stack hE, ?_⟩
    let G : {b : Fin E.numLegs // b ≠ l ∧ E.colour b = y} →
        {b : Fin ((D.widen C).stack E).numLegs //
          b ≠ l' ∧ ((D.widen C).stack E).colour b = y} := fun b =>
      ⟨b.1.natAdd _, fun h => b.2.1 (Fin.natAdd_injective _ _ h),
        (Fin.append_right (D.widen C).colour E.colour b.1).trans b.2.2⟩
    refine Fintype.sum_bijective G ⟨fun p q h => Subtype.ext (Fin.natAdd_injective _ _
      (congrArg Subtype.val h)), fun b => ?_⟩ _ _ fun b => ?_
    · obtain ⟨j | j, hj⟩ := finSumFinEquiv.surjective b.1
      · exact (D.colour j).elim
      · rw [finSumFinEquiv_apply_right] at hj
        refine ⟨⟨j, fun h => b.2.1 (hj ▸ h ▸ rfl), ?_⟩, Subtype.ext hj⟩
        rw [← Fin.append_right (D.widen C).colour E.colour j]
        exact (congrArg ((D.widen C).stack E).colour hj).trans b.2.2
    · rw [stackProduct_mk]
      exact JacobiModule.mk_eq_of_iso _ _ (Classical.choice
        ((D.widen C).stack_graft E D.numLegs_eq_zero l b.1 b.2.1))

end JacobiSpace

variable [Invertible (2 : R)]

/-- The connected sum `#` of closed Jacobi diagrams on a circle: both are cut open anywhere, one
is stacked on the other, and the result is closed.


-/
def connectedSum : ClosedJacobiSpace R Skeleton.circle →ₗ[R]
    ClosedJacobiSpace R Skeleton.circle →ₗ[R] ClosedJacobiSpace R Skeleton.circle :=
  (stackProduct.compl₁₂ (closingEquiv R).symm.toLinearMap (closingEquiv R).symm.toLinearMap).compr₂
    (closingEquiv R).toLinearMap

/-- The module structure of `C(x | y₁, …)` over `C(x)`: connected sum along the circle `x`.


-/
def connectedSumAction [DecidableEq C] : ClosedJacobiSpace R Skeleton.circle →ₗ[R]
    MixedJacobiSpace R Skeleton.circle C →ₗ[R] MixedJacobiSpace R Skeleton.circle C where
  toFun a := (mixedClosingEquiv R).toLinearMap ∘ₗ
    Submodule.mapQ (linkRelations R) (linkRelations R)
      (stackProduct (widen R ((closingEquiv R).symm a)))
      (fun _ hv => stackProduct_widen_mem_linkRelations R _ hv) ∘ₗ
    (mixedClosingEquiv R).symm.toLinearMap
  map_add' a b := by
    refine LinearMap.ext fun u => ?_
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ ((mixedClosingEquiv R).symm u)
    simp [← hv]
  map_smul' c a := by
    refine LinearMap.ext fun u => ?_
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ ((mixedClosingEquiv R).symm u)
    simp [← hv]

theorem connectedSum_closingEquiv (a b : ClosedJacobiSpace R Skeleton.interval) :
    connectedSum R (closingEquiv R a) (closingEquiv R b) = closingEquiv R (a * b) := by
  simp [connectedSum, mul_def]

theorem connectedSumAction_mixedClosingEquiv [DecidableEq C]
    (a : ClosedJacobiSpace R Skeleton.interval) (u : StarredSpace R Skeleton.interval C) :
    connectedSumAction R (closingEquiv R a)
        (mixedClosingEquiv R ((linkRelations R).mkQ u)) =
      mixedClosingEquiv R ((linkRelations R).mkQ (widen R a * u)) := by
  simp [connectedSumAction, mul_def]

end

end Canon.FiniteType
