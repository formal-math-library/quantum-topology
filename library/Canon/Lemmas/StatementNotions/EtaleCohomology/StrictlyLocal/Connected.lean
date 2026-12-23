import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Integral

/-!
# Connected integral algebras over strictly local rings

An integral algebra without non-trivial idempotents over a local ring with étale sections is local.
In particular the integral closure of a strictly local domain in an extension of its fraction field
is strictly local.
-/

universe u v

open IsLocalRing

namespace StatementNotions

namespace HasEtaleSections

variable (C : Type u) [CommRing C] [IsLocalRing C] [HasEtaleSections C]

/-- An integral algebra without non-trivial idempotents over a local ring with étale sections is a
local ring. -/
theorem isLocalRing_of_forall_isIdempotentElem (D : Type v) [CommRing D] [Nontrivial D]
    [Algebra C D] [Algebra.IsIntegral C D] (hD : ∀ e : D, IsIdempotentElem e → e = 0 ∨ e = 1) :
    IsLocalRing D := by
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal D
  refine .of_unique_max_ideal ⟨Q, hQ, fun Q' hQ' => (hQ'.eq_of_le hQ.ne_top fun x hx => ?_)⟩
  let A := Algebra.adjoin C {x}
  have : Algebra.IsIntegral C A := .of_injective A.val Subtype.val_injective
  have : Module.Finite C A :=
    Module.Finite.iff_fg.2 (Algebra.IsIntegral.isIntegral (R := C) x).fg_adjoin_singleton
  have : Algebra.IsIntegral A D := .tower_top C
  obtain ⟨n, e, he, h⟩ := exists_completeOrthogonalIdempotents C A
  obtain ⟨i, hi⟩ : ∃ i, e i = 1 := by
    by_contra! hne
    have h0 (i : Fin n) : e i = 0 := Subtype.ext <|
      (hD _ ((he.idem i).map A.val)).resolve_right fun h => hne i (Subtype.ext h)
    have h1 := he.complete
    simp only [h0, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  have hmem (P : Ideal A) (hP : P.IsMaximal) : e i ∉ P := by
    rw [hi]
    exact (Ideal.ne_top_iff_one P).1 hP.ne_top
  have hQA : (Q.under A).IsMaximal := inferInstance
  have hQA' : (Q'.under A).IsMaximal := inferInstance
  have heq := h i _ _ hQA' hQA (hmem _ hQA') (hmem _ hQA)
  have hx' : (⟨x, Algebra.self_mem_adjoin_singleton C x⟩ : A) ∈ Q'.under A := hx
  rw [heq] at hx'
  exact hx'

/-- A domain which is integral over a local ring with étale sections is a local ring. -/
theorem isLocalRing_of_isDomain (D : Type v) [CommRing D] [IsDomain D] [Algebra C D]
    [Algebra.IsIntegral C D] : IsLocalRing D :=
  isLocalRing_of_forall_isIdempotentElem C D fun _ he => IsIdempotentElem.iff_eq_zero_or_one.1 he

end HasEtaleSections

/-- Every domain has an integral injective extension `V` which is a domain, integrally closed, with
algebraically closed field of fractions. -/
theorem exists_isIntegrallyClosed_isAlgClosed (A : Type u) [CommRing A] [IsDomain A] :
    ∃ (V K : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : Algebra A V) (_ : Field K)
      (_ : Algebra V K), Algebra.IsIntegral A V ∧ FaithfulSMul A V ∧ IsFractionRing V K ∧
        IsIntegrallyClosed V ∧ IsAlgClosed K := by
  let K := AlgebraicClosure (FractionRing A)
  have : Algebra.IsAlgebraic A K :=
    (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := FractionRing A) (C := K)).2 inferInstance
  have hinj : Function.Injective (algebraMap A K) := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) K]
    exact (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A _)
  have hV : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_algebraic fun x hx => hinj (hx.trans (map_zero _).symm)
  refine ⟨integralClosure A K, K, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, hV, ?_, inferInstance⟩
  · exact (faithfulSMul_iff_algebraMap_injective A _).2 fun x y h => hinj (congrArg Subtype.val h)
  · refine (isIntegrallyClosed_iff K).2 fun {x} hx => ?_
    exact ⟨⟨x, isIntegral_trans (A := integralClosure A K) x hx⟩, rfl⟩

end StatementNotions
