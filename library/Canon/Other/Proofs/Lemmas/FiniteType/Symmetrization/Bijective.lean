import Canon.Other.Proofs.FiniteType.Jacobi.Closure
import Canon.Other.Proofs.Lemmas.FiniteType.Symmetrization.Surjective
import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.LinkRelations
import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.Symmetrisation

/-!
# Symmetrisation is bijective

The circle is cut open, the universal value is taken in the enveloping algebra, and by the
Poincaré–Birkhoff–Witt isomorphism it is a polynomial, from which the functional of open diagrams
recovers the open diagram. Link relations go to link relations on the way, so symmetrisation of one
label is bijective modulo link relations, and `χ : B → C` is bijective.

## Main definitions

* `Canon.FiniteType.UniversalWeight.intervalInverse`: the inverse of symmetrisation in one degree,
  on the interval.

## Main results

* `Canon.FiniteType.mixedSymmetrization_bijective`, `Canon.FiniteType.chi_bijective`.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C C' : Type*}

namespace UniversalWeight

variable (R) (β : Type*) [Fintype β] [DecidableEq β]

/-- Symmetrisation as an isomorphism from polynomials to the enveloping algebra. -/
def symEquiv (C' : Type*) :
    MvPolynomial β (Coeff R C' β) ≃ₗ[Coeff R C' β] (constants R C' β).Env :=
  LinearEquiv.ofBijective (constants R C' β).sym (constants R C' β).sym_bijective

/-- The inverse of symmetrisation in degree `d`, on diagrams on the interval: the universal value,
read as a polynomial, under the functional of open diagrams. -/
def intervalInverse (e : C ≃ Option C') (d : ℕ) :
    StarredSpace R Skeleton.interval C' →ₗ[R] OpenJacobiSpace R C :=
  legFunctional R β e d ∘ₗ (symEquiv R β C').symm.toLinearMap.restrictScalars R ∘ₗ
    evalIntervalMap R β

variable {R β} {d : ℕ}

omit [DecidableEq β] in
/-- The functional on a coefficient times a polynomial. -/
theorem legFunctional_smul (e : C ≃ Option C') (s : Coeff R C' β)
    (q : MvPolynomial β (Coeff R C' β)) :
    legFunctional R β e d (s • q) = openFunctional R β d
      (liftCoeff (R := R) (constants R C β) (fun c => legVar (e.symm (some c))) s *
        joinLegs R β e q) := by
  refine congrArg (openFunctional R β d) ?_
  show joinLegs R β e (s • q) = _
  rw [MvPolynomial.smul_eq_C_mul, map_mul, joinLegs, MvPolynomial.eval₂Hom_C]
  rfl

open scoped Classical in
/-- The inverse takes the mean over all orders back to the diagram in its degree. -/
theorem intervalInverse_attach (hN : 3 * d < Fintype.card β) (e : C ≃ Option C')
    (D : JacobiDiagram (Skeleton.circles 0) C) (hD : D.HasNoClosedComponent) :
    intervalInverse R β e d (orderWeight R e D.colour • ∑ o, cls R (D.intervalAttach e o)) =
      if D.degree = d then cls R D else 0 := by
  have hev : evalIntervalMap R β
      (orderWeight R e D.colour • ∑ o, cls R (D.intervalAttach e o)) =
      (constants R C' β).sym (evalPoly R β e D) := by
    rw [map_smul, map_sum, ← smul_sum_evalInterval_intervalAttach e D, orderWeight,
      IsScalarTower.algebraMap_apply ℚ R (Coeff R C' β),
      algebraMap_smul]
    refine congrArg _ (Finset.sum_congr rfl fun o _ => ?_)
    have hh : (D.intervalAttach e o).HasNoClosedComponent :=
      (hD.reboundary _ _ (attachEnd_bijective D.numPoints e D.colour o)).reboundary _ _
        (mapSkeletonEnd_bijective (D.attachLegs e o).numPoints intervalToCircle.symm)
    rw [cls_of hh, evalIntervalMap_mk]
  simp only [intervalInverse, LinearMap.comp_apply, hev, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe]
  rw [show (symEquiv R β C').symm ((constants R C' β).sym (evalPoly R β e D)) = evalPoly R β e D
    from (symEquiv R β C').symm_apply_apply _]
  exact legFunctional_evalPoly hN e D

omit [DecidableEq β] in
/-- Polynomials with coefficients made of structure constants join to elements without legs of any
colour but the symmetrised one. -/
theorem joinLegs_mem_avoiding (e : C ≃ Option C') (y : C') {q : MvPolynomial β (Coeff R C' β)}
    (hq : ∀ m, q.coeff m ∈ Algebra.adjoin ℚ
      ({x | ∃ a b c, x = (constants R C' β).f a b c} : Set (Coeff R C' β))) :
    joinLegs R β e q ∈ avoiding R β (e.symm (some y)) := by
  have hx : ∀ a, (legVar (e.symm none) a : Coeff R C β) ∈ avoiding R β (e.symm (some y)) :=
    fun a => by
      rw [avoiding]
      exact Algebra.subset_adjoin (Or.inr ⟨e.symm none, a,
        fun h => Option.some_ne_none y (e.symm.injective h).symm, rfl⟩)
  rw [q.as_sum, map_sum]
  refine Subalgebra.sum_mem _ fun m _ => ?_
  rw [joinLegs, MvPolynomial.eval₂Hom_monomial]
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.prod_mem _ fun a _ => Subalgebra.pow_mem _ (hx a) _)
  have h : ∀ x ∈ Algebra.adjoin ℚ ({x | ∃ a b c, x = (constants R C' β).f a b c} :
      Set (Coeff R C' β)), (liftCoeff (R := R) (constants R C β)
        fun c => legVar (e.symm (some c))).toRingHom x ∈ avoiding R β (e.symm (some y)) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, b, c, rfl⟩ := hx
      rw [avoiding]
      exact Algebra.subset_adjoin (Or.inl ⟨a, b, c, liftCoeff_f _ _ a b c⟩)
    | algebraMap r =>
      rw [RingHom.map_rat_algebraMap]
      exact Subalgebra.algebraMap_mem _ r
    | add x x' _ _ hx hx' => rw [map_add]; exact Subalgebra.add_mem _ hx hx'
    | mul x x' _ _ hx hx' => rw [map_mul]; exact Subalgebra.mul_mem _ hx hx'
  exact h _ (hq m)

/-- The inverse takes link relations to link relations. -/
theorem intervalInverse_mem_linkRelations [DecidableEq C] [DecidableEq C'] (e : C ≃ Option C')
    {v : StarredSpace R Skeleton.interval C'} (hv : v ∈ linkRelations R) :
    intervalInverse R β e d v ∈ linkRelations R := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  | mem u hu =>
    obtain ⟨D, a, y, h, hD, rfl⟩ := hu
    classical
    set g := constants R C' β
    let word : Labelling D β → List β := fun ℓ =>
      (List.ofFn fun p => ℓ.1 (pointEnd (.inr 0) p)).reverse
    choose q hq hqs using fun ℓ : Labelling D β => g.exists_sym_eq_prod
      (Algebra.adjoin ℚ ({x | ∃ a b c, x = g.f a b c} : Set (Coeff R C' β)))
      (fun a b c => Algebra.subset_adjoin ⟨a, b, c, rfl⟩) (word ℓ)
    let s : Labelling D β → Coeff R C' β := fun ℓ =>
      linkSum (fun w => tripleAt ℓ.1 w) D.colour (fun j => ℓ.1 (legEnd j)) a y
    have hev : evalIntervalMap R β (∑ b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y},
        JacobiModule.mk (D.graft a b b.2.1) (h b)) = g.sym (∑ ℓ, s ℓ • q ℓ) := by
      simp only [map_sum, map_smul, hqs, evalIntervalMap_mk, ← wordValue_reverse_prod,
        wordValue_graft, s, linkSum, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr (by convert rfl) fun x _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      rfl
    simp only [intervalInverse, LinearMap.comp_apply, hev, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_coe]
    rw [show (symEquiv R β C').symm (g.sym (∑ ℓ, s ℓ • q ℓ)) = ∑ ℓ, s ℓ • q ℓ
      from (symEquiv R β C').symm_apply_apply _, map_sum]
    refine Submodule.sum_mem _ fun ℓ _ => ?_
    rw [legFunctional_smul, mul_comm]
    have hs : liftCoeff (R := R) (constants R C β) (fun c => legVar (e.symm (some c))) (s ℓ) =
        linkSum (fun w => tripleAt ℓ.1 w) (fun j => e.symm (some (D.colour j)))
          (fun j => ℓ.1 (legEnd j)) a (e.symm (some y)) := by
      simp only [s, linkSum, graftTerm, map_sum, map_mul, map_prod, liftCoeff_f, liftCoeff_legVar]
      exact Fintype.sum_equiv ((Equiv.refl _).subtypeEquiv fun b => by simp) _ _ fun b => rfl
    rw [hs]
    exact openFunctional_linkSum_mem (e.symm (some y)) (joinLegs_mem_avoiding e y (hq ℓ)) _ _ _ _

end UniversalWeight

namespace JacobiSpace

/-- An open element whose symmetrisation is a sum of link relations lies in every submodule to
which the inverses of symmetrisation take link relations. -/
theorem mem_of_symmetrization [DecidableEq C'] (e : C ≃ Option C')
    (K : Submodule R (OpenJacobiSpace R C))
    (hK : ∀ (n d : ℕ) {v : StarredSpace R Skeleton.interval C'}, v ∈ linkRelations R →
      UniversalWeight.intervalInverse R (Fin n) e d v ∈ K)
    {u : OpenJacobiSpace R C} (hu : symmetrizeLegs R e u ∈ linkRelations R) : u ∈ K := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (2 : R) :=
    (Invertible.map (algebraMap ℚ R) 2).copy 2 (map_ofNat (algebraMap ℚ R) 2).symm
  obtain ⟨r, rfl⟩ : ∃ r, JacobiModule.ofCombination r = u := Submodule.mkQ_surjective _ u
  set n := r.support.sup fun D => D.1.degree
  let β := Fin (3 * n + 1)
  let S : StarredSpace R Skeleton.interval C' →ₗ[R] OpenJacobiSpace R C :=
    ∑ d ∈ Finset.range (n + 1), UniversalWeight.intervalInverse R β e d
  let L : MixedJacobiSpace R Skeleton.interval C' →ₗ[R]
      OpenJacobiSpace R C ⧸ K :=
    (linkRelations R).liftQ (K.mkQ ∘ₗ S) fun v hv => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun d _ => hK _ d hv
  let T := L ∘ₗ cutCircle R ∘ₗ symmetrizeLegs R (X := Skeleton.circles 0) e
  have hT : ∀ D ∈ r.support, T (JacobiModule.mk D.1 D.2) =
      K.mkQ (JacobiModule.mk D.1 D.2) := fun D hD => by
    have hcut : cutCircle R (symmetrizeLegs R (X := Skeleton.circles 0) e
        (JacobiModule.mk D.1 D.2)) = (linkRelations R).mkQ
          (orderWeight R e D.1.colour • ∑ o, cls R (D.1.intervalAttach e o)) := by
      rw [symmetrizeLegs_mk, attachMean, attachSum, map_smul, map_sum, map_smul, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun o _ => ?_)
      have hh : (D.1.attachLegs e o).HasNoClosedComponent :=
        D.2.reboundary _ _ (attachEnd_bijective D.1.numPoints e D.1.colour o)
      rw [cls_of hh]
      exact cutCircle_mk R _ _
    simp only [T, LinearMap.comp_apply, hcut]
    show K.mkQ (S _) = _
    refine congrArg _ ?_
    rw [LinearMap.sum_apply, Finset.sum_eq_single D.1.degree]
    · rw [UniversalWeight.intervalInverse_attach (by
        have := Finset.le_sup (f := fun D => D.1.degree) hD
        simp only [β, Fintype.card_fin]
        omega) e D.1 D.2, if_pos rfl, cls_of D.2]
    · intro d hd hne
      rw [UniversalWeight.intervalInverse_attach (by
        simp only [β, Fintype.card_fin]
        have := Finset.mem_range.1 hd
        omega) e D.1 D.2, if_neg hne.symm]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le
        (Finset.le_sup (f := fun D => D.1.degree) hD))) h
  have key : T (JacobiModule.ofCombination r) =
      K.mkQ (JacobiModule.ofCombination r) := by
    have hr : JacobiModule.ofCombination (P := fun D => D.HasNoClosedComponent) r =
        ∑ D ∈ r.support, r D • JacobiModule.mk D.1 D.2 := by
      conv_lhs => rw [← Finsupp.sum_single r, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun D _ => by
        rw [← Finsupp.smul_single_one, map_smul]; rfl
    rw [hr, map_sum, map_sum]
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [map_smul, map_smul]
    exact congrArg _ (hT D hD)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← key]
  simp only [T, LinearMap.comp_apply,
    LinearMap.mem_ker.1 (cutCircle_linkRelations R hu), map_zero]

end JacobiSpace

/-- Symmetrisation of one label of open diagrams is bijective modulo link relations. -/
theorem mixedSymmetrization_bijective [DecidableEq C] [DecidableEq C'] (e : C ≃ Option C') :
    Function.Bijective (mixedSymmetrization R (X := Skeleton.circles 0) e) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, mixedSymmetrization_surjective e⟩
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ v
  exact (Submodule.Quotient.mk_eq_zero _).2 (mem_of_symmetrization e _
    (fun _ _ {_} h => UniversalWeight.intervalInverse_mem_linkRelations e h)
    ((Submodule.Quotient.mk_eq_zero _).1 hv))

/-- The symmetrisation map `χ : B → C` is bijective. -/
theorem chi_bijective : Function.Bijective (chi R) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, chi_surjective⟩
  rw [← Submodule.mem_bot R]
  refine mem_of_symmetrization (Equiv.ofUnique Unit (Option Empty)) ⊥ (fun _ _ v hv => ?_) ?_
  · rw [linkRelations_eq_bot, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact Submodule.zero_mem _
  · rw [show ((Equiv.ofUnique Unit (Option Empty)) : Unit → Option Empty) = fun _ => none from
      funext fun _ => Subsingleton.elim _ _,
      show symmetrizeLegs R (X := Skeleton.circles 0) (fun _ : Unit => (none : Option Empty)) u = 0
        from hu]
    exact Submodule.zero_mem _

end Canon.FiniteType
