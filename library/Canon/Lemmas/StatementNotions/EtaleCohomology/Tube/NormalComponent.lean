import Canon.Lemmas.StatementNotions.EtaleCohomology.Dedekind

/-!
# Components of étale algebras over normal domains

An étale algebra over a Noetherian normal domain is a finite product of normal domains. So every
homomorphism from it to a local ring factors through a normal domain.

## Main results

* `EtaleTube.exists_algEquiv_pi_isIntegrallyClosed`: the product.
* `EtaleTube.exists_isIntegrallyClosed_factor`: the factorisation.
-/

universe u v

open TensorProduct Algebra.TensorProduct Polynomial StatementNotions.EtaleCohomology

namespace StatementNotions.EtaleTube

/-- An étale algebra over a Noetherian normal domain is a finite product of normal domains. -/
theorem exists_algEquiv_pi_isIntegrallyClosed (A E : Type u) [CommRing A] [CommRing E] [IsDomain A]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [Algebra A E] [Algebra.Etale A E] :
    ∃ (ι : Type u) (_ : Finite ι) (D : ι → Type u) (_ : ∀ i, CommRing (D i))
      (_ : ∀ i, Algebra A (D i)) (_ : E ≃ₐ[A] ∀ i, D i),
      ∀ i, IsDomain (D i) ∧ IsIntegrallyClosed (D i) ∧ Algebra.Etale A (D i) := by
  classical
  let F := FractionRing A
  obtain ⟨ι, _, L, _, _, e, -⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod F (F ⊗[A] E)).1 inferInstance
  cases nonempty_fintype ι
  let (i : ι) : Algebra A (L i) := Algebra.compHom _ (algebraMap A F)
  have (i : ι) : IsScalarTower A F (L i) := .of_algebraMap_eq' rfl
  let f : E →ₐ[A] ∀ i, L i := (e.toAlgHom.restrictScalars A).comp includeRight
  have hf : Function.Injective f :=
    e.injective.comp (includeRight_injective (IsFractionRing.injective A F))
  let g (i : ι) : E →ₐ[A] L i := (Pi.evalAlgHom A L i).comp f
  -- elements of the product that are integral over `E` lie in `E`
  have hint (v : ∀ i, L i) (p : E[X]) (hp : p.Monic) (hv : eval₂ (f : E →+* ∀ i, L i) v p = 0) :
      ∃ x, f x = v := by
    obtain ⟨x, hx⟩ := exists_one_tmul_eq_of_isIntegralElem (R := A) (S := E) (F := F)
      (v := e.symm v) ⟨p, hp, e.injective (by
        have := hom_eval₂ p (includeRight : E →ₐ[A] F ⊗[A] E).toRingHom
          (e : F ⊗[A] E →+* ∀ i, L i) (e.symm v)
        rw [map_zero]
        refine this.trans ?_
        rw [← hv]
        congr 1
        exact e.apply_symm_apply v)⟩
    exact ⟨x, (congrArg e hx).trans (e.apply_symm_apply _)⟩
  have hid (i : ι) : ∃ x, f x = Pi.single i 1 := hint _ (X ^ 2 - X)
    (monic_X_pow_sub (degree_X_le.trans_lt (by norm_num))) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_X, pow_two, ← Pi.single_mul, mul_one, sub_self])
  choose x hx using hid
  let h : E →ₐ[A] ∀ i, (g i).range := AlgHom.pi fun i => (g i).rangeRestrict
  have hh : Function.Bijective h := by
    refine ⟨fun y z hyz => hf (funext fun i => congrArg Subtype.val (congrFun hyz i)), fun y => ?_⟩
    choose z hz using fun i => (y i).2
    refine ⟨∑ i, x i * z i, funext fun j => Subtype.ext ?_⟩
    change g j (∑ i, x i * z i) = y j
    have hxj (i : ι) : g j (x i) = (Pi.single i 1 : ∀ i, L i) j := congrFun (hx i) j
    rw [map_sum, Finset.sum_eq_single j, map_mul, hxj, Pi.single_eq_same, one_mul]
    · exact hz j
    · intro i _ hij
      rw [map_mul, hxj, Pi.single_eq_of_ne' hij, zero_mul]
    · simp
  let e' : E ≃ₐ[A] ∀ i, (g i).range := .ofBijective h hh
  have h1 := (Algebra.FormallyEtale.pi_iff _).1 (Algebra.FormallyEtale.of_equiv e')
  refine ⟨ι, inferInstance, fun i => (g i).range, inferInstance, inferInstance, e',
    fun i => ⟨inferInstance, ?_, h1 i, ?_⟩⟩
  · let K := FractionRing (g i).range
    let val : (g i).range →+* L i := (g i).range.val
    have hval : Function.Injective val := Subtype.val_injective
    let j : K →+* L i := IsFractionRing.lift hval
    have hj (d : (g i).range) : j (algebraMap _ K d) = d := IsFractionRing.lift_algebraMap hval d
    refine (isIntegrallyClosed_iff K).2 fun {y} ⟨P, hP, hy⟩ => ?_
    -- a monic polynomial over `E` that kills `j y` in the component `i`
    obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic
      (f := ((g i).rangeRestrict : E →+* (g i).range))
      ((lifts_iff_coeff_lifts P).2 fun n => (g i).rangeRestrict_surjective _) hP
    have hyP : eval₂ (g i : E →+* L i) (j y) Q = 0 := by
      have h2 := hom_eval₂ P (algebraMap (g i).range K) j y
      rw [hy, map_zero, show j.comp (algebraMap (g i).range K) = val from RingHom.ext hj, ← hQ,
        eval₂_map] at h2
      exact h2.symm
    obtain ⟨z, hz⟩ := hint (Pi.single i (j y)) (X * Q) (monic_X.mul hQm) (by
      rw [eval₂_mul, eval₂_X]
      funext k
      rcases eq_or_ne k i with rfl | hk
      · have h2 := hom_eval₂ Q (f : E →+* ∀ i, L i) (Pi.evalRingHom L k) (Pi.single k (j y))
        rw [Pi.evalRingHom_apply, Pi.evalRingHom_apply, Pi.single_eq_same] at h2
        rw [Pi.mul_apply, h2]
        exact (congrArg _ hyP).trans (mul_zero _)
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hk, zero_mul]
        rfl)
    refine ⟨(g i).rangeRestrict z, j.injective ?_⟩
    rw [hj]
    exact (congrFun hz i).trans (Pi.single_eq_same i _)
  have : Algebra.FiniteType A (g i).range :=
    .of_surjective (g i).rangeRestrict (g i).rangeRestrict_surjective
  exact Algebra.FinitePresentation.of_finiteType.1 inferInstance

/-- A homomorphism `φ` from an étale algebra `E` over a Noetherian normal domain to a local ring
factors through a normal domain, the quotient of `E` by an idempotent. -/
theorem exists_isIntegrallyClosed_factor {A E : Type u} {C : Type v} [CommRing A] [CommRing E]
    [CommRing C] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] [Algebra A E]
    [Algebra.Etale A E] [IsLocalRing C] (φ : E →+* C) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra A D) (ψ : E →ₐ[A] D) (φ' : D →+* C) (ε : E),
      (IsDomain D ∧ IsIntegrallyClosed D ∧ Algebra.Etale A D) ∧ Function.Surjective ψ ∧
        (∀ x, φ' (ψ x) = φ x) ∧ φ ε = 1 ∧ ψ ε = 1 ∧ ∀ x, ψ x = 0 ↔ ε * x = 0 := by
  classical
  obtain ⟨ι, _, D, _, _, e, hD⟩ := exists_algEquiv_pi_isIntegrallyClosed A E
  cases nonempty_fintype ι
  let s (i : ι) : E := e.symm (Pi.single i 1)
  have hs (i : ι) (x : E) : s i * x = e.symm (Pi.single i (e x i)) := e.injective (by
    rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj])
  obtain ⟨i, hi⟩ : ∃ i, φ (s i) = 1 := by
    by_contra! hno
    have h0 (i : ι) : φ (s i) = 0 := by
      have hid : φ (s i) * (1 - φ (s i)) = 0 := by
        have : s i * s i = s i := by
          rw [hs i (s i), e.apply_symm_apply, Pi.single_eq_same]
        rw [mul_sub, mul_one, ← map_mul, this, sub_self]
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (φ (s i)) with h | h
      · exact absurd (sub_eq_zero.1 (h.mul_right_eq_zero.1 hid)).symm (hno i)
      · exact h.mul_left_eq_zero.1 hid
    have h1 : ∑ i, s i = 1 := e.injective (by
      rw [map_sum, map_one]
      simp only [s, AlgEquiv.apply_symm_apply]
      exact Finset.univ_sum_single (1 : ∀ i, D i))
    have := congrArg φ h1
    rw [map_sum, map_one, Finset.sum_eq_zero fun i _ => h0 i] at this
    exact zero_ne_one this
  let φ' : D i →+* C :=
    { toFun d := φ (e.symm (Pi.single i d))
      map_one' := hi
      map_mul' a b := by rw [Pi.single_mul, map_mul, map_mul]
      map_zero' := by rw [Pi.single_zero, map_zero, map_zero]
      map_add' a b := by rw [Pi.single_add, map_add, map_add] }
  refine ⟨D i, inferInstance, inferInstance, (Pi.evalAlgHom A D i).comp e.toAlgHom, φ', s i, hD i,
    fun d => ⟨e.symm (Pi.single i d), ?_⟩, fun x => ?_, hi, ?_, fun x => ?_⟩
  · exact (congrFun (e.apply_symm_apply _) i).trans (Pi.single_eq_same i d)
  · exact (congrArg φ (hs i x).symm).trans (by rw [map_mul, hi, one_mul])
  · exact (congrFun (e.apply_symm_apply _) i).trans (Pi.single_eq_same i 1)
  · rw [hs, map_eq_zero_iff _ e.symm.injective, Pi.single_eq_zero_iff]
    rfl

end StatementNotions.EtaleTube
