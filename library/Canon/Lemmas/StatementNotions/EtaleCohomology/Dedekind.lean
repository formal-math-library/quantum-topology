/-
Étale algebras over normal domains and over Dedekind domains.
-/
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Étale algebras over Dedekind domains

## Main results

* `EtaleCohomology.exists_one_tmul_eq_of_isIntegralElem`: a smooth algebra over a normal domain is
  integrally closed in its base change to the fraction field.
* `EtaleCohomology.isDedekindDomain_of_formallyUnramified`: domains of finite type that are
  unramified over a Dedekind domain are Dedekind domains.
* `EtaleCohomology.exists_algEquiv_pi_isDomain`: an étale algebra over a Dedekind domain is a finite
  product of domains.
-/

universe u

open TensorProduct IsLocalRing Algebra.TensorProduct Polynomial

namespace StatementNotions.EtaleCohomology

/-- The base change of a smooth algebra `S` over a normal domain `R` to the fraction field is
integrally closed: elements integral over `S` lie in `S`. -/
theorem exists_one_tmul_eq_of_isIntegralElem {R S F : Type*} [CommRing R] [CommRing S] [Field F]
    [Algebra R S] [Algebra R F] [IsFractionRing R F] [IsIntegrallyClosed R] [Algebra.Smooth R S]
    {v : F ⊗[R] S}
    (hv : (includeRight : S →ₐ[R] F ⊗[R] S).toRingHom.IsIntegralElem v) : ∃ z : S, 1 ⊗ₜ z = v := by
  let e := Algebra.TensorProduct.comm R F S
  have h : IsIntegral S (e v) := by
    obtain ⟨p, hp, hv⟩ := hv
    refine ⟨p, hp, ?_⟩
    have h := hom_eval₂ p (includeRight : S →ₐ[R] F ⊗[R] S).toRingHom
      (e : F ⊗[R] S →+* S ⊗[R] F) v
    rw [hv, map_zero] at h
    exact h.symm
  have hz (y : S ⊗[R] integralClosure R F) :
      ∃ z : S, (toIntegralClosure R S F y : S ⊗[R] F) = z ⊗ₜ 1 := by
    induction y with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by rw [map_add, AddMemClass.coe_add, hx', hy', add_tmul]⟩
    | tmul s b =>
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 b.2
      refine ⟨r • s, ?_⟩
      rw [smul_tmul, ← Algebra.algebraMap_eq_smul_one, hr]
      rfl
  obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := F)).2 ⟨e v, h⟩
  obtain ⟨z, hz⟩ := hz y
  refine ⟨z, e.injective ?_⟩
  rw [← show _ = e v from congrArg Subtype.val hy, hz]
  rfl

/-- Domains of finite type that are unramified over a Dedekind domain are Dedekind domains. -/
theorem isDedekindDomain_of_formallyUnramified (A D : Type*) [CommRing A] [CommRing D]
    [IsDedekindDomain A] [IsDomain D] [Algebra A D] [Algebra.FiniteType A D]
    [Algebra.FormallyUnramified A D] : IsDedekindDomain D :=
  have : IsDedekindDomainDvr D :=
  { __ := Algebra.FiniteType.isNoetherianRing A D
    is_dvr_at_nonzero_prime := by
      intro q hq hqp
      let p := q.under A
      let := Localization.AtPrime.algebraOfLiesOver p q
      suffices (maximalIdeal (Localization.AtPrime q)).IsPrincipal from
        ((IsDiscreteValuationRing.TFAE (Localization.AtPrime q)
          (IsLocalization.AtPrime.not_isField D hq (Localization.AtPrime q))).out 4 0).mp this
      have h := ((Algebra.isUnramifiedAt_iff_map_eq A p q).1 inferInstance).2
      rw [← h, IsScalarTower.algebraMap_eq A (Localization.AtPrime p) (Localization.AtPrime q),
        ← Ideal.map_map]
      infer_instance }
  inferInstance

/-- An étale algebra over a Dedekind domain is a finite product of domains. -/
theorem exists_algEquiv_pi_isDomain (A E : Type u) [CommRing A] [CommRing E]
    [IsDedekindDomain A] [Algebra A E] [Algebra.Etale A E] :
    ∃ (ι : Type u) (_ : Finite ι) (D : ι → Type u) (_ : ∀ i, CommRing (D i))
      (_ : ∀ i, Algebra A (D i)) (_ : E ≃ₐ[A] ∀ i, D i),
      ∀ i, IsDomain (D i) ∧ Algebra.Etale A (D i) := by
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
  -- the idempotents of the product are integral over `E`, so they lie in `E`
  have hid (i : ι) : ∃ x, f x = Pi.single i 1 := by
    obtain ⟨x, hx⟩ := exists_one_tmul_eq_of_isIntegralElem (R := A) (S := E) (F := F)
      (v := e.symm (Pi.single i 1))
      ⟨X ^ 2 - X, monic_X_pow_sub (degree_X_le.trans_lt (by norm_num)), by
        rw [eval₂_sub, eval₂_X_pow, eval₂_X, ← map_pow, pow_two, ← Pi.single_mul, mul_one,
          sub_self]⟩
    exact ⟨x, (congrArg e hx).trans (e.apply_symm_apply _)⟩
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
    fun i => ⟨inferInstance, h1 i, ?_⟩⟩
  have : Algebra.FiniteType A (g i).range :=
    .of_surjective (g i).rangeRestrict (g i).rangeRestrict_surjective
  exact Algebra.FinitePresentation.of_finiteType.1 inferInstance

end StatementNotions.EtaleCohomology
