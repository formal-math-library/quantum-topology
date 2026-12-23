/-
A criterion for the connectedness of an affine group scheme through its simple comodules.
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.ActSemisimple
import Canon.Lemmas.Comodule.Tannaka.RegularSubcomodule
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Lemmas.Hopf.FinitePrimitive
import Canon.Lemmas.SatakeCategory.FiniteTypeSubgroup
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Connectedness from the growth of tensor powers

Let `H` be a commutative Hopf algebra over an algebraically closed field of characteristic
zero. An idempotent of `H` besides `0` and `1` lies in a finite-dimensional subalgebra stable
under translations, the functions on a finite quotient group; this quotient has a non-trivial
simple comodule, and only finitely many simple comodules. So `H` has no such idempotent as soon
as, for every non-trivial simple comodule, infinitely many simple comodules live over every
subalgebra that carries its matrix coefficients. This holds in particular if its tensor powers
have infinitely many different simple subquotients.

## Main results

* `SatakeCategory.exists_simple_nontrivial_of_idempotent`: the non-trivial simple comodule of a
  finite quotient.
* `SatakeCategory.eq_zero_or_one_of_growth`: the criterion.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra CategoryTheory

universe u v

namespace SatakeCategory

/-- A Noetherian commutative ring has finitely many idempotents. -/
theorem finite_isIdempotentElem (R : Type*) [CommRing R] [IsNoetherianRing R] :
    {e : R | IsIdempotentElem e}.Finite := by
  classical
  have := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  refine Set.Finite.of_finite_image (f := fun e => {P : minimalPrimes R | e ∈ P.1})
    (Set.toFinite _) fun e he e' he' h => ?_
  have key : ∀ a b : R, IsIdempotentElem a → IsIdempotentElem b →
      (∀ P : minimalPrimes R, b ∈ P.1 → a ∈ P.1) → a = a * b := by
    intro a b ha hb hab
    have hnil : IsNilpotent (a * (1 - b)) := by
      rw [← mem_nilradical, nilradical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      intro P hP
      have hPp : P.IsPrime := hP.1.1
      rcases hPp.mem_or_mem (show b * (1 - b) ∈ P by rw [hb.mul_one_sub_self]; exact P.zero_mem)
        with h' | h'
      · exact P.mul_mem_right _ (hab ⟨P, hP⟩ h')
      · exact P.mul_mem_left _ h'
    have := (ha.mul hb.one_sub).eq_zero_of_isNilpotent hnil
    rwa [mul_sub, mul_one, sub_eq_zero] at this
  have h1 := key e e' he he' fun P hP => (Set.ext_iff.1 h P).2 hP
  have h2 := key e' e he' he fun P hP => (Set.ext_iff.1 h P).1 hP
  rw [h1, mul_comm, ← h2]

/-- The span of the idempotents of a commutative algebra is a subalgebra. -/
theorem adjoin_idempotents_toSubmodule (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] :
    (Algebra.adjoin k {e : R | IsIdempotentElem e}).toSubmodule =
      Submodule.span k {e : R | IsIdempotentElem e} := by
  have h : (Submonoid.closure {e : R | IsIdempotentElem e} : Set R) =
      {e : R | IsIdempotentElem e} := by
    refine Set.Subset.antisymm (fun x hx => ?_) Submonoid.subset_closure
    induction hx using Submonoid.closure_induction with
    | mem x hx => exact hx
    | one => exact IsIdempotentElem.one
    | mul a b _ _ ha hb => exact IsIdempotentElem.mul ha hb
  rw [Algebra.adjoin_eq_span, h]

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- If the contractions of a tensor with the points lie in a subspace, then so do its
contractions with all functionals. -/
theorem rid_lTensor_mem_of_points [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    {M : Type*} [AddCommGroup M] [Module k M] (W : Submodule k M) (t : M ⊗[k] H)
    (h : ∀ g : H →ₐ[k] k, TensorProduct.rid k M (g.toLinearMap.lTensor M t) ∈ W)
    (φ : H →ₗ[k] k) : TensorProduct.rid k M (φ.lTensor M t) ∈ W := by
  have h0 : W.mkQ.rTensor H t = 0 := HopfAlgebra.tensor_ext_of_points fun g => by
    rw [FDComod.rid_lTensor_rTensor, map_zero, map_zero, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact h g
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← FDComod.rid_lTensor_rTensor, h0,
    map_zero, map_zero]

/-- The right translate of a function by a point is its action on the function. -/
theorem rid_lTensor_comul_eq_rightShift (g : H →ₐ[k] k) (x : H) :
    TensorProduct.rid k H (g.toLinearMap.lTensor H (comul (R := k) x)) =
      HopfAlgebra.rightShift g x := by
  simp only [HopfAlgebra.rightShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Bialgebra.comulAlgHom_apply]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The left translate of a function by a point. -/
theorem rid_lTensor_comm_comul_eq_leftShift (g : H →ₐ[k] k) (x : H) :
    TensorProduct.rid k H (g.toLinearMap.lTensor H
      (TensorProduct.comm k H H (comul (R := k) x))) = HopfAlgebra.leftShift g x := by
  simp only [HopfAlgebra.leftShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Bialgebra.comulAlgHom_apply]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

omit [CommRing H] in
/-- Contracting the first factor through a flipped tensor. -/
theorem lid_rTensor_eq_rid_lTensor_comm {V : Type*} [AddCommGroup V] [Module k V] {W : Type*}
    [AddCommGroup W] [Module k W] (φ : V →ₗ[k] k) (t : V ⊗[k] W) :
    TensorProduct.lid k W (φ.rTensor W t) =
      TensorProduct.rid k W (φ.lTensor W (TensorProduct.comm k V W t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

variable [CharZero k] [IsAlgClosed k]

/-- In a Hopf algebra of finite type the span of the idempotents is stable under all
translations. -/
theorem regAct_mem_adjoin_idempotents [Algebra.FiniteType k H] (φ : H →ₗ[k] k) {x : H}
    (hx : x ∈ Algebra.adjoin k {e : H | IsIdempotentElem e}) :
    FDComod.regAct φ x ∈ Algebra.adjoin k {e : H | IsIdempotentElem e} ∧
      TensorProduct.lid k H (φ.rTensor H (comul (R := k) x)) ∈
        Algebra.adjoin k {e : H | IsIdempotentElem e} := by
  rw [← Subalgebra.mem_toSubmodule, adjoin_idempotents_toSubmodule] at hx
  rw [← Subalgebra.mem_toSubmodule, ← Subalgebra.mem_toSubmodule,
    adjoin_idempotents_toSubmodule]
  induction hx using Submodule.span_induction with
  | mem e he =>
    refine ⟨?_, ?_⟩
    · rw [FDComod.regAct_apply]
      refine rid_lTensor_mem_of_points _ _ (fun g => ?_) φ
      rw [rid_lTensor_comul_eq_rightShift]
      exact Submodule.subset_span (IsIdempotentElem.map he _)
    · rw [lid_rTensor_eq_rid_lTensor_comm]
      refine rid_lTensor_mem_of_points _ _ (fun g => ?_) φ
      rw [rid_lTensor_comm_comul_eq_leftShift]
      exact Submodule.subset_span (IsIdempotentElem.map he _)
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  | smul c a _ ha =>
    simp only [map_smul]
    exact ⟨Submodule.smul_mem _ _ ha.1, Submodule.smul_mem _ _ ha.2⟩

omit [CharZero k] [IsAlgClosed k] in
/-- Contracting the image of a tensor. -/
theorem rid_lTensor_map {K : Type*} [AddCommGroup K] [Module k K] (f : K →ₗ[k] H)
    (φ : H →ₗ[k] k) (t : K ⊗[k] K) :
    TensorProduct.rid k H (φ.lTensor H (TensorProduct.map f f t)) =
        f (TensorProduct.rid k K ((φ ∘ₗ f).lTensor K t)) ∧
      TensorProduct.lid k H (φ.rTensor H (TensorProduct.map f f t)) =
        f (TensorProduct.lid k K ((φ ∘ₗ f).rTensor K t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha.1, hb.1, ha.2, hb.2, and_self]

/-- An idempotent lies in a finite-dimensional subalgebra stable under all translations. -/
theorem exists_stable_subalgebra_of_idempotent {e : H} (he : IsIdempotentElem e) :
    ∃ B : Subalgebra k H, FiniteDimensional k B ∧ e ∈ B ∧
      (∀ φ : H →ₗ[k] k, ∀ x ∈ B, FDComod.regAct φ x ∈ B) ∧
      ∀ φ : H →ₗ[k] k, ∀ x ∈ B, TensorProduct.lid k H (φ.rTensor H (comul (R := k) x)) ∈ B := by
  let M := FDComod.regularSub (FDComod.orbitSpan (k := k) e)
    (fun φ w hw => FDComod.regAct_mem_orbitSpan e φ hw)
  obtain ⟨K, _, _, f, hf, _, hcoeff⟩ := exists_finiteType_bialgHom (fun _ : Fin 1 => M)
  obtain ⟨v, hv⟩ := FDComod.exists_regularSubIncl_eq (FDComod.orbitSpan (k := k) e)
    (fun φ w hw => FDComod.regAct_mem_orbitSpan e φ hw) (FDComod.self_mem_orbitSpan e)
  obtain ⟨y, hy⟩ : ∃ y, f y = e := by
    refine hcoeff 0 e ?_
    rw [← hv, ← FDComod.coeffMap_counit_comp]
    exact FDComod.coeffMap_mem_coeffSpan _ _ _
  have hyid : IsIdempotentElem y := hf (by rw [map_mul, hy, he.eq])
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing k K
  have hfin : FiniteDimensional k (Algebra.adjoin k {e : K | IsIdempotentElem e}) := by
    have : FiniteDimensional k (Submodule.span k {e : K | IsIdempotentElem e}) :=
      FiniteDimensional.span_of_finite k (finite_isIdempotentElem K)
    rw [← adjoin_idempotents_toSubmodule] at this
    exact this
  let g : K →ₐ[k] H := f
  refine ⟨(Algebra.adjoin k {e : K | IsIdempotentElem e}).map g, ?_, ?_, ?_, ?_⟩
  · have : FiniteDimensional k (Algebra.adjoin k {e : K | IsIdempotentElem e}).toSubmodule := hfin
    exact Module.Finite.map (Algebra.adjoin k {e : K | IsIdempotentElem e}).toSubmodule
      g.toLinearMap
  · exact ⟨y, Algebra.subset_adjoin hyid, hy⟩
  all_goals
    rintro φ _ ⟨x, hx, rfl⟩
    have hΔ : comul (R := k) (f x) =
        TensorProduct.map (f : K →ₗ[k] H) (f : K →ₗ[k] H) (comul x) :=
      (CoalgHomClass.map_comp_comul_apply f x).symm
  · refine ⟨FDComod.regAct (φ ∘ₗ (f : K →ₗ[k] H)) x, (regAct_mem_adjoin_idempotents _ hx).1, ?_⟩
    change f (FDComod.regAct _ x) = FDComod.regAct φ (f x)
    rw [FDComod.regAct_apply φ, hΔ, (rid_lTensor_map _ φ _).1]
    rfl
  · refine ⟨_, (regAct_mem_adjoin_idempotents (φ ∘ₗ (f : K →ₗ[k] H)) hx).2, ?_⟩
    change f _ = TensorProduct.lid k H (φ.rTensor H (comul (R := k) (f x)))
    rw [hΔ, (rid_lTensor_map _ φ _).2]
    rfl

omit [CharZero k] [IsAlgClosed k] in
/-- The coefficients of a subcomodule lie among those of the comodule. -/
theorem coeffSpan_le_of_injective_hopf {M N : FDComod k H} (i : M ⟶ N)
    (hi : Function.Injective (FDComod.Hom.toLinearMap i)) :
    FDComod.coeffSpan M ≤ FDComod.coeffSpan N := by
  refine iSup_le fun ξ => ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨r, hr⟩ := (FDComod.Hom.toLinearMap i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hi)
  have h : FDComod.coeffMap M ξ v =
      FDComod.coeffMap N (ξ ∘ₗ r) (FDComod.Hom.toLinearMap i v) := by
    rw [FDComod.coeffMap_apply, FDComod.coeffMap_apply, FDComod.Hom.comm_apply,
      ← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc, hr, LinearMap.comp_id]
  rw [h]
  exact FDComod.coeffMap_mem_coeffSpan _ _ _

omit [CharZero k] [IsAlgClosed k] in
/-- The coefficients of a quotient comodule lie among those of the comodule. -/
theorem coeffSpan_le_of_surjective {M N : FDComod k H} (p : M ⟶ N)
    (hp : Function.Surjective (FDComod.Hom.toLinearMap p)) :
    FDComod.coeffSpan N ≤ FDComod.coeffSpan M := by
  refine iSup_le fun ξ => ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨v, rfl⟩ := hp w
  rw [FDComod.coeffMap_apply, FDComod.Hom.comm_apply, ← LinearMap.rTensor_comp_apply,
    ← FDComod.coeffMap_apply]
  exact FDComod.coeffMap_mem_coeffSpan _ _ _

omit [CharZero k] [IsAlgClosed k] in
/-- A subalgebra with the coefficients of two comodules has those of their tensor product. -/
theorem coeffSpan_tensorObj_le_of_le (B : Subalgebra k H) {M N : FDComod k H}
    (hM : FDComod.coeffSpan M ≤ B.toSubmodule) (hN : FDComod.coeffSpan N ≤ B.toSubmodule) :
    FDComod.coeffSpan (FDComod.tensorObj M N) ≤ B.toSubmodule := by
  classical
  let a := Module.finBasis k M
  let b := Module.finBasis k N
  rw [FDComod.coeffSpan_eq_span_of_basis (FDComod.tensorObj M N) (a.tensorProduct b)
    (fun p q => FDComod.coordTensor a H p.1 (M.coact (a q.1)) *
      FDComod.coordTensor b H p.2 (N.coact (b q.2)))]
  · rw [Submodule.span_le]
    rintro _ ⟨⟨p, q⟩, rfl⟩
    exact B.mul_mem (hM (FDComod.coeffMap_mem_coeffSpan M (a.coord p.1) _))
      (hN (FDComod.coeffMap_mem_coeffSpan N (b.coord p.2) _))
  · intro q
    change FDComod.tensorCoact M N (a.tensorProduct b q) = _
    simp only [Module.Basis.tensorProduct_apply', FDComod.tensorCoact_tmul]
    conv_lhs =>
      rw [← FDComod.sum_basis_tmul_coordTensor a (M.coact (a q.1)),
        ← FDComod.sum_basis_tmul_coordTensor b (N.coact (b q.2))]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, FDComod.mulTensor_tmul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]

omit [IsAlgClosed k] in
/-- A comodule with coefficients in a finite-dimensional subalgebra and a vector that is not
invariant has a non-trivial simple subquotient. -/
theorem exists_simple_nontrivial (B : Subalgebra k H) [FiniteDimensional k B] (M : FDComod k H)
    (hM : FDComod.coeffSpan M ≤ B.toSubmodule) (v : M) (hv : M.coact v ≠ v ⊗ₜ[k] 1) :
    ∃ X : FDComod k H, Simple X ∧ FDComod.coeffSpan X ≤ B.toSubmodule ∧
      ∃ x : X, X.coact x ≠ x ⊗ₜ[k] 1 := by
  induction hn : Module.finrank k M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hne : Module.finrank k M ≠ 0 := fun h0 => by
      have : Subsingleton M := (Module.finrank_eq_zero_iff_of_free k M).1 h0
      exact hv (by rw [Subsingleton.elim v 0, map_zero, TensorProduct.zero_tmul])
    obtain ⟨Z, p, hZ, hp⟩ := FDComod.exists_simple_quotient M hne
    have hZtriv := hcon Z hZ ((coeffSpan_le_of_surjective p hp).trans hM)
    have hi := FDComod.kernelι_injective p
    have hlt : Module.finrank k (FDComod.kernel p) < n := by
      have h1 := FDComod.finrank_of_shortExact (FDComod.shortExact_kernelι p hp)
      have h2 := FDComod.finrank_ne_zero_of_simple Z
      change Module.finrank k M = Module.finrank k (FDComod.kernel p) + Module.finrank k Z at h1
      omega
    have hKtriv : ∀ w : FDComod.kernel p, (FDComod.kernel p).coact w = w ⊗ₜ[k] 1 := by
      intro w
      by_contra hw
      obtain ⟨X, hX, hXB, x, hx⟩ := ih _ hlt (FDComod.kernel p)
        ((coeffSpan_le_of_injective_hopf _ hi).trans hM) w hw rfl
      exact hx (hcon X hX hXB x)
    -- the difference from a trivial coaction comes from the kernel
    obtain ⟨s, hs⟩ : M.coact v - v ⊗ₜ[k] 1 ∈
        LinearMap.range ((FDComod.Hom.toLinearMap (FDComod.kernelι p)).rTensor H) := by
      refine FDComod.mem_range_rTensor_subtype_ker H (FDComod.Hom.toLinearMap p) ?_
      rw [map_sub, LinearMap.rTensor_tmul, ← FDComod.Hom.comm_apply, hZtriv, sub_self]
    have hKK : (FDComod.kernel p).coact = (TensorProduct.mk k _ H).flip 1 :=
      LinearMap.ext hKtriv
    have hprim : ∀ ξ : M →ₗ[k] k,
        FDComod.coeffMap M ξ v - ξ v • (1 : H) = 0 := by
      intro ξ
      have hmem : FDComod.coeffMap M ξ v - ξ v • (1 : H) ∈ B :=
        B.sub_mem (hM (FDComod.coeffMap_mem_coeffSpan M ξ v)) (B.smul_mem B.one_mem _)
      refine Bialgebra.eq_zero_of_primitive_of_mem B hmem ?_
      have hL : FDComod.coeffMap M ξ v - ξ v • (1 : H) =
          TensorProduct.lid k H (ξ.rTensor H (M.coact v - v ⊗ₜ[k] 1)) := by
        simp [FDComod.coeffMap_apply]
      have hcoass := congrArg (fun z => TensorProduct.lid k (H ⊗[k] H)
        (ξ.rTensor (H ⊗[k] H) z)) (FDComod.coassoc_apply M v)
      rw [← FDComod.comul_lid_rTensor, ← FDComod.coeffMap_apply] at hcoass
      have hv' : M.coact v = v ⊗ₜ[k] 1 +
          (FDComod.Hom.toLinearMap (FDComod.kernelι p)).rTensor H s := by rw [hs]; abel
      have hcc : M.coact.rTensor H (M.coact v) = M.coact v ⊗ₜ[k] 1 +
          ((TensorProduct.mk k M H).flip 1).rTensor H (M.coact v - v ⊗ₜ[k] 1) := by
        conv_lhs => rw [hv']
        rw [← hs, map_add, LinearMap.rTensor_tmul]
        congr 1
        rw [← LinearMap.rTensor_comp_apply, FDComod.Hom.comm, hKK, ← LinearMap.rTensor_comp_apply]
        congr 1
      have hA : ∀ z : M ⊗[k] H, TensorProduct.lid k (H ⊗[k] H) (ξ.rTensor (H ⊗[k] H)
          (TensorProduct.assoc k M H H (z ⊗ₜ[k] (1 : H)))) =
          TensorProduct.lid k H (ξ.rTensor H z) ⊗ₜ[k] (1 : H) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [TensorProduct.smul_tmul']
        | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      have hB : ∀ z : M ⊗[k] H, TensorProduct.lid k (H ⊗[k] H) (ξ.rTensor (H ⊗[k] H)
          (TensorProduct.assoc k M H H (((TensorProduct.mk k M H).flip 1).rTensor H z))) =
          (1 : H) ⊗ₜ[k] TensorProduct.lid k H (ξ.rTensor H z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [TensorProduct.tmul_smul]
        | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.tmul_add]
      rw [hcc, map_add, map_add, map_add, hA, hB, ← hL, ← FDComod.coeffMap_apply] at hcoass
      rw [map_sub, map_smul, Bialgebra.comul_one, ← hcoass, Algebra.TensorProduct.one_def,
        TensorProduct.sub_tmul, TensorProduct.smul_tmul']
      abel
    refine hv (sub_eq_zero.1 ?_)
    let c := Module.finBasis k M
    rw [← FDComod.sum_basis_tmul_coordTensor c (M.coact v - v ⊗ₜ[k] 1)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 := hprim (c.coord i)
    rw [FDComod.coeffMap_apply] at h0
    have h1 : FDComod.coordTensor c H i (M.coact v - v ⊗ₜ[k] 1) = 0 := by
      rw [← h0]
      simp [FDComod.coordTensor]
    rw [h1, TensorProduct.tmul_zero]

/-- An idempotent besides `0` and `1` gives a non-trivial simple comodule with coefficients in a
finite-dimensional subalgebra. -/
theorem exists_simple_nontrivial_of_idempotent {e : H} (he : IsIdempotentElem e) (h0 : e ≠ 0)
    (h1 : e ≠ 1) :
    ∃ (B : Subalgebra k H) (X : FDComod k H), FiniteDimensional k B ∧ Simple X ∧
      FDComod.coeffSpan X ≤ B.toSubmodule ∧ ∃ x : X, X.coact x ≠ x ⊗ₜ[k] 1 := by
  obtain ⟨B, hB, heB, hright, hleft⟩ := exists_stable_subalgebra_of_idempotent (k := k) he
  have : Module.Finite k B.toSubmodule := hB
  let M := FDComod.regularSub B.toSubmodule hright
  have hM : FDComod.coeffSpan M ≤ B.toSubmodule := by
    refine iSup_le fun ξ => ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := (FDComod.regularSubIncl B.toSubmodule hright).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (FDComod.regularSubIncl_injective _ _))
    have h : FDComod.coeffMap M ξ x = TensorProduct.lid k H ((ξ ∘ₗ r).rTensor H
        (comul (R := k) (FDComod.regularSubIncl B.toSubmodule hright x))) := by
      rw [← FDComod.rTensor_regularSubIncl_coact, ← LinearMap.rTensor_comp_apply,
        LinearMap.comp_assoc, hr, LinearMap.comp_id, FDComod.coeffMap_apply]
    rw [h]
    exact hleft _ _ (FDComod.regularSubIncl_mem B.toSubmodule hright x)
  obtain ⟨v, hv⟩ := FDComod.exists_regularSubIncl_eq B.toSubmodule hright heB
  have hvne : M.coact v ≠ v ⊗ₜ[k] 1 := by
    intro h
    have hΔ := FDComod.rTensor_regularSubIncl_coact B.toSubmodule hright v
    rw [h, LinearMap.rTensor_tmul, hv] at hΔ
    have hc := congrArg (fun z => TensorProduct.lid k H
      ((counit (R := k) (A := H)).rTensor H z)) hΔ
    rw [Coalgebra.rTensor_counit_comul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, one_smul] at hc
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (he.map (Bialgebra.counitAlgHom k H)) with
      hε | hε
    all_goals rw [Bialgebra.counitAlgHom_apply] at hε; rw [hε] at hc
    · exact h0 (by rw [← hc, zero_smul])
    · exact h1 (by rw [← hc, one_smul])
  obtain ⟨X, hX, hXB, hx⟩ := exists_simple_nontrivial B M hM v hvne
  exact ⟨B, X, hB, hX, hXB, hx⟩

omit [CharZero k] [IsAlgClosed k] in
/-- The simple comodules with coefficients in a finite-dimensional subspace are finitely many:
their coefficient spaces are independent. -/
theorem le_finrank_of_pairwise_not_iso (W : Submodule k H) [FiniteDimensional k W] (n : ℕ)
    (S : ℕ → FDComod k H) [∀ i, Simple (S i)]
    (hS : ∀ i j, Nonempty (S i ≅ S j) → i = j) (hW : ∀ i, FDComod.coeffSpan (S i) ≤ W) :
    n ≤ Module.finrank k W := by
  suffices h : n ≤ Module.finrank k (⨆ i : Fin n, FDComod.coeffSpan (S i) : Submodule k H) from
    h.trans (Submodule.finrank_mono (iSup_le fun i => hW i))
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let P : Submodule k H := ⨆ i : Fin n, FDComod.coeffSpan (S i)
    let Q : Submodule k H := ⨆ i : Fin (n + 1), FDComod.coeffSpan (S i)
    have hPQ : P ≤ Q := iSup_le fun i => le_iSup (fun j : Fin (n + 1) => FDComod.coeffSpan (S j))
      i.castSucc
    have : FiniteDimensional k Q := Submodule.finiteDimensional_of_le
      (iSup_le fun i => hW i : Q ≤ W)
    have hne : P ≠ Q := by
      intro h
      have hle : FDComod.coeffSpan (S n) ≤ P :=
        h ▸ le_iSup (fun j : Fin (n + 1) => FDComod.coeffSpan (S j)) (Fin.last n)
      obtain ⟨j, i, r, hir⟩ := FDComod.exists_retract_of_coeffSpan_le (fun j : Fin n => S j)
        (fun j => by
          intro U hU
          rcases FDComod.eq_bot_or_eq_top_of_simple (S j) U hU with h | h
          · exact ⟨⊤, h ▸ isCompl_bot_top, fun _ _ _ => trivial⟩
          · exact ⟨⊥, h ▸ isCompl_top_bot, fun φ w hw => by
              rw [Submodule.mem_bot] at hw
              simp [hw]⟩)
        (S n) hle
      have hi : i ≠ 0 := fun h0 => Simple.not_isZero (S n) <| by
        rw [Limits.IsZero.iff_id_eq_zero, ← hir, h0, Limits.zero_comp]
      have : Mono i := mono_of_mono_fac hir
      have : IsIso i := (Simple.mono_isIso_iff_nonzero i).2 hi
      exact absurd (hS n j ⟨asIso i⟩) (by omega)
    exact Nat.succ_le_of_lt ((ih).trans_lt
      (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hPQ hne)))

/-- **Connectedness from growth.** If for every non-trivial simple comodule there are infinitely
many simple comodules that live over every subalgebra carrying its coefficients, then `0` and
`1` are the only idempotents. -/
theorem eq_zero_or_one_of_growth
    (hgrow : ∀ X : FDComod k H, Simple X → (∃ x : X, X.coact x ≠ x ⊗ₜ[k] 1) →
      ∃ S : ℕ → FDComod k H, (∀ i, Simple (S i)) ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
        ∀ i (B : Subalgebra k H), FDComod.coeffSpan X ≤ B.toSubmodule →
          FDComod.coeffSpan (S i) ≤ B.toSubmodule)
    (e : H) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  by_contra h
  rw [not_or] at h
  obtain ⟨B, X, hB, hX, hXB, hx⟩ := exists_simple_nontrivial_of_idempotent (k := k) he h.1 h.2
  obtain ⟨S, hSs, hS, hSB⟩ := hgrow X hX hx
  have : FiniteDimensional k B.toSubmodule := hB
  have := le_finrank_of_pairwise_not_iso B.toSubmodule (Module.finrank k B.toSubmodule + 1) S hS
    fun i => hSB i B hXB
  omega

end SatakeCategory
