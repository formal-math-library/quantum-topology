/-
The local ring of a fibre product of a smooth variety and an étale one.
-/
import Canon.Lemmas.RingTheory.EssSmooth
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Local rings of fibre products

Let `C` be the functions on a smooth variety over a field, and `R` an étale algebra over a ring `H`
of functions on `C`. The local ring `S` of the fibre product at a pair of points is regular, so it
is a domain, and it contains the functions on both factors.

## Main result

* `exists_isLocalRing_of_formallyEtale`
-/

universe u

open scoped TensorProduct

/-- Two homomorphisms that agree on `H` are one on the tensor product. -/
private theorem exists_ringHom_tensorProduct {H C R B : Type*} [CommRing H] [CommRing C]
    [CommRing R] [CommRing B] [Algebra H C] [Algebra H R] (φ : R →+* B) (ψ : C →+* B)
    (h : φ.comp (algebraMap H R) = ψ.comp (algebraMap H C)) :
    ∃ Φ : C ⊗[H] R →+* B, (∀ r, Φ (1 ⊗ₜ r) = φ r) ∧ ∀ c, Φ (c ⊗ₜ 1) = ψ c := by
  let _ : Algebra H B := (ψ.comp (algebraMap H C)).toAlgebra
  let f : C →ₐ[H] B := { ψ with commutes' := fun _ => rfl }
  let g : R →ₐ[H] B := { φ with commutes' := fun x => congr($h x) }
  refine ⟨(Algebra.TensorProduct.productMap f g).toRingHom, fun r => ?_, fun c => ?_⟩
  · exact (Algebra.TensorProduct.productMap_right_apply f g r)
  · exact (Algebra.TensorProduct.productMap_left_apply f g c)

/-- **The local ring of a fibre product** of a smooth variety and an étale one at a pair of points
contains the functions on both. -/
theorem exists_isLocalRing_of_formallyEtale {k H C R : Type u} [Field k] [CommRing H] [CommRing C]
    [IsDomain C] [Algebra k C] [Algebra.EssFiniteType k C] [Algebra.FormallySmooth k C]
    [CommRing R] [IsDomain R] [Algebra H R] [Algebra.EssFiniteType H R] [Algebra.FormallyEtale H R]
    [IsNoetherianRing H] {u : H →+* C} (hu : Function.Injective u) (p : R →+* k) (q : C →+* k)
    (hpq : p.comp (algebraMap H R) = q.comp u) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : IsLocalRing S) (_ : IsNoetherianRing S)
      (i : R →+* S) (j : C →+* S), Function.Injective i ∧ Function.Injective j ∧
      i.comp (algebraMap H R) = j.comp u ∧
      (∀ s : S, ∃ d ∈ Subring.closure (Set.range i ∪ Set.range j), d ≠ 0 ∧
        d * s ∈ Subring.closure (Set.range i ∪ Set.range j)) ∧
      ∀ (B : Type u) [CommRing B] (ε : B →+* k) [IsLocalHom ε] (φ : R →+* B) (ψ : C →+* B),
        φ.comp (algebraMap H R) = ψ.comp u → ε.comp φ = p → ε.comp ψ = q →
        ∃ Φ : S →+* B, Φ.comp i = φ ∧ Φ.comp j = ψ := by
  let _ : Algebra H C := u.toAlgebra
  have hHC : Function.Injective (algebraMap H C) := hu
  have : IsDomain H := hHC.isDomain _
  have : IsNoetherianRing C := Algebra.EssFiniteType.isNoetherianRing k C
  have : SMulCommClass H k C := ⟨fun h a c => by simp only [Algebra.smul_def, mul_left_comm]⟩
  let T := C ⊗[H] R
  have : IsScalarTower k C T := .of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType k T := .comp k C T
  have : Algebra.FormallySmooth k T := .comp k C T
  obtain ⟨ev, hev, hev'⟩ := exists_ringHom_tensorProduct p q hpq
  let P : Ideal T := RingHom.ker ev
  have : P.IsPrime := RingHom.ker_isPrime ev
  let S := Localization.AtPrime P
  have := Algebra.FormallySmooth.isRegularLocalRing k P
  have : IsDomain S := IsRegularLocalRing.isDomain S
  have hj : Function.Injective (algebraMap C S) := by
    have : Module.Flat C T := Algebra.FormallySmooth.flat_of_essFiniteType C T
    have : Module.Flat C S := .trans C T S
    exact FaithfulSMul.algebraMap_injective C S
  obtain ⟨ι, hι⟩ : ∃ ι : R →+* S, ∀ r, ι r = algebraMap T S (1 ⊗ₜ r) :=
    ⟨(algebraMap T S).comp (Algebra.TensorProduct.includeRight : R →ₐ[H] C ⊗[H] R).toRingHom,
      fun _ => rfl⟩
  have hιj : ι.comp (algebraMap H R) = (algebraMap C S).comp u := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, hι, IsScalarTower.algebraMap_apply C T S]
    congr 1
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul x).symm
  have hi : Function.Injective ι := by
    refine (injective_iff_map_eq_zero _).2 fun r hr => by_contra fun hr0 => ?_
    have : Module.Flat H R := Algebra.FormallySmooth.flat_of_essFiniteType H R
    let E := FractionRing H
    have : Module.Finite E (E ⊗[H] R) := Algebra.FormallyUnramified.finite_of_free E _
    let i : R →ₐ[H] E ⊗[H] R := Algebra.TensorProduct.includeRight
    have hi : Function.Injective i :=
      Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective H E)
    have halg : IsAlgebraic H r := by
      rw [← isAlgebraic_algHom_iff i hi, IsFractionRing.isAlgebraic_iff H E]
      exact (Algebra.IsIntegral.isIntegral _).isAlgebraic
    obtain ⟨x, hx, y, hy⟩ := halg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hr0)
    refine hx (hu (hj ?_))
    have h := congr($hιj x)
    rw [RingHom.comp_apply, hy, map_mul, hr, zero_mul] at h
    rw [map_zero, map_zero, h]
    rfl
  have htmul (c : C) (r : R) : c ⊗ₜ[H] r = (c ⊗ₜ 1) * (1 ⊗ₜ r) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hT (t : T) : algebraMap T S t ∈
      Subring.closure (Set.range ι ∪ Set.range (algebraMap C S)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c r =>
      rw [htmul, map_mul, ← hι]
      exact mul_mem (Subring.subset_closure (.inr ⟨c, rfl⟩))
        (Subring.subset_closure (.inl ⟨r, rfl⟩))
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, ι, algebraMap C S, hi, hj,
    hιj, fun s => ?_, fun B _ ε _ φ ψ h hφ hψ => ?_⟩
  · obtain ⟨t, d, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl s
    refine ⟨algebraMap T S d, hT _, (IsLocalization.map_units S d).ne_zero, ?_⟩
    rw [IsLocalization.mk'_spec']
    exact hT t
  · obtain ⟨Φ, hΦ, hΦ'⟩ := exists_ringHom_tensorProduct φ ψ h
    have hεΦ : ε.comp Φ = ev := by
      refine RingHom.ext fun t => ?_
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul c r =>
        rw [htmul, map_mul, map_mul, hev, hev', RingHom.comp_apply, RingHom.comp_apply, hΦ, hΦ',
          ← hφ, ← hψ]
        rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have hunit (d : P.primeCompl) : IsUnit (Φ d) := by
      refine isUnit_of_map_unit ε _ (IsUnit.mk0 _ fun h => d.2 ?_)
      rwa [← RingHom.comp_apply, hεΦ] at h
    refine ⟨IsLocalization.lift hunit, RingHom.ext fun r => ?_, RingHom.ext fun c => ?_⟩
    · rw [RingHom.comp_apply, hι, IsLocalization.lift_eq, hΦ]
    · rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply C T S, IsLocalization.lift_eq]
      exact hΦ' c
