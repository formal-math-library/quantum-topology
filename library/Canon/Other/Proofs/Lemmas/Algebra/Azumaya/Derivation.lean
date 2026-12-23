import Canon.Other.Proofs.Lemmas.Algebra.Azumaya.Open
import Canon.Other.Proofs.Lemmas.Algebra.ConnectionFree
import Canon.Other.Proofs.Lemmas.Algebra.Derivation.Localization
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Azumaya locus contains the points with enough liftable derivations

Over a Noetherian domain `B` in characteristic zero let `A` be a finite algebra whose Azumaya
locus is nonempty. A maximal ideal lies in the locus as soon as derivations of `B` that span the
dual of its cotangent space all lift to derivations of `A`.
-/

open scoped TensorProduct
open MulOpposite

namespace Canon

variable {S T : Type*} [CommRing S] [Ring T] [Algebra S T] {ι : Type*} [Fintype ι]

/-- For a free algebra with connections, if every endomorphism becomes a two-sided multiplication
after scaling by some regular element, then every endomorphism is one. -/
theorem mulLeftRight_surjective_of_connection [IsLocalRing S] [IsNoetherianRing S] [Module.Free S T]
    [Module.Finite S T] (δ : ι → Derivation ℤ S S) (D : ι → T →+ T)
    (hD : ∀ i (s : S) (t : T), D i (s • t) = δ i s • t + s • D i t)
    (hDmul : ∀ i (t t' : T), D i (t * t') = D i t * t' + t * D i t') (x : ι → S)
    (hxm : ∀ i, x i ∈ IsLocalRing.maximalIdeal S)
    (hx : ∀ a ∈ IsLocalRing.maximalIdeal S,
      ∑ i, x i * δ i a - a ∈ IsLocalRing.maximalIdeal S ^ 2)
    (hchar : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : S))
    (hgen : ∀ f : Module.End S T, ∃ c ∈ nonZeroDivisors S,
      c • f ∈ LinearMap.range (AlgHom.mulLeftRight S T).toLinearMap) :
    Function.Surjective (AlgHom.mulLeftRight S T) := by
  let R := LinearMap.range (AlgHom.mulLeftRight S T).toLinearMap
  let P : ι → Module.End S T →+ Module.End S T := fun i =>
    AddMonoidHom.mk' (fun f =>
      { toFun := fun t => D i (f t) - f (D i t)
        map_add' := fun t t' => by simp only [map_add]; abel
        map_smul' := fun s t => by
          simp only [map_smul, hD, map_add, RingHom.id_apply, smul_sub]; abel })
      fun f g => LinearMap.ext fun t => by simp; abel
  have hP : ∀ i (f : Module.End S T) t, P i f t = D i (f t) - f (D i t) := fun _ _ _ => rfl
  have hPsmul : ∀ i (s : S) f, P i (s • f) = δ i s • f + s • P i f := fun i s f =>
    LinearMap.ext fun t => by
      simp only [hP, LinearMap.smul_apply, LinearMap.add_apply, hD, smul_sub]; abel
  have hR : ∀ i, ∀ f ∈ R, P i f ∈ R := fun i f hf => by
    obtain ⟨u, rfl⟩ := hf
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      refine ⟨D i a ⊗ₜ b + a ⊗ₜ op (D i b.unop), LinearMap.ext fun t => ?_⟩
      simp only [AlgHom.toLinearMap_apply, map_add, LinearMap.add_apply,
        AlgHom.mulLeftRight_apply, hP, hDmul, unop_op, add_mul]
      abel
    | add u v hu hv => simp only [map_add]; exact add_mem hu hv
  let Q : ι → (Module.End S T ⧸ R) →+ (Module.End S T ⧸ R) := fun i =>
    QuotientAddGroup.map R.toAddSubgroup R.toAddSubgroup (P i) fun f hf => hR i f hf
  have hQ : ∀ i (s : S) v, Q i (s • v) = δ i s • v + s • Q i v := fun i s v => by
    induction v using Submodule.Quotient.induction_on with
    | _ f =>
      show Submodule.Quotient.mk (P i (s • f)) = _
      rw [hPsmul]
      rfl
  have : Module.Free S (Module.End S T ⧸ R) := free_of_connection δ Q hQ x hxm hx hchar
  intro f
  suffices h : Submodule.Quotient.mk (p := R) f = 0 from (Submodule.Quotient.mk_eq_zero R).1 h
  obtain ⟨c, hc, hcf⟩ := hgen f
  let e := Module.Free.chooseBasis S (Module.End S T ⧸ R)
  refine e.repr.injective (Finsupp.ext fun j => ?_)
  have h0 : c * e.repr (Submodule.Quotient.mk f) j = 0 := by
    rw [← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, ← Submodule.Quotient.mk_smul,
      (Submodule.Quotient.mk_eq_zero R).2 hcf, map_zero, Finsupp.zero_apply]
  rw [mul_comm] at h0
  simpa using (mem_nonZeroDivisors_iff_right.1 hc) _ h0

variable {B A : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [Ring A] [Algebra B A]
    [Module.Finite B A] [FaithfulSMul B A]

/-- Let a finite faithful algebra over a Noetherian domain of characteristic zero have a nonempty
Azumaya locus. A maximal ideal `m` is in the locus if there are derivations `δ i` of the base,
each lifting to the algebra, and `x i ∈ m` with `∑ i, x i * δ i a ≡ a` modulo `m ^ 2` on `m`. -/
theorem mem_azumayaLocus_of_derivation (k : Type*) [Field k] [CharZero k] [Algebra k B]
    (hne : (azumayaLocus B A).Nonempty) (m : MaximalSpectrum B)
    (δ : ι → Derivation ℤ B B) (D : ι → A →+ A)
    (hsmul : ∀ i (b : B) (a : A), D i (b • a) = δ i b • a + b • D i a)
    (hmul : ∀ i a a', D i (a * a') = D i a * a' + a * D i a') (x : ι → B)
    (hxm : ∀ i, x i ∈ m.asIdeal)
    (hx : ∀ a ∈ m.asIdeal, ∑ i, x i * δ i a - a ∈ m.asIdeal ^ 2) : m ∈ azumayaLocus B A := by
  let S := Localization.AtPrime m.asIdeal
  let T := S ⊗[B] A
  let φ := algebraMap B S
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing m.asIdeal.primeCompl S inferInstance
  have hmax : IsLocalRing.maximalIdeal S = m.asIdeal.map φ :=
    (Localization.AtPrime.map_eq_maximalIdeal).symm
  have hle : m.asIdeal.primeCompl ≤ nonZeroDivisors B :=
    m.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hle
  have hφ : Function.Injective φ := IsLocalization.injective S hle
  choose δ' hδ' using fun i => exists_derivation_localization m.asIdeal.primeCompl S (δ i)
  choose D' hD' hD'mul using fun i =>
    exists_connection_baseChange (δ i) (δ' i) (hδ' i) (D i) (hsmul i) (hmul i)
  have hxm' : ∀ i, φ (x i) ∈ IsLocalRing.maximalIdeal S := fun i =>
    hmax ▸ Ideal.mem_map_of_mem φ (hxm i)
  have hx' : ∀ a ∈ IsLocalRing.maximalIdeal S,
      ∑ i, φ (x i) * δ' i a - a ∈ IsLocalRing.maximalIdeal S ^ 2 := fun a ha => by
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq m.asIdeal.primeCompl a
    have hb : b ∈ m.asIdeal := (IsLocalization.AtPrime.mk'_mem_maximal_iff S m.asIdeal b s).1 ha
    have hE : ∑ i, φ (x i) * δ' i (φ s) ∈ IsLocalRing.maximalIdeal S := Submodule.sum_mem _
      fun i _ =>
      Ideal.mul_mem_right _ _ (hxm' i)
    have h2 : φ (∑ i, x i * δ i b - b) ∈ IsLocalRing.maximalIdeal S ^ 2 := by
      rw [hmax, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem φ (hx b hb)
    refine (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S s)).1 ?_
    have hexp : φ (∑ i, x i * δ i b - b) =
        φ s * (∑ i, φ (x i) * δ' i (IsLocalization.mk' S b s) - IsLocalization.mk' S b s) +
          IsLocalization.mk' S b s * ∑ i, φ (x i) * δ' i (φ s) := by
      have hb' : φ b = φ s * IsLocalization.mk' S b s := (IsLocalization.mk'_spec' S b s).symm
      simp only [map_sub, map_sum, map_mul, φ, ← hδ']
      rw [show algebraMap B S b = _ from hb', mul_sub, Finset.mul_sum, Finset.mul_sum]
      simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, φ]
      simp only [mul_left_comm]
      ring
    rw [hexp] at h2
    refine (Submodule.add_mem_iff_left _ ?_).1 h2
    rw [pow_two]
    exact Ideal.mul_mem_mul ha hE
  have hchar : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : S) := fun n => by
    have h : IsUnit ((n + 1 : ℕ) : k) := (Nat.cast_ne_zero.2 n.succ_ne_zero).isUnit
    simpa using (h.map (algebraMap k B)).map φ
  have : Module.Free S T := free_of_connection δ' D' hD' _ hxm' hx' hchar
  let u : A →ₗ[B] T := TensorProduct.mk B S A 1
  obtain ⟨m₀, hm₀⟩ := hne
  obtain ⟨n, c, b, hc, hb, hsep⟩ := exists_separated_of_mem_azumayaLocus hm₀
  have hc0 : φ c ≠ 0 := fun h => hc <| by
    rw [hφ (h.trans (map_zero φ).symm)]
    exact m₀.asIdeal.zero_mem
  have hu : ∀ a, u (c • a) = φ c • u a := fun a => by rw [map_smul, algebraMap_smul]
  have hu' : ∀ a a', u (a * a') = u a * u a' := fun a a' => by
    simp [u, T, Algebra.TensorProduct.tmul_mul_tmul]
  have hspan : ∀ y : T, φ c • y ∈ Submodule.span S (Set.range fun p => u (b p)) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s a =>
      have h : ∀ z ∈ Submodule.span B (Set.range b),
          u z ∈ Submodule.span S (Set.range fun p => u (b p)) := fun z hz => by
        induction hz using Submodule.span_induction with
        | mem z hz => obtain ⟨i, rfl⟩ := hz; exact Submodule.subset_span ⟨i, rfl⟩
        | zero => simp
        | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
        | smul r y _ hy => rw [map_smul, ← algebraMap_smul S r]; exact Submodule.smul_mem _ _ hy
      rw [show s ⊗ₜ[B] a = s • u a by simp [u, T, TensorProduct.smul_tmul'], smul_comm, ← hu]
      exact Submodule.smul_mem _ _ (h _ (hb a))
    | add y z hy hz => rw [smul_add]; exact add_mem hy hz
  have key : ∀ i j, ∃ t : T ⊗[S] Tᵐᵒᵖ, ∀ p,
      AlgHom.mulLeftRight S T t (u (b p)) = if p = i then φ c • u (b j) else 0 := fun i j => by
    obtain ⟨L, hL⟩ := hsep i j
    have hsum : ∀ (l : List (A × A)) (a : A),
        AlgHom.mulLeftRight S T (l.map fun q => u q.1 ⊗ₜ[S] op (u q.2)).sum (u a) =
          u (l.map fun q => q.1 * a * q.2).sum := fun l a => by
      induction l <;> simp_all
    refine ⟨(L.map fun q => u q.1 ⊗ₜ[S] op (u q.2)).sum, fun p => ?_⟩
    rw [hsum, hL, apply_ite u, map_zero, hu]
  have hsurj : Function.Surjective (AlgHom.mulLeftRight S T) := by
    refine mulLeftRight_surjective_of_connection δ' D' hD' hD'mul _ hxm' hx' hchar fun f => ?_
    choose t ht using key
    have hmem : ∀ p, ∃ g : Fin n → S, ∑ j, g j • u (b j) = φ c • f (u (b p)) := fun p =>
      (Submodule.mem_span_range_iff_exists_fun S).1 (hspan _)
    choose g hg using hmem
    have he : ∀ p, AlgHom.mulLeftRight S T (∑ i, ∑ j, g i j • t i j) (u (b p)) =
        (φ c * φ c) • f (u (b p)) := fun p => by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ht]
      rw [Finset.sum_eq_single p (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
      simp only [if_true, smul_comm _ (φ c)]
      rw [← Finset.smul_sum, hg, smul_smul]
    refine ⟨φ c * φ c, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hc0 hc0),
      ∑ i, ∑ j, g i j • t i j, LinearMap.ext fun y => ?_⟩
    have hy : ∀ z ∈ Submodule.span S (Set.range fun p => u (b p)),
        AlgHom.mulLeftRight S T (∑ i, ∑ j, g i j • t i j) z = (φ c * φ c) • f z := fun z hz => by
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨p, rfl⟩ := hz; exact he p
      | zero => simp
      | add y z _ _ hy hz => simp only [map_add, smul_add, hy, hz]
      | smul r z _ hz => rw [map_smul, map_smul, hz, smul_comm]
    refine smul_right_injective T hc0 ?_
    simpa only [map_smul, AlgHom.toLinearMap_apply, LinearMap.smul_apply, smul_comm (φ c)] using
      hy _ (hspan y)
  have hinj : ∀ r : S, r • (1 : T) = 0 → r = 0 := fun r hr => by
    obtain ⟨z, s, rfl⟩ := IsLocalization.exists_mk'_eq (M := m.asIdeal.primeCompl) r
    have hz : u (z • 1) = 0 := by
      rw [map_smul, show u 1 = 1 from rfl, ← algebraMap_smul S z, ← IsLocalization.mk'_spec' S z s,
        mul_smul, hr, smul_zero]
    obtain ⟨s', hs'⟩ := (IsLocalizedModule.eq_zero_iff m.asIdeal.primeCompl u).1 hz
    refine (IsLocalization.mk'_eq_zero_iff z s).2 ⟨s', FaithfulSMul.algebraMap_injective B A ?_⟩
    rw [map_zero, Algebra.algebraMap_eq_smul_one, mul_smul]
    exact hs'
  have : FaithfulSMul S T := ⟨fun {r r'} h => sub_eq_zero.1 (hinj _ (by
    rw [sub_smul r r' (1 : T), h 1, sub_self]))⟩
  have : Module.Free S Tᵐᵒᵖ := Module.Free.of_equiv (MulOpposite.opLinearEquiv S)
  have : Module.Finite S Tᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv S)
  let E : Module.End S T ≃ₗ[S] T ⊗[S] Tᵐᵒᵖ := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_linearMap, Module.finrank_tensorProduct (M := T) (M' := Tᵐᵒᵖ),
      ← (MulOpposite.opLinearEquiv S : T ≃ₗ[S] Tᵐᵒᵖ).finrank_eq])
  have hinj' : Function.Injective (AlgHom.mulLeftRight S T) := fun y y' h =>
    OrzechProperty.injective_of_surjective_endomorphism
      ((E : _ →ₗ[S] _).comp (AlgHom.mulLeftRight S T).toLinearMap)
      (E.surjective.comp hsurj) (congrArg E h)
  exact mem_azumayaLocus.2 ⟨hinj', hsurj⟩

end Canon
