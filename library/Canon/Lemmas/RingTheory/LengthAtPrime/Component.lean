import Canon.Lemmas.RingTheory.LengthAtPrime.Endomorphism
import Canon.Lemmas.RingTheory.LengthAtPrime.Finite
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Finite fibres and components

Let the zero set of a function on the support of a finite module have a finite fibre over a point.
Then the kernel and the cokernel of the function have finite length there. If the cokernel off the
part where the function is nilpotent has length zero, the points of the fibre are components of the
support.

## Main results

* `Module.lengthAt_ker_ne_top`, `Module.lengthAt_coker_ne_top`
* `Module.mem_minimalPrimes_annihilator`
-/

noncomputable section

open Polynomial

namespace Module

variable {S : Type*} [CommRing S] (p : PrimeSpectrum S) {T : Type*} [CommRing T] [Algebra S T]

/-- Where the length is finite, there are no inclusions between primes. -/
theorem eq_of_le_of_lengthAt_ne_top {q' q : PrimeSpectrum T} (h : q' ≤ q)
    (hq : q.comap (algebraMap S T) ≤ p) (hl : lengthAt p.asIdeal (T ⧸ q'.asIdeal) ≠ ⊤) :
    q' = q := by
  refine PrimeSpectrum.ext (le_antisymm h fun b hb => by_contra fun hb' => ?_)
  let y : End S (T ⧸ q'.asIdeal) := LinearMap.mulLeft S (Ideal.Quotient.mk q'.asIdeal b)
  have hy : Function.Injective y := by
    refine mul_right_injective₀ fun h => hb' (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have h1 := lengthAt_eq_add p.asIdeal (LinearMap.range y)
  rw [← (LinearEquiv.ofInjective y hy).lengthAt_eq p.asIdeal] at h1
  have h2 : lengthAt p.asIdeal ((T ⧸ q'.asIdeal) ⧸ LinearMap.range y) = 0 :=
    ENat.add_right_injective_of_ne_top hl (h1.symm.trans (add_zero _).symm)
  obtain ⟨r, hr, h3⟩ := (lengthAt_eq_zero_iff p.asIdeal).1 h2 (Submodule.Quotient.mk 1)
  obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range y)).1 h3
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  have h4 : Ideal.Quotient.mk q'.asIdeal (b * c) = Ideal.Quotient.mk q'.asIdeal
      (algebraMap S T r) := by
    rw [map_mul]
    exact hc.trans (show r • (1 : T ⧸ q'.asIdeal) = _ by rw [Algebra.smul_def, mul_one]; rfl)
  have h5 := h (Ideal.Quotient.eq.1 h4)
  refine hr (hq (?_ : algebraMap S T r ∈ q.asIdeal))
  exact (Submodule.sub_mem_iff_right _ (q.asIdeal.mul_mem_right _ hb)).1 h5

/-- The residue ring of a prime with finite fibre has finite length. -/
theorem lengthAt_quotient_prime_ne_top [IsNoetherianRing S] {t x : T}
    (h : Algebra.adjoin S {t, x} = ⊤) {q : PrimeSpectrum T} (hx : x ∈ q.asIdeal) {g : S[X]}
    (hg : g ∉ p.asIdeal.map C) (hgq : aeval t g ∈ q.asIdeal)
    (hq : q.comap (algebraMap S T) ≤ p → q.comap (algebraMap S T) = p) :
    lengthAt p.asIdeal (T ⧸ q.asIdeal) ≠ ⊤ := by
  by_cases hqp : q.comap (algebraMap S T) ≤ p
  · have hqp' := hq hqp
    refine lengthAt_ne_top_of_aeval_eq_zero p.asIdeal (t := Ideal.Quotient.mk q.asIdeal t) ?_
      (fun r hr => ?_) hg ?_
    · have h1 := Algebra.adjoin_image S (Ideal.Quotient.mkₐ S q.asIdeal) {x, t}
      rw [Set.image_pair, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hx,
        Algebra.adjoin_insert_zero, Set.pair_comm, h, Algebra.map_top] at h1
      rw [h1]
      exact (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective _ _)
    · rw [← hqp'] at hr
      exact Ideal.Quotient.eq_zero_iff_mem.2 hr
    · rw [← Ideal.Quotient.mkₐ_eq_mk S, aeval_algHom_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hgq
  · obtain ⟨r, hr, hr'⟩ := SetLike.not_le_iff_exists.1
      (mt (PrimeSpectrum.asIdeal_le_asIdeal _ _).1 hqp)
    rw [lengthAt_eq_zero p.asIdeal fun m => ⟨r, hr', ?_⟩]
    · exact ENat.zero_ne_top
    · obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [Algebra.smul_def]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (q.asIdeal.mul_mem_right m hr)

variable {N : Type*} [AddCommGroup N] [Module S N] [Module T N] [IsScalarTower S T N]
  [Module.Finite T N] {x : T} {f : End S N} (hf : ∀ y, f y = x • y)

omit [Algebra S T] [IsScalarTower S T N] [Module.Finite T N] in
include hf in
theorem pow_apply_eq_smul (n : ℕ) (y : N) : (f ^ n) y = x ^ n • y := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, End.one_apply]
  | succ n ih => rw [pow_succ', End.mul_apply, hf, ih, pow_succ', mul_smul]

include hf in
theorem lengthAt_ker_ne_top [IsNoetherianRing T]
    (h : ∀ q ∈ support T N, x ∈ q.asIdeal → lengthAt p.asIdeal (T ⧸ q.asIdeal) ≠ ⊤) :
    lengthAt p.asIdeal (LinearMap.ker f) ≠ ⊤ := by
  let K := Submodule.torsionBy T N x
  have h1 : LinearMap.ker f = K.restrictScalars S := by
    ext y
    rw [LinearMap.mem_ker, hf]
    exact (Submodule.mem_torsionBy_iff x y).symm
  rw [h1, LinearEquiv.lengthAt_eq p.asIdeal
    ((Submodule.restrictScalarsEquiv S T N K).restrictScalars S)]
  refine lengthAt_ne_top_of_support (T := T) p.asIdeal fun q hq => h q ?_ ?_
  · exact support_subset_of_injective K.subtype K.subtype_injective hq
  · refine annihilator_le_of_mem_support hq (mem_annihilator.2 fun m => Subtype.ext ?_)
    exact (Submodule.mem_torsionBy_iff x _).1 m.2

include hf in
theorem lengthAt_coker_ne_top [IsNoetherianRing T]
    (h : ∀ q ∈ support T N, x ∈ q.asIdeal → lengthAt p.asIdeal (T ⧸ q.asIdeal) ≠ ⊤) :
    lengthAt p.asIdeal (N ⧸ LinearMap.range f) ≠ ⊤ := by
  let R := LinearMap.range (LinearMap.lsmul T N x)
  have h1 : LinearMap.range f = R.restrictScalars S := by
    ext y
    exact exists_congr fun z => by rw [hf]; rfl
  rw [h1, LinearEquiv.lengthAt_eq p.asIdeal (Submodule.Quotient.restrictScalarsEquiv S R)]
  refine lengthAt_ne_top_of_support (T := T) p.asIdeal fun q hq => h q ?_ ?_
  · exact support_subset_of_surjective R.mkQ R.mkQ_surjective hq
  · refine annihilator_le_of_mem_support hq (mem_annihilator.2 fun m => ?_)
    obtain ⟨m, rfl⟩ := R.mkQ_surjective m
    exact (Submodule.Quotient.mk_eq_zero R).2 ⟨m, rfl⟩

omit [Algebra S T] [IsScalarTower S T N] in
include hf in
theorem eventually_ker_pow_succ_le [IsNoetherianRing T] :
    ∀ᶠ n in Filter.atTop, LinearMap.ker (f ^ (n + 1)) ≤ LinearMap.ker (f ^ n) := by
  filter_upwards [(LinearMap.lsmul T N x).eventually_iSup_ker_pow_eq] with n hn y hy
  have h1 : y ∈ LinearMap.ker (LinearMap.lsmul T N x ^ n) := by
    rw [← hn]
    refine Submodule.mem_iSup_of_mem (n + 1) ?_
    rw [LinearMap.mem_ker, pow_apply_eq_smul (f := LinearMap.lsmul T N x) fun _ => rfl,
      ← pow_apply_eq_smul hf]
    exact hy
  rw [LinearMap.mem_ker, pow_apply_eq_smul (f := LinearMap.lsmul T N x) fun _ => rfl] at h1
  rw [LinearMap.mem_ker, pow_apply_eq_smul hf, h1]

include hf in
/-- A point of the zero set of `x` near which the module is killed by a power of `x` is a component,
if the zero set has finite fibres. -/
theorem mem_minimalPrimes_annihilator {n : ℕ}
    (hn : lengthAt p.asIdeal (N ⧸ LinearMap.range f ⊔ LinearMap.ker (f ^ n)) = 0)
    (h : ∀ q ∈ support T N, x ∈ q.asIdeal → lengthAt p.asIdeal (T ⧸ q.asIdeal) ≠ ⊤)
    {q : PrimeSpectrum T} (hq : q ∈ support T N) (hx : x ∈ q.asIdeal)
    (hqp : q.comap (algebraMap S T) ≤ p) :
    q.asIdeal ∈ (annihilator T N).minimalPrimes := by
  let K := Submodule.torsionBy T N (x ^ n)
  have h1 : q ∉ support T (N ⧸ K) := fun h1 => by
    have h2 : q ∈ support T ((N ⧸ K) ⧸ Ideal.span {x} • (⊤ : Submodule T (N ⧸ K))) := by
      rw [support_quotient]
      refine ⟨h1, ?_⟩
      simpa using hx
    obtain ⟨m, hm⟩ := mem_support_iff'.1 h2
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    obtain ⟨m, rfl⟩ := K.mkQ_surjective m
    obtain ⟨r, hr, h3⟩ := (lengthAt_eq_zero_iff p.asIdeal).1 hn (Submodule.Quotient.mk m)
    obtain ⟨_, ⟨a, rfl⟩, b, hb, h4⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 h3)
    refine hm (algebraMap S T r) (fun h => hr (hqp h)) ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    have h5 : K.mkQ b = 0 := by
      rw [LinearMap.mem_ker, pow_apply_eq_smul hf] at hb
      exact (Submodule.Quotient.mk_eq_zero K).2 hb
    have h6 : algebraMap S T r • K.mkQ m = x • K.mkQ a := by
      rw [← map_smul, algebraMap_smul, ← map_smul, ← hf]
      exact (congrArg K.mkQ h4).symm.trans (by rw [map_add, h5, add_zero])
    change algebraMap S T r • K.mkQ m ∈ _
    rw [h6]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) trivial
  refine ⟨⟨q.2, annihilator_le_of_mem_support hq⟩, fun q' hq' hle => ?_⟩
  have hq'N : (⟨q', hq'.1⟩ : PrimeSpectrum T) ∈ support T N := by
    rw [support_eq_zeroLocus]
    exact hq'.2
  have h2 := hq'N
  rw [support_of_exact (LinearMap.exact_subtype_mkQ K) K.subtype_injective K.mkQ_surjective] at h2
  have h3 : x ∈ q' := by
    refine hq'.1.mem_of_pow_mem n (annihilator_le_of_mem_support (h2.resolve_right fun h3 =>
      h1 (mem_support_mono hle h3)) (mem_annihilator.2 fun m => Subtype.ext ?_))
    exact (Submodule.mem_torsionBy_iff (x ^ n) _).1 m.2
  exact (PrimeSpectrum.ext_iff.1 (eq_of_le_of_lengthAt_ne_top p hle hqp (h _ hq'N h3))).ge

end Module
