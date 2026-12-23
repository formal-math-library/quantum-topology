import Canon.Lemmas.RingTheory.Derivation.Sweep
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Canon.Lemmas.StatementNotions.EtaleCohomology.Tube.Divisorial
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Finiteness of modules with connections

Let all derivations of a smooth domain in characteristic zero act on a module, of any size, by the
Leibniz rule.  If the fibres at the primes of height at most one have one finite dimension, then the
torsion-free quotient is finite.

The primes of height one are used through elements `π` that generate them locally:
`∀ c ∈ p, ∃ e ∉ p, π ∣ e * c`.

## Main results

* `Module.exists_pow_smul_mem_span`: a torsion-free module is finite at a prime of height one if the
  fibre there is as large as the rank.
* `Module.exists_smul_mem_of_pow_smul_mem`: connections without poles have no denominators.
* `Module.finite_of_connections`, `Module.finite_quotient_torsion`.
-/

noncomputable section

open TensorProduct

namespace Ideal

variable {R : Type*} [CommRing R] {p : Ideal R} [p.IsPrime] {π : R}
  (h : ∀ c ∈ p, ∃ e ∉ p, π ∣ e * c)

include h

/-- Common denominators for elements of a prime ideal that `π` generates locally. -/
theorem exists_forall_mul_eq_mul {r : ℕ} {a : Fin r → R} (ha : ∀ i, a i ∈ p) :
    ∃ e ∉ p, ∃ a' : Fin r → R, ∀ i, e * a i = π * a' i := by
  choose e he a' ha' using fun i => h (a i) (ha i)
  refine ⟨∏ i, e i, fun hp => ?_, fun i => (∏ j ∈ Finset.univ.erase i, e j) * a' i, fun i => ?_⟩
  · obtain ⟨i, -, hi⟩ := (IsPrime.prod_mem_iff (p := p)).1 hp
    exact he i hi
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, ha' i]
    ring

variable [IsDomain R] [IsNoetherianRing R] (hπ : π ∈ p)

include hπ

/-- Every element is locally a power of `π` times a unit. -/
theorem exists_mul_eq_pow_mul {a : R} (ha : a ≠ 0) :
    ∃ n : ℕ, ∃ e ∉ p, ∃ u ∉ p, e * a = π ^ n * u := by
  let A := Localization.AtPrime p
  have hinj := IsLocalization.injective A p.primeCompl_le_nonZeroDivisors
  have hunit : ¬ IsUnit (algebraMap R A π) := fun hu =>
    ((IsLocalization.AtPrime.isUnit_to_map_iff A p π).1 hu) hπ
  obtain ⟨n, y, hy, hn⟩ := WfDvdMonoid.max_power_factor' (a₀ := algebraMap R A a)
    (by rwa [Ne, map_eq_zero_iff _ hinj]) hunit
  obtain ⟨u, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl y
  refine ⟨n, s, s.2, u, fun hu => hy ?_, hinj ?_⟩
  · obtain ⟨e, he, c, hc⟩ := h u hu
    refine ⟨IsLocalization.mk' A c (⟨e, he⟩ * s), ?_⟩
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, ← hc, IsLocalization.mk'_eq_iff_eq]
    refine congrArg _ ?_
    rw [Submonoid.coe_mul]
    ring
  · rw [map_mul, hn, map_mul, map_pow, mul_comm, mul_assoc, IsLocalization.mk'_spec]

/-- A locally principal prime ideal is minimal over each of its nonzero elements. -/
theorem mem_minimalPrimes_span_of_dvd {f : R} (hf : f ∈ p) (hf0 : f ≠ 0) :
    p ∈ (span {f}).minimalPrimes := by
  refine ⟨⟨inferInstance, (span_singleton_le_iff_mem _).2 hf⟩, fun q hq hqp => ?_⟩
  have := hq.1
  have hfq := (span_singleton_le_iff_mem _).1 hq.2
  obtain ⟨n, e, he, u, hu, hn⟩ := exists_mul_eq_pow_mul h hπ hf0
  have hπq : π ∈ q := this.mem_of_pow_mem n <|
    (this.mem_or_mem (hn ▸ q.mul_mem_left e hfq)).resolve_right fun h => hu (hqp h)
  intro c hc
  obtain ⟨e, he, hd⟩ := h c hc
  exact (this.mem_or_mem (q.mem_of_dvd hd hπq)).resolve_left fun h => he (hqp h)

end Ideal

/-- A smooth domain over a field is integrally closed. -/
theorem Algebra.Smooth.isIntegrallyClosed (k R : Type*) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.Smooth k R] : IsIntegrallyClosed R :=
  .of_localization_maximal fun p _ _ =>
    have := Algebra.Smooth.uniqueFactorizationMonoid_atPrime k R p
    UniqueFactorizationMonoid.instIsIntegrallyClosed

namespace Module

/-- A basis of the fibre at a prime ideal comes from elements of the module. -/
theorem exists_forall_mem_of_finrank_eq {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N]
    [Module R N] (p : Ideal R) [p.IsPrime] {r : ℕ}
    [Module.Finite p.ResidueField (p.ResidueField ⊗[R] N)]
    (hr : finrank p.ResidueField (p.ResidueField ⊗[R] N) = r) :
    ∃ b : Fin r → N, ∀ (a : Fin r → R) (π : R) (y : N), π ∈ p → ∑ i, a i • b i = π • y →
      ∀ i, a i ∈ p := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' p.ResidueField
    fun x : N => (1 : p.ResidueField) ⊗ₜ[R] x
  have htop : ⊤ ≤ Submodule.span p.ResidueField
      (Set.range ((fun x : N => (1 : p.ResidueField) ⊗ₜ[R] x) ∘ a)) := by
    rw [hspan]
    intro z _
    induction z with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul c x =>
      rw [← mul_one c, ← smul_eq_mul, ← smul_tmul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  let B := Basis.mk hli htop
  have := Module.Finite.finite_basis B
  have := Fintype.ofFinite κ
  let e := Fintype.equivFinOfCardEq ((finrank_eq_card_basis B).symm.trans hr)
  refine ⟨a ∘ e.symm, fun c π y hπ hy i => ?_⟩
  have h1 : ∑ i, algebraMap R p.ResidueField (c (e i)) • (1 : p.ResidueField) ⊗ₜ[R] a i = 0 := by
    have h2 := congrArg (TensorProduct.mk R p.ResidueField N 1) hy
    rw [map_sum, ← e.sum_comp, map_smul, ← algebraMap_smul p.ResidueField π,
      Ideal.algebraMap_residueField_eq_zero.2 hπ, zero_smul] at h2
    simpa using h2
  have h2 := Fintype.linearIndependent_iff.1 hli _ h1 (e.symm i)
  rwa [e.apply_symm_apply, Ideal.algebraMap_residueField_eq_zero] at h2

variable {R : Type*} [CommRing R] [IsDomain R] {N : Type*} [AddCommGroup N] [Module R N] {r : ℕ}

/-- An independent family as long as the rank generates the module up to torsion. -/
theorem exists_smul_mem_span_of_rank_eq {b : Fin r → N}
    (hb : LinearIndependent R b) (h : Module.rank R N = r) (x : N) :
    ∃ a : R, a ≠ 0 ∧ a • x ∈ Submodule.span R (Set.range b) := by
  have h1 := rank_quotient_add_rank_of_isDomain (Submodule.span R (Set.range b))
  have h2 : Cardinal.mk (Set.range b) = r := by
    simpa using Cardinal.mk_range_eq_of_injective hb.injective
  rw [h, rank_span hb, h2, ← zero_add (r : Cardinal), ← add_assoc, Cardinal.add_nat_inj, add_zero,
    rank_eq_zero_iff] at h1
  obtain ⟨a, ha, h⟩ := h1 (Submodule.Quotient.mk x)
  exact ⟨a, ha, (Submodule.Quotient.mk_eq_zero _).1 h⟩

section LocallyPrincipal

variable [IsNoetherianRing R] [Module.IsTorsionFree R N] {p : Ideal R} [p.IsPrime] {π : R}
  (h : ∀ c ∈ p, ∃ e ∉ p, π ∣ e * c) (hπ : π ∈ p) (hπ0 : π ≠ 0) {b : Fin r → N}
  (hb : ∀ (a : Fin r → R) (y : N), ∑ i, a i • b i = π • y → ∀ i, a i ∈ p)

include h hπ hπ0 hb

/-- Elements that are independent in the fibre at a locally principal prime ideal are
independent. -/
theorem linearIndependent_of_forall_mem : LinearIndependent R b := by
  have key (n : ℕ) (a : Fin r → R) (ha : ∑ i, a i • b i = 0) :
      ∃ e ∉ p, ∀ i, π ^ n ∣ e * a i := by
    induction n generalizing a with
    | zero => exact ⟨1, p.primeCompl.one_mem, fun i => by simp⟩
    | succ n ih =>
      obtain ⟨e, he, a', ha'⟩ := Ideal.exists_forall_mul_eq_mul h (hb a 0 (by rw [ha, smul_zero]))
      obtain ⟨e', he', hd⟩ := ih a' <| (smul_eq_zero.1 (show π • ∑ i, a' i • b i = 0 by
        simp_rw [Finset.smul_sum, smul_smul, ← ha', mul_smul, ← Finset.smul_sum, ha,
          smul_zero])).resolve_left hπ0
      refine ⟨e' * e, p.primeCompl.mul_mem he' he, fun i => ?_⟩
      rw [mul_assoc, ha', mul_left_comm, pow_succ']
      exact mul_dvd_mul_left _ (hd i)
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  by_contra h0
  obtain ⟨n, e, he, u, hu, hn⟩ := Ideal.exists_mul_eq_pow_mul h hπ h0
  obtain ⟨e', he', hd⟩ := key (n + 1) a ha
  have h1 := (hd i).mul_left e
  rw [mul_left_comm, hn, mul_left_comm, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ hπ0)] at h1
  exact p.primeCompl.mul_mem he' hu (p.mem_of_dvd h1 hπ)

/-- If the fibre at a locally principal prime ideal is as large as the rank, then its bases generate
the module locally. -/
theorem exists_smul_mem_span (hr : Module.rank R N = r) (x : N) :
    ∃ c ∉ p, c • x ∈ Submodule.span R (Set.range b) := by
  have key (n : ℕ) (y : N) (hy : π ^ n • y ∈ Submodule.span R (Set.range b)) :
      ∃ c ∉ p, c • y ∈ Submodule.span R (Set.range b) := by
    induction n generalizing y with
    | zero => exact ⟨1, p.primeCompl.one_mem, by simpa using hy⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hy
      obtain ⟨e, he, a', ha'⟩ := Ideal.exists_forall_mul_eq_mul h
        (hb a (π ^ n • y) (by rw [ha, pow_succ', mul_smul]))
      obtain ⟨c, hc, hcy⟩ := ih (e • y) (by
        refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨a', smul_right_injective N hπ0 ?_⟩
        simp only [Finset.smul_sum, smul_smul, ← ha']
        simp only [mul_smul, ← Finset.smul_sum, ha]
        rw [smul_comm e, ← mul_smul π, ← pow_succ'])
      exact ⟨c * e, p.primeCompl.mul_mem hc he, by rwa [mul_smul]⟩
  obtain ⟨a, ha, hx⟩ := exists_smul_mem_span_of_rank_eq
    (linearIndependent_of_forall_mem h hπ hπ0 hb) hr x
  obtain ⟨n, e, he, u, hu, hn⟩ := Ideal.exists_mul_eq_pow_mul h hπ ha
  obtain ⟨c, hc, hcx⟩ := key n (u • x) (by
    rw [← mul_smul, ← hn, mul_smul]
    exact Submodule.smul_mem _ _ hx)
  exact ⟨c * u, p.primeCompl.mul_mem hc hu, by rwa [mul_smul]⟩

/-- If the fibre at a locally principal prime ideal is as large as the rank, then a power of `π`
puts the module locally into the span of any independent family as long as the rank. -/
theorem exists_pow_smul_mem_span (hr : Module.rank R N = r) {e : Fin r → N}
    (he : LinearIndependent R e) :
    ∃ m : ℕ, ∀ x : N, ∃ c ∉ p, c • π ^ m • x ∈ Submodule.span R (Set.range e) := by
  have h1 (i : Fin r) : ∃ n : ℕ, ∃ u ∉ p, (π ^ n * u) • b i ∈ Submodule.span R (Set.range e) := by
    obtain ⟨a, ha, hx⟩ := exists_smul_mem_span_of_rank_eq he hr (b i)
    obtain ⟨n, e, he, u, hu, hn⟩ := Ideal.exists_mul_eq_pow_mul h hπ ha
    exact ⟨n, u, hu, by rw [← hn, mul_smul]; exact Submodule.smul_mem _ _ hx⟩
  choose n u hu hn using h1
  refine ⟨∑ i, n i, fun x => ?_⟩
  obtain ⟨c, hc, hx⟩ := exists_smul_mem_span h hπ hπ0 hb hr x
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
  refine ⟨(∏ i, u i) * c, p.primeCompl.mul_mem (fun hp => ?_) hc, ?_⟩
  · obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (p := p)).1 hp
    exact hu i hi
  · rw [mul_smul, smul_comm c, ← ha, Finset.smul_sum, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨w, hw⟩ := mul_dvd_mul (pow_dvd_pow π (Finset.single_le_sum_of_canonicallyOrdered
      (f := n) (Finset.mem_univ i))) (Finset.dvd_prod_of_mem u (Finset.mem_univ i))
    rw [← mul_smul, mul_comm, hw, smul_comm, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hn i))

end LocallyPrincipal

variable {k : Type*} [Field k] [CharZero k] [Algebra k R]

omit [IsDomain R] in
/-- **Connections without poles have no denominators.**  Let a derivation move `π` out of a prime
ideal, and let its action keep a submodule up to an element outside the prime ideal.  If a power of
`π` puts the module locally into the submodule, then the two agree locally. -/
theorem exists_smul_mem_of_pow_smul_mem {p : Ideal R} [p.IsPrime] {π : R}
    {δ : Derivation k R R} (hδ : δ π ∉ p) {D : N →+ N} (hD : ∀ r m, D (r • m) = δ r • m + r • D m)
    {L : Submodule R N} {f : R} (hf : f ∉ p) (hL : ∀ x ∈ L, f • D x ∈ L) (m : ℕ)
    (h : ∀ x : N, ∃ c ∉ p, c • π ^ m • x ∈ L) (x : N) : ∃ c ∉ p, c • x ∈ L := by
  induction m generalizing x with
  | zero => simpa using h x
  | succ m ih =>
    refine ih (fun x => ?_) x
    obtain ⟨c, hc, hx⟩ := h x
    obtain ⟨c', hc', hx'⟩ := h (D x)
    have hm : ((m + 1 : ℕ) : R) ∉ p := fun hp => ‹p.IsPrime›.ne_top <|
      p.eq_top_of_isUnit_mem hp (by
        rw [← map_natCast (algebraMap k R)]
        exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 m.succ_ne_zero)).map _)
    refine ⟨c * c * c' * f * (((m + 1 : ℕ) : R) * δ π), ?_, ?_⟩
    · simp only [Ideal.IsPrime.mul_mem_iff_mem_or_mem ‹p.IsPrime›, hc, hc', hf, hm, hδ, or_self,
        not_false_eq_true]
    · have h2 : (c * c * c' * f * (((m + 1 : ℕ) : R) * δ π)) • π ^ m • x =
          (c * c') • f • D (c • π ^ (m + 1) • x) - (c' * f * δ c) • c • π ^ (m + 1) • x -
            (c * c * f) • c' • π ^ (m + 1) • D x := by
        rw [hD, hD, Derivation.leibniz_pow, m.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
        module
      rw [h2]
      exact sub_mem (sub_mem (L.smul_mem _ (hL _ hx)) (L.smul_mem _ hx)) (L.smul_mem _ hx')

variable [Algebra.Smooth k R]

variable (k R) in
/-- Finitely many derivations of a smooth domain move the local generators of all its locally
principal prime ideals. -/
theorem exists_fin_derivation_notMem :
    ∃ (n : ℕ) (δ : Fin n → Derivation k R R), ∀ (p : Ideal R) [p.IsPrime] (π : R), π ∈ p → π ≠ 0 →
      (∀ c ∈ p, ∃ e ∉ p, π ∣ e * c) → ∃ j, δ j π ∉ p := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R Ω[R⁄k]
  refine ⟨n, fun j => (LinearMap.proj j ∘ₗ g).compDer (KaehlerDifferential.D k R),
    fun p _ π hπ hπ0 h => ?_⟩
  by_contra! hc
  refine ‹p.IsPrime›.ne_top (Ideal.eq_top_of_derivation_mem (k := k)
    (fun h0 => hπ0 (by simpa [h0] using hπ)) fun δ c hcp => ?_)
  have h1 : δ π ∈ p := by
    rw [← δ.liftKaehlerDifferential_comp_D, ← LinearMap.id_apply (R := R)
      (KaehlerDifferential.D k R π), ← hfg, LinearMap.comp_apply, f.pi_apply_eq_sum_univ, map_sum]
    refine p.sum_mem fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    exact p.mul_mem_right _ (hc j)
  obtain ⟨e, he, w, hw⟩ := h c hcp
  have h2 := congrArg δ hw
  rw [δ.leibniz, δ.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← eq_sub_iff_add_eq] at h2
  refine (‹p.IsPrime›.mem_or_mem (h2 ▸ ?_)).resolve_left he
  exact sub_mem (add_mem (p.mul_mem_right _ hπ) (p.mul_mem_left _ h1)) (p.mul_mem_right _ hcp)

/-- **Finiteness of modules with connections**: a torsion-free module over a smooth domain in
characteristic zero, on which all derivations act, is finite if its fibres at the primes of height
at most one have one finite dimension. -/
theorem finite_of_connections [Module.IsTorsionFree R N]
    (h : ∀ δ : Derivation k R R, ∃ D : N →+ N, ∀ r m, D (r • m) = δ r • m + r • D m)
    (hr : ∀ (p : Ideal R) [p.IsPrime], p.height ≤ 1 →
      Module.Finite p.ResidueField (p.ResidueField ⊗[R] N) ∧
        Module.finrank p.ResidueField (p.ResidueField ⊗[R] N) = r) :
    Module.Finite R N := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsIntegrallyClosed R := Algebra.Smooth.isIntegrallyClosed k R
  have hrank : Module.rank R N = r := by
    obtain ⟨h1, h2⟩ := hr ⊥ (by simp)
    have h3 := IsLocalizedModule.lift_rank_eq (nonZeroDivisors R)
      (TensorProduct.mk R (⊥ : Ideal R).ResidueField N 1) le_rfl
    rw [← IsFractionRing.rank_right_eq R (⊥ : Ideal R).ResidueField,
      ← finrank_eq_rank, h2] at h3
    simpa using h3.symm
  obtain ⟨e, he⟩ := Module.le_rank_iff.1 hrank.ge
  obtain ⟨n, δ, hδ⟩ := exists_fin_derivation_notMem R k
  choose D hD using fun j => h (δ j)
  let L := Submodule.span R (Set.range e)
  obtain ⟨f, hf0, hf⟩ : ∃ f : R, f ≠ 0 ∧ ∀ j, ∀ x ∈ L, f • D j x ∈ L := by
    choose a ha ha' using fun ji : Fin n × Fin r =>
      exists_smul_mem_span_of_rank_eq he hrank (D ji.1 (e ji.2))
    refine ⟨∏ ji, a ji, Finset.prod_ne_zero_iff.2 fun ji _ => ha ji, fun j x hx => ?_⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (j, i)), mul_smul]
      exact L.smul_mem _ (ha' (j, i))
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul c x hx' hx =>
      rw [hD, smul_add, smul_comm _ c]
      exact add_mem (L.smul_mem _ (L.smul_mem _ hx')) (L.smul_mem _ hx)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ (p : Ideal R) [p.IsPrime] (π : R), π ∈ p → π ≠ 0 →
      (∀ c ∈ p, ∃ e ∉ p, π ∣ e * c) → ∀ x : N, ∃ c ∉ p, c • f ^ m • x ∈ L := by
    have h1 (p : Ideal R) [p.IsPrime] (π : R) (hπ : π ∈ p) (hπ0 : π ≠ 0)
        (h1 : ∀ c ∈ p, ∃ e ∉ p, π ∣ e * c) : ∃ m : ℕ, ∀ x : N, ∃ c ∉ p, c • π ^ m • x ∈ L := by
      obtain ⟨h2, h3⟩ := hr p (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
        (Ideal.span {π}) p (Ideal.mem_minimalPrimes_span_of_dvd h1 hπ hπ hπ0))
      obtain ⟨b, hb⟩ := exists_forall_mem_of_finrank_eq p h3
      exact exists_pow_smul_mem_span h1 hπ hπ0 (fun a y => hb a π y hπ) hrank he
    have h2 (p : Ideal R) (hp : p ∈ (Ideal.span {f}).minimalPrimes) : ∀ᶠ m : ℕ in Filter.atTop,
        ∀ (_ : p.IsPrime) (π : R), π ∈ p → π ≠ 0 → (∀ c ∈ p, ∃ e ∉ p, π ∣ e * c) →
          ∀ x : N, ∃ c ∉ p, c • f ^ m • x ∈ L := by
      have := hp.1.1
      by_cases hπ : ∃ π ∈ p, π ≠ 0 ∧ ∀ c ∈ p, ∃ e ∉ p, π ∣ e * c
      · obtain ⟨π, hπ, hπ0, h2⟩ := hπ
        obtain ⟨m, hm⟩ := h1 p π hπ hπ0 h2
        obtain ⟨e, he, w, hw⟩ := h2 f ((Ideal.span_singleton_le_iff_mem _).1 hp.1.2)
        filter_upwards [Filter.eventually_ge_atTop m] with n hn _ _ _ _ _ x
        obtain ⟨c, hc, hx⟩ := hm x
        refine ⟨c * e ^ m, p.primeCompl.mul_mem hc (p.primeCompl.pow_mem he m), ?_⟩
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
        have h3 : (c * e ^ m) • f ^ (m + l) • x = (w ^ m * f ^ l) • c • π ^ m • x := by
          rw [smul_smul, smul_smul, smul_smul]
          refine congrArg (· • x) ?_
          have h4 := congrArg (· ^ m) hw
          simp only [mul_pow] at h4
          linear_combination c * f ^ l * h4
        exact h3 ▸ L.smul_mem _ hx
      · exact .of_forall fun m _ π h1 h2 h3 => (hπ ⟨π, h1, h2, h3⟩).elim
    obtain ⟨m, hm⟩ := ((Filter.eventually_all_finite
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {f}))).2 h2).exists
    refine ⟨m, fun p hp π hπ hπ0 h3 x => ?_⟩
    by_cases hfp : f ∈ p
    · exact hm p (Ideal.mem_minimalPrimes_span_of_dvd h3 hπ hfp hf0) hp π hπ hπ0 h3 x
    · obtain ⟨j, hj⟩ := hδ p π hπ hπ0 h3
      obtain ⟨l, hl⟩ := h1 p π hπ hπ0 h3
      exact exists_smul_mem_of_pow_smul_mem hj (hD j) hfp (hf j) l hl _
  have hL (x : N) : f ^ m • x ∈ L := by
    obtain ⟨a, ha, hx⟩ := exists_smul_mem_span_of_rank_eq he hrank x
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
    have hd (i : Fin r) : a ∣ f ^ m * c i := by
      by_contra hn
      obtain ⟨p, hp, h1, π, hπ, hπ0, h2⟩ := StatementNotions.EtaleTube.exists_prime_of_not_dvd ha hn
      obtain ⟨u, hu, hx'⟩ := hm p π hπ hπ0 h2 x
      obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx'
      refine hu (h1 u ⟨b i, Fintype.linearIndependent_iffₛ.1 he
        (fun i => u * (f ^ m * c i)) (fun i => a * b i) ?_ i⟩)
      simp only [mul_smul, ← Finset.smul_sum, hc, hb]
      rw [smul_comm a, smul_comm a]
    choose b hb using hd
    refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨b, smul_right_injective N ha ?_⟩
    simp only [Finset.smul_sum, smul_smul, ← hb]
    simp only [mul_smul, ← Finset.smul_sum, hc]
    exact smul_comm _ _ _
  have : Module.Finite R L := .span_of_finite R (Set.finite_range e)
  exact .of_injective (((f ^ m) • (LinearMap.id : N →ₗ[R] N)).codRestrict L hL) fun x y h =>
    smul_right_injective N (pow_ne_zero m hf0) (congrArg Subtype.val h)

/-- The torsion-free quotient of a module with connections is finite if the fibres in codimension
one are. -/
theorem finite_quotient_torsion
    (h : ∀ δ : Derivation k R R, ∃ D : N →+ N, ∀ r m, D (r • m) = δ r • m + r • D m)
    (hr : ∀ (p : Ideal R) [p.IsPrime], p.height ≤ 1 →
      Module.Finite p.ResidueField (p.ResidueField ⊗[R] N) ∧
        Module.finrank p.ResidueField (p.ResidueField ⊗[R] N) = r) :
    Module.Finite R (N ⧸ Submodule.torsion R N) := by
  refine finite_of_connections (k := k) (r := r) (fun δ => ?_) fun p _ hp => ?_
  · obtain ⟨D, hD⟩ := h δ
    refine ⟨QuotientAddGroup.lift (Submodule.torsion R N).toAddSubgroup
      ((Submodule.torsion R N).mkQ.toAddMonoidHom.comp D) fun x ⟨a, ha⟩ =>
        (Submodule.Quotient.mk_eq_zero _).2 ⟨a * a, ?_⟩, fun r m => ?_⟩
    · have h1 := congrArg (a • D ·) ha
      simp only [Submonoid.smul_def, hD, map_zero, smul_add, smul_zero] at h1 ha
      rwa [smul_comm, ha, smul_zero, zero_add, ← mul_smul] at h1
    · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      exact congrArg _ (hD r m)
  · obtain ⟨h1, h2⟩ := hr p hp
    let e := LinearEquiv.ofBijective ((Submodule.torsion R N).mkQ.baseChange p.ResidueField)
      (bijective_lTensor_mkQ_torsion h _)
    exact ⟨.equiv e, e.finrank_eq.symm.trans h2⟩

end Module
