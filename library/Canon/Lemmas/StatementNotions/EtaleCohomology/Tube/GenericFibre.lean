import Canon.Lemmas.StatementNotions.EtaleCohomology.Tube.Cover
import Canon.Lemmas.StatementNotions.EtaleCohomology.Tube.Root

/-!
# Kummer theory of the generic fibre of a strict localisation of the affine line

Let `V` be a normal domain with algebraically closed fraction field `K` over a perfect field, and
`C` a strict localisation of `V[X]` whose closed point is closed in its fibre over `V`. A fraction
of the generic fibre `K ⊗ C` that is an `N`-th power over an étale cover is an `N`-th power. So the
first cohomology of the `N`-th roots of unity of `K ⊗ C` vanishes.

## Main result

* `EtaleTube.exists_pow_eq_of_cover`.
-/

universe u

open Polynomial TensorProduct StatementNotions.EtaleCohomology

namespace StatementNotions.EtaleTube

/-- Sums of the products `b * b'` over a localisation are such sums over the ring, up to a
denominator. -/
theorem exists_mul_mem_span_of_isLocalization {C R F : Type*} [CommRing C] [CommRing R] [Field F]
    [Algebra C R] [Algebra R F] [Algebra C F] [IsScalarTower C R F] (M : Submonoid C)
    [IsLocalization M R] {N : ℕ} (hN : N ≠ 0) {f x : F}
    (hx : x ∈ Submodule.span R (rootProducts R N f)) :
    ∃ m ∈ M, algebraMap C F m * x ∈ Submodule.span C (rootProducts C N f) := by
  have hM (r : R) : ∃ m ∈ M, ∃ c, algebraMap C F c = algebraMap C F m * algebraMap R F r := by
    obtain ⟨⟨c, m⟩, h⟩ := IsLocalization.surj M r
    exact ⟨m, m.2, c, by
      rw [IsScalarTower.algebraMap_apply C R F, IsScalarTower.algebraMap_apply C R F, ← map_mul,
        mul_comm, h]⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, b', rfl, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := hx
    obtain ⟨m, hm, c, hc⟩ := hM r
    obtain ⟨m', hm', c', hc'⟩ := hM r'
    refine ⟨m * m', mul_mem hm hm', Submodule.subset_span ⟨algebraMap C F m * b,
      algebraMap C F m' * b', by rw [map_mul]; ring, ⟨m ^ (N - 1) * c, ?_⟩,
      ⟨m' ^ (N - 1) * c', ?_⟩⟩⟩
    · rw [map_mul, hc, hr, map_pow, mul_pow, ← pow_sub_one_mul hN (algebraMap C F m)]
      ring
    · rw [map_mul, hc', hr', map_pow, mul_pow, ← pow_sub_one_mul hN (algebraMap C F m')]
      ring
  | zero => exact ⟨1, one_mem M, by rw [mul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨m', hm', hy⟩ := hy
    refine ⟨m * m', mul_mem hm hm', ?_⟩
    have := add_mem (Submodule.smul_mem _ m' hx) (Submodule.smul_mem _ m hy)
    rw [Algebra.smul_def, Algebra.smul_def] at this
    rw [map_mul]
    convert this using 1
    ring
  | smul r x _ hx =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨m', hm', c, hc⟩ := hM r
    refine ⟨m' * m, mul_mem hm' hm, ?_⟩
    have := Submodule.smul_mem _ c hx
    rw [Algebra.smul_def, hc] at this
    rw [map_mul, Algebra.smul_def]
    convert this using 1
    ring

/-- The fraction field of a localisation of a domain is the fraction field of the domain. -/
theorem isFractionRing_of_isLocalization {C R F : Type*} [CommRing C] [IsDomain C] [CommRing R]
    [Field F] [Algebra C R] [Algebra R F] [Algebra C F] [IsScalarTower C R F] [IsFractionRing R F]
    {M : Submonoid C} (hM : M ≤ nonZeroDivisors C) [IsLocalization M R] : IsFractionRing C F := by
  have : FaithfulSMul C F := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq C R F]
    exact (IsFractionRing.injective R F).comp (IsLocalization.injective R hM)
  refine .of_field C F fun z => ?_
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  obtain ⟨⟨c, d⟩, m, h⟩ : ∃ (p : C × C) (m : M), (algebraMap C R p.1 = algebraMap C R m * x ∧
      algebraMap C R p.2 = algebraMap C R m * y) := by
    obtain ⟨⟨c, m⟩, hc⟩ := IsLocalization.surj M x
    obtain ⟨⟨d, m'⟩, hd⟩ := IsLocalization.surj M y
    refine ⟨(c * m', d * m), m * m', ?_, ?_⟩
    · rw [map_mul, ← hc, Submonoid.coe_mul, map_mul]
      ring
    · rw [map_mul, ← hd, Submonoid.coe_mul, map_mul]
      ring
  have hm : algebraMap C F m ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C F)).2
    (nonZeroDivisors.ne_zero (hM m.2))
  refine ⟨c, d, ?_⟩
  rw [IsScalarTower.algebraMap_apply C R F c, IsScalarTower.algebraMap_apply C R F d, h.1, h.2,
    map_mul, map_mul, ← IsScalarTower.algebraMap_apply C R F, mul_div_mul_left _ _ hm]

/-- **Kummer theory of the generic fibre**: let `R` be the generic fibre over `V` of a strict
localisation `C` of `V[X]` whose closed point is closed in its fibre over `V`. A fraction of `R`
that is an `N`-th power over an étale cover is an `N`-th power. -/
theorem exists_pow_eq_of_cover (k K : Type*) {V C : Type u} {R F S : Type*} [Field k]
    [PerfectField k] [CommRing V] [Algebra k V] [IsDomain V] [IsIntegrallyClosed V] [Field K]
    [IsAlgClosed K] [Algebra V K] [IsFractionRing V K] [CommRing C] [Algebra V C] [Algebra V[X] C]
    [IsScalarTower V V[X] C] (hC : IsStrictLocalization V[X] C) {a b : V}
    (hb : IsUnit (algebraMap V C b)) (ha : ¬ IsUnit (algebraMap V[X] C (.C b * X - .C a)))
    [CommRing R] [Algebra C R]
    [IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors V)) R] [Field F] [Algebra R F]
    [IsFractionRing R F] {N : ℕ} (hN : (N : k) ≠ 0) {f : F} (hf : f ≠ 0)
    [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S] {w : F ⊗[R] S}
    (hw : w ^ N = f ⊗ₜ 1) : ∃ g, g ^ N = f := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hN Nat.cast_zero
  have := hC.isDomain
  have := hC.isIntegrallyClosed
  have hVC (v : V) : algebraMap V C v = algebraMap V[X] C (.C v) :=
    IsScalarTower.algebraMap_apply V V[X] C v
  have hle : Algebra.algebraMapSubmonoid C (nonZeroDivisors V) ≤ nonZeroDivisors C := by
    rintro _ ⟨v, hv, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rw [hVC, map_ne_zero_iff _ hC.algebraMap_injective, C_ne_zero]
    exact nonZeroDivisors.ne_zero hv
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hle
  have : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R _ hle
  let _ : Algebra C F := ((algebraMap R F).comp (algebraMap C R)).toAlgebra
  have : IsScalarTower C R F := .of_algebraMap_eq' rfl
  have : IsFractionRing C F := isFractionRing_of_isLocalization (R := R) hle
  obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := exists_mul_mem_span_of_isLocalization
    (Algebra.algebraMapSubmonoid C (nonZeroDivisors V)) hN0 (one_mem_span_rootProducts hN0 hf hw)
  rw [mul_one, hVC] at h
  exact exists_pow_eq_of_mem_span k K hC (hVC b ▸ hb) ha hN hf (nonZeroDivisors.ne_zero hs) h

end StatementNotions.EtaleTube
