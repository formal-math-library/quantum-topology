import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic.LinearCombination

/-!
# Functions away from a divisor, locally

Let `s` be a regular element of a ring `R` and `R'` the ring of functions away from `s`.  For each
`f` in `R` the functions away from `f` embed into the functions away from `f` and `s`.  So an
element of `R'` comes from `R` if it does so near each prime.

## Main results

* `MainEquivalence.exists_awaySquare`: the ring of functions away from `f` and `s`.
* `MainEquivalence.mem_range_of_forall_prime`: functions that extend locally extend.
* `MainEquivalence.span_eq_top_of_forall_prime`: so do unimodular rows.
-/

universe u

namespace MainEquivalence

variable {k R R' : Type u} [CommRing k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [Algebra R R'] [IsScalarTower k R R'] {s : R} [IsLocalization.Away s R']
  (hs : s ∈ nonZeroDivisors R)

include hs

/-- **Functions away from two divisors** of which one is regular. -/
theorem exists_awaySquare (f : R) :
    ∃ (K : Type u) (_ : CommRing K) (_ : Algebra k K) (j : Localization.Away f →ₐ[k] K)
      (e : R' →ₐ[k] K), Function.Injective j ∧ (∀ r, e (algebraMap R R' r) = j (algebraMap R _ r)) ∧
        (∀ x, e x = 0 → ∃ m : ℕ, algebraMap R R' f ^ m * x = 0) ∧
          ∀ {T : Type u} [CommRing T] [Algebra k T] (u : R' →ₐ[k] T)
            (v : Localization.Away f →ₐ[k] T), (∀ r, u (algebraMap R R' r) = v (algebraMap R _ r)) →
              ∃ w : K →ₐ[k] T, w.comp e = u ∧ w.comp j = v := by
  let A := Localization.Away f
  let K := Localization.Away (algebraMap R A s)
  let j : A →ₐ[k] K := IsScalarTower.toAlgHom k A K
  have hj : Function.Injective j := IsLocalization.injective K (M := .powers (algebraMap R A s))
    (Submonoid.powers_le.2 (IsLocalization.map_nonZeroDivisors_le (.powers f) A ⟨s, hs, rfl⟩))
  have hu : IsUnit (j.comp (IsScalarTower.toAlgHom k R A) s) :=
    IsLocalization.Away.algebraMap_isUnit (algebraMap R A s)
  let e : R' →ₐ[k] K := IsLocalization.Away.liftAlgHom s hu
  have he (r) : e (algebraMap R R' r) = j (algebraMap R A r) := IsLocalization.Away.lift_eq s hu r
  refine ⟨K, _, _, j, e, hj, he, fun x hx => ?_, fun {T _ _} u v h => ?_⟩
  · obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj s x
    have h₁ : j (algebraMap R A r) = 0 := by rw [← he, ← hr, map_mul, hx, zero_mul]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (.powers f) A r).1
      (hj (h₁.trans (map_zero j).symm))
    refine ⟨m, ((IsLocalization.Away.algebraMap_isUnit (S := R') s).pow n).mul_left_injective ?_⟩
    change _ * _ * _ = 0 * _
    rw [mul_assoc, hr, ← map_pow, ← map_mul, zero_mul]
    exact (congrArg _ hm).trans (map_zero _)
  · have hv : IsUnit (v (algebraMap R A s)) :=
      h s ▸ (IsLocalization.Away.algebraMap_isUnit s).map u
    let w : K →ₐ[k] T := IsLocalization.Away.liftAlgHom (algebraMap R A s) hv
    have hw (a) : w (j a) = v a := IsLocalization.Away.lift_eq (algebraMap R A s) hv a
    refine ⟨w, AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (.powers s)
      (RingHom.ext fun r => ?_)), AlgHom.ext hw⟩
    exact (congrArg w (he r)).trans ((hw _).trans (h r).symm)

/-- **Functions that extend locally** over a divisor extend. -/
theorem mem_range_of_forall_prime {x : R'}
    (h : ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal, ∀ {K : Type u} [CommRing K] [Algebra k K]
      (j : Localization.Away f →ₐ[k] K) (e : R' →ₐ[k] K), Function.Injective j →
        (∀ r, e (algebraMap R R' r) = j (algebraMap R _ r)) → e x ∈ j.range) :
    x ∈ (algebraMap R R').range := by
  let M := LinearMap.range (Algebra.linearMap R R')
  refine M.mem_of_span_eq_top_of_smul_pow_mem {f | ∃ n : ℕ, f ^ n • x ∈ M} ?_ x fun f => f.2
  by_contra hJ
  obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ hJ
  obtain ⟨f, hf, hx⟩ := h ⟨P, hP.isPrime⟩
  obtain ⟨K, _, _, j, e, hj, he, he', -⟩ := exists_awaySquare (k := k) (R' := R') hs f
  obtain ⟨a, ha⟩ := hx j e hj he
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj f a
  obtain ⟨m, hm⟩ := he' (x * algebraMap R R' f ^ n - algebraMap R R' r) (by
    rw [map_sub, map_mul, map_pow, he, he, ← hr, ← ha, map_mul, map_pow]
    exact sub_self _)
  refine hf (hJP (Ideal.subset_span ⟨m + n, f ^ m * r, ?_⟩))
  rw [Algebra.linearMap_apply, Algebra.smul_def, map_mul, map_pow, map_pow]
  linear_combination -hm

/-- **Rows that are unimodular locally** are unimodular. -/
theorem span_eq_top_of_forall_prime {ι : Type*} {x : ι → R'}
    (hx : ∀ i, x i ∈ (algebraMap R R').range)
    (h : ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal, ∀ {K : Type u} [CommRing K] [Algebra k K]
      (j : Localization.Away f →ₐ[k] K) (e : R' →ₐ[k] K), Function.Injective j →
        (∀ r, e (algebraMap R R' r) = j (algebraMap R _ r)) →
          Ideal.span {a | ∃ i, j a = e (x i)} = ⊤) :
    Ideal.span {r | ∃ i, algebraMap R R' r = x i} = ⊤ := by
  by_contra hJ
  obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ hJ
  obtain ⟨f, hf, h⟩ := h ⟨P, hP.isPrime⟩
  obtain ⟨K, _, _, j, e, hj, he, -⟩ := exists_awaySquare (k := k) (R' := R') hs f
  refine (IsLocalization.map_algebraMap_ne_top_iff_disjoint (.powers f) (Localization.Away f) P).2
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime f).2 hf) ?_
  refine top_le_iff.1 ((h j e hj he).ge.trans (Ideal.span_le.2 ?_))
  rintro a ⟨i, ha⟩
  obtain ⟨r, hr⟩ := hx i
  have h' : algebraMap R (Localization.Away f) r = a := hj (by rw [← he, hr, ha])
  exact h' ▸ Ideal.mem_map_of_mem _ (hJP (Ideal.subset_span ⟨i, hr⟩))

end MainEquivalence
