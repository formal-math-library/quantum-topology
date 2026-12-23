/-
Independence from independence modulo a parameter and torsion killed by a character.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Descent along a parameter

Let a map `Φ` kill all the torsion by powers of a parameter `t` and let a family be independent
modulo `t` under `Φ`.  If every nonzero coefficient is a power of `t` times one prime to `t`, the
family is linearly independent: so a spanning family of this kind is a basis.

## Main results

* `Skein.RogerYang.linearIndependent_of_adicDescent`: the descent.
* `Skein.RogerYang.exists_eq_pow_mul_single`: the coefficients `k[G]` over a factorial `k`.
-/

noncomputable section

namespace Skein.RogerYang

/-- **Descent along a parameter.** -/
theorem linearIndependent_of_adicDescent {R M F κ : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup F] {t : R} (ht : IsLeftRegular t) (e : κ → M) (Φ : M →+ F)
    (hsep : ∀ r : R, r ≠ 0 → ∃ m r', r = t ^ m * r' ∧ ¬ t ∣ r')
    (htor : ∀ (m : ℕ) (x : M), t ^ m • x = 0 → Φ x = 0)
    (hind : ∀ c : κ →₀ R, Φ (Finsupp.linearCombination R e c) = 0 → ∀ i, t ∣ c i) :
    LinearIndependent R e := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.1 hne
  -- divide all the coefficients by the largest common power of `t`
  obtain ⟨m₀, r₀, hr₀, hr₀'⟩ := hsep (c i₀) (by simpa using hi₀)
  have hbound : ∀ m, (∀ i, t ^ m ∣ c i) → t ^ m ∣ t ^ m₀ * r₀ := fun m hm => hr₀ ▸ hm i₀
  have key : ∀ m, (∀ i, t ^ m ∣ c i) → ∀ i, t ^ (m + 1) ∣ c i := by
    intro m hm
    choose d hd using hm
    let c' : κ →₀ R := Finsupp.onFinset c.support (fun i => if c i = 0 then 0 else d i)
      fun i hi => Finsupp.mem_support_iff.2 fun h => hi (if_pos h)
    have hc' : t ^ m • c' = c := Finsupp.ext fun i => by
      by_cases h : c i = 0
      · simp [c', h]
      · simpa [c', h] using (hd i).symm
    have h0 := htor m (Finsupp.linearCombination R e c') (by rw [← map_smul, hc', hc])
    intro i
    obtain ⟨a, ha⟩ := hind c' h0 i
    refine ⟨a, ?_⟩
    rw [← hc', Finsupp.smul_apply, smul_eq_mul, ha, pow_succ, mul_assoc]
  have hall : ∀ m i, t ^ m ∣ c i := fun m => by
    induction m with
    | zero => simp
    | succ m ih => exact key m ih
  -- so `t` divides the coefficient that is prime to it
  obtain ⟨d, hd⟩ := hbound (m₀ + 1) (hall _)
  exact hr₀' ⟨d, (ht.pow m₀) (by simpa only [pow_succ, mul_assoc] using hd)⟩

/-- In the monoid algebra over a factorial domain, every nonzero element is a power of a prime
constant times an element that it does not divide. -/
theorem exists_eq_pow_mul_single {k G : Type*} [CommRing k] [IsDomain k] [WfDvdMonoid k]
    [AddCommMonoid G] {t₀ : k} (ht₀ : Irreducible t₀) {r : AddMonoidAlgebra k G} (hr : r ≠ 0) :
    ∃ m r', r = AddMonoidAlgebra.single 0 t₀ ^ m * r' ∧
      ¬ AddMonoidAlgebra.single 0 t₀ ∣ r' := by
  classical
  -- a coefficient bounds the powers of the constant that divide the element
  obtain ⟨g, hg⟩ := Finsupp.ne_iff.1 (mt AddMonoidAlgebra.coeff_eq_zero.1 hr)
  obtain ⟨N, a, hna, hrg⟩ :=
    WfDvdMonoid.max_power_factor (show r.coeff g ≠ 0 by simpa using hg) ht₀
  have hdvd : ∀ m, AddMonoidAlgebra.single 0 t₀ ^ m ∣ r → m ≤ N := by
    rintro m ⟨q, hq⟩
    by_contra hm
    rw [AddMonoidAlgebra.single_pow, smul_zero] at hq
    have h1 : r.coeff g = t₀ ^ m * q.coeff g := by
      rw [hq, AddMonoidAlgebra.coeff_single_zero_mul]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hm)
    refine hna ⟨t₀ ^ j * q.coeff g, mul_left_cancel₀ (pow_ne_zero N ht₀.ne_zero) ?_⟩
    rw [← hrg, h1]
    ring
  let m := Nat.findGreatest (fun m => AddMonoidAlgebra.single 0 t₀ ^ m ∣ r) N
  have hm : AddMonoidAlgebra.single 0 t₀ ^ m ∣ r :=
    Nat.findGreatest_spec (P := fun m => AddMonoidAlgebra.single 0 t₀ ^ m ∣ r) (Nat.zero_le N)
      (by simp)
  obtain ⟨r', hr'⟩ := hm
  refine ⟨m, r', hr', fun ⟨q, hq⟩ => ?_⟩
  have h1 : AddMonoidAlgebra.single 0 t₀ ^ (m + 1) ∣ r := ⟨q, by rw [hr', hq, pow_succ, mul_assoc]⟩
  have h2 : m + 1 ≤ m := Nat.le_findGreatest (hdvd _ h1) h1
  omega

end Skein.RogerYang
