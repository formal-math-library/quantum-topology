import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.DNumber

/-!
# The coefficient test for d-numbers

If an algebraic integer divides and is divided by each of its conjugates and `a₀, …, aₙ = 1` are
the coefficients of its minimal polynomial, then `a₀ ^ (n - k)` divides `aₖ ^ n` for each `k`.

## Main results

* `SmallIndexSubfactors.coeff_zero_pow_dvd_coeff_pow`: the divisibility.
-/

open Polynomial CategoryTheory MonoidalCategory

universe v u

namespace SmallIndexSubfactors

open TensorCat

/-- **The coefficients of a d-number.** If the quotients of `x` by its conjugates are algebraic
integers and `g` is its monic irreducible integer polynomial, of degree `n`, then
`g₀ ^ (n - k) ∣ gₖ ^ n`. -/
theorem coeff_zero_pow_dvd_coeff_pow {x : ℂ} (hx0 : x ≠ 0)
    (hx : ∀ σ : ℂ →+* ℂ, IsIntegral ℤ (x / σ x)) {g : ℤ[X]} (hmon : g.Monic)
    (hirr : Irreducible g) (hgx : aeval x g = 0) {k : ℕ} (hk : k ≤ g.natDegree) :
    g.coeff 0 ^ (g.natDegree - k) ∣ g.coeff k ^ g.natDegree := by
  set n := g.natDegree
  set P := g.map (algebraMap ℤ ℂ) with hP
  have hdeg : P.natDegree = n := natDegree_map_eq_of_injective Int.cast_injective _
  have hcard : P.roots.card = P.natDegree := (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have hmin : minpoly ℚ x = g.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      hmon.isPrimitive).1 hirr) (by
        rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hgx) (hmon.map _)).symm.trans
      (by rw [algebraMap_int_eq])
  have halg : IsAlgebraic ℚ x :=
    ⟨g.map (algebraMap ℤ ℚ), (hmon.map _).ne_zero, by rwa [aeval_map_algebraMap]⟩
  have hroot : ∀ a ∈ P.roots, a ≠ 0 ∧ IsIntegral ℤ (a / x) ∧ IsIntegral ℤ (x / a) := by
    intro a ha
    obtain ⟨σ, rfl⟩ := Complex.exists_ringEquiv_apply_eq_of_aeval_minpoly_eq_zero (w := a) halg
      (by rw [hmin, aeval_map_algebraMap, aeval_def, ← eval_map]; exact (mem_roots'.1 ha).2)
    refine ⟨(map_ne_zero σ.toRingHom).2 hx0, ?_, hx σ.toRingHom⟩
    have h1 := (hx σ.symm.toRingHom).map σ.toRingHom.toIntAlgHom
    simpa using h1
  have hck : ∀ j ≤ n, (g.coeff j : ℂ) = (-1) ^ (n - j) * P.roots.esymm (n - j) := fun j hj => by
    have h := coeff_eq_esymm_roots_of_card hcard (hdeg.symm ▸ hj)
    rw [(hmon.map _).leadingCoeff, one_mul, hdeg] at h
    rw [← h, hP, coeff_map, eq_intCast]
  have hsymm : ∀ m, IsIntegral ℤ (P.roots.esymm m / x ^ m) := fun m => by
    rw [Multiset.esymm, ← Multiset.sum_map_div]
    refine IsIntegral.multiset_sum fun c hc => ?_
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hc
    obtain ⟨hsub, hm⟩ := Multiset.mem_powersetCard.1 hs
    have e : s.prod / x ^ m = (s.map fun a => a / x).prod := by
      rw [Multiset.prod_map_div]
      simp [hm]
    change IsIntegral ℤ (s.prod / x ^ m)
    rw [e]
    refine IsIntegral.multiset_prod fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hd
    exact (hroot a (Multiset.mem_of_le hsub ha)).2.1
  have hlast : P.roots.esymm n = P.roots.prod := by
    rw [← hdeg, ← hcard, Multiset.esymm, Multiset.powersetCard_self]
    simp
  have hprod : IsIntegral ℤ (x ^ n / P.roots.prod) := by
    have e : x ^ n / P.roots.prod = (P.roots.map fun a => x / a).prod := by
      rw [Multiset.prod_map_div]
      simp [← hdeg, ← hcard]
    rw [e]
    refine IsIntegral.multiset_prod fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hd
    exact (hroot a ha).2.2
  have h0 : (g.coeff 0 : ℂ) ≠ 0 := by
    rw [hck 0 n.zero_le, Nat.sub_zero, hlast]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Multiset.prod_ne_zero fun h => (hroot 0 h).1 rfl)
  have hint : IsIntegral ℤ (algebraMap ℚ ℂ
      ((g.coeff k : ℚ) ^ n / (g.coeff 0 : ℚ) ^ (n - k))) := by
    rw [map_div₀, map_pow, map_pow, map_intCast, map_intCast]
    have e : (g.coeff k : ℂ) ^ n / (g.coeff 0 : ℂ) ^ (n - k) =
        ((-1) ^ (n - k) * (P.roots.esymm (n - k) / x ^ (n - k))) ^ n *
          ((-1) ^ n * (x ^ n / P.roots.prod)) ^ (n - k) := by
      rw [hck k hk, hck 0 n.zero_le, Nat.sub_zero, hlast]
      have hne := Multiset.prod_ne_zero (s := P.roots) fun h => (hroot 0 h).1 rfl
      set m := n - k
      have h1 : ((-1 : ℂ) ^ (n * m)) * ((-1) ^ (n * m)) = 1 := by
        rw [← mul_pow]
        norm_num
      simp only [mul_pow, div_pow, ← pow_mul, mul_comm m n]
      rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)), mul_mul_mul_comm, h1,
        one_mul, div_mul_div_cancel₀ (pow_ne_zero _ hx0)]
    rw [e]
    exact (((IsIntegral.neg isIntegral_one).pow _).mul (hsymm _)).pow _ |>.mul
      ((((IsIntegral.neg isIntegral_one).pow _).mul hprod).pow _)
  rw [isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective, IsIntegrallyClosed.isIntegral_iff]
    at hint
  obtain ⟨j, hj⟩ := hint
  refine ⟨j, ?_⟩
  have h0' : (g.coeff 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun h => h0 (by rw [h, Int.cast_zero])
  rw [eq_intCast, eq_div_iff (pow_ne_zero _ h0')] at hj
  exact_mod_cast hj.symm.trans (mul_comm _ _)

end SmallIndexSubfactors
