import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# A Drinfeld eigenvalue series determines its monomial

The series `Q(u/q) R(uq) / (Q(uq) R(u/q))` remembers the multiset of roots of `Q` minus that of
`R`, as soon as `q` has infinite order. Thus the monomial attached to an eigenvalue series is
well defined, and distinct monomials have distinct series.
-/

open Polynomial

namespace QuantumAffine

/-- A finitely supported function invariant under translation by an element of infinite order
vanishes. -/
theorem finsupp_eq_zero_of_periodic {G M : Type*} [Group G] [Zero M] {c : G}
    (hc : ¬ IsOfFinOrder c) {f : G →₀ M} (h : ∀ a, f (a * c) = f a) : f = 0 := by
  ext a
  by_contra ha
  have hn : ∀ n : ℕ, f (a * c ^ n) = f a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, h, ih]
  refine Set.infinite_range_of_injective (f := fun n : ℕ => a * c ^ n) ?_
    (f.support.finite_toSet.subset ?_)
  · exact fun x y hxy => injective_pow_iff_not_isOfFinOrder.mpr hc (mul_left_cancel hxy)
  · rintro _ ⟨n, rfl⟩
    simpa [hn] using ha

variable {K : Type*} [Field K]

/-- A product of factors `1 - a X` with nonzero `a` determines the multiset of these `a`. -/
theorem multiset_eq_of_prod_one_sub_eq {A B : Multiset Kˣ}
    (h : (A.map fun a : Kˣ => 1 - C (a : K) * X).prod =
      (B.map fun a : Kˣ => 1 - C (a : K) * X).prod) : A = B := by
  have hroots : ∀ A : Multiset Kˣ,
      (A.map fun a : Kˣ => 1 - C (a : K) * X).prod.roots = A.map fun a : Kˣ => (a : K)⁻¹ := by
    intro A
    have hfac : ∀ a : Kˣ, 1 - C (a : K) * X = C (-(a : K)) * (X - C (a : K)⁻¹) := fun a => by
      rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ a.ne_zero]
      simp [sub_eq_add_neg, add_comm]
    rw [Multiset.map_congr rfl fun a _ => hfac a, Multiset.prod_map_mul,
      show (A.map fun a : Kˣ => C (-(a : K))) = (A.map fun a : Kˣ => -(a : K)).map C from
        (Multiset.map_map _ _ _).symm, ← map_multiset_prod C,
      roots_C_mul _ (Multiset.prod_ne_zero (by simp [Multiset.mem_map])),
      show (A.map fun a : Kˣ => X - C (a : K)⁻¹) =
        (A.map fun a : Kˣ => (a : K)⁻¹).map fun b : K => X - C b by
        rw [Multiset.map_map]; rfl,
      roots_multiset_prod_X_sub_C]
  refine Multiset.map_injective (f := fun a : Kˣ => (a : K)⁻¹)
    (fun a b hab => Units.ext (inv_injective hab)) ?_
  rw [← hroots, ← hroots, h]

/-- Two pairs of multisets giving the same Drinfeld eigenvalue series, cross-multiplied, have
the same difference: `A + B' = A' + B`. -/
theorem add_eq_add_of_series_eq {q : Kˣ} (hq : ¬ IsOfFinOrder q) {A B A' B' : Multiset Kˣ}
    (h : ((A + B').map fun a : Kˣ => 1 - C ((a * q⁻¹ : Kˣ) : K) * X).prod *
        ((A' + B).map fun a : Kˣ => 1 - C ((a * q : Kˣ) : K) * X).prod =
      ((A + B').map fun a : Kˣ => 1 - C ((a * q : Kˣ) : K) * X).prod *
        ((A' + B).map fun a : Kˣ => 1 - C ((a * q⁻¹ : Kˣ) : K) * X).prod) :
    A + B' = A' + B := by
  classical
  set S := A + B'
  set T := A' + B
  have hms : S.map (· * q⁻¹) + T.map (· * q) = S.map (· * q) + T.map (· * q⁻¹) := by
    refine multiset_eq_of_prod_one_sub_eq (K := K) ?_
    simpa [Multiset.map_add, Multiset.prod_add, Multiset.map_map] using h
  have hcount : ∀ (M : Multiset Kˣ) (r a : Kˣ), (M.map (· * r)).count (a * r) = M.count a :=
    fun M r a => Multiset.count_map_eq_count' _ _ (mul_left_injective r) a
  let f : Kˣ →₀ ℤ :=
    Finsupp.onFinset (S.toFinset ∪ T.toFinset) (fun a => (S.count a : ℤ) - T.count a) fun a ha => by
      by_contra hmem
      simp only [Finset.mem_union, Multiset.mem_toFinset, not_or] at hmem
      exact ha (by simp [Multiset.count_eq_zero_of_notMem hmem.1,
        Multiset.count_eq_zero_of_notMem hmem.2])
  have hqq : ¬ IsOfFinOrder (q * q) := fun hf => hq (by
    rw [← pow_two] at hf
    exact hf.of_pow (by norm_num))
  have hf : f = 0 := finsupp_eq_zero_of_periodic hqq fun a => by
    have hc := congrArg (Multiset.count (a * q)) hms
    rw [Multiset.count_add, Multiset.count_add, hcount S q, hcount T q,
      show a * q = a * (q * q) * q⁻¹ by simp [mul_assoc], hcount S q⁻¹, hcount T q⁻¹] at hc
    simp only [f, Finsupp.onFinset_apply]
    omega
  ext a
  have := DFunLike.congr_fun hf a
  simp only [f, Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply] at this
  omega

end QuantumAffine
