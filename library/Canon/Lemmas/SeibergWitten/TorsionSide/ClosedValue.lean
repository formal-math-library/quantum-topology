import Canon.Lemmas.SeibergWitten.TorsionSide.Centre
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The value of a closed manifold with infinite cyclic homology

An equation `P f = ± T ^ m Q` read in `T = t^{1/2}` with `Q ≠ 0` is one in `t`, as its exponents
have one parity.  So when the fraction computed on the cable of a surgery presentation is
`± Δ(T²) / (T - T⁻¹)²`, the centred value of the manifold is, in degree `j`, `± ∑ k a_{k-j}`, the
expansion of `t Δ(t) / (t - 1)²`.

* `GroupRing.exists_seriesAction_eq_of_doubledSeries`: the parity.
* `SeibergWitten.TorsionSide.Centring.coeff_value_eq_sum`: the value, with its degree.
-/

open GroupRing AddMonoidAlgebra
open scoped LaurentPolynomial

namespace GroupRing

/-- A polynomial is read in `T` as a series or as a polynomial alike. -/
theorem doubledSeries_coeff (x : AddMonoidAlgebra ℤ ℤ) :
    doubledSeries ⇑x.coeff = doubleHom x := by
  have h1 : doubledSeries ⇑(1 : AddMonoidAlgebra ℤ ℤ).coeff = 1 := by
    ext n
    rw [coeff_doubledSeries
      (isFiniteBelow_of_finite (1 : AddMonoidAlgebra ℤ ℤ).coeff.hasFiniteSupport),
      show (1 : LaurentSeries ℤ) = HahnSeries.single 0 1 from rfl, HahnSeries.coeff_single,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> grind
  conv_lhs => rw [← mul_one x]
  rw [← seriesAction_coeff, doubledSeries_seriesAction
    (isFiniteBelow_of_finite (1 : AddMonoidAlgebra ℤ ℤ).coeff.hasFiniteSupport), h1, mul_one]

/-- **Parity**: an equation in `T = t^{1/2}` with a polynomial of `t` which is not zero on the
right is an equation in `t`. -/
theorem exists_seriesAction_eq_of_doubledSeries {f : ℤ → ℤ}
    (hf : IsFiniteBelow (AddMonoidHom.id ℤ) f) (P : AddMonoidAlgebra ℤ ℤ)
    {Q : AddMonoidAlgebra ℤ ℤ} (hQ : Q ≠ 0) {m : ℤ} {σ : ℤˣ}
    (h : doubleHom P * doubledSeries f = HahnSeries.single m (σ : ℤ) * doubleHom Q) :
    ∃ k : ℤ, m = 2 * k ∧ seriesAction P f = ⇑(single k (σ : ℤ) * Q).coeff := by
  have hPf := hf.seriesAction P
  rw [← doubledSeries_seriesAction hf] at h
  obtain ⟨n, hn⟩ : ∃ n, Q.coeff n ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hQ (coeff_injective (Finsupp.ext fun a => by simpa using h0 a))
  have heven : Even m := by
    have hc := congrArg (fun s : LaurentSeries ℤ => s.coeff (2 * n + m)) h
    rw [HahnSeries.coeff_single_mul, add_sub_cancel_right, ← doubledSeries_coeff,
      coeff_doubledSeries (isFiniteBelow_of_finite Q.coeff.hasFiniteSupport),
      if_pos (even_two_mul n), Int.mul_ediv_cancel_left _ two_ne_zero,
      coeff_doubledSeries hPf] at hc
    by_contra hm
    rw [if_neg fun h2 => hm (by simpa using h2.sub (even_two_mul n))] at hc
    exact mul_ne_zero σ.ne_zero hn hc.symm
  obtain ⟨k, hk⟩ := heven
  refine ⟨k, by omega, eq_of_doubledSeries_eq hPf
    (isFiniteBelow_of_finite (single k (σ : ℤ) * Q).coeff.hasFiniteSupport) ?_⟩
  rw [h, doubledSeries_coeff, map_mul, doubleHom_single, hk, two_mul]

/-- The series `j ↦ ∑ k a_{k-j}` of a Laurent polynomial. -/
noncomputable def secondOrderSeries (Δ : ℤ[T;T⁻¹]) (j : ℤ) : ℤ :=
  Δ.coeff.sum fun n r => r * ((n + j).toNat : ℤ)

theorem secondOrderSeries_eq_finsum (Δ : ℤ[T;T⁻¹]) (j : ℤ) :
    secondOrderSeries Δ j = ∑ᶠ k : ℕ, (k : ℤ) * Δ.coeff ((k : ℤ) - j) := by
  classical
  rw [secondOrderSeries, finsum_eq_sum_of_support_subset _
    (s := (Δ.coeff.support.image fun n => (n + j).toNat)) fun k hk => ?_]
  · rw [Finsupp.sum, ← Finset.sum_filter_add_sum_filter_not Δ.coeff.support fun n => 0 ≤ n + j,
      Finset.sum_eq_zero (s := Δ.coeff.support.filter fun n => ¬0 ≤ n + j) fun n hn => ?_,
      add_zero]
    · refine Finset.sum_bij_ne_zero (fun n _ _ => (n + j).toNat) (fun n hn _ => ?_)
        (fun n hn _ n' hn' _ he => ?_) (fun k hk hne => ?_) (fun n hn _ => ?_)
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.1 hn).1
      · have := (Finset.mem_filter.1 hn).2
        have := (Finset.mem_filter.1 hn').2
        omega
      · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
        refine ⟨(k : ℤ) - j, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h2, by omega⟩, ?_,
          by omega⟩
        simp only [sub_add_cancel, Int.toNat_natCast]
        exact mul_ne_zero h2 h1
      · have := (Finset.mem_filter.1 hn).2
        rw [show (((n + j).toNat : ℕ) : ℤ) - j = n by omega, mul_comm]
    · have := (Finset.mem_filter.1 hn).2
      rw [show (n + j).toNat = 0 by omega, Nat.cast_zero, mul_zero]
  · obtain ⟨-, h2⟩ := mul_ne_zero_iff.1 hk
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(k : ℤ) - j, Finsupp.mem_support_iff.2 h2, by omega⟩)

theorem isFiniteBelow_secondOrderSeries (Δ : ℤ[T;T⁻¹]) :
    IsFiniteBelow (AddMonoidHom.id ℤ) (secondOrderSeries Δ) := by
  intro k
  refine (Δ.coeff.support.finite_toSet.biUnion fun n _ =>
    Set.finite_Icc (-n) k).subset fun j hj => ?_
  obtain ⟨n, hn, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj.1
  obtain ⟨-, h2⟩ := mul_ne_zero_iff.1 hne
  refine Set.mem_biUnion hn ⟨?_, hj.2⟩
  have : (n + j).toNat ≠ 0 := by exact_mod_cast h2
  omega

/-- The series `j ↦ ∑ k a_{k-j}` times `(t - 1)²` is `t Δ(t⁻¹)`. -/
theorem seriesAction_secondOrderSeries (Δ : ℤ[T;T⁻¹]) :
    seriesAction ((single 1 1 - 1) ^ 2) (secondOrderSeries Δ) =
      ⇑(single 1 1 * LaurentPolynomial.invert Δ : AddMonoidAlgebra ℤ ℤ).coeff := by
  induction Δ using AddMonoidAlgebra.induction_linear with
  | zero =>
    have h0 : secondOrderSeries 0 = 0 := funext fun j => by simp [secondOrderSeries]
    simp [h0]
  | add x y hx hy =>
    have h1 : secondOrderSeries (x + y) = secondOrderSeries x + secondOrderSeries y :=
      funext fun j => by
        simp only [secondOrderSeries, AddMonoidAlgebra.coeff_add, Pi.add_apply]
        exact Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
    rw [h1, map_add, hx, hy, map_add LaurentPolynomial.invert, mul_add, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add]
  | single n r =>
    funext j
    have hS : ∀ i, secondOrderSeries (single n r) i = r * ((n + i).toNat : ℤ) := fun i => by
      rw [secondOrderSeries, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by rw [zero_mul])]
    rw [pow_two, map_mul, Module.End.mul_apply, seriesAction_single_sub_one,
      seriesAction_single_sub_one, seriesAction_single_sub_one, hS, hS, hS]
    have hinv : (LaurentPolynomial.invert (single n r : ℤ[T;T⁻¹])) = single (-n) r := by
      ext i
      rw [LaurentPolynomial.invert_apply]
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs <;> omega
    rw [hinv, single_mul_single, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · obtain rfl : j = 1 + -n := h.symm
      rw [show (n + (1 + -n - 1 - 1)).toNat = 0 by omega,
        show (n + (1 + -n - 1)).toNat = 0 by omega, show (n + (1 + -n)).toNat = 1 by omega]
      ring
    · have h3 : ((n + (j - 1 - 1)).toNat : ℤ) - 2 * ((n + (j - 1)).toNat : ℤ) +
          ((n + j).toNat : ℤ) = 0 := by omega
      linear_combination r * h3

end GroupRing

namespace SeibergWitten.TorsionSide

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}} {J : Valuation 𝒯}

/-- **The value of a homology `S¹ × S²`**: if a non-zero `P`, the product of the factors of a
surgery presentation, carries the centred value to `X`, and `X / P` is `± Δ(T²) / (T - T⁻¹)²`
with `Δ` symmetric and not zero, the term of degree `j` is `± ∑ k a_{k-j}`. -/
theorem Centring.coeff_value_eq_sum {Z : Centring 𝒯} {M : 𝒯.Piece} {c : 𝒯.H M →+ ℤ}
    (hM : 𝒯.IsAdmissible M c) {P X : LaurentSeries ℤ} (hP : P ≠ 0)
    (hX : P * Z.value J M c = X) {Δ : ℤ[T;T⁻¹]} (hΔ : LaurentPolynomial.invert Δ = Δ)
    (hΔ0 : Δ ≠ 0) {σ : ℤˣ}
    (hτ : X * Centring.factor 1 ^ 2 = HahnSeries.single 0 (σ : ℤ) * doubleHom Δ * P) :
    ∀ j : ℤ, (Z.value J M c).coeff (2 * j) =
      σ * ∑ᶠ i : ℕ, (i : ℤ) * Δ.coeff ((i : ℤ) - j) := by
  have hf := J.isFiniteBelow_valueAlong hM
  have hv : Z.value J M c * Centring.factor 1 ^ 2 =
      HahnSeries.single 0 (σ : ℤ) * doubleHom Δ :=
    mul_left_cancel₀ hP (by rw [← mul_assoc, hX, hτ, mul_comm])
  have hsq : HahnSeries.single (2 : ℤ) (1 : ℤ) * Centring.factor 1 ^ 2 =
      doubleHom ((single 1 1 - 1) ^ 2) := by
    have h1 : HahnSeries.single (1 : ℤ) (1 : ℤ) * Centring.factor 1 =
        HahnSeries.single 2 1 - 1 := by
      simp only [Centring.factor, mul_sub, HahnSeries.single_mul_single, mul_one]
      rfl
    rw [map_pow, map_sub doubleHom, map_one doubleHom, doubleHom_single, mul_one, ← h1, mul_pow,
      pow_two (HahnSeries.single (1 : ℤ) (1 : ℤ)), HahnSeries.single_mul_single, mul_one]
    rfl
  set cM := Z.centre M c with hcM
  have hone : HahnSeries.single (2 - cM) (1 : ℤ) * HahnSeries.single cM 1 =
      HahnSeries.single 2 1 := by
    rw [HahnSeries.single_mul_single, sub_add_cancel, mul_one]
  obtain ⟨k, hk2, hk⟩ := exists_seriesAction_eq_of_doubledSeries hf ((single 1 1 - 1) ^ 2) hΔ0
    (m := 2 - cM) (σ := σ) (by
      rw [← hsq, show HahnSeries.single (2 - cM) (σ : ℤ) =
        HahnSeries.single (2 - cM) 1 * HahnSeries.single 0 (σ : ℤ) by
          rw [HahnSeries.single_mul_single, add_zero, one_mul], mul_assoc, mul_assoc, ← hv,
        ← hone, Centring.value]
      ring)
  have hG := seriesAction_secondOrderSeries Δ
  rw [hΔ] at hG
  have heq : J.valueAlong M c =
      seriesAction (single (k - 1) (σ : ℤ)) (secondOrderSeries Δ) := by
    refine eq_of_seriesAction_listDenominator (φ := AddMonoidHom.id ℤ) (l := [1, 1])
      (fun g hg => by simp_all) hf ((isFiniteBelow_secondOrderSeries Δ).seriesAction _) ?_
    rw [show listDenominator [(1 : ℤ), 1] = ((single 1 1 - 1) ^ 2 : AddMonoidAlgebra ℤ ℤ) by
      simp [listDenominator, pow_two], hk, ← Module.End.mul_apply, ← map_mul,
      mul_comm ((single 1 1 - 1) ^ 2 : AddMonoidAlgebra ℤ ℤ), map_mul, Module.End.mul_apply, hG,
      seriesAction_coeff, ← mul_assoc, single_mul_single, mul_one, sub_add_cancel]
  intro j
  rw [Centring.value, HahnSeries.coeff_single_mul, one_mul, coeff_doubledSeries hf,
    if_pos (by rw [← hcM, show 2 * j - cM = 2 * (j + k - 1) by omega]; exact even_two_mul _),
    ← hcM, show 2 * j - cM = 2 * (j + (k - 1)) by omega, Int.mul_ediv_cancel_left _ two_ne_zero,
    heq, seriesAction_single, add_sub_cancel_right, secondOrderSeries_eq_finsum]

end SeibergWitten.TorsionSide
