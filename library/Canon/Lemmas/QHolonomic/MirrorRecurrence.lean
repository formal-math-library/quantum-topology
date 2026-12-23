import Canon.ColoredJones.KnotFunction
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.TrefoilSum
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.QHolonomic.RecurrenceCriteria
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The recurrence polynomial of a mirror image

Let `R` be a domain with a unit `t` and an involution `x ↦ x̄` with `t̄ = t⁻¹`, such as the Laurent
polynomials in `t` with `t ↦ t⁻¹`. If an odd function `f : ℤ → R` satisfies the recurrence
`∑_j α_j(t ^ (2 * n)) f (n + j) = 0` of order `d`, then applying the involution and replacing `n`
by `-n - d` gives the recurrence `∑_i ᾱ_(d - i)(t ^ (2 * d) t ^ (2 * n)) f̄ (n + i) = 0` for the
function `f̄ : n ↦ (f n)‾`. This transformation of operators is an involution, so it carries
recurrence polynomials of `f` to recurrence polynomials of `f̄`. For the coloured Jones function of
a knot, `f̄` is the function of the mirror image, and at `t = -1` the transformation reverses the
order of the coefficients: the polynomial `ε(β)(L, M)` becomes `L^d ε(β)(L⁻¹, M)`.

## Main definitions

* `QHolonomic.barScale σ t d`: the substitution `a(M) ↦ ā(t ^ (2 * d) M)` on polynomials in `M`.
* `QHolonomic.mirrorPoly σ t d α`: the operator `∑_i ᾱ_(d - i)(t ^ (2 * d) M) L^i`.

## Main results

* `QHolonomic.sum_mirrorPoly`: the action of the transformed operator on `f̄`.
* `QHolonomic.IsRecurrencePolynomial.mirror`: the transform of a recurrence polynomial of an odd
  function `f` is a recurrence polynomial of `f̄`.
* `QHolonomic.IsRecurrencePolynomial.exists_invert`: over `ℂ[t, t⁻¹]`, the function
  `n ↦ f(n)(t⁻¹)` has a recurrence polynomial whose specialisation at `t = -1` is the reflected
  specialisation of a recurrence polynomial of `f`.
* `ColoredJones.wordFunction_mirror`: the function of the mirror braid word.
* `QHolonomic.exists_isRecurrencePolynomial_leftTrefoil`: the function of the braid word `σ₀⁻³`,
  whose closure is the left-handed trefoil, has a recurrence polynomial whose specialisation at
  `t = -1` is `(L - 1) (L + M⁶)` up to a factor in `M`.
-/

open Polynomial

namespace QHolonomic

section General

variable {R : Type*} [CommRing R]

/-- A ring endomorphism `σ` with `σ t = t⁻¹` sends `t ^ m` to `t ^ (-m)`. -/
theorem map_val_zpow_of_map_eq_inv (σ : R →+* R) (t : Rˣ) (hσt : σ (t : R) = ((t⁻¹ : Rˣ) : R))
    (m : ℤ) : σ ((t ^ m : Rˣ) : R) = ((t ^ (-m) : Rˣ) : R) := by
  have h : Units.map (σ : R →* R) t = t⁻¹ := Units.ext hσt
  have h2 : σ ((t ^ m : Rˣ) : R) = ((Units.map (σ : R →* R) (t ^ m) : Rˣ) : R) := rfl
  rw [h2, map_zpow, h, inv_zpow']

/-- The substitution `a(M) ↦ ā(t ^ (2 * d) M)` on polynomials in `M`: the ring endomorphism `σ`
is applied to the coefficients and `M` is replaced by `t ^ (2 * d) M`. -/
noncomputable def barScale (σ : R →+* R) (t : Rˣ) (d : ℕ) : R[X] →+* R[X] :=
  eval₂RingHom (C.comp σ) (C ((t ^ (2 * (d : ℤ)) : Rˣ) : R) * X)

/-- `barScale` on constants. -/
theorem barScale_C (σ : R →+* R) (t : Rˣ) (d : ℕ) (r : R) :
    barScale σ t d (C r) = C (σ r) := by
  simp [barScale]

/-- `barScale` on the variable. -/
theorem barScale_X (σ : R →+* R) (t : Rˣ) (d : ℕ) :
    barScale σ t d X = C ((t ^ (2 * (d : ℤ)) : Rˣ) : R) * X := by
  simp [barScale]

/-- The value of `barScale σ t d a` at `t ^ (2 * n)` is `σ` of the value of `a` at
`t ^ (2 * (-n - d))`, when `σ t = t⁻¹`. -/
theorem eval_barScale (σ : R →+* R) (t : Rˣ)
    (hσt : σ (t : R) = ((t⁻¹ : Rˣ) : R)) (d : ℕ) (a : R[X]) (n : ℤ) :
    (barScale σ t d a).eval ((t ^ (2 * n) : Rˣ) : R) =
      σ (a.eval ((t ^ (2 * (-n - d)) : Rˣ) : R)) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, eval_add, map_add, hp, hq]
  | monomial k r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, barScale_C, barScale_X]
    simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow]
    rw [map_val_zpow_of_map_eq_inv σ t hσt, ← Units.val_mul, ← zpow_add]
    congr 4
    ring

/-- `barScale` is an involution when `σ` is an involution with `σ t = t⁻¹`. -/
theorem barScale_barScale (σ : R →+* R) (t : Rˣ) (hσσ : ∀ x, σ (σ x) = x)
    (hσt : σ (t : R) = ((t⁻¹ : Rˣ) : R)) (d : ℕ) (a : R[X]) :
    barScale σ t d (barScale σ t d a) = a := by
  have h : (barScale σ t d).comp (barScale σ t d) = RingHom.id R[X] := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, barScale_C, barScale_C, hσσ, RingHom.id_apply]
    · rw [RingHom.comp_apply, barScale_X, map_mul, barScale_C, barScale_X,
        map_val_zpow_of_map_eq_inv σ t hσt, ← mul_assoc, ← C_mul, ← Units.val_mul, ← zpow_add,
        neg_add_cancel, zpow_zero, Units.val_one, C_1, one_mul, RingHom.id_apply]
  exact congrArg (fun φ : R[X] →+* R[X] => φ a) h

/-- A ring homomorphism `φ` with `φ ∘ σ = φ` and `φ t ^ 2 = 1` does not see `barScale`. -/
theorem map_barScale {S : Type*} [CommRing S] (σ : R →+* R) (t : Rˣ) (d : ℕ) (φ : R →+* S)
    (hφσ : ∀ x, φ (σ x) = φ x) (hφt : φ t * φ t = 1) (a : R[X]) :
    (barScale σ t d a).map φ = a.map φ := by
  have hu : Units.map (φ : R →* S) t * Units.map (φ : R →* S) t = 1 := Units.ext hφt
  have hk : φ ((t ^ (2 * (d : ℤ)) : Rˣ) : R) = 1 := by
    have h1 : φ ((t ^ (2 * (d : ℤ)) : Rˣ) : R) =
        ((Units.map (φ : R →* S) t ^ (2 * (d : ℤ)) : Sˣ) : S) := by
      rw [← map_zpow]
      rfl
    rw [h1, zpow_mul, zpow_two, hu, one_zpow, Units.val_one]
  have h : (mapRingHom φ).comp (barScale σ t d) = mapRingHom φ := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, barScale_C, coe_mapRingHom, map_C, map_C, hφσ]
    · rw [RingHom.comp_apply, barScale_X, coe_mapRingHom, Polynomial.map_mul, map_C, map_X, hk,
        C_1, one_mul]
  exact congrArg (fun ψ : R[X] →+* S[X] => ψ a) h

/-- The mirror transform of a polynomial `α = ∑ α_j(M) L^j` of degree at most `d` in `L`: the
polynomial `∑ ᾱ_(d - i)(t ^ (2 * d) M) L^i`. -/
noncomputable def mirrorPoly (σ : R →+* R) (t : Rˣ) (d : ℕ) (α : R[X][X]) : R[X][X] :=
  (α.map (barScale σ t d)).reflect d

/-- The coefficients of the mirror transform. -/
theorem coeff_mirrorPoly (σ : R →+* R) (t : Rˣ) (d : ℕ) (α : R[X][X]) (i : ℕ) :
    (mirrorPoly σ t d α).coeff i = barScale σ t d (α.coeff (revAt d i)) := by
  rw [mirrorPoly, coeff_reflect, coeff_map]

/-- The mirror transform does not raise the degree in `L` above `d`. -/
theorem natDegree_mirrorPoly_le (σ : R →+* R) (t : Rˣ) {d : ℕ} {α : R[X][X]}
    (hα : α.natDegree ≤ d) : (mirrorPoly σ t d α).natDegree ≤ d := by
  refine (natDegree_reflect_le).trans (max_le le_rfl ((natDegree_map_le).trans hα))

/-- The mirror transform is an involution. -/
theorem mirrorPoly_mirrorPoly (σ : R →+* R) (t : Rˣ) (hσσ : ∀ x, σ (σ x) = x)
    (hσt : σ (t : R) = ((t⁻¹ : Rˣ) : R)) (d : ℕ) (α : R[X][X]) :
    mirrorPoly σ t d (mirrorPoly σ t d α) = α := by
  rw [mirrorPoly, mirrorPoly, ← reflect_map, reflect_reflect, Polynomial.map_map]
  have h : (barScale σ t d).comp (barScale σ t d) = RingHom.id R[X] :=
    RingHom.ext fun a => barScale_barScale σ t hσσ hσt d a
  rw [h, Polynomial.map_id]

/-- The mirror transform of a multiple by a polynomial in `M`. -/
theorem mirrorPoly_C_mul (σ : R →+* R) (t : Rˣ) (d : ℕ) (s : R[X]) (α : R[X][X]) :
    mirrorPoly σ t d (C s * α) = C (barScale σ t d s) * mirrorPoly σ t d α := by
  rw [mirrorPoly, mirrorPoly, Polynomial.map_mul, map_C, reflect_C_mul]

/-- The mirror transform of a nonzero polynomial is not zero. -/
theorem mirrorPoly_ne_zero (σ : R →+* R) (t : Rˣ) (hσσ : ∀ x, σ (σ x) = x)
    (hσt : σ (t : R) = ((t⁻¹ : Rˣ) : R)) (d : ℕ) {α : R[X][X]} (hα : α ≠ 0) :
    mirrorPoly σ t d α ≠ 0 := by
  intro h
  apply hα
  rw [← mirrorPoly_mirrorPoly σ t hσσ hσt d α, h, mirrorPoly, Polynomial.map_zero, reflect_zero]

/-- **The mirror transform and the action.**  Let `f` be an odd function and `σ` a ring
endomorphism with `σ t = t⁻¹`. For a polynomial `α` of degree at most `d` in `L`, the operator of
the mirror transform of `α` applied to `n ↦ σ (f n)` has the value at `n` that is minus `σ` of the
value at `-n - d` of the operator of `α` applied to `f`. -/
theorem sum_mirrorPoly (σ : R →+* R) (t : Rˣ) (hσt : σ (t : R) = ((t⁻¹ : Rˣ) : R))
    {f : ℤ → R} (hodd : ∀ n : ℤ, f (-n) = -f n) {d : ℕ} {α : R[X][X]} (hα : α.natDegree ≤ d)
    (n : ℤ) :
    ((mirrorPoly σ t d α).sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * σ (f (n + j))) =
      -σ (α.sum fun j a => a.eval ((t ^ (2 * (-n - d)) : Rˣ) : R) * f (-n - d + j)) := by
  rw [Polynomial.sum_over_range' _ (fun j => by rw [eval_zero, zero_mul]) (d + 1)
      (Nat.lt_succ_of_le (natDegree_mirrorPoly_le σ t hα)),
    Polynomial.sum_over_range' _ (fun j => by rw [eval_zero, zero_mul]) (d + 1)
      (Nat.lt_succ_of_le hα),
    ← Finset.sum_range_reflect, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : d + 1 - 1 - j = d - j := by omega
  have h2 : revAt d (d - j) = j := by
    rw [revAt_le (Nat.sub_le d j)]
    omega
  have h3 : n + ((d - j : ℕ) : ℤ) = -(-n - (d : ℤ) + (j : ℤ)) := by
    rw [Nat.cast_sub hj']
    ring
  rw [h1, coeff_mirrorPoly, h2, eval_barScale σ t hσt, h3, hodd, map_mul, map_neg, mul_neg]

end General

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **The recurrence polynomial of the mirror function.**  Let `σ` be an involution of the domain
`R` with `σ t = t⁻¹` and let `f : ℤ → R` be an odd function with recurrence polynomial
`β = ∑ β_j(M) L^j` of degree `d` in `L`. Then `∑ β̄_(d - i)(t ^ (2 * d) M) L^i`, where the bar
applies `σ` to the coefficients, is a recurrence polynomial of the function `n ↦ σ (f n)`. -/
theorem IsRecurrencePolynomial.mirror (σ : R →+* R) (t : Rˣ) (hσσ : ∀ x, σ (σ x) = x)
    (hσt : σ (t : R) = ((t⁻¹ : Rˣ) : R)) {f : ℤ → R} (hodd : ∀ n : ℤ, f (-n) = -f n)
    {β : R[X][X]} (hβ : IsRecurrencePolynomial t f β) :
    IsRecurrencePolynomial t (fun n => σ (f n)) (mirrorPoly σ t β.natDegree β) := by
  rw [isRecurrencePolynomial_iff_forall_eval] at hβ ⊢
  obtain ⟨hprim, ⟨s, hs, hann⟩, hmin⟩ := hβ
  refine ⟨?_, ⟨barScale σ t β.natDegree s, ?_, ?_⟩, ?_⟩
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    rintro r ⟨q, hq⟩
    have h1 : β = C (barScale σ t β.natDegree r) * mirrorPoly σ t β.natDegree q := by
      rw [← mirrorPoly_C_mul, ← hq, mirrorPoly_mirrorPoly σ t hσσ hσt]
    have h2 : IsUnit (barScale σ t β.natDegree r) :=
      (isPrimitive_iff_isUnit_of_C_dvd.mp hprim) _ ⟨_, h1⟩
    have h3 := h2.map (barScale σ t β.natDegree)
    rwa [barScale_barScale σ t hσσ hσt] at h3
  · intro h
    apply hs
    rw [← barScale_barScale σ t hσσ hσt β.natDegree s, h, map_zero]
  · intro n
    rw [sum_mirrorPoly σ t hσt hodd le_rfl, eval_barScale σ t hσt, mul_neg, ← map_mul, hann,
      map_zero, neg_zero]
  · intro γ hγ hdeg
    by_contra hcon
    rw [not_exists] at hcon
    have hcon' : ∀ n : ℤ,
        (γ.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * σ (f (n + j))) = 0 :=
      fun n => not_not.mp (hcon n)
    have hlt : γ.natDegree < β.natDegree :=
      lt_of_lt_of_le hdeg (natDegree_mirrorPoly_le σ t le_rfl)
    obtain ⟨n, hn⟩ := hmin (mirrorPoly σ t γ.natDegree γ)
      (mirrorPoly_ne_zero σ t hσσ hσt _ hγ)
      (lt_of_le_of_lt (natDegree_mirrorPoly_le σ t le_rfl) hlt)
    apply hn
    have hodd' : ∀ m : ℤ, σ (f (-m)) = -σ (f m) := fun m => by rw [hodd, map_neg]
    have key := sum_mirrorPoly σ t hσt (f := fun m => σ (f m)) hodd' (le_refl γ.natDegree) n
    simp only [hσσ] at key
    rw [key, hcon', map_zero, neg_zero]

end Domain

section Laurent

open LaurentPolynomial

/-- The substitution `T ↦ T⁻¹` as a ring endomorphism of the Laurent polynomials. -/
private noncomputable abbrev invertHom (A : Type*) [CommRing A] : A[T;T⁻¹] →+* A[T;T⁻¹] :=
  ((invert : A[T;T⁻¹] ≃ₐ[A] A[T;T⁻¹]) : A[T;T⁻¹] →+* A[T;T⁻¹])

/-- The substitution `T ↦ T⁻¹` inverts a unit of the Laurent polynomials that is a power of
`T`. -/
theorem invert_val_eq_val_inv {A : Type*} [CommRing A] (t : A[T;T⁻¹]ˣ) {k : ℤ}
    (ht : (t : A[T;T⁻¹]) = T k) : invert (t : A[T;T⁻¹]) = ((t⁻¹ : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) := by
  rw [ht, invert_T]
  symm
  rw [Units.inv_eq_of_mul_eq_one_right]
  rw [ht, ← T_add, add_neg_cancel, T_zero]

/-- **The recurrence polynomial of the mirror image.**  Let `f : ℤ → ℂ[t, t⁻¹]` be an odd function
with a recurrence polynomial `β` of degree `d` in `L`. Then the function `n ↦ f(n)(t⁻¹)` has a
recurrence polynomial whose specialisation at `t = -1` is the specialisation of `β` with the order
of its coefficients reversed, `L^d ε(β)(L⁻¹)`. -/
theorem IsRecurrencePolynomial.exists_invert (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1)
    {f : ℤ → ℂ[T;T⁻¹]} (hodd : ∀ n : ℤ, f (-n) = -f n) {β : Polynomial (Polynomial ℂ[T;T⁻¹])}
    (hβ : IsRecurrencePolynomial t f β) :
    ∃ β' : Polynomial (Polynomial ℂ[T;T⁻¹]),
      IsRecurrencePolynomial t (fun n => invert (f n)) β' ∧
      β'.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))) =
        (β.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1)))).reflect β.natDegree := by
  have hσσ : ∀ x : ℂ[T;T⁻¹], invertHom ℂ (invertHom ℂ x) = x := fun x => involutive_invert x
  have hσt : invertHom ℂ (t : ℂ[T;T⁻¹]) = ((t⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) :=
    invert_val_eq_val_inv t ht
  refine ⟨mirrorPoly (invertHom ℂ) t β.natDegree β, hβ.mirror (invertHom ℂ) t hσσ hσt hodd, ?_⟩
  have h : (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))).comp
      (barScale (invertHom ℂ) t β.natDegree) =
      Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1)) := by
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, Polynomial.coe_mapRingHom]
    refine map_barScale (invertHom ℂ) t β.natDegree _ (fun x => ?_) ?_ a
    · rw [RingHom.coe_coe, eval₂_invert, inv_neg, inv_one]
    · rw [ht, eval₂_T]
      simp
  rw [mirrorPoly, ← reflect_map, Polynomial.map_map, h]

/-- Reading an integral Laurent polynomial in a unit `u = T ^ k` of the Laurent polynomials over
`A` commutes with the substitution `T ↦ T⁻¹`. -/
theorem invert_eval₂_intCast {A : Type*} [CommRing A] (u : A[T;T⁻¹]ˣ) {k : ℤ}
    (hu : (u : A[T;T⁻¹]) = T k) (p : ℤ[T;T⁻¹]) :
    invert (eval₂ (Int.castRingHom A[T;T⁻¹]) u p) =
      eval₂ (Int.castRingHom A[T;T⁻¹]) u (invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    simp only [map_mul, invert_T, eval₂_T, eq_intCast, map_intCast]
    congr 1
    exact map_val_zpow_of_map_eq_inv (invertHom A) u (invert_val_eq_val_inv u hu) n

end Laurent

end QHolonomic

namespace ColoredJones

open LaurentPolynomial

/-- **The function of the mirror word.**  Exchanging every generator of a braid word with its
inverse changes the function `ℤ → A[t, t⁻¹]` of the word by the substitution `t ↦ t⁻¹`. -/
theorem wordFunction_mirror (A : Type*) [CommRing A] (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool))
    (n : ℤ) :
    wordFunction A (m + 1) (w.map fun x => (x.1, !x.2)) n =
      invert (wordFunction A (m + 1) w n) := by
  rw [wordFunction, wordFunction, unnormalized_mirror, map_zsmul,
    QHolonomic.invert_eval₂_intCast _ (k := -1) (IsUnit.unit_spec _)]

end ColoredJones

namespace QHolonomic

section LeftTrefoil

open LaurentPolynomial

/-- Reversing the order of the coefficients of `(M⁴ - 1) (L - 1) (L M⁶ + 1)` as a polynomial of
degree `2` in `L` gives `-(M⁴ - 1) (L - 1) (L + M⁶)`. -/
theorem reflect_two_trefoil {K : Type*} [CommRing K] :
    (Polynomial.C (X ^ 4 - 1 : K[X]) * (X - 1) * (Polynomial.C (X ^ 6) * X + 1)).reflect 2 =
      Polynomial.C (-(X ^ 4 - 1 : K[X])) * ((X - 1) * (X + Polynomial.C (X ^ 6))) := by
  have h1 : (X - 1 : K[X][X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by rw [natDegree_one]; exact zero_le_one))
  have h2 : (Polynomial.C (X ^ 6 : K[X]) * X + 1 : K[X][X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      (by rw [natDegree_one]; exact zero_le_one))
  rw [mul_assoc, reflect_C_mul, show (2 : ℕ) = 1 + 1 from rfl, reflect_mul _ _ h1 h2, reflect_sub,
    reflect_one_X, reflect_one, reflect_add, reflect_C_mul, reflect_one_X, reflect_one, map_neg]
  ring

/-- **The left-handed trefoil**, from the right-handed one: if the function of the braid word
`σ₀³` is the trefoil sequence, the function of the word `σ₀⁻³` has a recurrence polynomial whose
specialisation at `t = -1` is `(L - 1) (L + M⁶)` up to a factor in `M`. -/
theorem exists_isRecurrencePolynomial_leftTrefoil_of (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1)
    (h : ColoredJones.wordFunction ℂ 2 [(0, true), (0, true), (0, true)] = trefoilSeq t) :
    ∃ β : Polynomial (Polynomial ℂ[T;T⁻¹]),
      IsRecurrencePolynomial t
        (ColoredJones.wordFunction ℂ 2 [(0, false), (0, false), (0, false)]) β ∧
      IsMEssentiallyEqual (β.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))))
        ((Polynomial.X - 1) * (Polynomial.X + Polynomial.C (Polynomial.X ^ 6))) := by
  obtain ⟨β', hβ', hε⟩ :=
    (isRecurrencePolynomial_trefoilSeq t ht).exists_invert t ht (trefoilSeq_neg t)
  have hf : ColoredJones.wordFunction ℂ 2 [(0, false), (0, false), (0, false)] =
      fun n => invert (trefoilSeq t n) := by
    funext n
    rw [← h]
    exact ColoredJones.wordFunction_mirror ℂ 1 [(0, true), (0, true), (0, true)] n
  have hφ : (eval₂ (RingHom.id ℂ) (-1) : ℂ[T;T⁻¹] →+* ℂ) (t : ℂ[T;T⁻¹]) *
      (eval₂ (RingHom.id ℂ) (-1) : ℂ[T;T⁻¹] →+* ℂ) (t : ℂ[T;T⁻¹]) = 1 := by
    rw [ht, eval₂_T]
    simp
  refine ⟨β', hf ▸ hβ', 1, -(X ^ 4 - 1), one_ne_zero, ?_, ?_⟩
  · intro h
    have h3 := congrArg (Polynomial.eval 0) h
    simp at h3
  · rw [hε, natDegree_trefoilPoly, trefoilPoly_map t _ hφ, reflect_two_trefoil, Polynomial.C_1,
      one_mul]

/-- **The recurrence polynomial of the left-handed trefoil.**  Over `ℂ[t, t⁻¹]`, the function of
the braid word `σ₀⁻³` on two strands has a recurrence polynomial whose specialisation at `t = -1`
differs from `(L - 1) (L + M⁶)` by nonzero polynomials in `M`. -/
theorem exists_isRecurrencePolynomial_leftTrefoil (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1) :
    ∃ β : Polynomial (Polynomial ℂ[T;T⁻¹]),
      IsRecurrencePolynomial t
        (ColoredJones.wordFunction ℂ 2 [(0, false), (0, false), (0, false)]) β ∧
      IsMEssentiallyEqual (β.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))))
        ((Polynomial.X - 1) * (Polynomial.X + Polynomial.C (Polynomial.X ^ 6))) :=
  exists_isRecurrencePolynomial_leftTrefoil_of t ht (ColoredJones.wordFunction_rightTrefoil t ht)

end LeftTrefoil

end QHolonomic
