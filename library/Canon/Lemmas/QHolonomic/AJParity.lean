/-
The coloured Jones function of a knot is even in `t`, and what follows for recurrence polynomials.
-/
import Canon.Lemmas.ColoredJones.QHolonomic
import Canon.Lemmas.QHolonomic.AJChoices
import Canon.Lemmas.YangBaxter.SiteTensor

/-!
# Evenness of the coloured Jones function in `t`

Every entry of the braiding matrices of the `N`-dimensional representation is a power of `T`
whose exponent has the parity of `N - 1`, times a Laurent polynomial in `T²`.  The number of
letters of a braid word has the parity of its exponent sum, and the factor that removes the
framing is a power of `T` whose exponent has the parity of `(N - 1)` times the exponent sum.
So the unframed coloured Jones polynomial of a braid word is a Laurent polynomial in `T²`: it is
fixed by the substitution `T ↦ -T`.

Consequently the recurrence polynomial of the coloured Jones function of a knot is carried to
itself, up to a unit `± t ^ a`, by `t ↦ -t`, and its values at `t = 1` and at `t = -1` differ by
a sign.

## Main results

* `ColoredJones.map_unnormalized_of_map_T`: the unframed coloured Jones polynomial of a braid
  word is fixed by every ring endomorphism with `T ↦ -T`.
* `QHolonomic.IsRecurrencePolynomial.map_of_involutive`: an involution of the ground ring that
  fixes `t²` and the values of `f` carries recurrence polynomials of `f` to recurrence
  polynomials of `f`.
* `QHolonomic.exists_map_eval₂_one_eq_of_isJonesFunction`: the value at `t = 1` of a recurrence
  polynomial of the coloured Jones function of a knot is a nonzero rational constant times its
  value at `t = -1`.
-/

open scoped Manifold

open LaurentPolynomial

namespace ColoredJones

variable (σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])

/-- A ring endomorphism of `ℤ[T;T⁻¹]` with `T ↦ -T` multiplies `T ^ j` by `(-1) ^ j`. -/
theorem map_T_of_map_T (hσ : σ (T 1) = -T 1) (j : ℤ) :
    σ (T j) = (((-1 : ℤ[T;T⁻¹]ˣ) ^ j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * T j := by
  have h1 : σ = LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
      (-(isUnit_T (R := ℤ) 1).unit) := by
    refine QHolonomic.laurent_ringHom_ext ?_
    rw [hσ, eval₂_T, zpow_one, Units.val_neg, IsUnit.unit_spec]
  have h2 : (isUnit_T (R := ℤ) 1).unit ^ j = (isUnit_T (R := ℤ) j).unit := by
    apply Units.ext
    rw [IsUnit.unit_spec]
    have := QHolonomic.laurent_val_zpow (isUnit_T (R := ℤ) 1).unit (IsUnit.unit_spec _) j
    simpa using this
  rw [h1, eval₂_T, ← neg_one_mul, mul_zpow, Units.val_mul, h2, IsUnit.unit_spec]

/-- The sign `(-1) ^ j` depends only on the parity of `j`. -/
theorem neg_one_zpow_eq_of_even_sub {j k : ℤ} (h : Even (j - k)) :
    (-1 : ℤ[T;T⁻¹]ˣ) ^ j = (-1) ^ k := by
  have h1 : j = (j - k) + k := by ring
  rw [h1, zpow_add, h.neg_one_zpow, one_mul]

/-- A ring endomorphism of `ℤ[T;T⁻¹]` with `T ↦ -T` fixes the even powers of `T`. -/
theorem map_T_of_even (hσ : σ (T 1) = -T 1) {j : ℤ} (h : Even j) : σ (T j) = T j := by
  rw [map_T_of_map_T σ hσ, h.neg_one_zpow, Units.val_one, one_mul]

/-- A ring endomorphism of `ℤ[T;T⁻¹]` with `T ↦ -T` fixes the unit `v = T²`. -/
theorem units_map_v_of_map_T (hσ : σ (T 1) = -T 1) :
    Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) v = v := by
  ext : 1
  exact map_T_of_even σ hσ (by decide)

/-- A ring endomorphism of `ℤ[T;T⁻¹]` with `T ↦ -T` fixes the Gaussian binomial coefficients
in `v = T²`. -/
theorem map_qBinomial_of_map_T (hσ : σ (T 1) = -T 1) (n k : ℕ) :
    σ (QuantumGroup.qBinomial v n k) = QuantumGroup.qBinomial v n k := by
  rw [QuantumGroup.map_qBinomial, units_map_v_of_map_T σ hσ]

/-- A ring endomorphism of `ℤ[T;T⁻¹]` with `T ↦ -T` fixes the products `{n}_k`. -/
theorem map_braceFactorial_of_map_T (hσ : σ (T 1) = -T 1) (n : ℤ) (k : ℕ) :
    σ (braceFactorial n k) = braceFactorial n k := by
  unfold braceFactorial brace
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub, map_T_of_even σ hσ (even_two_mul _), map_T_of_even σ hσ (even_two_mul _).neg]

/-- Under a ring endomorphism with `T ↦ -T` the building block `f₊` of the braiding operator of
the colour `N` takes the sign `(-1) ^ (N - 1)`. -/
theorem map_fPlus_of_map_T (hσ : σ (T 1) = -T 1) (N a b k : ℕ) :
    σ (fPlus N N a b k) =
      (((-1 : ℤ[T;T⁻¹]ˣ) ^ ((N : ℤ) - 1) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * fPlus N N a b k := by
  have h : Even (-(((N : ℤ) - 1 - 2 * a) * ((N : ℤ) - 1 - 2 * b) + k * ((k : ℤ) - 1)) -
      ((N : ℤ) - 1)) := by
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self ((N : ℤ) - 1)
    obtain ⟨s, hs⟩ := Int.even_mul_succ_self ((k : ℤ) - 1)
    exact ⟨-(r + s - ((N : ℤ) - 1) * (a + b) + 2 * a * b), by linear_combination -hr - hs⟩
  unfold fPlus
  rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_T_of_map_T σ hσ,
    map_qBinomial_of_map_T σ hσ, map_braceFactorial_of_map_T σ hσ,
    neg_one_zpow_eq_of_even_sub h]
  ring

/-- Under a ring endomorphism with `T ↦ -T` the building block `f₋` of the inverse braiding
operator of the colour `N` takes the sign `(-1) ^ (N - 1)`. -/
theorem map_fMinus_of_map_T (hσ : σ (T 1) = -T 1) (N a b k : ℕ) :
    σ (fMinus N N a b k) =
      (((-1 : ℤ[T;T⁻¹]ˣ) ^ ((N : ℤ) - 1) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * fMinus N N a b k := by
  have h : Even ((((N : ℤ) - 1 - 2 * a - 2 * k) * ((N : ℤ) - 1 - 2 * b + 2 * k)) +
      k * ((k : ℤ) - 1) - ((N : ℤ) - 1)) := by
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self ((N : ℤ) - 2)
    obtain ⟨s, hs⟩ := Int.even_mul_succ_self ((k : ℤ) - 1)
    exact ⟨r + s - ((N : ℤ) - 1) * (a + b) + 2 * (a + k) * (b - k), by
      linear_combination hr + hs⟩
  unfold fMinus
  rw [map_mul, map_mul, map_T_of_map_T σ hσ, map_qBinomial_of_map_T σ hσ,
    map_braceFactorial_of_map_T σ hσ, neg_one_zpow_eq_of_even_sub h]
  ring

/-- Under a ring endomorphism with `T ↦ -T` the matrix of the braiding operator of the colour
`N` takes the sign `(-1) ^ (N - 1)`. -/
theorem map_rPlus_of_map_T (hσ : σ (T 1) = -T 1) (N : ℕ) :
    (rPlus N).map σ =
      (((-1 : ℤ[T;T⁻¹]ˣ) ^ ((N : ℤ) - 1) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • rPlus N := by
  refine Matrix.ext fun cd ab => ?_
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  unfold rPlus bPlus
  split_ifs
  · exact map_fPlus_of_map_T σ hσ N _ _ _
  · rw [map_zero, mul_zero]

/-- Under a ring endomorphism with `T ↦ -T` the matrix of the inverse braiding operator of the
colour `N` takes the sign `(-1) ^ (N - 1)`, which is its own inverse. -/
theorem map_rMinus_of_map_T (hσ : σ (T 1) = -T 1) (N : ℕ) :
    (rMinus N).map σ =
      ((((-1 : ℤ[T;T⁻¹]ˣ) ^ ((N : ℤ) - 1))⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • rMinus N := by
  have h : ((-1 : ℤ[T;T⁻¹]ˣ) ^ ((N : ℤ) - 1))⁻¹ = (-1) ^ ((N : ℤ) - 1) := by
    rw [← inv_zpow, inv_neg_one]
  refine Matrix.ext fun cd ab => ?_
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, h]
  unfold rMinus bMinus
  split_ifs
  · exact map_fMinus_of_map_T σ hσ N _ _ _
  · rw [map_zero, mul_zero]

/-- Under a ring endomorphism with `T ↦ -T` the operator of a braid word whose strands have the
colour `N` takes the sign `(-1) ^ ((N - 1) e)`, for `e` the exponent sum of the word. -/
theorem map_braidMatrix_of_map_T (hσ : σ (T 1) = -T 1) (N m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    (braidMatrix N m w).map σ =
      ((((-1 : ℤ[T;T⁻¹]ˣ) ^ ((N : ℤ) - 1)) ^ wordExponent w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        braidMatrix N m w := by
  unfold braidMatrix
  rw [← YangBaxter.wordMatrix_map, map_rPlus_of_map_T σ hσ, map_rMinus_of_map_T σ hσ,
    YangBaxter.wordMatrix_units_smul]
  rfl

/-- Under a ring endomorphism with `T ↦ -T` the framed coloured Jones polynomial of a braid
word, for the colour `N`, takes the sign `(-1) ^ ((N - 1) e)`, for `e` the exponent sum of the
word. -/
theorem map_framed_of_map_T (hσ : σ (T 1) = -T 1) (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    σ (framed N m w) =
      ((((-1 : ℤ[T;T⁻¹]ˣ) ^ ((N : ℤ) - 1)) ^ wordExponent w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        framed N m w := by
  unfold framed
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrFun (congrFun (map_braidMatrix_of_map_T σ hσ N m w) a) a
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [map_mul, h, map_T_of_even σ hσ (even_two_mul _).neg, mul_assoc]

/-- **The coloured Jones polynomial is even in `T`.**  The unframed coloured Jones polynomial of
a braid word, for every colour, is fixed by every ring endomorphism of `ℤ[T;T⁻¹]` with
`T ↦ -T`. -/
theorem map_unnormalized_of_map_T (hσ : σ (T 1) = -T 1) (N m : ℕ)
    (w : List (Fin (m - 1) × Bool)) : σ (unnormalized N m w) = unnormalized N m w := by
  have h : Even (((N : ℤ) ^ 2 - 1) * wordExponent w - ((N : ℤ) - 1) * wordExponent w) := by
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self ((N : ℤ) - 1)
    exact ⟨r * wordExponent w, by linear_combination wordExponent w * hr⟩
  have hu : (-1 : ℤ[T;T⁻¹]ˣ) ^ ((N : ℤ) - 1) * (-1) ^ ((N : ℤ) - 1) = 1 := by
    rw [← zpow_add, Even.neg_one_zpow ⟨_, rfl⟩]
  have h2 : ((((-1 : ℤ[T;T⁻¹]ˣ) ^ ((N : ℤ) - 1)) ^ wordExponent w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
      ((((-1 : ℤ[T;T⁻¹]ˣ) ^ ((N : ℤ) - 1)) ^ wordExponent w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 1 := by
    rw [← Units.val_mul, ← mul_zpow, hu, one_zpow, Units.val_one]
  unfold unnormalized
  rw [map_mul, map_framed_of_map_T σ hσ, map_T_of_map_T σ hσ, neg_one_zpow_eq_of_even_sub h,
    zpow_mul]
  linear_combination (T (((N : ℤ) ^ 2 - 1) * wordExponent w) * framed N m w) * h2

/-- **The coloured Jones function is even in `t`.**  The function of a braid word with integer
coefficients is fixed by every ring endomorphism of `ℤ[t, t⁻¹]` with `t ↦ -t`. -/
theorem map_wordFunction_of_map_T (hσ : σ (T 1) = -T 1) (m : ℕ) (w : List (Fin (m - 1) × Bool))
    (n : ℤ) : σ (wordFunction ℤ m w n) = wordFunction ℤ m w n := by
  have h1 : σ.comp (LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
        (isUnit_T (R := ℤ) (-1)).unit) =
      (LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) (-1)).unit).comp
        σ := by
    refine QHolonomic.laurent_ringHom_ext ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, hσ, map_neg, eval₂_T, zpow_one, IsUnit.unit_spec,
      map_T_of_map_T σ hσ, Odd.neg_one_zpow (by decide), Units.val_neg, Units.val_one,
      neg_one_mul]
  unfold wordFunction
  rw [map_zsmul]
  congr 1
  have h2 := congrArg (fun f : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] => f (unnormalized n.natAbs m w)) h1
  simp only [RingHom.comp_apply] at h2
  rw [h2, map_unnormalized_of_map_T σ hσ]

/-- The coloured Jones function of a knot, with integer coefficients, is even in `t`: it is
fixed by every ring endomorphism of `ℤ[t, t⁻¹]` with `t ↦ -t`. -/
theorem IsJonesFunction.map_of_map_T
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {J : ℤ → ℤ[T;T⁻¹]} (hJ : IsJonesFunction K J) (hσ : σ (T 1) = -T 1) (n : ℤ) :
    σ (J n) = J n := by
  obtain ⟨K₀, m, w, -, -, rfl⟩ := hJ
  exact map_wordFunction_of_map_T σ hσ m w n

end ColoredJones

namespace QHolonomic

open Polynomial

section Involution

variable {R : Type*} [CommRing R]

/-- A ring endomorphism that fixes `t²` fixes the even powers of the unit `t`. -/
theorem map_zpow_two_mul_of_map_mul_self (t : Rˣ) (σ : R →+* R) (ht : σ (t * t) = t * t)
    (n : ℤ) : σ ((t ^ (2 * n) : Rˣ) : R) = ((t ^ (2 * n) : Rˣ) : R) := by
  have h1 : t ^ (2 * n) = (t * t) ^ n := by rw [mul_zpow, ← zpow_add, two_mul]
  have h2 : Units.map (σ : R →* R) (t * t) = t * t := Units.ext ht
  calc σ ((t ^ (2 * n) : Rˣ) : R) = ((Units.map (σ : R →* R) ((t * t) ^ n) : Rˣ) : R) := by
        rw [h1]
        rfl
    _ = ((t ^ (2 * n) : Rˣ) : R) := by rw [map_zpow, h2, h1]

/-- The sequence `n ↦ ∑ α_j(t ^ (2 n)) f (n + j)` of the pointwise criterion for recurrence
polynomials, for the image of `α` under an injective endomorphism `σ` of the ground ring that
fixes `t²` and the values of `f`, is the image under `σ` of the sequence of `α`. -/
theorem sum_eval_map_of_map (t : Rˣ) (f : ℤ → R) (σ : R →+* R) (hσ : Function.Injective σ)
    (ht : σ (t * t) = t * t) (hf : ∀ n, σ (f n) = f n) (α : R[X][X]) (n : ℤ) :
    ((α.map (mapRingHom σ)).sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j)) =
      σ (α.sum fun j a => a.eval ((t ^ (2 * n) : Rˣ) : R) * f (n + j)) := by
  have hinj : Function.Injective (mapRingHom σ) := by
    rw [coe_mapRingHom]
    exact Polynomial.map_injective σ hσ
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum, Polynomial.support_map_of_injective _ hinj]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_map, coe_mapRingHom, map_mul, hf]
  congr 1
  conv_lhs => rw [← map_zpow_two_mul_of_map_mul_self t σ ht n]
  exact Polynomial.eval_map_apply σ _

variable [IsDomain R]

/-- An involution `σ` of the ground ring that fixes `t²` and the values of `f` carries a
recurrence polynomial of `f`, normalised over the ground ring, to a recurrence polynomial of
`f`. -/
theorem IsRecurrencePolynomial.map_of_involutive {t : Rˣ} {f : ℤ → R} {α : R[X][X]}
    (h : IsRecurrencePolynomial t f α) (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x)
    (ht : σ (t * t) = t * t) (hf : ∀ n, σ (f n) = f n) :
    IsRecurrencePolynomial t f (α.map (mapRingHom σ)) := by
  have hinj : Function.Injective σ := Function.LeftInverse.injective hσ
  have hτ : ∀ p : R[X], (p.map σ).map σ = p := fun p => by
    have h1 : σ.comp σ = RingHom.id R := RingHom.ext hσ
    rw [Polynomial.map_map, h1, Polynomial.map_id]
  have hττ : ∀ β : R[X][X], (β.map (mapRingHom σ)).map (mapRingHom σ) = β := fun β => by
    have h1 : (mapRingHom σ).comp (mapRingHom σ) = RingHom.id R[X] :=
      RingHom.ext fun p => by
        rw [RingHom.comp_apply, coe_mapRingHom, hτ]
        rfl
    rw [Polynomial.map_map, h1, Polynomial.map_id]
  have hinj' : Function.Injective (mapRingHom σ) := by
    rw [coe_mapRingHom]
    exact Polynomial.map_injective σ hinj
  obtain ⟨hp, ⟨s, hs, hs'⟩, hmin⟩ := (isRecurrencePolynomial_iff_forall_eval t f α).mp h
  rw [isRecurrencePolynomial_iff_forall_eval]
  refine ⟨fun r hr => ?_, ⟨s.map σ, ?_, fun n => ?_⟩, fun γ hγ hdeg => ?_⟩
  · have h1 : Polynomial.C (r.map σ) ∣ α := by
      have h2 := Polynomial.map_dvd (mapRingHom σ) hr
      rwa [Polynomial.map_C, hττ, coe_mapRingHom] at h2
    have h3 := (hp _ h1).map (mapRingHom σ)
    rwa [coe_mapRingHom, hτ] at h3
  · exact (Polynomial.map_ne_zero_iff hinj).mpr hs
  · have h1 : (s.map σ).eval ((t ^ (2 * n) : Rˣ) : R) = σ (s.eval ((t ^ (2 * n) : Rˣ) : R)) := by
      conv_lhs => rw [← map_zpow_two_mul_of_map_mul_self t σ ht n]
      exact Polynomial.eval_map_apply σ _
    rw [sum_eval_map_of_map t f σ hinj ht hf, h1, ← map_mul, hs', map_zero]
  · have hγ' : γ.map (mapRingHom σ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj').mpr hγ
    have hdeg' : (γ.map (mapRingHom σ)).natDegree < α.natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective hinj'] at hdeg ⊢
      exact hdeg
    obtain ⟨n, hn⟩ := hmin _ hγ' hdeg'
    refine ⟨n, fun h0 => hn ?_⟩
    rw [sum_eval_map_of_map t f σ hinj ht hf, h0, map_zero]

end Involution

/-! ### The recurrence polynomial of a knot at `t = 1` and at `t = -1` -/

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The recurrence polynomial of a knot at `t = 1`.**  For a recurrence polynomial `α` of the
coloured Jones function of a knot, normalised over `ℤ[t, t⁻¹]`, the value of `α` at `t = 1` is a
nonzero rational constant times its value at `t = -1`: the substitution `t ↦ -t` fixes the
function, so it carries `α` to a recurrence polynomial of the same function, which is `α` up to
a unit `± t ^ a`. -/
theorem exists_map_eval₂_one_eq_of_isJonesFunction {J : ℤ → ℤ[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]}
    (hJ : ColoredJones.IsJonesFunction K J)
    (hα : IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α) :
    ∃ c : ℚ, c ≠ 0 ∧
      α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1)) =
        Polynomial.C (Polynomial.C c) *
          α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹], σ (T 1) = -T 1 :=
    ⟨LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit), by
      rw [eval₂_T, zpow_one, Units.val_neg, IsUnit.unit_spec]⟩
  have hσσ : ∀ x, σ (σ x) = x := by
    have h1 : σ.comp σ = RingHom.id _ := laurent_ringHom_ext (by
      rw [RingHom.comp_apply, hσ, map_neg, hσ, neg_neg]
      rfl)
    exact fun x => congrArg (fun g : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] => g x) h1
  have ht : σ (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) * (isUnit_T (R := ℤ) 1).unit) =
      ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) * (isUnit_T (R := ℤ) 1).unit := by
    rw [IsUnit.unit_spec, map_mul, hσ, neg_mul_neg]
  obtain ⟨u, hu⟩ := hα.exists_unit_mul_int
    (hα.map_of_involutive σ hσσ ht fun n => hJ.map_of_map_T σ hσ n)
  have h2 : (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1)).comp σ =
      LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1 := laurent_ringHom_ext (by
    rw [RingHom.comp_apply, hσ, map_neg, eval₂_T, eval₂_T]
    simp)
  refine ⟨LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1) u, (u.isUnit.map _).ne_zero, ?_⟩
  have h3 := congrArg
    (Polynomial.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1)))) hu
  rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom,
    Polynomial.map_C] at h3
  rw [← h3]
  congr 1
  exact RingHom.ext fun p => by
    rw [RingHom.comp_apply, coe_mapRingHom, coe_mapRingHom, coe_mapRingHom, Polynomial.map_map,
      h2]

/-- For a recurrence polynomial `α` of the coloured Jones function of a knot, normalised over
`ℤ[t, t⁻¹]`, the value at `t = 1` is a nonzero polynomial in `M` times a given polynomial `B`
if and only if the value at `t = -1` is. -/
theorem exists_map_eval₂_one_eq_C_mul_iff {J : ℤ → ℤ[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]}
    (hJ : ColoredJones.IsJonesFunction K J)
    (hα : IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α) (B : ℚ[X][X]) :
    (∃ f : ℚ[X], f ≠ 0 ∧
      α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1)) =
        Polynomial.C f * B) ↔
    ∃ f : ℚ[X], f ≠ 0 ∧
      α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) =
        Polynomial.C f * B := by
  obtain ⟨c, hc, e⟩ := exists_map_eval₂_one_eq_of_isJonesFunction hJ hα
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨Polynomial.C c⁻¹ * f, mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hf, ?_⟩
    have h1 : α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) =
        Polynomial.C (Polynomial.C c⁻¹) *
          α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1)) := by
      rw [e, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hc,
        Polynomial.C_1, Polynomial.C_1, one_mul]
    rw [h1, h, Polynomial.C_mul, mul_assoc]
  · rintro ⟨f, hf, h⟩
    refine ⟨Polynomial.C c * f, mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hf, ?_⟩
    rw [e, h, Polynomial.C_mul, mul_assoc]

end QHolonomic
