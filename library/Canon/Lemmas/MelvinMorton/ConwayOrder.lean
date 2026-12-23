import Canon.Knot.FiniteType
import Canon.Lemmas.MelvinMorton.AlexanderConway
import Canon.Lemmas.MelvinMorton.ConwayDiagram
import Canon.Lemmas.LinkPoly.ConwayCube
import Canon.Lemmas.Vassiliev.BirmanLin

/-!
# The order of the coefficients of the Alexander–Conway power series

Let `A` be an invariant of knots with values in power series in `h` that on the closure of a
braid word is the Alexander–Conway power series of the word.  The coefficient of `hⁿ` of `A` is a
Vassiliev invariant of order at most `n`.

The series of a knot is computed on a diagram from the state sum of the Conway polynomial: it is
`h / (e^{h/2} - e^{-h/2})` times the value of the polynomial at `z = e^{h/2} - e^{-h/2}`.  On the
cube of crossing changes at `k` crossings the alternating sum of the Conway polynomials has no
terms of degree below `k`, so the alternating sum of the series is divisible by `h ^ k`.

## Main results

* `MelvinMorton.coeff_hDivExpHalfSub_mul_eval₂`: the lowest coefficient of the series of a
  polynomial in `z = e^{h/2} - e^{-h/2}`.
* `MelvinMorton.isVassilievOfOrderLE_coeff_of_forall_isClosure`: the order.
-/

open scoped Manifold

namespace MelvinMorton

open Diagram

/-! ### The series of a polynomial in `z` -/

/-- The substitution `z = e^{h/2} - e^{-h/2}` in a polynomial divisible by `z ^ k`, times
`h / (e^{h/2} - e^{-h/2})`, is `h ^ k` times a power series whose constant coefficient is the
coefficient of `z ^ k` of the polynomial. -/
theorem exists_hDivExpHalfSub_mul_eval₂_eq (Q : Polynomial ℤ) (k : ℕ)
    (hQ : ∀ j < k, Q.coeff j = 0) :
    ∃ G : PowerSeries ℚ, PowerSeries.constantCoeff G = (Q.coeff k : ℚ) ∧
      hDivExpHalfSub * Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub Q =
        PowerSeries.X ^ k * G := by
  obtain ⟨Q', rfl⟩ : Polynomial.X ^ k ∣ Q := Polynomial.X_pow_dvd_iff.2 hQ
  refine ⟨hDivExpHalfSub * expHalfSubDivX ^ k *
    Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub Q', ?_, ?_⟩
  · rw [map_mul, map_mul, map_pow, constantCoeff_hDivExpHalfSub, constantCoeff_expHalfSubDivX,
      one_pow, one_mul, one_mul, Polynomial.hom_eval₂, constantCoeff_expHalfSub,
      Polynomial.eval₂_at_zero]
    have h : Polynomial.coeff (Polynomial.X ^ k * Q') k = Q'.coeff 0 := by
      have := Polynomial.coeff_X_pow_mul Q' k 0
      rwa [zero_add] at this
    rw [h]
    simp
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, ← X_mul_expHalfSubDivX,
      mul_pow]
    ring

/-- The coefficient of `h ^ k` after the substitution `z = e^{h/2} - e^{-h/2}` in a polynomial
divisible by `z ^ k` and multiplication by `h / (e^{h/2} - e^{-h/2})`. -/
theorem coeff_hDivExpHalfSub_mul_eval₂ (Q : Polynomial ℤ) (k : ℕ) (hQ : ∀ j < k, Q.coeff j = 0) :
    PowerSeries.coeff k
      (hDivExpHalfSub * Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub Q) =
        (Q.coeff k : ℚ) := by
  obtain ⟨G, hG, h⟩ := exists_hDivExpHalfSub_mul_eval₂_eq Q k hQ
  rw [h]
  have := PowerSeries.coeff_X_pow_mul G k 0
  rw [zero_add] at this
  rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply, hG]

/-! ### The cube of crossing changes -/

/-- The coefficients of the alternating sum of the Conway polynomials over the cube of crossing
changes at a set `U` of crossings. -/
theorem coeff_sum_crossingChanges_conway {D : PD} (o : D.Orientation) (U : Finset D.Crossing)
    (j : ℕ) :
    (∑ T ∈ U.powerset, (-1 : Polynomial ℤ) ^ T.card *
        LinkPoly.conway (D.crossingChanges T) (o.crossingChanges T)).coeff j =
      ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card *
        (LinkPoly.conway (D.crossingChanges T) (o.crossingChanges T)).coeff j := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h : (-1 : Polynomial ℤ) ^ T.card = Polynomial.C ((-1 : ℤ) ^ T.card) := by
    rw [map_pow, map_neg, map_one]
  rw [h, Polynomial.coeff_C_mul]

/-- The alternating sum of the Alexander–Conway series of the diagrams of a cube of crossing
changes is the series of one polynomial. -/
theorem sum_crossingChanges_series {D : PD} (o : D.Orientation) (U : Finset D.Crossing) :
    ∑ T ∈ U.powerset, (-1 : PowerSeries ℚ) ^ T.card *
        (hDivExpHalfSub * Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub
          (LinkPoly.conway (D.crossingChanges T) (o.crossingChanges T))) =
      hDivExpHalfSub * Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub
        (∑ T ∈ U.powerset, (-1 : Polynomial ℤ) ^ T.card *
          LinkPoly.conway (D.crossingChanges T) (o.crossingChanges T)) := by
  rw [Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one]
  ring

/-- The alternating sum of the Conway polynomials over the cube of crossing changes at a set of
`k` crossings has no terms of degree below `k`. -/
theorem coeff_sum_crossingChanges_conway_of_lt {D : PD} (o : D.Orientation)
    (U : Finset D.Crossing) {j : ℕ} (hj : j < U.card) :
    (∑ T ∈ U.powerset, (-1 : Polynomial ℤ) ^ T.card *
        LinkPoly.conway (D.crossingChanges T) (o.crossingChanges T)).coeff j = 0 := by
  rw [coeff_sum_crossingChanges_conway]
  exact LinkPoly.conway.sum_crossingChanges_coeff_of_lt o U hj

/-! ### The order -/

variable
  {A : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ}

/-- The coefficient of `hⁿ` of an invariant of knots that on the closure of a braid word is the
Alexander–Conway power series of the word is a Vassiliev invariant of order at most `n`. -/
theorem isVassilievOfOrderLE_coeff_of_forall_isClosure
    (hA : ∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      [NeZero n] (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
        A K = alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    (n : ℕ) :
    Knot.Link.IsVassilievOfOrderLE n fun K => PowerSeries.coeff n (A K) := by
  have h := Vassiliev.isVassilievOfOrderLE_coeff_of_cube (F := ℚ)
    (fun X : Σ D : PD, D.Orientation => hDivExpHalfSub *
      Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub (LinkPoly.conway X.1 X.2))
    A (fun K D o hD => (apply_eq_of_isDiagramOf hA hD).symm) (fun D _ o U => ?_) n
  · exact h
  · show ∑ T ∈ U.powerset, (-1 : PowerSeries ℚ) ^ T.card *
        (hDivExpHalfSub * Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub
          (LinkPoly.conway (D.crossingChanges T) (o.crossingChanges T))) ∈ _
    rw [sum_crossingChanges_series]
    obtain ⟨G, -, hG⟩ := exists_hDivExpHalfSub_mul_eval₂_eq
      (∑ T ∈ U.powerset, (-1 : Polynomial ℤ) ^ T.card *
        LinkPoly.conway (D.crossingChanges T) (o.crossingChanges T)) U.card
      fun j hj => coeff_sum_crossingChanges_conway_of_lt o U hj
    rw [hG, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact Dvd.intro _ rfl

end MelvinMorton
