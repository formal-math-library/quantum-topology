import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Jones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.WhiteheadDouble.Growth
import Canon.Other.Proofs.Knot.Families.TorusKnot

/-!
# The coloured Jones values of a Whitehead double of `T(2, b)`

If the coloured Jones polynomials of a knot are the combinations of those of `T(2, b)` with the
colour coefficients or their mirror images, its reduced values at `exp (2 π i / N)` are eventually
nonzero and `2 π / N` times the logarithm of their modulus tends to `8 Λ(π/4)`.

## Main results

* `Canon.WhiteheadDouble.eventually_ne_zero_and_tendsto_log_of_coloredJones_eq_sum`
* `Canon.WhiteheadDouble.eventually_ne_zero_and_tendsto_log_of_represents`
-/

noncomputable section

open Finset Filter Topology Real LaurentPolynomial
open Canon.TorusKnotJones (mortonSum mortonSum_neg_right sub_mul_bracketQInt
  isIsotopic_torusLink_of_isIsotopicUnoriented coloredJones_eq_mortonSum)
open Canon.TorusKnotAsymptotics (valueAt rootArg rootArg_eq valueAt_invert T_sub_T_ne_zero)

namespace Canon.WhiteheadDouble

variable {b : ℤ} {Dc D : LinkDiagram}

/-- The reduced value at `exp (2 π i / N)` is that of the quotient at the root of unity. -/
theorem norm_reducedColoredJonesValue (hD : D.IsKnotDiagram) {N : ℕ} (hN : 0 < N) {P : ℤ[T;T⁻¹]}
    (hP : D.coloredJones N = bracketQInt (N : ℤ) * P) :
    ‖D.reducedColoredJonesValue N (2 * π * Complex.I / N)‖ = ‖valueAt (rootArg N) P‖ := by
  have h0 : intLaurentToRatFunc (bracketQInt (N : ℤ)) ≠ 0 :=
    (map_ne_zero_iff _ QHolonomicity.intLaurentToRatFunc_injective).2 fun h =>
      T_sub_T_ne_zero (show (0 : ℤ) < 2 * N by omega) (by rw [← sub_mul_bracketQInt, h, mul_zero])
  rw [LinkDiagram.reducedColoredJonesValue, LinkDiagram.reducedColoredJones,
    show D.numComponents = 1 from hD, hP, map_mul, mul_div_cancel_left₀ _ h0, ← rootArg_eq,
    valueAt, ← MelvinMorton.val_expC, ← MelvinMorton.eval_intLaurentToRatFunc]
  simp

/-- The growth for a diagram whose coloured Jones polynomials are the combinations of those of a
diagram satisfying Morton's formula of `T(2, b)`. -/
theorem eventually_ne_zero_and_tendsto_log_of_coloredJones_eq_sum (hb : Odd b) (hb' : 3 ≤ |b|)
    (hcK : Dc.IsKnotDiagram) (hcP : Dc.IsPlanar)
    (hc : ∀ n : ℕ, (T 2 - T (-2)) * Dc.coloredJones n = mortonSum 2 b n)
    (hDK : D.IsKnotDiagram) (hDP : D.IsPlanar) (σ : Bool)
    (hsum : ∀ N : ℕ, N ≠ 0 → D.coloredJones N = ∑ c ∈ range N,
      (if σ then invert (colourCoeff N c) else colourCoeff N c) *
        Dc.coloredJones ((2 * c + 1 : ℕ) : ℤ)) :
    (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * π * Complex.I / N) ≠ 0) ∧
      Tendsto (fun N : ℕ => 2 * π / N *
          log ‖D.reducedColoredJonesValue N (2 * π * Complex.I / N)‖) atTop
        (𝓝 (8 * lobachevsky (π / 4))) := by
  choose P hP using fun N : ℕ => fun hN : 1 ≤ N => D.bracketQInt_dvd_coloredJones hDK hDP hN
  choose R hR using fun N : ℕ => fun hN : 1 ≤ N => Dc.bracketQInt_dvd_coloredJones hcK hcP hN
  set p : ℕ → ℤ[T;T⁻¹] := fun N => if hN : 1 ≤ N then P N hN else 0
  set r : ℕ → ℤ[T;T⁻¹] := fun N => if hN : 1 ≤ N then R N hN else 0
  have hp : ∀ N : ℕ, 0 < N → D.coloredJones N = bracketQInt (N : ℤ) * p N := fun N hN => by
    simp only [p, dif_pos (show 1 ≤ N from hN)]
    exact hP N hN
  have hr : ∀ N : ℕ, 0 < N →
      (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * r N = mortonSum 2 b N := fun N hN => by
    simp only [r, dif_pos (show 1 ≤ N from hN)]
    rw [← sub_mul_bracketQInt, mul_assoc, ← hR N hN, hc]
  have hp' : ∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * p N = ∑ c ∈ range N,
      (if σ then invert (colourCoeff N c) else colourCoeff N c) * mortonSum 2 b (2 * c + 1) :=
    fun N hN => by
      rw [← sub_mul_bracketQInt, mul_assoc, ← hp N hN, hsum N hN.ne', mul_sum]
      exact sum_congr rfl fun c _ => by rw [mul_left_comm, hc]
  suffices h : ∀ {b : ℤ} {P R : ℕ → ℤ[T;T⁻¹]}, Odd b → 3 ≤ |b| →
      (∀ N : ℕ, 0 < N → ‖valueAt (rootArg N) (P N)‖ = ‖valueAt (rootArg N) (p N)‖) →
      (∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * P N =
        ∑ c ∈ range N, colourCoeff N c * mortonSum 2 b (2 * c + 1)) →
      (∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * R N = mortonSum 2 b N) →
      (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * π * Complex.I / N) ≠ 0) ∧
        Tendsto (fun N : ℕ => 2 * π / N *
            log ‖D.reducedColoredJonesValue N (2 * π * Complex.I / N)‖) atTop
          (𝓝 (8 * lobachevsky (π / 4))) by
    cases σ
    · exact h hb hb' (fun N _ => rfl) (fun N hN => by simpa using hp' N hN) hr
    · refine h (b := -b) (P := fun N => invert (p N)) (R := fun N => invert (r N)) hb.neg
        (by rwa [abs_neg]) (fun N _ => ?_) (fun N hN => ?_) fun N hN => ?_
      · simp only [rootArg, valueAt_invert, RCLike.norm_conj]
      · have e := congrArg invert (hp' N hN)
        simp only [map_mul, map_sub, map_sum, invert_T, neg_neg, if_true,
          LaurentPolynomial.involutive_invert _] at e
        simp only [mortonSum_neg_right, mul_neg, sum_neg_distrib]
        rw [← e]
        ring
      · have e := congrArg invert (hr N hN)
        simp only [map_mul, map_sub, invert_T, neg_neg] at e
        rw [mortonSum_neg_right, ← e]
        ring
  intro b P R hb hb' hnorm hP hR
  obtain ⟨h1, h2⟩ := eventually_ne_zero_and_tendsto_log_of_eq_sum hb hb' hP hR
  have he : ∀ᶠ N : ℕ in atTop, ‖D.reducedColoredJonesValue N (2 * π * Complex.I / N)‖ =
      ‖valueAt (rootArg N) (P N)‖ := (eventually_gt_atTop 0).mono fun N hN => by
    rw [norm_reducedColoredJonesValue hDK hN (hp N hN), hnorm N hN]
  refine ⟨(h1.and he).mono fun N h => norm_pos_iff.1 ?_, h2.congr' (he.mono fun N h => by simp [h])⟩
  rw [h.2]
  exact norm_pos_iff.2 h.1

/-- The growth for every diagram of a knot, from one diagram of it up to direction and one of
`T(2, b)`. -/
theorem eventually_ne_zero_and_tendsto_log_of_represents (hb : Odd b) (hb' : 3 ≤ |b|)
    (h : IsCoprime 2 b) {K : Knot} {D' : LinkDiagram}
    (hDc : ∃ M, (torusKnot 2 b h).1.IsIsotopicUnoriented M ∧ Dc.IsProjectionOf M)
    (hD' : ∃ M, K.1.IsIsotopicUnoriented M ∧ D'.IsProjectionOf M) (σ : Bool)
    (hsum : ∀ N : ℕ, N ≠ 0 → D'.coloredJones N = ∑ c ∈ range N,
      (if σ then invert (colourCoeff N c) else colourCoeff N c) *
        Dc.coloredJones ((2 * c + 1 : ℕ) : ℤ))
    (hD : D.Represents K.1) :
    (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * π * Complex.I / N) ≠ 0) ∧
      Tendsto (fun N : ℕ => 2 * π / N *
          log ‖D.reducedColoredJonesValue N (2 * π * Complex.I / N)‖) atTop
        (𝓝 (8 * lobachevsky (π / 4))) := by
  obtain ⟨M, hCM, hM⟩ := hDc
  obtain ⟨M', hKM, hM'⟩ := hD'
  have hMT : M.IsIsotopic (Link.torusLink 2 b) :=
    isIsotopic_torusLink_of_isIsotopicUnoriented h hCM.symm
  have hrep : Dc.Represents (Link.torusLink 2 b) := ⟨M, hMT.symm, hM⟩
  have hc := coloredJones_eq_mortonSum (by norm_num) h hrep
  have hcK : Dc.IsKnotDiagram := hrep.isKnotDiagram_iff.2 (Int.isCoprime_iff_gcd_eq_one.1 h)
  have hM'1 : M'.IsKnot := hKM.numComponents_eq.symm.trans K.2
  have hrep' : D'.Represents M' := ⟨M', Link.isIsotopic_refl _, hM'⟩
  have hcol : ∀ n : ℤ, D.coloredJones n = D'.coloredJones n := fun n =>
    Knot.coloredJones_eq_of_isIsotopicUnoriented (K' := ⟨M', hM'1⟩) hD hrep' hKM n
  refine eventually_ne_zero_and_tendsto_log_of_coloredJones_eq_sum hb hb' hcK hrep.isPlanar hc
    (hD.isKnotDiagram_iff.2 K.2) hD.isPlanar σ fun N hN => ?_
  rw [hcol, hsum N hN]

end Canon.WhiteheadDouble

end
