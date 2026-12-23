/-
The skein relation for the threading of a Chebyshev polynomial at every crossing.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerCurl
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerFinger
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerUnswap
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingMirror
import Canon.Lemmas.Skein.ChebyshevFrobenius.Kink
import Canon.Lemmas.Skein.ChebyshevFrobenius.TripleRelation
import Canon.Lemmas.Skein.ChebyshevFrobenius.ZeroBands

/-!
# The skein relation for the threading of `T_N` at every crossing

Let `ξ⁴` be a primitive `N`-th root of unity and `ε = ξ ^ N²`.  Threading the Chebyshev
polynomial `T_N` along a framed link satisfies the skein relation with `ε` in place of `ξ` at a
crossing of two different bands (`Skein.KCF.threadLink_chebyshev_of_isSkeinTripleAt_of_ne`,
the miraculous cancellations).  This file removes the hypothesis that the two bands are
different.

At a crossing of a band with itself, a finger move of one of the two smoothings (the second
Reidemeister move, in the corner model of `Skein.KCF.exists_cornerFinger`) gives a framed link
with a new crossing of two different bands.  One of the smoothings of the new crossing is
isotopic to `L₊` (`Skein.KCF.isotopic_of_coe_eq_cornerSmoothing_infty`), the other one differs
from the remaining smoothing of the old crossing by one twist of the framing
(`Skein.KCF.exists_isFramingTwist_of_coe_eq_cornerSmoothing_zero`), and a twist of the framing
multiplies the threading of `T_N` by `-ε³` (`Skein.KCF.threadLink_chebyshev_of_isFramingTwist`).
The relation at the old crossing follows from the relation at the new one.

## Main statements

* `Skein.KCF.exists_isSkeinTripleAt_ne_of_mul_pos`,
  `Skein.KCF.exists_isSkeinTripleAt_ne_of_mul_neg`: the second Reidemeister move at a crossing of
  a band with itself, for the two senses in which the band can run through the crossing.
* `Skein.KCF.threadLink_chebyshev_of_isSkeinTripleAt_self`: the skein relation at a crossing of a
  band with itself.
* `Skein.KCF.threadLink_chebyshev_of_isSkeinTriple`: the skein relation for the threading of
  `T_N` at every skein triple.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **Reidemeister II at a self-crossing run through in the same sense.**  Let the band `i` of
`L₊` cross itself in the ball of a skein triple, running along the two strands in the same
sense.  A finger move of the `0`-smoothing (corner model) gives a framed link `Q`, isotopic to
`L₀`, with a crossing of two different bands whose `∞`-smoothing is isotopic to `L₊` and whose
`0`-smoothing is, up to isotopy, a framed link of which `L∞` is a positive twist of the
framing. -/
theorem exists_isSkeinTripleAt_ne_of_mul_pos (o : Manifold.Orientation I M)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTripleAt o φ b i i t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) (hc : 0 < c₁ * c₂) :
    ∃ (Q Q0 Qi Q0' Li' : FramedLink I M) (φ' : EuclideanSpace ℝ (Fin 3) → M) (n' : ℕ)
      (b' : Fin n' → ℝ × ℝ → M) (j₁ j₂ : Fin n') (s₁ d₁ f₁ s₂ d₂ f₂ : ℝ),
      IsSkeinTripleAt o φ' b' j₁ j₂ s₁ d₁ f₁ s₂ d₂ f₂ Q Q0 Qi ∧ j₁ ≠ j₂ ∧
        Q.IsotopicB L0 ∧ Qi.IsotopicB Lp ∧
        Q0'.IsotopicB Q0 ∧ Li'.IsotopicB Li ∧ IsFramingTwist o Q0' Li' := by
  obtain ⟨B, -, -⟩ := h.ball.2.1 0
  have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
  have : FiniteDimensional ℝ E := B'.finiteDimensional
  obtain ⟨n0, b0, iW, iS, tW, cW, eW, tS, cS, eS, hb0, hL0, hne, hcW, heW, hcS, heS, hW, hS⟩ :=
    exists_bands_zero_of_mul_pos h hc
  have hinter : bandSet b0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) := by
    rw [← hL0]
    exact h.inter_zero
  have hdiff : bandSet b0 \ φ '' standardBall = (Lp : Set M) \ φ '' standardBall := by
    rw [← hL0, h.diff_zero]
  obtain ⟨n', b', jS, jW, s₁, d₁, f₁, s₂, d₂, f₂, Q, Q0, Qi, hj, hiso, -, htriple, hQ0, hQi⟩ :=
    exists_cornerFinger h.ball hb0 hinter hne hcW heW hcS heS hW hS
  rw [hdiff] at hQ0 hQi
  have hL0' : (⟨bandSet b0, n0, b0, hb0, rfl⟩ : FramedLink I M) = L0 := FramedLink.ext hL0.symm
  rw [hL0'] at hiso
  obtain ⟨X', Li', hX', hLi', htw⟩ := exists_isFramingTwist_of_coe_eq_cornerSmoothing_zero h hQ0
  exact ⟨Q, Q0, Qi, X', Li', _, _, b', _, _, _, _, _, _, _, _, htriple, hj, hiso,
    isotopic_of_coe_eq_cornerSmoothing_infty h hQi, hX', hLi', htw⟩

/-- **Reidemeister II at a self-crossing run through in opposite senses**: the mirror image of
`Skein.KCF.exists_isSkeinTripleAt_ne_of_mul_pos`.  A finger move of the `∞`-smoothing gives a
framed link `Q`, isotopic to `L∞`, with a crossing of two different bands whose `0`-smoothing
is isotopic to `L₊` and whose `∞`-smoothing is, up to isotopy, a positive twist of the framing
of `L₀`. -/
theorem exists_isSkeinTripleAt_ne_of_mul_neg (o : Manifold.Orientation I M)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTripleAt o φ b i i t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) (hc : c₁ * c₂ < 0) :
    ∃ (Q Q0 Qi L0' Qi' : FramedLink I M) (φ' : EuclideanSpace ℝ (Fin 3) → M) (n' : ℕ)
      (b' : Fin n' → ℝ × ℝ → M) (j₁ j₂ : Fin n') (s₁ d₁ f₁ s₂ d₂ f₂ : ℝ),
      IsSkeinTripleAt o φ' b' j₁ j₂ s₁ d₁ f₁ s₂ d₂ f₂ Q Q0 Qi ∧ j₁ ≠ j₂ ∧
        Q.IsotopicB Li ∧ Q0.IsotopicB Lp ∧
        L0'.IsotopicB L0 ∧ Qi'.IsotopicB Qi ∧ IsFramingTwist o L0' Qi' := by
  obtain ⟨Q, Q0, Qi, Q0', Li', φ', n', b', j₁, j₂, s₁, d₁, f₁, s₂, d₂, f₂, hQ, hne, hQL, hQi,
    hQ0', hLi', htw⟩ := exists_isSkeinTripleAt_ne_of_mul_pos (-o) h.neg
      (by rw [neg_mul]; linarith)
  obtain ⟨X', Y', hX', hY', htw'⟩ := exists_isFramingTwist_of_neg htw
  exact ⟨Q, Qi, Q0, X', Y', φ' ∘ crossingMirror, n', b', j₁, j₂, s₁, -d₁, f₁, s₂, d₂, -f₂,
    hQ.of_neg, hne, hQL, hQi, Relation.EqvGen.trans _ _ _ hX' hLi',
    Relation.EqvGen.trans _ _ _ hY' hQ0', htw'⟩

/-- **The skein relation for the threading of `T_N` at a crossing of a band with itself.**  Let
`ξ⁴` be a primitive `N`-th root of unity and `ε = ξ ^ N²`.  For a skein triple `L₊`, `L₀`, `L∞`
at a crossing of a band of `L₊` with itself, threading the Chebyshev polynomial `T_N` along `L₊`
is `ε` times threading it along `L₀` plus `ε⁻¹` times threading it along `L∞`. -/
theorem threadLink_chebyshev_of_isSkeinTripleAt_self (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} {i : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTripleAt o φ b i i t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    threadLink o ξ (Chebyshev.C ℂ N) Lp =
      ((ξ ^ N ^ 2 : ℂˣ) : ℂ) • threadLink o ξ (Chebyshev.C ℂ N) L0 +
        (((ξ ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) • threadLink o ξ (Chebyshev.C ℂ N) Li := by
  have hε : ((ξ ^ N ^ 2 : ℂˣ) : ℂ) * (((ξ ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv _
  have hcc : c₁ * c₂ ≠ 0 := mul_ne_zero h.speed_over h.speed_under
  rcases lt_or_gt_of_ne hcc with hc | hc
  · obtain ⟨Q, Q0, Qi, L0', Qi', φ', n', b', j₁, j₂, s₁, d₁, f₁, s₂, d₂, f₂, hQ, hne, hQLi, hQ0,
      hL0', hQi', htw⟩ := exists_isSkeinTripleAt_ne_of_mul_neg o h hc
    have key := threadLink_chebyshev_of_isSkeinTripleAt_of_ne o ξ hN hξ hQ hne
    have hk := threadLink_chebyshev_of_isFramingTwist hE o ξ hN hξ htw
    rw [threadLink_eq_of_isotopic o ξ _ hQLi, threadLink_eq_of_isotopic o ξ _ hQ0,
      ← threadLink_eq_of_isotopic o ξ _ hQi', hk, threadLink_eq_of_isotopic o ξ _ hL0'] at key
    generalize ((ξ ^ N ^ 2 : ℂˣ) : ℂ) = ε at hε key ⊢
    generalize (((ξ ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) = ε' at hε key ⊢
    have h1 : ε' * ε = 1 := by rw [mul_comm, hε]
    have h2 : ε' * ε' * ε ^ 3 = ε := by linear_combination (ε * (ε' * ε + 1)) * hε
    rw [key, smul_add, smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, h1, h2, one_smul]
    abel
  · obtain ⟨Q, Q0, Qi, Q0', Li', φ', n', b', j₁, j₂, s₁, d₁, f₁, s₂, d₂, f₂, hQ, hne, hQL0, hQi,
      hQ0', hLi', htw⟩ := exists_isSkeinTripleAt_ne_of_mul_pos o h hc
    have key := threadLink_chebyshev_of_isSkeinTripleAt_of_ne o ξ hN hξ hQ hne
    have hk := threadLink_chebyshev_of_isFramingTwist hE o ξ hN hξ htw
    rw [threadLink_eq_of_isotopic o ξ _ hLi', threadLink_eq_of_isotopic o ξ _ hQ0'] at hk
    rw [threadLink_eq_of_isotopic o ξ _ hQL0, threadLink_eq_of_isotopic o ξ _ hQi] at key
    generalize ((ξ ^ N ^ 2 : ℂˣ) : ℂ) = ε at hε key hk ⊢
    generalize (((ξ ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) = ε' at hε key ⊢
    have h2 : threadLink o ξ (Chebyshev.C ℂ N) Q0 =
        -(ε' ^ 3 • threadLink o ξ (Chebyshev.C ℂ N) Li) := by
      have h3 : ε' ^ 3 * ε ^ 3 = 1 := by rw [← mul_pow, mul_comm, hε, one_pow]
      rw [hk, smul_neg, smul_smul, h3, one_smul, neg_neg]
    have h5 : ε * ε * ε' ^ 3 = ε' := by linear_combination (ε' * (ε * ε' + 1)) * hε
    rw [key, h2, smul_add, smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, hε, h5, one_smul]
    abel

/-- **The skein relation for the threading of `T_N`.**  Let `ξ⁴` be a primitive `N`-th root of
unity and `ε = ξ ^ N²`.  For every skein triple `L₊`, `L₀`, `L∞` of framed links, threading the
Chebyshev polynomial `T_N` along `L₊` is `ε` times threading it along `L₀` plus `ε⁻¹` times
threading it along `L∞`. -/
theorem threadLink_chebyshev_of_isSkeinTriple (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    threadLink o ξ (Chebyshev.C ℂ N) Lp =
      ((ξ ^ N ^ 2 : ℂˣ) : ℂ) • threadLink o ξ (Chebyshev.C ℂ N) L0 +
        (((ξ ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) • threadLink o ξ (Chebyshev.C ℂ N) Li := by
  obtain ⟨φ, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, h'⟩ := isSkeinTriple_iff_exists.1 h
  by_cases hi : i₁ = i₂
  · subst hi
    exact threadLink_chebyshev_of_isSkeinTripleAt_self hE o ξ hN hξ h'
  · exact threadLink_chebyshev_of_isSkeinTripleAt_of_ne o ξ hN hξ h' hi

end Skein.KCF
