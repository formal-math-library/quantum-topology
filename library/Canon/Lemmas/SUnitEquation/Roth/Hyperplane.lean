import Canon.Lemmas.SUnitEquation.Roth.Point
import Canon.Lemmas.SUnitEquation.Slicing
import Canon.Lemmas.SUnitEquation.Roth.PairHeight

/-!
# Roth's lemma for hyperplanes

A non-zero multihomogeneous polynomial with integer coefficients in `m` blocks of variables,
whose multidegree decreases rapidly and whose coefficients are small compared with the heights
of the normal vectors `b h` of `m` hyperplanes over a number field, has small index along the
product of these hyperplanes (`SUnitEquation.not_indexGE_of_height`).

The statement follows from Roth's lemma at a point of the number field
(`Roth.not_weightedOrderGE_translate`): in every block choose two coordinates `p h`, `q h` of
the normal vector such that the pair `(b h (q h), b h (p h))` carries a fixed proportion of the
height of `b h` (`SUnitEquation.exists_pair_log_mulHeight_le`), and cut out of the polynomial a
polynomial in `m` variables with the same index at the point
`ξ h = - b h (q h) / b h (p h)` (`SUnitEquation.exists_weightedOrderGE_of_indexGE`).
-/

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- **Roth's lemma for hyperplanes.** For `m` blocks and `ε' > 0` there are `σ` and `C` such
that a non-zero multihomogeneous integer polynomial of multidegree `d`, with
`d (h + 1) ≤ σ * d h`, with coefficients bounded by `B`, cannot have index `≥ ε'` along
hyperplanes with normal vectors `b h` of heights `H (b h)` with
`C * (log B + d 0) ≤ d h * log (H (b h))`. -/
theorem not_indexGE_of_height (hι : 2 ≤ Fintype.card ι) (m : ℕ) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (d : Fin m → ℕ), (∀ h, 0 < d h) →
        (∀ h h' : Fin m, (h : ℕ) + 1 = h' → (d h' : ℝ) ≤ σ * d h) →
        ∀ (P : MvPolynomial (Fin m × ι) ℤ), P ≠ 0 → IsMultiHomogeneous P d →
        ∀ B : ℝ, 1 ≤ B → (∀ γ, |((P.coeff γ : ℤ) : ℝ)| ≤ B) →
        ∀ b : Fin m → ι → K, (∀ h, b h ≠ 0) →
        (∀ h h₀ : Fin m, (h₀ : ℕ) = 0 →
          C * (Real.log B + d h₀) ≤ d h * Real.log (Height.mulHeight (b h))) →
        ¬ IndexGE P d b ε' := by
  obtain ⟨σ, hσ0, hσ1, C, hC, H⟩ := Roth.not_weightedOrderGE_translate K m hε'
  have hn : (0 : ℝ) < Fintype.card ι - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    linarith
  refine ⟨σ, hσ0, hσ1, (Fintype.card ι - 1) * C, mul_pos hn hC, ?_⟩
  intro d hd hdd P hP hPd B hB hcoeff b hb hht hidx
  -- two coordinates of every normal vector carrying its height
  choose p q hqp hbp hlog using fun h => exists_pair_log_mulHeight_le hι (b h) (hb h)
  obtain ⟨F, hF0, hFdeg, hFcoeff, hFord⟩ :=
    exists_weightedOrderGE_of_indexGE P hP d hPd b p q (fun h => (hqp h).symm) hbp hidx
  refine H d hd hdd F hF0 hFdeg B hB (fun γ => ?_) (fun h => - b h (q h) / b h (p h))
    (fun h h₀ hh₀ => ?_) hFord
  · obtain ⟨γ', hγ'⟩ := hFcoeff γ
    rw [hγ']
    exact hcoeff γ'
  · rw [neg_div, Height.mulHeight₁_neg, Height.mulHeight₁_div_eq_mulHeight]
    have h1 := hht h h₀ hh₀
    have h2 : (d h : ℝ) * Real.log (Height.mulHeight (b h)) ≤
        d h * ((Fintype.card ι - 1) * Real.log (Height.mulHeight ![b h (q h), b h (p h)])) :=
      mul_le_mul_of_nonneg_left (hlog h) (Nat.cast_nonneg _)
    have h3 : (Fintype.card ι - 1 : ℝ) * (C * (Real.log B + d h₀)) ≤
        (Fintype.card ι - 1) *
          (d h * Real.log (Height.mulHeight ![b h (q h), b h (p h)])) := by
      calc (Fintype.card ι - 1 : ℝ) * (C * (Real.log B + d h₀))
          = (Fintype.card ι - 1) * C * (Real.log B + d h₀) := by ring
        _ ≤ d h * Real.log (Height.mulHeight (b h)) := h1
        _ ≤ d h * ((Fintype.card ι - 1) *
            Real.log (Height.mulHeight ![b h (q h), b h (p h)])) := h2
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hn

end SUnitEquation
