import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesDegree
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSmall
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConnectedSumColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Limit
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ReducedColoredJonesExists
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.LinkTypes
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The growth of coloured Jones values under connected sum

The values of the reduced coloured Jones polynomials multiply under connected sum, so the
exponential growth rates of the values along any sequence of arguments add.
-/

noncomputable section

open Filter Topology LaurentPolynomial

namespace Canon

/-- When the coloured Jones polynomial of a knot diagram is `p [n]`, its reduced value at `θ` is
the value of `p` at `A = exp (θ / 4)`. -/
theorem LinkDiagram.reducedColoredJonesValue_eq_eval {D : LinkDiagram} (hD : D.IsKnotDiagram)
    {n : ℕ} (hn : 1 ≤ n) {p : ℤ[T;T⁻¹]} (h : D.coloredJones n = p * bracketQInt n) (θ : ℂ) :
    D.reducedColoredJonesValue n θ = eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (θ / 4)) (Complex.exp_ne_zero _)) p := by
  rw [LinkDiagram.reducedColoredJonesValue, LinkDiagram.reducedColoredJones, h, map_mul,
    mul_div_assoc, div_self ((map_ne_zero_iff _ QHolonomicity.intLaurentToRatFunc_injective).2
      (bracketQInt_ne_zero hn)), mul_one, show D.numComponents = 1 from hD]
  simp only [Nat.cast_one, sub_self, mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one,
    one_mul]
  exact MelvinMorton.eval_intLaurentToRatFunc (Units.mk0 _ (Complex.exp_ne_zero _)) p

namespace Knot

variable {K₁ K₂ K : Knot} {D D₁ D₂ : LinkDiagram}

/-- The reduced coloured Jones values of a connected sum are the products of those of the
summands. -/
theorem IsConnectedSum.reducedColoredJonesValue_mul (h : IsConnectedSum K₁ K₂ K)
    (hD₁ : D₁.Represents K₁.1) (hD₂ : D₂.Represents K₂.1) (hD : D.Represents K.1)
    {n : ℕ} (hn : 1 ≤ n) (θ : ℂ) :
    D.reducedColoredJonesValue n θ =
      D₁.reducedColoredJonesValue n θ * D₂.reducedColoredJonesValue n θ := by
  have h₁ := hD₁.isKnotDiagram_iff.2 K₁.2
  have h₂ := hD₂.isKnotDiagram_iff.2 K₂.2
  obtain ⟨a, ha⟩ := LinkDiagram.bracketQInt_dvd_coloredJones h₁ hD₁.isPlanar hn
  obtain ⟨b, hb⟩ := LinkDiagram.bracketQInt_dvd_coloredJones h₂ hD₂.isPlanar hn
  have hab : D.coloredJones n = a * b * bracketQInt n :=
    mul_right_cancel₀ (bracketQInt_ne_zero hn) (by
      rw [h.coloredJones_mul hD₁ hD₂ hD hn, ha, hb]; ring)
  rw [LinkDiagram.reducedColoredJonesValue_eq_eval (hD.isKnotDiagram_iff.2 K.2) hn hab,
    LinkDiagram.reducedColoredJonesValue_eq_eval h₁ hn (ha.trans (mul_comm _ _)),
    LinkDiagram.reducedColoredJonesValue_eq_eval h₂ hn (hb.trans (mul_comm _ _)), map_mul]

/-- If the values of the summands are eventually non-zero and grow with rates `g`, the values of
their connected sum are eventually non-zero and grow with the sum of the rates. -/
theorem IsConnectedSumList.tendsto_log_norm {Ks : List Knot} (hK : IsConnectedSumList Ks K)
    (θ : ℕ → ℂ) (g : Knot → ℝ)
    (hg : ∀ P ∈ Ks, ∀ E : LinkDiagram, E.Represents P.1 →
      (∀ᶠ N : ℕ in atTop, E.reducedColoredJonesValue N (θ N) ≠ 0) ∧
      Tendsto (fun N : ℕ => Real.log ‖E.reducedColoredJonesValue N (θ N)‖ / N) atTop
        (𝓝 (g P))) :
    ∀ D : LinkDiagram, D.Represents K.1 →
      (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (θ N) ≠ 0) ∧
      Tendsto (fun N : ℕ => Real.log ‖D.reducedColoredJonesValue N (θ N)‖ / N) atTop
        (𝓝 (Ks.map g).sum) := by
  induction hK with
  | @nil U hU =>
    intro D hD
    have hk := hD.isKnotDiagram_iff.2 U.2
    have hv : ∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (θ N) = 1 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      rw [LinkDiagram.reducedColoredJonesValue, show D.numComponents = 1 from hk,
        LinkDiagram.reducedColoredJones,
        LinkDiagram.coloredJones_eq_of_isIsotopic hD (represents_circles_of_isUnknot hU)
          (Link.isIsotopic_refl _) hk, ← LinkDiagram.reducedColoredJones,
        LinkDiagram.reducedColoredJones_circle, RatFunc.eval_one]
      simp
    refine ⟨hv.mono fun N h => by rw [h]; exact one_ne_zero, ?_⟩
    exact tendsto_const_nhds.congr' (hv.mono fun N h => by simp [h])
  | @cons P K' K Ps hK' hsum ih =>
    intro D hD
    obtain ⟨D₁, hD₁⟩ := P.1.exists_represents
    obtain ⟨D₂, hD₂⟩ := K'.1.exists_represents
    obtain ⟨hn₁, hl₁⟩ := hg P List.mem_cons_self D₁ hD₁
    obtain ⟨hn₂, hl₂⟩ := ih (fun Q hQ => hg Q (List.mem_cons_of_mem _ hQ)) D₂ hD₂
    have hv : ∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (θ N) =
        D₁.reducedColoredJonesValue N (θ N) * D₂.reducedColoredJonesValue N (θ N) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact hsum.reducedColoredJonesValue_mul hD₁ hD₂ hD hN _
    refine ⟨?_, ?_⟩
    · filter_upwards [hn₁, hn₂, hv] with N h₁ h₂ h
      rw [h]
      exact mul_ne_zero h₁ h₂
    · rw [List.map_cons, List.sum_cons]
      refine (hl₁.add hl₂).congr' ?_
      filter_upwards [hn₁, hn₂, hv] with N h₁ h₂ h
      rw [h, norm_mul, Real.log_mul (norm_ne_zero_iff.2 h₁) (norm_ne_zero_iff.2 h₂), add_div]

end Knot

end Canon

end
