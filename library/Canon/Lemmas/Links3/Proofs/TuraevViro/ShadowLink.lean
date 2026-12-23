/-
The exterior, the twists and the factorial of the proofs on fundamental shadow links.
-/
import Canon.Published3.Skein.ColourEigenvalues
import Canon.QuantumGroup.CurlyFactorial
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.CellHomeomorph
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorComplement
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopSymmetry
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ShadowSumGrowth

/-!
# Fundamental shadow links: the exterior, the twists and the quantum factorial

The proofs on the growth of the Turaev–Viro invariants of fundamental shadow links use a space of
glued tetrahedra, the twists of the even colours and a product of sines. They are the exterior of
the link, the twist eigenvalues of the Kauffman bracket colours and the quantum factorial `{n}!`.

## Main results

* `Published3.Links.isExterior_shadowLinkExterior`: the glued tetrahedra are an exterior.
* `Published3.Links.rootTwist_eq_twistEigenvalue`: the twists agree.
* `Published3.Links.curlyFactorial_eq_sineFactorial`: the factorials agree up to a power of `i`.
-/

open TuraevViro.ShadowLink

namespace Published3.Links

/-- **The octahedral tetrahedra of a fundamental shadow link, glued and truncated at the strands,
are an exterior of the link.** -/
theorem isExterior_shadowLinkExterior {g : ℕ} (D : FundamentalShadowLink g) :
    Manifold3.IsExterior D.link (Exterior D) := by
  obtain ⟨hN, n, ν, hν, hcore, ⟨e⟩⟩ := D.isExterior_cellSpace
  exact ⟨hN, n, ν, hν, hcore, ⟨(exteriorHomeomorph D).trans e⟩⟩

/-- **The twist of an even colour is its twist eigenvalue**, for the square root of the parameter as
the variable of the Kauffman bracket. -/
theorem rootTwist_eq_twistEigenvalue {r : ℕ} (ζ : ℂˣ) (a : Canon.RobertsDouble.Colour r) :
    rootTwist ζ a = Skein.twistEigenvalue (ζ : ℂ) a.1 := by
  rw [rootTwist, Skein.twistEigenvalue, (colour_le_and_even a).2.neg_one_pow, one_mul,
    ← zpow_natCast]
  congr 1
  push_cast
  ring

/-- **The quantum factorial `{n}!` is the product of sines** `2 sin (2π/r) ⋯ 2 sin (2πn/r)`, each
factor multiplied by `i`. -/
theorem curlyFactorial_eq_sineFactorial (r n : ℕ) :
    QuantumGroup.curlyFactorial r n = Complex.I ^ n * (sineFactorial r n : ℂ) := by
  induction n with
  | zero => simp [QuantumGroup.curlyFactorial, sineFactorial]
  | succ n ih =>
    have h : Complex.exp (2 * Real.pi * Complex.I / r) ^ (n + 1) -
        (Complex.exp (2 * Real.pi * Complex.I / r) ^ (n + 1))⁻¹ =
          Complex.I * (2 * Real.sin (((n : ℝ) + 1) * (2 * Real.pi / r)) : ℝ) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
      push_cast
      rw [Complex.sin]
      have h1 : ((n : ℂ) + 1) * (2 * Real.pi * Complex.I / r) =
          (n + 1) * (2 * Real.pi / r) * Complex.I := by ring
      rw [h1, neg_mul]
      linear_combination (Complex.exp ((n + 1) * (2 * Real.pi / r) * Complex.I) -
        Complex.exp (-((n + 1) * (2 * Real.pi / r) * Complex.I))) * Complex.I_mul_I
    have h1 : QuantumGroup.curlyFactorial r (n + 1) = QuantumGroup.curlyFactorial r n *
        (Complex.exp (2 * Real.pi * Complex.I / r) ^ (n + 1) -
          (Complex.exp (2 * Real.pi * Complex.I / r) ^ (n + 1))⁻¹) :=
      Finset.prod_Icc_succ_top (by omega) _
    have h2 : sineFactorial r (n + 1) = sineFactorial r n *
        (2 * Real.sin (((n : ℝ) + 1) * (2 * Real.pi / r))) := Finset.prod_range_succ _ _
    rw [h1, ih, h, h2]
    push_cast
    ring

end Published3.Links
