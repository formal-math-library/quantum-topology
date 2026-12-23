import Canon.AlgebraicGeometry.Perfectoid.AffinoidTilting
import Mathlib.NumberTheory.Padics.Complex

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Perfectoid.AffinoidTilting

/-- The `2`-adic absolute value `|·| = ‖·‖` of `ℂ₂`. -/
def absTwo : AbsoluteValue ℂ_[2] ℝ := NormedField.toAbsoluteValue ℂ_[2]

theorem absTwo_apply (x : ℂ_[2]) : absTwo x = ‖x‖ := rfl

/-- `|p| = 1/p` in `ℂ_p`. -/
theorem norm_natCast_padicComplex (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [show (p : ℂ_[p]) = ((p : ℚ_[p]) : ℂ_[p]) by simp, PadicComplex.norm_extends', Padic.norm_p]

/-- `|2| = 1/2` in `ℂ₂`. -/
theorem absTwo_two : absTwo ((2 : ℕ) : ℂ_[2]) = 2⁻¹ := by
  rw [absTwo_apply, norm_natCast_padicComplex 2]
  norm_num

/-- The source's choice of the elements `p^r ∈ ℂ₂`, `p = 2`, `r ∈ log Γ`: for each `r` an element
`2^r` with `|2^r| = |2|^r = 2^{-r}` (the source fixes one without further constraint; here it is
an `x ≠ 0` with `log_{|2|} |x| = r`, which exists by the definition of `log Γ`).
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 22, prose (`K = ℂ₂`,
perfectoid of characteristic `0`, `p = 2`). Catalogue: nt-not-the-element-p-r. -/
def rpowChoiceTwo : absTwo.RpowChoice 2 where
  rpow r := Classical.choose r.2
  map_rpow r := by
    obtain ⟨hx, hxr⟩ := Classical.choose_spec r.2
    have b0 : 0 < absTwo ((2 : ℕ) : ℂ_[2]) := by rw [absTwo_two]; norm_num
    have b1 : absTwo ((2 : ℕ) : ℂ_[2]) ≠ 1 := by rw [absTwo_two]; norm_num
    conv_rhs => rw [← hxr]
    rw [Real.rpow_logb b0 b1 (absTwo.pos_iff.2 hx)]

/-- For the choice `rpowChoiceTwo`, `|2^1| = 1/2` and every `2^r` is nonzero: the choice is not
the junk case `|p| ∈ {0, 1}` where `log Γ = 0`. -/
theorem rpowChoiceTwo_ne_zero (r : absTwo.logValueGroup 2) : rpowChoiceTwo r ≠ 0 := by
  intro h
  have := rpowChoiceTwo.map_rpow r
  rw [AbsoluteValue.RpowChoice.coe_apply] at h
  rw [h, map_zero, absTwo_two] at this
  exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) _).ne this

end NT.Witnesses.AlgebraicGeometry.Perfectoid.AffinoidTilting
