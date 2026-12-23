import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Terms
import Canon.Published3.NahmPole.ExpansionTerm

/-!
# Terms of polyhomogeneous expansions

`KapustinWitten.complexTerm` and `KapustinWitten.termSubmodule` are the terms
`y ^ γ (log y) ^ p c(x)` and their finite sums, with values in `ℂ` and as functions on the whole
coordinate space.  For `y > 0` they are `Published3.NahmPole.complexTerm` and
`Published3.NahmPole.finiteExpansions`.
-/

open scoped ContDiff

namespace Published3.Links.NahmPole

open KapustinWitten

/-- **The terms agree** for `y > 0`. -/
theorem complexTerm_eq (γ : ℂ) (p : ℕ) (c : (Fin 3 → ℝ) → ℂ) {z : Coord} (hz : 0 < z 3) :
    complexTerm γ p c z = Published3.NahmPole.complexTerm γ p c z := by
  have hz' : (z 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
  rw [complexTerm, Published3.NahmPole.complexTerm, Complex.cpow_def_of_ne_zero hz',
    Complex.ofReal_log hz.le, mul_comm γ, smul_eq_mul]

/-- **The finite sums of terms agree**: on the functions of `(x, y)` with `x` in `U` and `y > 0`. -/
theorem map_termSubmodule (U : Set (Fin 3 → ℝ)) :
    (termSubmodule U).map (LinearMap.funLeft ℂ ℂ
      (Subtype.val : {z : Coord // Fin.init z ∈ U ∧ 0 < z 3} → Coord)) =
      Published3.NahmPole.finiteExpansions U ℂ := by
  rw [termSubmodule, Submodule.map_span, Published3.NahmPole.finiteExpansions]
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨γ, p, c, hc, rfl⟩, rfl⟩
    exact ⟨γ, p, c, hc, fun z => complexTerm_eq γ p c z.2.2⟩
  · rintro ⟨γ, p, c, hc, h⟩
    exact ⟨_, ⟨γ, p, c, hc, rfl⟩, funext fun z => (complexTerm_eq γ p c z.2.2).trans (h z).symm⟩

end Published3.Links.NahmPole
