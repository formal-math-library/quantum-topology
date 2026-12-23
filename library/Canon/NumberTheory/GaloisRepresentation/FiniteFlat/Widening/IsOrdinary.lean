import Canon.NumberTheory.GaloisRepresentation.FiniteFlat
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section

namespace FiniteFlatWidening.Ordinary

/-- `ℚ_3`, with its `3`-adic topology and the trivial action of `G_3`, is an ordinary
`ℤ_3[G_3]`-module: `N = M^{(-1)} = 0` is closed and stable, and `I_3` acts trivially on `M/N`.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered bullet, p. 63.
Catalogue: nt-def-ordinary-profinite-o-g-module. -/
theorem isOrdinary_trivial_padic :
    (Representation.trivial ℤ_[3] Gal(PadicAlgCl 3/ℚ_[3]) ℚ_[3]).IsOrdinary :=
  ⟨⊥, by rw [Submodule.bot_coe]; exact isClosed_singleton, fun σ x hx => by simp_all,
    fun σ _ x hx => by simp_all, fun σ _ x => by simp⟩

/-- `ℚ_3` with the trivial action of `G_3` is not a profinite `ℤ_3[G_3]`-module: `ℚ_3` is not
compact. The source's standing assumption (profiniteness) fails for this module.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 62.
Catalogue: nt-def-ordinary-profinite-o-g-module. -/
theorem not_isProfinite_trivial_padic :
    ¬ (Representation.trivial ℤ_[3] Gal(PadicAlgCl 3/ℚ_[3]) ℚ_[3]).IsProfinite := fun h =>
  (not_compactSpace_iff.2 inferInstance) h.compactSpace

end FiniteFlatWidening.Ordinary
