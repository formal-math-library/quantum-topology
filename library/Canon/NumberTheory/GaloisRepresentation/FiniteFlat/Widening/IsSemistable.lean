import Canon.NumberTheory.GaloisRepresentation.FiniteFlat
import Mathlib.Analysis.Normed.Module.Basic


noncomputable section

namespace FiniteFlatWidening.Semistable

theorem isSemistable_trivial_padic :
    (Representation.trivial ℤ_[3] Gal(PadicAlgCl 3/ℚ_[3]) ℚ_[3]).IsSemistable :=
  Or.inr ⟨⊥, by rw [Submodule.bot_coe]; exact isClosed_singleton, fun σ x hx => by simp_all,
    fun σ _ x hx => by simp_all, fun σ _ x => by simp⟩

theorem not_isProfinite_trivial_padic :
    ¬ (Representation.trivial ℤ_[3] Gal(PadicAlgCl 3/ℚ_[3]) ℚ_[3]).IsProfinite := fun h =>
  (not_compactSpace_iff.2 inferInstance) h.compactSpace

end FiniteFlatWidening.Semistable
