import Canon.Models.TangleStacking.CompactSupport
import Canon.Models.TangleStacking.CompactExtension

open Set

noncomputable section

namespace TangleStacking

universe u

open RibbonTangle

variable {Lab : Type u}

/-- Isotopy of ribbon tangles is isotopy through an isotopy with compact support. -/
theorem isotopicCS_of_isotopic {T T' : RibbonTangle Lab} (h : T.Isotopic T') : IsotopicCS T T' := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, h1, h2, h3, ⟨ε, hε, h4⟩, h5, h6, h7, h8⟩ := h
  obtain ⟨Ψ, hΨ, hΨinv, hΨ0, hΨP, hΨK, hΨS⟩ :=
    exists_isotopy_compactSupport (E := ℝ × ℝ × ℝ) h1 h2 h3
      (P := {p | p.2.2 < ε ∨ 1 - ε < p.2.2}) (fun t p hp => h4 t p hp)
      (isCompact_range T.toFun.continuous)
  refine ⟨hs, ht, Ψ, eb, ea, ρb, ρa, hΨ, hΨinv, hΨ0, ⟨ε, hε, fun t p hp => hΨP t p hp⟩, h5,
    fun b p => ?_, fun j p => ?_, h8, hΨK⟩
  · rw [hΨS _ (mem_range_self _)]
    exact h6 b p
  · rw [hΨS _ (mem_range_self _)]
    exact h7 j p

/-- The two isotopy relations of ribbon tangles agree: with and without compact support. -/
theorem isotopicCS_iff_isotopic {T T' : RibbonTangle Lab} : IsotopicCS T T' ↔ T.Isotopic T' :=
  ⟨IsotopicCS.isotopic, isotopicCS_of_isotopic⟩

end TangleStacking
