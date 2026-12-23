import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.MissedRelabelling
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Rule

/-!
# The maps of relabellings are column maps over missed discs

Over a missed disc the replacement of a column is made by each relabelling that follows the
motion, so the step maps of that relabelling are maps of the column in degree zero.

## Main results

* `LinkHomology.KhovanovRozansky.columnRule_of_relabel`.
-/

noncomputable section

open Set

namespace Canon.LinkHomology.KhovanovRozansky

open LinkCobordism

variable {n : ℕ} {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
  {X Y : DrawnDiagram}

/-- A step map of a relabelling that follows the motion of a column over a missed disc is a map
of the column of degree zero. -/
theorem columnRule_of_relabel (hn : 0 < n) (K : T.ColumnCut centre radius a b X.drawing Y.drawing)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hout : ∀ p ∈ T.carrier, p.2 ∈ ({a, b} : Set ℝ) → shadowPoint p ∉ roundDisc centre radius)
    (M : X.diagram.Relabelling Y.diagram)
    (hcross : ∀ x, Y.drawing.crossingPoint (M.crossing x) =
      K.motion.planeMap (X.drawing.crossingPoint x))
    (hcirc : ∀ z, Y.drawing.circleSet (M.circle z) =
      K.motion.spaceMap '' X.drawing.circleSet z)
    {φ : GradedMap n X.diagram Y.diagram} (hφ : IsStepMap n (.relabel M) φ) :
    columnRule n K 0 φ := by
  have hL := K.isMadeBy_relabel_of_missed hX hY hout M hcross hcirc
  have hp := resolutionParity_relabel M
  have hf := hL.isTotal.isHomotopyEquivalence_renameChains n
  obtain ⟨ψ, hψ⟩ := hf.1.exists_induces
    (by rw [hp, add_zero] : resolutionParity X.diagram + 0 = resolutionParity Y.diagram)
  obtain ⟨r, hr, rfl⟩ := IsStepMap.exists_eq_smul_of_relabel
    ((isStepMap_relabel_iff n).2 ⟨_, _, hL, hf, hψ⟩) hφ
  unfold columnRule
  rw [hp, sub_self, mul_zero]
  exact ⟨hasGenerator_of_missed hn K hX hY hout, _, hf.1.smul r, fun h =>
      hL.isTotal.not_isNullHomotopic_renameChains n
    (by simpa [smul_smul, inv_mul_cancel₀ hr] using h.smul r⁻¹), hψ.smul r⟩

end Canon.LinkHomology.KhovanovRozansky

end
