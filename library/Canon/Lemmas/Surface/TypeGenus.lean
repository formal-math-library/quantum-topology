/-
The genus of a surface of finite type is determined by its topology.
-/
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.StandardCup

/-!
# The genus of a surface of finite type is well defined

A topological space is a surface of genus `g` with some numbers of boundary circles and of
punctures for at most one `g`: the closed surface is recovered from the surface with boundary
circles and punctures (`Surface.nonempty_homeomorph_of_homeomorph_compl_discs_of_homeomorph`),
and the standard closed surfaces of different genus are not homeomorphic
(`ContinuousLog.eq_of_homeomorph_doubleSet`).

## Main statement

* `Surface.IsOfType.genus_unique`
-/

open Topology Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] {g n p g' n' p' : ℕ}

/-- **The genus of a surface is well defined.**  A space that is a surface of genus `g` with `n`
boundary circles and `p` punctures and also one of genus `g'` with `n'` boundary circles and `p'`
punctures has `g = g'`. -/
theorem IsOfType.genus_unique (h : IsOfType S g n p) (h' : IsOfType S g' n' p') : g = g' := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  obtain ⟨D', P', hD', hdisj', hDP', -, ⟨e'⟩⟩ := h'
  have := isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier g)
  have := isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier g')
  obtain ⟨E⟩ := nonempty_homeomorph_of_homeomorph_compl_discs_of_homeomorph
    (StandardModel.exists_chart g) (StandardModel.exists_chart g') D (P : Set (standard g)) D'
    (P' : Set (standard g')) hD hD' hdisj hdisj' P.finite_toSet P'.finite_toSet hDP hDP' e e'
  exact ContinuousLog.eq_of_homeomorph_doubleSet (isHoleData_standard g) (isHoleData_standard g') E

end Surface
