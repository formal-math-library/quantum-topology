/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.Proofs.Variety
import Canon.Lemmas.FurtherNotions.ModuliPicard.Proofs.DeterminantGenerator
import Canon.Lemmas.QuantumRep.AnalyticSections.AmpleCriterion
import Canon.Lemmas.QuantumRep.AnalyticSections.Extensions
import Canon.Lemmas.QuantumRep.SemistableSections.Proofs.Sections

/-!
# Ampleness of the prequantum line bundle

A point of Teichmüller space makes the moduli space of flat `SU(N)`-connections on a closed surface
the moduli space of semistable bundles with trivial determinant on a smooth projective curve.  The
analytic criterion for ampleness of the prequantum line bundle at this point holds exactly if the
determinant line bundle is an ample generator of the Picard group.

## Main results

* `QuantumRep.SUn.QuantumModuli.eventuallyEmbeds_iff_isAmple_determinant`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CurveField.Complex FlatConnection LaszloLoops
open StackVerlinde.Bridge
open scoped MatrixGroups

namespace QuantumRep.SUn.QuantumModuli

/-- **Ampleness of the prequantum line bundle** at a point of Teichmüller space: the holomorphic
sections of all its large powers have no common zero and separate points exactly if the determinant
line bundle on the moduli space of semistable bundles on the curve of this point is ample and
generates the Picard group. -/
theorem eventuallyEmbeds_iff_isAmple_determinant {g N : ℕ} (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
    {P : ℂ → Surface (RationalFunctions X)} (hP : IsUniformisation (mirrorMarking h) P)
    (S : Scheme.SemistableModuli X N) :
    EventuallyEmbeds Q.proj (fun k => Q.globalSections k h hh) ↔
      StatementNotions.IsAmple S.L.1 ∧ Subgroup.zpowers (Scheme.LineClass.mk S.L.1 S.L.2) = ⊤ := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨C, U, b, -, -, H⟩ := exists_homeomorph_verlindeFibre Q.two_le_genus hh hP
  obtain ⟨Φ, -, -, hsec⟩ := H Q hN S
  choose e he he' using hsec
  choose E hE hE' using fun k => Q.exists_extension k hh
  have : CompactSpace (analyticPoints S.space.pt) := Φ.symm.compactSpace
  have := ComplementaryLemmas.SemistableModuli.isProper S (by omega)
  refine (Q.eventuallyEmbeds_iff_isAmple_of_range S.space.pt S.L.2 Φ.toEquiv
    (e := fun k s => E k (e k s)) (fun k => ?_) fun k s p => ?_).trans
      (and_iff_left (ComplementaryLemmas.SemistableModuli.zpowers_eq_top S (by omega))).symm
  · exact ((e k).surjective.range_comp (E k)).trans (hE' k)
  · exact he' k s _ ((hE' k).le ⟨e k s, rfl⟩).1 (hE k _) p

end QuantumRep.SUn.QuantumModuli

end
