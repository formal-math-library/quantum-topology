import Canon.Other.Proofs.Lemmas.Knot.FlypeInvariance
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem
import Canon.Other.Proofs.Lemmas.Knot.UnorientedRepresents
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CrossingNumber
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesSpecialValues
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.LinkTypes
import Canon.Other.Proofs.Lemmas.LinkHomology.AdequateHomology
import Canon.Other.Proofs.Lemmas.LinkHomology.Invariance.ReidemeisterEquiv

/-!
# Counts that reduced alternating diagrams of one link share

Reduced alternating diagrams are adequate, so the extreme degrees of Khovanov homology fix their
positive and negative crossings, and the top term of the bracket the number of circles of the
all-`A` state. In particular a reduced alternating diagram with a crossing draws no unknot.

## Main results

* `Canon.LinkDiagram.Represents.numPositive_eq_and_numNegative_eq`
* `Canon.LinkDiagram.Represents.stateCircles_empty_eq`
* `Canon.LinkDiagram.not_isUnknot_of_isReduced_isAlternating`
* `Canon.UnorientedDiagram.Represents.exists_linkDiagram`
-/

open LaurentPolynomial

namespace Canon

namespace LinkDiagram

variable {L : Link} {D D' : LinkDiagram}

/-- Reduced alternating diagrams of one oriented link have the same numbers of positive and of
negative crossings. -/
theorem Represents.numPositive_eq_and_numNegative_eq (hD : D.Represents L)
    (hD' : D'.Represents L) (halt : D.IsAlternating) (hred : D.IsReduced)
    (halt' : D'.IsAlternating) (hred' : D'.IsReduced) :
    D.numPositive = D'.numPositive ∧ D.numNegative = D'.numNegative := by
  have hp := hD.isPlanar
  have hp' := hD'.isPlanar
  obtain ⟨hA, hB⟩ := hred.isAdequate halt hp
  obtain ⟨hA', hB'⟩ := hred'.isAdequate halt' hp'
  have h := hD.reidemeisterEquiv hD' (Link.isIsotopic_refl L)
  have kh : ∀ i j, Nonempty (LinkHomology.khovanovHomology ℤ D i j ≃+
      LinkHomology.khovanovHomology ℤ D' i j) := fun i j =>
    (LinkHomology.nonempty_khovanovHomology_equiv_of_reidemeisterEquiv ℤ hp h i j).map
      LinearEquiv.toAddEquiv
  have kh' : ∀ i j, Nonempty (LinkHomology.khovanovHomology ℤ D' i j ≃+
      LinkHomology.khovanovHomology ℤ D i j) := fun i j => (kh i j).map AddEquiv.symm
  exact ⟨le_antisymm (LinkHomology.numPositive_le_of_isBAdequate kh hp hB)
      (LinkHomology.numPositive_le_of_isBAdequate kh' hp' hB'),
    le_antisymm (LinkHomology.numNegative_le_of_isAAdequate kh hA)
      (LinkHomology.numNegative_le_of_isAAdequate kh' hA')⟩

/-- Reduced alternating diagrams of one oriented link have equally many crossings. -/
theorem Represents.numCrossings_eq (hD : D.Represents L) (hD' : D'.Represents L)
    (halt : D.IsAlternating) (hred : D.IsReduced) (halt' : D'.IsAlternating)
    (hred' : D'.IsReduced) : D.numCrossings = D'.numCrossings := by
  obtain ⟨h₁, h₂⟩ := hD.numPositive_eq_and_numNegative_eq hD' halt hred halt' hred'
  rw [← D.numPositive_add_numNegative, ← D'.numPositive_add_numNegative, h₁, h₂]

/-- The all-`A` states of reduced alternating diagrams of one oriented link have equally many
circles. -/
theorem Represents.stateCircles_empty_eq (hD : D.Represents L) (hD' : D'.Represents L)
    (halt : D.IsAlternating) (hred : D.IsReduced) (halt' : D'.IsAlternating)
    (hred' : D'.IsReduced) : D.stateCircles ∅ = D'.stateCircles ∅ := by
  obtain ⟨h₁, h₂⟩ := hD.numPositive_eq_and_numNegative_eq hD' halt hred halt' hred'
  have hw : D.writhe = D'.writhe := by rw [D.writhe_eq_sub, D'.writhe_eq_sub, h₁, h₂]
  have h := (hD.reidemeisterEquiv hD'
    (Link.isIsotopic_refl L)).writheFactor_mul_kauffmanBracket_eq
  rw [hw] at h
  have hu : IsUnit (C ((D'.writhe.negOnePow : ℤˣ) : ℤ) * T (-3 * D'.writhe) : ℤ[T;T⁻¹]) :=
    ((Units.isUnit _).map C).mul (isUnit_T _)
  have he := hu.mul_left_cancel h
  have tA := UnorientedDiagram.IsAAdequate.hasTopTerm_kauffmanBracket
    (hred.isAdequate halt hD.isPlanar).1
  have tA' := UnorientedDiagram.IsAAdequate.hasTopTerm_kauffmanBracket
    (hred'.isAdequate halt' hD'.isPlanar).1
  rw [← he] at tA'
  have hn := hD.numCrossings_eq hD' halt hred halt' hred'
  have l₁ := tA.le_of_ne_zero (by simp) tA'
  have l₂ := tA'.le_of_ne_zero (by simp) tA
  omega

/-- A reduced alternating diagram with a crossing draws no unknot. -/
theorem not_isUnknot_of_isReduced_isAlternating (hD : D.Represents L) (halt : D.IsAlternating)
    (hred : D.IsReduced) (hn : 0 < D.numCrossings) : ¬ L.IsUnknot := fun h => by
  have := hD.numCrossings_eq (represents_circles_of_isUnknot h) halt hred
    (fun x => x.1.elim0) fun c => c.elim0
  change D.numCrossings = 0 at this
  omega

end LinkDiagram

/-- A code that represents a link has an orientation whose diagram represents it as oriented. -/
theorem UnorientedDiagram.Represents.exists_linkDiagram {D : UnorientedDiagram} {L : Link}
    (hD : D.Represents L) :
    ∃ E : LinkDiagram, E.toUnorientedDiagram.IsIso D ∧ E.Represents L := by
  obtain ⟨F, hF, r, M, hM, hproj⟩ := hD
  obtain ⟨e, he⟩ := hM.symm.reverseComponents_comp
  obtain ⟨E, hE, hEproj⟩ := hproj.exists_reverseComponents (r ∘ e)
  have hM' := he r
  simp only [Link.reverseComponents_reverseComponents, Bool.xor_self,
    Link.reverseComponents_false] at hM'
  exact ⟨E, hE.trans hF, hEproj.represents.of_isIsotopic hM'⟩

end Canon
