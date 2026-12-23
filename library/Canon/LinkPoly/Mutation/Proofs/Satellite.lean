/-
Satellites of mutant knots have the same Jones polynomial: proof.
-/
import Canon.Bridge.Proofs.KnotPolynomial.DiagramOfLink
import Canon.LinkPoly.Mutation.Statements
import Canon.Lemmas.Khovanov.Mutation.Mutant
import Canon.Lemmas.Khovanov.Mutation.TurnedPairHomology
import Canon.Lemmas.LinkPoly.Mutation.Coloured
import Canon.Lemmas.LinkPoly.Mutation.Satellite
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# The theorem of Morton and Traczyk

A knot and a mutant of it have codes that differ by turning a disc with the signs kept, hence one
writhe and one multi-bracket in every colour, which determine the bracket of every pattern placed
in a zero-framed tube.
-/

open scoped Manifold
open Polynomial LaurentPolynomial

namespace LinkPoly

/-- Isotopic links of `ℝ³` have the same Jones polynomial. -/
theorem jonesPolynomial_eq_of_isotopicB {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB L') :
    L.jonesPolynomial = L'.jonesPolynomial :=
  jones_eq_of_isDiagramOf_of_isotopic h
    (Diagram.PD.exists_isDiagramOf_link L).choose_spec.choose_spec
    (Diagram.PD.exists_isDiagramOf_link L').choose_spec.choose_spec

/-- **The theorem of Morton and Traczyk**, proved.

Route: Morton and Traczyk's skein argument. A mutant gives codes that differ by turning a disc with
equal signs (`Knot.Link.IsMutant.exists_turnedPair`, `Knot.TurnedPair.exists_codes`); these have one
writhe and one multi-bracket in every colour (`Diagram.PD.DiscMutation.multiBracketAt_eq`): a
Jones–Wenzl projector (`TemperleyLiebB.exists_projectorWeight`) can stand at each of the four groups
of strands (`Diagram.PD.sum_weight_mul_cableSum_eq_sum_prod`), which leaves only pairings without
turn-backs, and the half turns fix these
(`Diagram.PD.DiscMutation.sum_prod_weight_mul_cableSum_turned`). A
satellite is the image of the pattern in any zero-framed tube of a knot of `ℝ³` isotopic to the
companion (`Knot.IsSatelliteLink.exists_euclidean_link`). The pattern gives bands in the thickened
annulus, whose skein algebra is spanned by the Chebyshev polynomials of the core
(`Skein.bijective_aeval_annulus_core`), and on these the bracket in the tube is the multi-bracket
times a twist factor fixed by the writhe (`Skein.Satellite.bracket_map_aeval_chebyshevS`). Framings
and linking numbers do not depend on the tube, so the Jones polynomials agree
(`Knot.Tube.jonesPolynomial_eq_of_multiBracketAt_eq`).
Departure: the invariance under mutation of the coloured brackets is taken on diagrams instead of
in the skein module of the disc with marked points. -/
theorem jones_satellite_eq_of_isMutant_proved
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : K.IsMutant K') (m : ℕ) (P : Fin (m + 1) → ℝ → ℝ × ℂ)
    (S S' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1))
    (hS : Knot.IsSatelliteLink (Manifold.sphereOrientation 3) K 0 (fun _ => 0) P S)
    (hS' : Knot.IsSatelliteLink (Manifold.sphereOrientation 3) K' 0 (fun _ => 0) P S')
    (S₀ S₀' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1))
    (h₀ : S₀.toSphere.IsotopicB S) (h₀' : S₀'.toSphere.IsotopicB S') :
    S₀'.jonesPolynomial = S₀.jonesPolynomial := by
  obtain ⟨L, L', hL, hL', ⟨T⟩⟩ := h.exists_turnedPair
  obtain ⟨Q, oQ, Q', oQ', M, hQ, hQ', hs⟩ := T.exists_codes hL hL'
  have h1 : Q.numComponentsB = 1 := hQ.numComponents_eq
  have h1' : Q'.numComponentsB = 1 := hQ'.numComponents_eq
  obtain ⟨K₁, hK₁, D, ⟨comp, par, hmk⟩, K₂, hK₂, hD⟩ := hQ
  obtain ⟨K₁', hK₁', D', ⟨comp', par', hmk'⟩, K₂', hK₂', hD'⟩ := hQ'
  obtain ⟨A, hA, hA0⟩ := Knot.Tube.exists_zeroFramed_positive K₂
  obtain ⟨B, hB, hB0⟩ := Knot.Tube.exists_zeroFramed_positive K₂'
  obtain ⟨C, hC, hCS⟩ :=
    hS.exists_euclidean_link (hK₁.trans hK₂.toSphere).symm A hA hA0
  obtain ⟨C', hC', hCS'⟩ :=
    hS'.exists_euclidean_link (hK₁'.trans hK₂'.toSphere).symm B hB hB0
  rw [jonesPolynomial_eq_of_isotopicB
      (Knot.Link.isotopic_of_isotopic_toSphere (h₀'.trans hCS'.symm)),
    jonesPolynomial_eq_of_isotopicB (Knot.Link.isotopic_of_isotopic_toSphere (h₀.trans hCS.symm))]
  have hcard : ∀ {E : Diagram.PD}, E.numComponentsB = 1 → Fintype.card E.Component = 1 :=
    fun {E} h => by rw [E.card_component, h]
  have hsub : ∀ {E : Diagram.PD}, E.numComponentsB = 1 → Subsingleton E.Component := fun {E} h =>
    Fintype.card_le_one_iff_subsingleton.1 (hcard h).le
  have hw : KauffmanDescent.selfWrithe Q' = KauffmanDescent.selfWrithe Q := by
    rw [KauffmanDescent.selfWrithe_eq Q' oQ', KauffmanDescent.selfWrithe_eq Q oQ]
    refine (Fintype.sum_equiv M.crossing _ _ fun c => ?_).symm
    rw [if_pos (@Subsingleton.elim _ (hsub h1) _ _), if_pos (@Subsingleton.elim _ (hsub h1') _ _),
      hs c]
  exact (Knot.Tube.jonesPolynomial_eq_of_multiBracketAt_eq A B hA hB hA0 hB0 hmk
    (Fintype.equivFinOfCardEq (hcard h1)) hD hmk' (Fintype.equivFinOfCardEq (hcard h1')) hD' hw
    (fun _ => M.multiBracketAt_eq h1 _ _) hS.1 hC hC').symm

end LinkPoly
