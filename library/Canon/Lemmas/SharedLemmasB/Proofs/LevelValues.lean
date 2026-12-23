/-
The invariant of a level of sl₂ is the invariant of the Kauffman bracket.
-/
import Canon.Bridge.Proofs.Export.Invariant.LevelValue
import Canon.Bridge.Proofs.Kirby.BlowUp
import Canon.Bridge.Proofs.QuantumLie.TypeA
import Canon.Bridge.Proofs.WRT.StarSurgery.WittenModel
import Canon.Lemmas.Kirby.CurlDisc
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.CurlSum

/-!
# The invariant of `SU(2)` at a level

At the level `k ≥ 1` the surgery formula of the quantum group of `sl₂`, with all weights as
characters, and the number `τ_ζ` of the Kauffman bracket of level `r = k + 2`, at the variable
`A = -exp (π i / (2 r))`, are one invariant of closed connected oriented 3-manifolds.

## Main results

* `SharedLemmasB.LevelValues.isLevelValue_iff_isValue`: the two relations agree.
-/

open scoped Manifold ContDiff
open Metric Canon

noncomputable section

namespace SharedLemmasB.LevelValues

/-- Every framed link has a blow-up, which has one more component. -/
theorem exists_isBlowUp (F : SpatialFramedLink) :
    ∃ G : SpatialFramedLink, F.IsBlowUp G ∧ G.numComponents = F.numComponents + 1 := by
  let A := (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere
  obtain ⟨P, o, f, K, D, comp, par, e, hiso, hD, -⟩ := WRT.exists_isFramedDiagramOfSphere A
  obtain ⟨a, -, h3, -, hblow, -⟩ := Kirby.exists_isBlowUp_curl hD
  let B : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (F.numComponents + 1) :=
    Knot.IntFramedLink.toSphere ⟨Knot.curl.consKnot a K h3, Fin.cons 1 A.framing⟩
  have hAB : Kirby.IsBlowUp ⟨K.toSphere, A.framing⟩ B :=
    (Kirby.isBlowUp_toSphere_iff ⟨K, A.framing⟩ _).2 (hblow _)
  obtain ⟨G, b, hG⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne B
  refine ⟨G, hAB.isBlowUp_ofPeriodOne (a := Equiv.refl _) ?_ hG, ?_⟩
  · exact Knot.IntFramedLink.isotopicB_of_toLink (L := ⟨K.toSphere, A.framing⟩) (L' := A)
      hiso.symm fun i => rfl
  · simpa using (Fintype.card_congr b).symm

/-- Every closed oriented 3-manifold with a presentation has one by a framed link of at least two
components. -/
theorem exists_isPresentedBy_two_le {T : Canon.ClosedOrientedManifold 3} {F : SpatialFramedLink}
    (hF : T.IsPresentedBy F) :
    ∃ G : SpatialFramedLink, T.IsPresentedBy G ∧ 2 ≤ G.numComponents := by
  have step : ∀ {F : SpatialFramedLink}, T.IsPresentedBy F →
      ∃ G : SpatialFramedLink, T.IsPresentedBy G ∧ G.numComponents = F.numComponents + 1 := by
    rintro F ⟨X, hX, hXT⟩
    obtain ⟨G, hFG, hG⟩ := exists_isBlowUp F
    obtain ⟨Y, hY⟩ := G.exists_isSurgeryPresentation
    exact ⟨G, ⟨Y, hY, (hFG.areOrientedHomeomorphic hX hY).symm.trans hXT⟩, hG⟩
  obtain ⟨G, hG, h1⟩ := step hF
  obtain ⟨H, hH, h2⟩ := step hG
  exact ⟨H, hH, by omega⟩

open Canon.CartanDatum in
/-- The values of the curls in the colour of the level are the Kirby coloured curls. -/
theorem eq_bracketEval_curl {k : ℕ} {ε : ℤˣ} {x : ℂ}
    (h : (Canon.CartanDatum.typeA 1).IsColourValue (suLevelRoot 2 k)
      (Canon.BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ())
      (fun _ : Unit => levelColour 2 k) x) :
    x = bracketEval (suLevelRoot 2 k)
      ((if ε = 1 then LinkDiagram.curl else LinkDiagram.curl.mirror).kirbyJones (k + 2)) := by
  obtain ⟨-, v, hv, e⟩ := h
  obtain ⟨-, v', hv', e'⟩ := isColourValue_curl_levelColour (m := 1) (k := k) ε
  have hx : x = ∑ a ∈ levelWeights 2 k,
      suTwistValue 2 k a ^ (ε : ℤ) * suQuantumDimension 2 k a ^ 2 := by
    rw [e, e']
    exact Finset.sum_congr rfl fun g hg =>
      congrArg _ ((hv g hg).unique TypeA.isFiniteType (hv' g hg))
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_pos rfl, hx]
    exact (sum_twist_mul_dimension_sq_eq_bracketEval_curl k).1
  · rw [if_neg (by decide), hx]
    exact (sum_twist_mul_dimension_sq_eq_bracketEval_curl k).2

open Canon.CartanDatum in
/-- The normalised value of a presentation in the colour of the level is the number `τ_ζ`. -/
theorem isWRTInvariant_of_isKirbyColourValue {k : ℕ} {T : Canon.ClosedOrientedManifold 3}
    {F : SpatialFramedLink} (hF : T.IsPresentedBy F) {z : ℂ}
    (hz : F.IsKirbyColourValue (Canon.CartanDatum.typeA 1) (suLevelRoot 2 k) (levelColour 2 k) z) :
    T.IsWRTInvariant (k + 2) (suLevelRoot 2 k) z := by
  have hΩ : (Canon.CartanDatum.typeA 1).IsKirbyColour (suLevelRoot 2 k) (levelColour 2 k) := by
    have h := (QuantumGroup.CartanDatum.isNormalisedSimple_toOther _
      QuantumInvariant.isSimple_typeA_one).isKirbyColour_alcoveColour k
    rwa [QuantumGroup.CartanDatum.toOther_typeA, shiftedLevelRoot_typeA, alcoveColour_typeA] at h
  obtain ⟨G, hG, h2⟩ := exists_isPresentedBy_two_le hF
  obtain ⟨x, hx⟩ := SpatialFramedLink.exists_isKirbyColourValue hΩ G
  obtain rfl : z = x := (hF.isKirbyEquivalent hG).isKirbyColourValue_eq hΩ hz hx
  obtain ⟨D, hD⟩ := G.exists_representsFramed
  refine ⟨⟨by omega, WRT.isPrimitiveRoot_suLevelRoot_two k⟩, G, hG, ?_⟩
  rw [if_neg (by omega), hD.isWRTValue_iff]
  obtain ⟨y, u, hy, hu, rfl⟩ := hx
  have hp : D.positiveIndex = G.sigmaPos := hD.indices_eq_inertia.1
  have hq : D.negativeIndex = G.sigmaNeg := hD.indices_eq_inertia.2
  rw [LinkDiagram.wrtValue, if_neg (by omega), hp, hq, hy.eq_bracketEval_kirbyJones h2 hD,
    eq_bracketEval_curl (hu 1).2, eq_bracketEval_curl (hu (-1)).2, if_pos rfl,
    if_neg (by decide)]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The invariant of `SU(2)` at a level**: at the level `k ≥ 1` the values of the surgery formula
of `sl₂` on a closed connected oriented 3-manifold are those of the Kauffman bracket of level
`k + 2` at the variable `-exp (π i / (2 (k + 2)))`. -/
theorem isLevelValue_iff_isValue {k : ℕ} (hk : 0 < k) (o : Manifold.Orientation (𝓡 3) M) (z : ℂ) :
    WRT.Lie.IsLevelValue (QuantumGroup.CartanDatum.typeA 1) k ⊤ M o z ↔
      WRT.IsValue (k + 2) (WRT.wittenRoot (k + 2)) M o z := by
  have hC := QuantumInvariant.isSimple_typeA_one
  let X : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  have ha := WRT.isPrimitiveRoot_suLevelRoot_two k
  have key : ∀ z t : ℂ, WRT.Lie.IsLevelValue (QuantumGroup.CartanDatum.typeA 1) k ⊤ M o z →
      WRT.IsValue (k + 2) (WRT.wittenRoot (k + 2)) M o t → z = t := by
    rintro _ t ⟨-, -, -, N, ρ, col, w₀, n, w, hmod, -, hs, rfl⟩ ht
    obtain ⟨F, hF, -, -, -, hv⟩ := Export.exists_isKirbyColourValue_formula hC hmod hs
      (T := X.toOther) ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id o⟩
    rw [QuantumGroup.CartanDatum.toOther_typeA, CartanDatum.shiftedLevelRoot_typeA,
      CartanDatum.alcoveColour_typeA] at hv
    rw [WRT.wittenRoot_eq_neg_suLevelRoot] at ht
    exact (isWRTInvariant_of_isKirbyColourValue hF hv).unique
      (WRT.IsValue.isWRTInvariant (M := X) (by omega) ha ht)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨t, ht, -⟩ := WRT.existsUnique_isValue (.inr ⟨by omega, ha⟩) X
    rw [← WRT.wittenRoot_eq_neg_suLevelRoot] at ht
    rwa [key z t h ht]
  · obtain ⟨N, ρ, col, w₀, n, w, hmod, hs⟩ := Export.exists_isModule_isClosureSurgery hC k o
    have h' : WRT.Lie.IsLevelValue (QuantumGroup.CartanDatum.typeA 1) k ⊤ M o _ :=
      ⟨hC, hk, fun _ => AddSubgroup.mem_top _, N, ρ, col, w₀, n, w, hmod, .inl rfl, hs, rfl⟩
    rwa [← key _ z h' h]

end SharedLemmasB.LevelValues

end
