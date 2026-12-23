/-
The closed two-handle of a twist carries the fundamental class over the integers along.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.DualOrientation
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.BijectiveMaps
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.BijectiveParts
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.FibredStructures
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.IntegralContacts
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.SideValues
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.SignedModelChoice
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.SurgeredAngle
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.CoreSides

/-!
# The closed two-handle of a twist over the integers

Let two fibred manifolds come from surgeries on bindings, and let a surgery on a curve in a fibre of
the one give the other.  The first Chern class has the least value on the fibres in the canonical
structures alone, up to structures whose groups vanish.  With absolute signs the map of the
two-handle is bijective between the groups of the two canonical structures.  So it carries the
homogeneous generator of the one to that of the other, up to sign.

## Main result

* `RefinedNotions.ClosedTwist.goesTo_of_isFundamental`: the fundamental classes.
-/

open FurtherTheory.FloerNaturality FloerAnalysis HeegaardFloer Manifold3 RefinedNotions.OpenBookClass
open RefinedNotions.SignedNaturality Set StatementNotions
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FurtherProofs.ContactClass hiding integralGroup
open StatementNotions.SignedFloerLimit (hasAbsoluteClass)
open scoped Manifold ENNReal

namespace RefinedNotions.ClosedTwist

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {K' : Knot.Link (𝓡 3) X'.carrier 1} {ρ' : X'.carrier → ℂ} {S : BindingSurgery X K ρ}
  {S' : BindingSurgery X' K' ρ'}

/-- **The closed two-handle of a twist** carries the fundamental class over the integers to that of
the other manifold. -/
theorem goesTo_of_isFundamental [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ)
    (hB' : IsSupportingOpenBook.IsOpenBook X'.orientation K' ρ')
    (hS : HasCyclicPlusGroup S) (hS' : HasCyclicPlusGroup S') {g : ℕ} (hg : 2 ≤ g)
    (hF : Surface.IsOfType ↥{y | S.fibration y = 1} g 0 0)
    (hF' : Surface.IsOfType ↥{y | S'.fibration y = 1} g 0 0)
    {C : Knot.Link (𝓡 3) S'.result.carrier 1} {P : Knot.Tube C} (hi : HasInfiniteCore C)
    (hw : S'.result.basepoint ∉ (backTurn P).closedTube)
    (hP : ∀ t w, S'.fibration (P 0 (t, w)) = Complex.I *
      Complex.exp (Complex.I * (Knot.radialShrink 1 (2 * Knot.radialShrink 1 w)).re))
    (hC : IsConnected ({y | S'.fibration y = Complex.I} \ range (C 0)))
    (E : DualTube S'.result S.result (backTurn P)) {v : S.result.carrier → ℝ}
    (hv : ContinuousOn v (range (E.knot 0))ᶜ)
    (hvf : ∀ z ∉ range (E.knot 0),
      S.fibration z = S'.fibration (E.toBase z) * Complex.exp (v z * Complex.I))
    {a : integralContacts.Class (Y := reversed S.result) S.canonicalClass}
    {b : integralContacts.Class (Y := reversed S'.result) S'.canonicalClass}
    (ha : integralContacts.IsFundamental a) (hb : integralContacts.IsFundamental b)
    {V : BasedSide S'.result} (hV : IsTubeSide (backTurn P) V) :
    integralContacts.GoesTo E V a b := by
  obtain ⟨n₀, o₀, x₀, h₀, hx₀, rfl⟩ := ha
  obtain ⟨n, o, x, h, hx, rfl⟩ := hb
  obtain ⟨g, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  obtain ⟨R, ⟨D⟩⟩ := exists_dualTube E.tube E.preservesOrientation fun h =>
    E.basepoint_notMem hw (DualTube.range_subset_closedTube E.tube h)
  have h1 : ∀ x, ‖S.fibration x‖ = 1 := fun x => (S.isExtended.2.1 x).1
  have h1' : ∀ x, ‖S'.fibration x‖ = 1 := fun x => (S'.isExtended.2.1 x).1
  obtain ⟨θ, u, hθ, hθ1, hθr, hθF, hu, hθu⟩ := exists_surgeredAngle E D S'.isExtended.1 h1'
    (fun x => (S'.isExtended.2.1 x).2) hP hF' hC
  obtain ⟨Z, c, hZ, hE⟩ := exists_isTwoHandle E hw
  obtain ⟨T, hZ₀, hY₀, hT⟩ := exists_turnedChoice hv hvf hu hθu hZ hE S'.isExtended.1 h1'
    S.isExtended.1 h1 hθ hθ1 hθr (by omega) hθF (κ := 2 - 2 * (g + 1 : ℕ))
    (by rw [abs_of_nonpos (by omega)]; omega) hi.reverse
    (fun D hD hadm => holdsForGenericPath_forall_subsingleton hB hS hg hF (D := D) hD hadm)
    fun D hD hadm => holdsForGenericPath_forall_subsingleton hB' hS' hg hF' (D := D) hD hadm
  -- the two maps to the circle on the surface
  have h2 : ∀ p, E.toBase (T.second.inclusion p) = T.third.inclusion p :=
    T.isTurnedPair.toBase_inclusion
  have h3 : ∀ p, T.second.inclusion p ∉ range (E.knot 0) := fun p h => T.inclusion_notMem p
    (DualTube.range_subset_closedTube _ (h2 p ▸ (E.toBase_mem_core_iff _).2 h))
  obtain ⟨o₁, o₂, m, e, ho₁, ho₂, hm, he, hbij, hsum⟩ := hT.exists_bijective
    S.isExtended.1 h1 S'.isExtended.1 h1' (w := fun p => -v (T.second.inclusion p))
    (hv.comp_continuous T.second.isDiagram.complexStructure.isEmbedding.continuous h3).neg
    (fun p => by
      rw [hvf _ (h3 p), h2, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        add_neg_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one])
    (hasChernValue_canonicalClass S hF) (hasChernValue_canonicalClass S' hF') hZ₀ hY₀
  -- it carries the homogeneous generator to the homogeneous generator, up to sign
  obtain ⟨a, ha⟩ := exists_isHomogeneousGenerator_vertex hS (T.source _) o₁
  obtain ⟨b, hb⟩ := exists_isHomogeneousGenerator_vertex hS' (T.target _) o₂
  obtain ⟨p₀⟩ := Supplements.ContactIndependence.nonempty_plusGroup_equiv hS (T.source _)
    (genus_pos_of_bindingSurgery S _) o₁
  obtain ⟨p⟩ := Supplements.ContactIndependence.nonempty_plusGroup_equiv hS' (T.target _)
    (genus_pos_of_bindingSurgery S' _) o₂
  have key := eq_or_eq_neg_of_isSignedUpperMap (n₀ := T.source _) (n := T.target _) T.triple he hbij
    p₀ p ha hb
  have h4 : SignedFloerLimit.of (T.target _) o₂ (e a) = SignedFloerLimit.of (T.target _) o₂ b :=
    key.elim (congrArg _) fun h => (congrArg _ h).trans (signedFloerLimit_of_neg _ _)
  have hA := hasAbsoluteClass fun n : FloerVertex (reversed S.result) .hat S.canonicalClass =>
    genus_pos_of_bindingSurgery S n.diagram
  have hA' := hasAbsoluteClass fun n : FloerVertex (reversed S'.result) .hat S'.canonicalClass =>
    genus_pos_of_bindingSurgery S' n.diagram
  obtain ⟨W, hW, hWT⟩ := exists_isTubeSide_turned (n₀ := T.source S.canonicalClass)
    (n := T.target S'.canonicalClass) T.triple
  obtain ⟨ι, hι⟩ := exists_hasCoefficients_inclusion (X := reversed S.result) o₁ (T.path 0 2)
    S.canonicalClass
  have hG := goesTo_integralClasses (n₀ := T.source _) (n := T.target _) (σ := T.triple) hE hW hm
    (ho₁ _) (fun t _ => ho₂ t) ⟨ι, hι, rfl⟩ (hsum (x₀ := a) ⟨ι, hι, rfl⟩)
  rw [h4, ← of_eq_of_isHomogeneousGenerator hA hS h₀ (ho₁ _) hx₀ ha,
    ← of_eq_of_isHomogeneousGenerator hA' hS' h (ho₂ _) hx hb] at hG
  exact goesTo_core E hi.reverse hw hWT hV hG

end RefinedNotions.ClosedTwist
