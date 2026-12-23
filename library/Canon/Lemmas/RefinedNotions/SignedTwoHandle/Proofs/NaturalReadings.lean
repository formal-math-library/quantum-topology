/-
Steps carry the readings of an element along, for every based manifold.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.StabilisedGroups
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.KeptElements
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.SphereGroups
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.EmptyWindows
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Proofs.AbsoluteSystems

/-!
# Readings of elements along steps

Composites of isotopies and bends between the sides of a based manifold carry the readings of an
element of its Floer homology over the integers to readings of the same element, up to sign.  No
manifold is left out: when one of its diagrams has no circles, or no generators of the structure,
its groups are too small to have other automorphisms.

## Main results

* `RefinedNotions.SignedNaturality.nonempty_of_ne_zero`: structures with an element that is not zero.
* `RefinedNotions.SignedNaturality.StabilisedGroups.isNatural`: **readings along steps**.
-/

noncomputable section

open FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open StatementNotions StatementNotions.SignedFloerLimit
open FurtherProofs.FloerNaturality BasedSurface
open FurtherProofs.ContactClass hiding integralGroup
open scoped ENNReal

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- A structure with an element that is not zero has generators in all diagrams. -/
theorem nonempty_of_ne_zero {n : FloerVertex X .hat s} {o : n.diagram.Orientations}
    {x : integralGroup n o} (hx : x ≠ 0) (n' : FloerVertex X .hat s) :
    (n'.diagram.spinGenerators s).Nonempty := by
  by_contra hn
  obtain ⟨o', e, -⟩ := exists_isMoveComposite n n' o
  obtain ⟨v, hv⟩ := exists_hasClass_of (e x)
  obtain rfl : v = 0 := Finsupp.ext fun p => (hn ⟨_, p.1.2⟩).elim
  exact hx (e.map_eq_zero_iff.1 (hv.unique hasClass_zero))

/-- **Steps carry the readings of an element along**, when some diagram has no generators. -/
theorem PlainReading.isNatural_of_not_nonempty {M : ModelTheory signedPairs SignedGroup.{0}}
    (G : PlainReading s M) {n₀ : FloerVertex X .hat s}
    (h₀ : ¬ (n₀.diagram.spinGenerators s).Nonempty) : G.IsNatural := by
  intro i j c _ o o' ho ho' x y _
  have h0 {n : FloerVertex X .hat s} {o : n.diagram.Orientations} (x : integralGroup n o) :
      x = 0 := by_contra fun hx => h₀ (nonempty_of_ne_zero hx n₀)
  rw [h0 x, h0 y]
  exact (CategoryTheory.Category.assoc _ _ _).trans (SignedGroup.point_zero_comp _ _)

/-- **Steps carry the readings of an element along**, up to sign, for every based manifold. -/
theorem StabilisedGroups.isNatural [Fact (1 ≤ (3 : ℝ≥0∞))] {T : SurfaceTheory .hat SignedGroup.{0}}
    {B : SurfaceNecks T} (G : StabilisedGroups B s) (hB : B.pairModel.toBendTheory.TowersAgree)
    (H : (∀ n : FloerVertex X .hat s, 0 < n.diagram.genus) → HasAbsoluteClass s) :
    G.groupReading.IsNatural := by
  by_cases hne : ∀ n : FloerVertex X .hat s, (n.diagram.spinGenerators s).Nonempty
  · by_cases hpos : ∀ n : FloerVertex X .hat s, 0 < n.diagram.genus
    · exact G.groupReading.isNatural hB hne hpos (H hpos).step
        (isInCanonicalClass_of_isAbsoluteFor H)
    · obtain ⟨n₀, h₀⟩ := not_forall.1 hpos
      have h₀ : n₀.diagram.genus = 0 := Nat.eq_zero_of_not_pos h₀
      exact G.groupReading.isNatural_of_subsingleton (subsingleton_spinGenerators h₀)
        (fun ho _ _ _ h => G.isIso_homAll_of_genus_eq_zero B h₀ ho h)
        (isInCanonicalClass_of_isAbsoluteFor H)
  · exact G.groupReading.isNatural_of_not_nonempty (not_forall.1 hne).choose_spec

end RefinedNotions.SignedNaturality

end
