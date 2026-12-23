/-
The closed two-handle of a twist carries the generator of the plus group along.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.DualOrientation
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.FibredStructures
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.InjectiveMaps
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.LargeValues
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ModelChoice
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.SecondMap
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.SideValues
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.SurgeredAngle
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ValueStructures

/-!
# The closed two-handle of a twist

Let two fibred manifolds come from surgeries on bindings, and let a surgery on a curve in a fibre of
the one give the other.  The surgery on the dual knot gives a third manifold, fibred with a fibre of
smaller genus.  Its groups vanish at the value of the canonical structures, so in the exact triangle
the map of the two-handle is injective there.  Hence it carries the generator of the plus group of
the one manifold to that of the other.

## Main result

* `RefinedNotions.ClosedTwist.goesTo_of_isPlusGenerator`: the generators, over the field with two
  elements.
-/

open Set Function HeegaardFloer FloerAnalysis StatementNotions Manifold3
open FurtherProofs.ContactClass FurtherTheory.FloerNaturality RefinedNotions.OpenBookClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.ClosedTwist

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {K' : Knot.Link (𝓡 3) X'.carrier 1} {ρ' : X'.carrier → ℂ} {S : BindingSurgery X K ρ}
  {S' : BindingSurgery X' K' ρ'}

/-- **The closed two-handle of a twist** carries the generator of the plus group to that of the
other manifold. -/
theorem goesTo_of_isPlusGenerator (hB' : IsSupportingOpenBook.IsOpenBook X'.orientation K' ρ')
    (hS : HasCyclicPlusGroup S) (hS' : HasCyclicPlusGroup S') {g : ℕ} (hg : 2 ≤ g)
    (hF : Surface.IsOfType ↥{y | S.fibration y = 1} g 0 0)
    (hF' : Surface.IsOfType ↥{y | S'.fibration y = 1} g 0 0)
    {C : Knot.Link (𝓡 3) S'.result.carrier 1} {P : Knot.Tube C}
    (hw : S'.result.basepoint ∉ (backTurn P).closedTube)
    (hP : ∀ t w, S'.fibration (P 0 (t, w)) = Complex.I *
      Complex.exp (Complex.I * (Knot.radialShrink 1 (2 * Knot.radialShrink 1 w)).re))
    (hC : IsConnected ({y | S'.fibration y = Complex.I} \ range (C 0)))
    (E : DualTube S'.result S.result (backTurn P)) {v : S.result.carrier → ℝ}
    (hv : ContinuousOn v (range (E.knot 0))ᶜ)
    (hvf : ∀ z ∉ range (E.knot 0),
      S.fibration z = S'.fibration (E.toBase z) * Complex.exp (v z * Complex.I))
    {V : BasedSide S'.result} (hV : IsTubeSide (backTurn P) V)
    {n₀ : FloerVertex (reversed S.result) .hat S.canonicalClass}
    {n : FloerVertex (reversed S'.result) .hat S'.canonicalClass} {a : n₀.floerGroup}
    (ha : IsPlusGenerator n₀.path (n₀.diagram.spinGenerators S.canonicalClass) a)
    {b : n.floerGroup}
    (hb : IsPlusGenerator n.path (n.diagram.spinGenerators S'.canonicalClass) b) :
    hatClasses.GoesTo E V (FloerLimit.of n₀ a) (FloerLimit.of n b) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨g, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  obtain ⟨R, ⟨D⟩⟩ := exists_dualTube E.tube E.preservesOrientation fun h =>
    E.basepoint_notMem hw (DualTube.range_subset_closedTube E.tube h)
  have h1 : ∀ x, ‖S.fibration x‖ = 1 := fun x => (S.isExtended.2.1 x).1
  have h1' : ∀ x, ‖S'.fibration x‖ = 1 := fun x => (S'.isExtended.2.1 x).1
  obtain ⟨θ, u, hθ, hθ1, hθr, hθF, hu, hθu⟩ := exists_surgeredAngle E D S'.isExtended.1 h1'
    (fun x => (S'.isExtended.2.1 x).2) hP hF' hC
  obtain ⟨Z, c, hZ, hE⟩ := exists_isTwoHandle E hw
  obtain ⟨T, ⟨a₀, ha₀, h0⟩, b₀, hb₀, -⟩ := exists_triangleChoice E D hZ hE
    (fun D => holdsForGenericPath_exists_isPlusGenerator hS D)
    (fun D => holdsForGenericPath_exists_isPlusGenerator hS' D)
  -- the two maps to the circle on the surface
  have h2 : ∀ p, E.toBase (T.second.inclusion p) = T.third.inclusion p :=
    T.isTurnedPair.toBase_inclusion
  have h3 : ∀ p, T.second.inclusion p ∉ range (E.knot 0) := fun p h => T.inclusion_notMem p
    (DualTube.range_subset_closedTube _ (h2 p ▸ (E.toBase_mem_core_iff _).2 h))
  have h4 : ∀ p, D.toBase (T.first.inclusion p) = T.second.inclusion p := fun p =>
    E.toBase.injective ((T.toBase_first p).trans (h2 p).symm)
  have h5 : ∀ p, T.first.inclusion p ∉ range (D.knot 0) := fun p h => h3 p
    (h4 p ▸ (D.toBase_mem_core_iff _).2 h)
  have hv' : Continuous fun p => v (T.second.inclusion p) :=
    hv.comp_continuous T.second.isDiagram.complexStructure.isEmbedding.continuous h3
  have hu' : Continuous fun p => v (T.second.inclusion p) - u (T.first.inclusion p) :=
    hv'.sub (hu.comp_continuous T.first.isDiagram.complexStructure.isEmbedding.continuous h5)
  have hk := hasChernValue_canonicalClass S hF
  -- the map of the two-handle
  have hd := pos_of_turnedTwoHandle T.triple
  have hd' := pos_of_turnedTwoHandle' T.triple
  obtain ⟨μ, hμ, -⟩ := exists_isMap_turned T.triple
    (FloerTheory.GenericPaths.isRegular_of_mem hd T.generic₂)
    (FloerTheory.GenericPaths.isRegular_of_mem hd' T.generic₃)
    (HeegaardFloer.isClassClosed_spinGenerators hd S.canonicalClass)
  have hi : Injective μ := T.injective_of_isMap S.isExtended.1 h1 hk hu' hμ hθ hθ1 (fun p => by
      rw [hvf _ (h3 p), hθu _ (h5 p), h4, mul_assoc, ← Complex.exp_add, ← add_mul,
        ← Complex.ofReal_add, add_sub_cancel]) fun t ht =>
    subsingleton_floerLimit_of_lt_abs hθF (by omega) hθr ht (by
      rw [abs_of_nonpos (by omega)]
      omega)
  obtain ⟨y, hy⟩ := T.exists_eq_inclusion (v := fun p => -v (T.second.inclusion p))
    (s := S'.canonicalClass) S.isExtended.1 h1 hk hv'.neg hμ S'.isExtended.1 h1' (fun p => by
      rw [hvf _ (h3 p), h2, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        add_neg_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]) (fun t ht hκ =>
    subsingleton_floerLimit_of_ne_canonicalClass hB' hS' hg hF' hκ ht) a₀
  obtain rfl := eq_of_isMap_of_injective (n₀ := T.source _) (n := T.target _) T.triple hμ hi ha₀ h0
    hb₀ hy
  -- the side of the diagrams lies below the tube
  obtain ⟨V₁, hV₁, hT₁⟩ := exists_isTubeSide_turned (n₀ := T.source S.canonicalClass)
    (n := T.target S'.canonicalClass) T.triple
  rw [floerLimit_of_eq_of_isPlusGenerator ha (n' := T.source _) ha₀,
    floerLimit_of_eq_of_isPlusGenerator hb (n' := T.target _) hb₀]
  exact goesTo_of_isTubeSide hw (.inl fun n => genus_pos_of_bindingSurgery S _) hT₁ hV
    (goesTo_of_isMap (n₀ := T.source _) (n := T.target _) T.triple hE hV₁ hμ hy)

end RefinedNotions.ClosedTwist
