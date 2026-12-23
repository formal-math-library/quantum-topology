/-
The image of an element of Floer homology under a two-handle turned around, for all diagrams.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassChains
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.FibredGenus
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.OfficialClasses

/-!
# One image for all diagrams of a two-handle

The map of a two-handle turned around is defined on the Floer homology of one diagram, by the
triangles of one Heegaard triple. When its value at an element lies in one structure, the value at
the same element is the same for all diagrams and triples, because the sides of the diagrams are
joined off the tube of the knot. The coefficients are those of the field with two elements.

## Main results

* `RefinedNotions.map_eq_of_isMap`: two-handles of which one end is not the three-sphere.
* `RefinedNotions.map_eq_of_isMap_binding`: surgeries on the binding of a book.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis StatementNotions
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open GaugeAnalysis.KnotExterior FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  {Z : BasedCobordism X X₀} {c : X.carrier × unitInterval → Z.bordism.carrier}
  {h : Z.IsTwoHandle T c} {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {n₀ n₀' : FloerVertex (reversed X₀) .hat k} {n n' : FloerVertex (reversed X) .hat s}

/-- **One element has one image** under the maps of a two-handle turned around, whatever the
diagrams and the triple. -/
theorem map_eq_of_isMap (σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path)
    (σ' : TurnedTwoHandleTriple h n₀'.diagram n₀'.path n'.diagram n'.path)
    (hpos : (∀ n : FloerVertex (reversed X₀) .hat k, 0 < n.diagram.genus) ∨
      ∀ t, ∀ n : FloerVertex (reversed X) .hat t, 0 < n.diagram.genus) {μ μ'}
    (hμ : σ.IsMap (n₀.diagram.spinGenerators k) univ μ)
    (hμ' : σ'.IsMap (n₀'.diagram.spinGenerators k) univ μ') {x₀ : n₀.floerGroup}
    {x₀' : n₀'.floerGroup} (h₀ : FloerLimit.of n₀ x₀ = FloerLimit.of n₀' x₀') {x : n.floerGroup}
    {x' : n'.floerGroup} (hx : FloerLimit.of n x = FloerLimit.of n' x')
    (e : μ x₀ = (homologyFunctor (ZMod 2)).map (inclusion n) x) :
    μ' x₀' = (homologyFunctor (ZMod 2)).map (inclusion n') x' := by
  obtain ⟨E, hE⟩ := exists_dualTube_of_isTwoHandle h
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction T
  let U : BasedSide X := ⟨n.side.carrier, n.side.exists_isSplittingSet, n.side.mem_frontier⟩
  let V : BasedSide X := ⟨n'.side.carrier, n'.side.exists_isSplittingSet, n'.side.mem_frontier⟩
  have hU : n.side = turnedSide U := rfl
  have hV : n'.side = turnedSide V := rfl
  have hG := goesTo_of_isMap σ hE hU hμ e
  refine map_eq_of_goesTo σ' hE hV hμ' (h₀ ▸ hx ▸ hG.of_eqvGen (f := fun x => -q x)
    (fun x hx => (hq0 x hx).mono fun y hy => (congrArg (-·) hy).trans (neg_sub _ _)) h.2.1 hpos
      (eqvGen_isTubeStep σ σ' hq hq0 hqT ?_ ?_) (isBelow_turned σ hU hq hq0 hqT)
        (isBelow_turned σ' hV hq hq0 hqT))
  · exact (compl_compl _).symm.trans (congrArg compl (compl_side n))
  · exact (compl_compl _).symm.trans (congrArg compl (compl_side n'))

/-- **One element has one image** under the maps of the surgery on a binding, turned around. -/
theorem map_eq_of_isMap_binding {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}
    {S : BindingSurgery X K π} {k : (reversed S.result).SpinClass}
    {n₀ n₀' : FloerVertex (reversed S.result) .hat k}
    (σ : TurnedTwoHandleTriple S.isTwoHandle n₀.diagram n₀.path n.diagram n.path)
    (σ' : TurnedTwoHandleTriple S.isTwoHandle n₀'.diagram n₀'.path n'.diagram n'.path) {μ μ'}
    (hμ : σ.IsMap (n₀.diagram.spinGenerators k) univ μ)
    (hμ' : σ'.IsMap (n₀'.diagram.spinGenerators k) univ μ') {x₀ : n₀.floerGroup}
    {x₀' : n₀'.floerGroup} (h₀ : FloerLimit.of n₀ x₀ = FloerLimit.of n₀' x₀') {x : n.floerGroup}
    {x' : n'.floerGroup} (hx : FloerLimit.of n x = FloerLimit.of n' x')
    (e : μ x₀ = (homologyFunctor (ZMod 2)).map (inclusion n) x) :
    μ' x₀' = (homologyFunctor (ZMod 2)).map (inclusion n') x' :=
  map_eq_of_isMap σ σ' (.inl fun n => genus_pos_of_bindingSurgery S n.diagram) hμ hμ' h₀ hx e

end RefinedNotions

end
