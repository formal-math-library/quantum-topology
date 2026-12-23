/-
Elements up to sign that a surgery carries to each other, along chains of sides.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.KeptElements
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.CarriedReadings

/-!
# Elements up to sign after surgery

A based manifold and its surgery on a knot have common sides off the tube of the knot.  Natural maps
from the pairs of handlebodies of the surgered manifold to those of the manifold carry the readings
of an element of Floer homology over the integers to those of another one, up to sign, at all sides
that are joined off the tube, when they do so at one of them.

## Main results

* `RefinedNotions.SignedNaturality.point_eq_of_areJoined`: sides with maps that agree along steps.
* `RefinedNotions.SignedNaturality.point_eq_of_eqvGen`: chains of steps off the tube.
-/

noncomputable section

open CategoryTheory Canon FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface StatementNotions
open FurtherProofs.ContactClass hiding integralGroup
open GaugeAnalysis.KnotExterior
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology

namespace RefinedNotions.SignedNaturality

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass} {E : DualTube X X₀ T}
  {M : ModelTheory signedPairs SignedGroup.{0}}
  {Rel : ∀ ⦃F : BasedSurface⦄, SignedPair F → SignedPair F → Prop}
  {hk : ∀ n : FloerVertex (reversed X₀) .hat k, (n.diagram.spinGenerators k).Nonempty}
  {hs : ∀ n : FloerVertex (reversed X) .hat s, (n.diagram.spinGenerators s).Nonempty}
  {i₀ j₀ : Σ n : FloerVertex (reversed X₀) .hat k, VertexReading n}
  {i j : Σ n : FloerVertex (reversed X) .hat s, VertexReading n}
  {gU : Diffeo i₀.2.surface i.2.surface} {gV : Diffeo j₀.2.surface j.2.surface}

/-- **A side of both manifolds**, with a relation of the pairs with trivial signs. -/
theorem isCarriedSide_pairSteps (h : IsCarriedSide (vertexSteps (pairReading .hat k) hk)
      (vertexSteps (pairReading .hat s) hs) E.toBase (@IsUpperExchange) gU)
    (hR : Rel (.ofBodyPair (BodyPair.move gU i₀.2.pair)) (.ofBodyPair i.2.pair)) :
    IsCarriedSide (i₀ := i₀) (i := i) (pairSteps M hk) (pairSteps M hs) E.toBase Rel gU :=
  ⟨h.carrier_eq, h.incl_apply, (congrArg (fun P => Rel P (.ofBodyPair i.2.pair))
    (SignedPair.move_ofBodyPair gU i₀.2.pair)).mpr hR⟩

variable {N : BendHoms M.toBendTheory Rel} {G₀ : PlainReading k M} {G : PlainReading s M}
  {o₀ : i₀.1.diagram.Orientations} {o₀' : j₀.1.diagram.Orientations}
  {o : i.1.diagram.Orientations} {o' : j.1.diagram.Orientations} {ho₀ : IsAbsoluteFor k o₀}
  {ho₀' : IsAbsoluteFor k o₀'} {ho : IsAbsoluteFor s o} {ho' : IsAbsoluteFor s o'}
  {x₀ : integralGroup i₀.1 o₀} {y₀ : integralGroup j₀.1 o₀'} {x : integralGroup i.1 o}
  {y : integralGroup j.1 o'}

/-- **Sides with maps that agree along steps** carry the same elements to each other. -/
theorem point_eq_of_areJoined (hG₀ : G₀.IsNatural) (hG : G.IsNatural)
    {hU : IsCarriedSide (i₀ := i₀) (i := i) (pairSteps M hk) (pairSteps M hs) E.toBase Rel gU}
    {hV : IsCarriedSide (i₀ := j₀) (i := j) (pairSteps M hk) (pairSteps M hs) E.toBase Rel gV}
    (hj : hU.AreJoined hV N) (h₀ : SignedFloerLimit.of i₀.1 o₀ x₀ = SignedFloerLimit.of j₀.1 o₀' y₀)
    (h : SignedFloerLimit.of i.1 o x = SignedFloerLimit.of j.1 o' y)
    (e : G₀.point ho₀ (P := .ofBodyPair i₀.2.pair) ⟨i₀.2.isDiagramPair, rfl⟩ x₀ ≫ hU.hom N =
      G.point ho (P := .ofBodyPair i.2.pair) ⟨i.2.isDiagramPair, rfl⟩ x) :
    G₀.point ho₀' (P := .ofBodyPair j₀.2.pair) ⟨j₀.2.isDiagramPair, rfl⟩ y₀ ≫ hV.hom N =
      G.point ho' (P := .ofBodyPair j.2.pair) ⟨j.2.isDiagramPair, rfl⟩ y := by
  obtain ⟨b, c, hb, hc, e'⟩ := hj
  rw [← hG₀ hb ho₀ ho₀' h₀, ← hG hc ho ho' h, ← e]
  exact (Category.assoc _ _ _).trans ((congrArg (G₀.point ho₀ (P := .ofBodyPair i₀.2.pair)
    ⟨i₀.2.isDiagramPair, rfl⟩ x₀ ≫ ·) e').trans (Category.assoc _ _ _).symm)

/-- **Chains of steps off the tube** carry the same elements to each other at both ends. -/
theorem point_eq_of_eqvGen {f : X.carrier → ℝ}
    (hf : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hw : X.basepoint ∉ T.closedTube)
    (hpos : (∀ n : FloerVertex (reversed X₀) .hat k, 0 < n.diagram.genus) ∨
      ∀ n : FloerVertex (reversed X) .hat s, 0 < n.diagram.genus)
    (hR : ∀ {W : BasedSide X} {i₀ : Σ n : FloerVertex (reversed X₀) .hat k, VertexReading n}
      {i : Σ n : FloerVertex (reversed X) .hat s, VertexReading n}
      {g : Diffeo i₀.2.surface i.2.surface}, W.IsBelow f T.closedTube →
        i.1.side = turnedSide W → IsCarriedSide (i₀ := i₀) (i := i)
          (vertexSteps (pairReading .hat k) hk) (vertexSteps (pairReading .hat s) hs) E.toBase
            (@IsUpperExchange) g →
      Rel (.ofBodyPair (BodyPair.move g i₀.2.pair)) (.ofBodyPair i.2.pair))
    {U V : BasedSide X} (hUV : Relation.EqvGen (IsTubeStep f T) U V)
    (hi : i.1.side = turnedSide U) (hj : j.1.side = turnedSide V) (hG₀ : G₀.IsNatural)
    (hG : G.IsNatural)
    {hU : IsCarriedSide (i₀ := i₀) (i := i) (pairSteps M hk) (pairSteps M hs) E.toBase Rel gU}
    {hV : IsCarriedSide (i₀ := j₀) (i := j) (pairSteps M hk) (pairSteps M hs) E.toBase Rel gV}
    (h₀ : SignedFloerLimit.of i₀.1 o₀ x₀ = SignedFloerLimit.of j₀.1 o₀' y₀)
    (h : SignedFloerLimit.of i.1 o x = SignedFloerLimit.of j.1 o' y)
    (e : G₀.point ho₀ (P := .ofBodyPair i₀.2.pair) ⟨i₀.2.isDiagramPair, rfl⟩ x₀ ≫ hU.hom N =
      G.point ho (P := .ofBodyPair i.2.pair) ⟨i.2.isDiagramPair, rfl⟩ x) :
    G₀.point ho₀' (P := .ofBodyPair j₀.2.pair) ⟨j₀.2.isDiagramPair, rfl⟩ y₀ ≫ hV.hom N =
      G.point ho' (P := .ofBodyPair j.2.pair) ⟨j.2.isDiagramPair, rfl⟩ y := by
  refine point_eq_of_areJoined hG₀ hG (areJoined_of_eqvGen (R₀ := pairSteps M hk)
    (R := pairSteps M hs) (i₀ := i₀) (j₀ := j₀) (i := i) (j := j) (N := N) E
    (hpos.imp
      (fun h => isStrong_pairSteps M hk ⟨h, fun {n _ _ _} => IsSurfaceMap.areHomotopic (h n)⟩)
      fun h => isStrong_pairSteps M hs ⟨h, fun {n _ _ _} => IsSurfaceMap.areHomotopic (h n)⟩)
    (fun W hW => ?_) hUV hi hj hU hV) h₀ h e
  obtain ⟨k₀, k, g, hk, hg⟩ := exists_isCarriedSide_vertexOver (hne₀ := hk) (hne := hs) E hf hw
    (pairReading .hat _) (pairReading .hat _) hpos hW
  exact ⟨k₀, k, g, hk, isCarriedSide_pairSteps hg (hR hW hk hg)⟩

end RefinedNotions.SignedNaturality

end
