/-
Elements of the Floer homology of a manifold, read in pairs of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.HomologyFunctor
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.CarriedChains
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatModel
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.LimitMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelReading

/-!
# Elements of Floer homology, read in pairs of handlebodies

An element of the Floer homology of a based manifold has a value in the homology of the complex of a
pair of handlebodies, at each side with these handlebodies. The value does not depend on the diagram
of the side.

## Main definitions

* `RefinedNotions.IsClassReading`: the value of an element at a side.

## Main results

* `RefinedNotions.IsClassReading.unique`: the value depends on the side and the pair alone.
-/

noncomputable section

open CategoryTheory Set Function Canon FloerAnalysis HeegaardFloer StatementNotions
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Polynomial

namespace RefinedNotions

variable {Y : BasedThreeManifold} {s : Y.SpinClass} {F : BasedSurface} {P : BodyPair F}
  {n n' : FloerVertex Y .hat s}

/-- The homology of the complex of a pair of handlebodies. -/
abbrev pairHomology (P : BodyPair F) : ModuleCat.{0} (ZMod 2)[X] :=
  (homologyFunctor (ZMod 2)).obj ((pairModel .hat).toBendTheory.obj P)

/-- The map of Floer groups of a morphism of complexes. -/
def groupMap (b : vertexComplex n ⟶ vertexComplex n') : n.floerGroup ⟶ n'.floerGroup :=
  (homologyFunctor (ZMod 2)).map b

/-- The Floer group of a vertex, read in the pair of its diagram. -/
def readGroup {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (h : IsDiagramPair s n.diagram d P) :
    n.floerGroup ⟶ pairHomology P :=
  (homologyFunctor (ZMod 2)).map ((pairReading .hat s).homAll h)

/-- The element of the Floer homology of `Y` is read as `z` in the pair `P` at the side `V`, the
boundary of which is `F`, included by `i`. -/
def IsClassReading (V : BasedSide Y) (i : C(F, Y.carrier)) (P : BodyPair F)
    (a : FloerLimit Y .hat s) (z : pairHomology P) : Prop :=
  ∃ (n : FloerVertex Y .hat s) (d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)
    (h : IsDiagramPair s n.diagram d P) (x : n.floerGroup), n.side = V ∧
      (∀ y, i (d y) = n.diagram.inclusion y) ∧ FloerLimit.of n x = a ∧ readGroup h x = z

/-- Naturality maps do not change the element of the direct limit. -/
theorem IsNaturalityIso.floerLimit_of_apply {b : vertexComplex n ≅ vertexComplex n'}
    (h : IsNaturalityIso n n' b) (x : n.floerGroup) :
    FloerLimit.of n' (groupMap b.hom x) = FloerLimit.of n x := by
  obtain ⟨φ, hφ, hc, e⟩ := h
  have h0 : IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ :=
    hφ
  obtain ⟨m, hm⟩ : ∃ m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup, InducesOnHomology φ m :=
    exists_inducesOnHomology h0.2 h0.1
  have e' : groupMap b.hom = ModuleCat.ofHom m :=
    (congrArg groupMap e).trans (homologyFunctor_map_of_inducesOnHomology hm hφ)
  exact (congrArg (fun g => FloerLimit.of n' (g x)) e').trans
    (RefinedNotions.floerLimit_of_apply hc hm x)

/-- The readings of vertices over one side. -/
theorem readGroup_groupMap {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {h : IsDiagramPair s n.diagram d P}
    {h' : IsDiagramPair s n'.diagram d' P} {b : vertexComplex n ⟶ vertexComplex n'}
    (e : b ≫ (pairReading .hat s).homAll h' = (pairReading .hat s).homAll h) (x : n.floerGroup) :
    readGroup h' (groupMap b x) = readGroup h x := by
  rw [readGroup, readGroup, ← e, Functor.map_comp]
  rfl

variable {V : BasedSide Y} {i : C(F, Y.carrier)} {a : FloerLimit Y .hat s} {z z' : pairHomology P}

/-- **The reading of an element** is unique. -/
theorem IsClassReading.unique (h : IsClassReading V i P a z) (h' : IsClassReading V i P a z') :
    z = z' := by
  obtain ⟨n, d, h, x, hn, hd, hx, rfl⟩ := h
  obtain ⟨n', d', h', x', hn', hd', hx', rfl⟩ := h'
  have e : ∀ y, n.diagram.inclusion (d.symm y) = i y := fun y => by
    rw [← hd]
    exact congrArg i (d.apply_symm_apply y)
  have e' : ∀ y, n'.diagram.inclusion (d'.symm y) = i y := fun y => by
    rw [← hd']
    exact congrArg i (d'.apply_symm_apply y)
  obtain ⟨b, hb, hb'⟩ := exists_isNaturalityIso_homAll (pairReading .hat s) h h'
    (funext fun y => (e' y).trans (e y).symm) (lowerBody_eq_of_side_eq (hn.trans hn'.symm))
  have hbx : groupMap b.hom x = x' :=
    (bijective_floerLimit_of n').1 ((hb.floerLimit_of_apply x).trans (hx.trans hx'.symm))
  rw [← hbx, readGroup_groupMap hb']

/-- The element zero is read as zero. -/
theorem IsClassReading.eq_zero (h : IsClassReading V i P a z) (ha : a = 0) : z = 0 := by
  obtain ⟨n, d, h, x, -, -, hx, rfl⟩ := h
  have h0 : x = 0 := (bijective_floerLimit_of n).1 ((hx.trans ha).trans (map_zero _).symm)
  rw [h0, map_zero]

/-- The map of an exchange of the second handlebody. -/
def exchangeMap {P Q : BodyPair F} (h : IsUpperExchange P Q) : pairHomology P ⟶ pairHomology Q :=
  (homologyFunctor (ZMod 2)).map (hatHoms.hom h)

end RefinedNotions

end
