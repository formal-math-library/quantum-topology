/-
The two tangle diagrams into which a circle cuts a link diagram.
-/
import Canon.Lemmas.CombinatorialMap.FourPointCut
import Canon.Lemmas.Diagram.ConnectSumCircles
import Canon.Lemmas.Tangle.FlowPlanar

/-!
# The two tangle diagrams into which a circle cuts a link diagram

A circle crosses a link diagram in four arcs.  If the diagram cut along the circle has genus zero,
each side of the circle is a tangle diagram with four ends.

## Main result

* `Links5.DiagramMutation.exists_tangle`: the tangle diagram on one side of the circle.
-/

namespace Links5.DiagramMutation

open Equiv CombinatorialMapB CircleArcs
open TangleB (RawPD)

variable {D : Diagram.PD} (K : CircleArcs D.rotPerm D.edgePerm 4)

/-- **The tangle diagram on one side of a circle.**  Its crossings are those on the side `b`, and
its ends are the points of the circle, numbered by `m` in the order in which they follow each other
on this side. -/
theorem exists_tangle {inside : D.Crossing → Bool} (hK : ∀ d, K.inside d = inside d.1)
    (h : IsGenusZero (cutRot D.rotPerm 4) (K.cutPerm D.edgePerm_edgePerm)) (b : Bool)
    (m : Fin 2 ⊕ Fin 2 ≃ Fin 4) (hm : ∀ p, m ((TangleB.PD.boundaryEquiv 2 2).symm
      ((finRotate (2 + 2)).symm (TangleB.PD.boundaryEquiv 2 2 p))) = (endTurn 4 (b, m p)).2)
    (l : ℕ) :
    ∃ (T : TangleB.PD 2 2) (c : T.Crossing ≃ {c : D.Crossing // inside c = b}), T.loops = l ∧
      (∀ x, T.oddOver x = D.oddOver (c x)) ∧
      (∀ x y : T.Crossing × ZMod 4, T.edge (.inl x) = .inl y →
        D.edge (↑(c x.1), x.2) = (↑(c y.1), y.2)) ∧
      ∀ p, ∃ x : T.Crossing × ZMod 4, T.edge (.inr p) = .inl x ∧
        K.ends (b, m p) = (↑(c x.1), x.2) := by
  have hne : ∀ d, D.edgePerm d ≠ d := D.edge_ne
  let c := (Fintype.equivFin {c : D.Crossing // inside c = b}).symm
  set n := Fintype.card {c : D.Crossing // inside c = b}
  let X := D.Dart ⊕ Bool × Fin 4
  -- the darts of the tangle diagram as darts of the cut diagram
  let f : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → X :=
    Sum.map (fun x => ((c x.1 : D.Crossing), x.2)) fun p => (b, m p)
  have hf : Function.Injective f := by
    refine Function.Injective.sumMap (fun x y h => ?_) fun p q h => ?_
    · exact Prod.ext (c.injective (Subtype.ext (Prod.mk.inj h).1)) (Prod.mk.inj h).2
    · exact m.injective (congrArg Prod.snd h)
  have hside : ∀ x, K.side (f x) = b := by
    rintro (x | p)
    · exact (hK _).trans (c x.1).2
    · rfl
  have hsurj : ∀ x, K.side x = b → ∃ y, f y = x := by
    rintro (⟨c', i⟩ | ⟨b', k⟩) hx
    · refine ⟨.inl (c.symm ⟨c', (hK _).symm.trans hx⟩, i), ?_⟩
      simp [f]
    · obtain rfl : b' = b := hx
      exact ⟨.inr (m.symm k), by simp [f]⟩
  have hcut : ∀ x, ∃ y, f y = K.cutPerm D.edgePerm_edgePerm (f x) := fun x =>
    hsurj _ ((K.side_cutPerm D.edgePerm_edgePerm _).trans (hside x))
  choose e he using hcut
  let R : RawPD 2 2 :=
    { numCrossings := n
      edge := e
      edge_edge := fun x => hf (by rw [he, he, K.cutPerm_cutPerm])
      edge_ne := fun x hx => K.cutPerm_ne D.edgePerm_edgePerm hne (f x) (by rw [← he, hx])
      oddOver := fun x => D.oddOver (c x)
      loops := l }
  have hR : R.IsPlanar := by
    rw [RawPD.isPlanar_iff_euler, ← isGenusZero_iff_euler _ _ R.edge_edge R.edge_ne]
    refine h.of_injective (K.cutPerm_cutPerm D.edgePerm_edgePerm)
      (K.cutPerm_ne D.edgePerm_edgePerm hne) R.edge_edge R.edge_ne f hf ?_ he
    rintro (x | p)
    · rw [RawPD.rotPerm_apply_inl]
      rfl
    · rw [RawPD.rotPerm_apply_inr]
      exact congrArg Sum.inr (Prod.ext rfl (hm p))
  refine ⟨R.toPD hR, c, rfl, fun _ => rfl, fun x y hxy => ?_, fun p => ?_⟩
  · have h1 : f (.inl y) = K.cutMap (f (.inl x)) := (congrArg f hxy).symm.trans (he _)
    by_cases hd : ∃ q, K.ends q = (↑(c x.1), x.2)
    · obtain ⟨q, hq⟩ := hd
      exact absurd ((h1.trans (congrArg (fun d => K.cutMap (.inl d)) hq.symm)).trans
        (K.cutMap_ends q)) Sum.inl_ne_inr
    · exact (Sum.inl_injective (h1.trans (K.cutMap_of_ne fun q hq => hd ⟨q, hq⟩))).symm
  · have h1 : f (e (.inr p)) = .inl (K.ends (b, m p)) := he _
    rcases hp : e (.inr p) with x | q
    · exact ⟨x, hp, Sum.inl_injective (h1.symm.trans (congrArg f hp))⟩
    · exact absurd ((congrArg f hp).symm.trans h1) Sum.inr_ne_inl

end Links5.DiagramMutation
