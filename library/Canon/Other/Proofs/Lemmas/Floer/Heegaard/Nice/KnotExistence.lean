import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Existence
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.ReadFromFlow
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Realised
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Existence

/-!
# A nice diagram of a knot

A smoothly embedded knot is carried by a gradient-like flow whose middle surface gives a diagram
with one base point of each kind. The fingers and slides of the algorithm keep it read from such
a flow, so at the end the diagram is nice and still compatible with the knot.

## Main results

* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_isNice_isCompatibleWithKnot`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

open CurveSystem

/-- A smoothly embedded knot has a compatible nice diagram with one base point of each kind. -/
theorem exists_isNice_isCompatibleWithKnot (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] {K : Circle → M.carrier}
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) :
    ∃ (H : PointedHeegaardDiagram) (z : Fin H.numBasepoints → H.surface),
      H.DefinesManifold M.carrier ∧ H.IsCompatibleWithKnot z M K ∧
      (H.curves.addBases z).IsNice H.orientation := by
  obtain ⟨G₀, hG₀⟩ := exists_heegaardFlow_carriesKnot M hK
  obtain ⟨G, m, B, B', hG, ht⟩ := HeegaardFlow.exists_isTransverse_cores_carriesKnot hG₀
  let e : Fin (G.zeros 1).card ≃ G.zeros 1 := (G.zeros 1).equivFin.symm
  let e' : Fin (G.zeros 1).card ≃ G.reverse.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans ((congrArg Finset.card
      (G.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega))).trans m.card_zeros_two))).symm
  let D := B.diagram B' e e' (fun i j => ht _ _) (m.upperFoot K)
    (fun i => m.notMem_comingFrom_of_eq_foot hG (Or.inl rfl) (e i).2)
    (fun j => m.notMem_reverse_comingFrom_of_eq_foot hG (Or.inl rfl) (e' j).2)
  let z : Fin D.numBasepoints → D.surface := fun _ => m.lowerFoot K
  have hD : IsReadFromKnotFlow D.orientation M K D.curves.alpha D.curves.beta (m.upperFoot K)
      (m.lowerFoot K) :=
    ⟨G, m, Diffeomorph.refl (𝓡 2) m.surface.carrier ∞, e, e'.trans (Equiv.subtypeEquivRight
      fun x => by
        rw [show G.reverse.zeros 1 = G.zeros 2 from
          G.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega)]), hG,
      isOrientationPreserving_id m.surface.orientation,
      fun i => (HeegaardFlow.MiddleSurface.SaddleBands.diagram_alpha i).trans (image_id _).symm,
      fun j => (HeegaardFlow.MiddleSurface.SaddleBands.diagram_beta j).trans (image_id _).symm,
      rfl, rfl⟩
  obtain ⟨c, ⟨hz, ⟨H', hc⟩, hr⟩, hn⟩ := D.exists_isNice_of_closed z
    (fun c => (∀ i, z i ∈ c.complement) ∧ (∃ H', D.IsCurveChange c H') ∧
      ∀ i, IsReadFromKnotFlow D.orientation M K c.alpha c.beta (c.base i) (z i))
    (fun c hc => ⟨hc.1, hc.2.1⟩)
    (fun c ⟨hz, ⟨H', hc⟩, hr⟩ χ => by
      obtain ⟨d, H'', f, hz', hd, -, hf, hiso, hb⟩ :=
        exists_fingerMove_addBases hz hc χ
      refine ⟨d, ⟨hz', ⟨H'', hd⟩, fun i => ?_⟩, hf⟩
      rw [show d.alpha = c.alpha from hf.alpha_eq, funext hb]
      have hbase : d.base = c.base := funext fun k => by
        have := congrFun hf.base_eq (Fin.castAdd _ k)
        simpa [addBases, CurveSystem.base_triple] using this
      rw [hbase]
      exact (hr i).image_beta hiso
        (by simpa [addBases, CurveSystem.base_triple] using χ.base_notMem (Fin.castAdd _ i))
        (fun h => χ.base_notMem (Fin.natAdd _ i) (by
          show Fin.append c.base z _ ∈ _
          rwa [Fin.append_right])))
    (fun c ⟨hz, ⟨H', hc⟩, hr⟩ site => by
      obtain ⟨d, H'', hz', hd, -, -, he, ha, hbase, hb⟩ :=
        exists_slideMove_addBases (M := M.carrier) hz hc site
      refine ⟨d, ⟨hz', ⟨H'', hd⟩, fun i => ?_⟩, he⟩
      rw [ha, hb, hbase]
      obtain ⟨-, -, -, hβd, -⟩ := hc
      exact (hr i).slide (c := c.addBases z) hβd site
        ⟨Fin.castAdd _ i, Fin.append_left _ _ i⟩ ⟨Fin.natAdd _ i, Fin.append_right _ _ i⟩)
    ⟨fun i => by
      rintro (h | h) <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
      · exact m.notMem_comingFrom_of_eq_foot hG (Or.inr rfl) (e j).2 ((B.range_core (e j)).le hj)
      · exact m.notMem_reverse_comingFrom_of_eq_foot hG (Or.inr rfl) (e' j).2
          ((B'.range_core (e' j)).le hj), ⟨D, D.isCurveChange_self⟩, fun i => hD⟩
  obtain ⟨hα, hβ, hαd, hβd, htr, hw, hwα, hwβ, rfl⟩ := hc
  let P : PointedHeegaardDiagram := { D with
      curves := c
      alpha_circle := hα
      beta_circle := hβ
      alpha_disjoint := hαd
      beta_disjoint := hβd
      isTransverse := htr
      base_mem_complement := hw
      existsUnique_base_alpha := hwα
      existsUnique_base_beta := hwβ }
  exact ⟨P, z, definesManifold_of_isReadFromKnotFlow (P := P) (hr ⟨0, D.numBasepoints_pos⟩),
      isCompatibleWithKnot_of_isReadFromKnotFlow (P := P) rfl hK hr, hn⟩

end Canon.Floer.Heegaard.PointedHeegaardDiagram

end
