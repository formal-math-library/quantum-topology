import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.DefinesManifold
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.TransverseCores

/-!
# A middle surface with transverse systems

A connected closed manifold has a flow whose middle surface splits it into handlebodies and
carries two transverse maximal cut systems bounding disc systems on the two sides.

## Main results

* `exists_middleSurface_transverse_systems`.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon

open Floer.Heegaard

/-- A connected manifold has a middle surface with the two sides of a splitting and transverse
systems bounding discs in them. -/
theorem exists_middleSurface_transverse_systems (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] :
    ∃ (F : HeegaardFlow M) (m : F.MiddleSurface) (g : ℕ) (a b : CutVertex g m.surface.carrier),
      (∀ i j, (a.curve i).IsTransverse (b.curve j)) ∧
      IsHeegaardSplitting g (m.sideBelow 0) (m.reverse.sideBelow 0) ∧
      (range fun p => m.collar (p, (0 : ℝ))) = m.sideBelow 0 ∩ m.reverse.sideBelow 0 ∧
      m.reverse.sideBelow 0 = F.highGraph ∪ m.collar '' (univ ×ˢ Ici 0) ∧
      BoundsDiscSystem (m.sideBelow 0) (m.sideBelow 0 ∩ m.reverse.sideBelow 0)
        (fun i => (fun p => m.collar (p, 0)) '' (a.curve i).range) ∧
      BoundsDiscSystem (m.reverse.sideBelow 0) (m.sideBelow 0 ∩ m.reverse.sideBelow 0)
        fun i => (fun p => m.collar (p, 0)) '' (b.curve i).range := by
  classical
  obtain ⟨F₀⟩ := exists_heegaardFlow M
  obtain ⟨m₀⟩ := F₀.nonempty_middleSurface
  obtain ⟨F, m, B, B', ht⟩ : ∃ (F : HeegaardFlow M) (m : F.MiddleSurface) (B : m.SaddleBands)
      (B' : m.reverse.SaddleBands), ∀ q q', (B.core q).IsTransverse (B'.core q') := by
    obtain ⟨Φ, hΦ, hΦ', h0, -, B, B', ht⟩ :=
      m₀.exists_isotopy_isTransverse_cores finite_empty (fun _ h => h.elim)
    exact ⟨_, _, B, B', ht⟩
  have := m.connectedSpace
  let e : Fin (F.zeros 1).card ≃ F.zeros 1 := (F.zeros 1).equivFin.symm
  let e' : Fin (F.zeros 1).card ≃ F.reverse.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans ((congrArg Finset.card
      (F.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega))).trans m.card_zeros_two))).symm
  have hs : IsHeegaardSplitting (F.zeros 1).card (m.sideBelow 0) (m.reverse.sideBelow 0) := by
    have h := m.isHeegaardSplitting 0
    rwa [neg_zero] at h
  have hmid : m.sideBelow 0 ∩ m.reverse.sideBelow 0 = m.collar '' (univ ×ˢ {0}) := by
    have h := m.sideBelow_inter_reverse 0
    rwa [neg_zero] at h
  let b : CutVertex (F.zeros 1).card m.surface.carrier := B'.cutVertex e'
  refine ⟨F, m, _, B.cutVertex e, b, fun i j => ht _ _, hs, ?_, ?_, ?_, ?_⟩
  · rw [hmid, prod_singleton, image_image, image_univ]
  · rw [← m.reverse_sideBelow, neg_zero]
  · have hc : ∀ i, ((B.cutVertex e).curve i).range = m.comingFrom (e i).1 := fun i =>
      B.range_core (e i)
    simpa only [hc] using m.boundsDiscSystem_sideBelow e
  · have hc : ∀ i, (b.curve i).range = m.reverse.comingFrom (e' i).1 := fun i =>
      B'.range_core (e' i)
    simpa only [hc] using m.boundsDiscSystem_sideBelow_reverse e'

end Canon

end
