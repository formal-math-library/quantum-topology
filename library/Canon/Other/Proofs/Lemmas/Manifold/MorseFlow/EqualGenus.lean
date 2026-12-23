import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ReversedRegluing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarSeparation

/-!
# A flow has as many saddles of index two as of index one

If cut systems with the same number of curves are carried to each other by bijective continuous
maps, one more curve of the upper system would be a curve in the planar part of the lower system
which does not separate it.

## Main results

* `HeegaardFlow.MiddleSurface.card_zeros_two_eq`: the two numbers of saddles agree.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- If cut systems are carried to each other, there are no more saddles of index two than of
index one. -/
theorem card_zeros_two_le
    (hT : ∀ (n : ℕ) (x y : Fin n → SimpleClosedCurve (𝓡 2) m.surface.carrier),
      IsCutSystem x → IsCutSystem y → ∃ T : m.surface.carrier → m.surface.carrier,
        Continuous T ∧ Bijective T ∧ ∀ i, T '' (y i).range = (x i).range) :
    (H.zeros 2).card ≤ (H.zeros 1).card := by
  by_contra hlt
  set a := (H.zeros 1).card
  obtain ⟨B⟩ := m.nonempty_saddleBands
  obtain ⟨B'⟩ := m.reverse.nonempty_saddleBands
  have hcard : a + 1 ≤ Fintype.card (H.reverse.zeros 1) := by
    rw [Fintype.card_coe, show H.reverse.zeros 1 = H.zeros 2 from
      H.toLinearZeroFlow.reverse_zeros (by norm_num)]
    omega
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (a + 1)) (β := H.reverse.zeros 1) (by rwa [Fintype.card_fin])
  let e : Fin a ≃ H.zeros 1 := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let x : Fin a → SimpleClosedCurve (𝓡 2) m.surface.carrier := fun i => B.core (e i)
  let y : Fin (a + 1) → SimpleClosedCurve (𝓡 2) m.surface.carrier := fun i => B'.core (e' i)
  have hy : IsCutSystem y := B'.isCutSystem_core e' e'.injective
  obtain ⟨T, hTc, hTb, hTy⟩ := hT a x (fun i => y i.castSucc) (B.isCutSystem_core e e.injective)
    (B'.isCutSystem_core (fun i => e' i.castSucc) (e'.injective.comp (Fin.castSucc_injective _)))
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (H.card_zeros_zero.symm ▸ Nat.one_pos)
  obtain ⟨g, hg, hfin⟩ := m.exists_isEmbedding_sphere hp
  obtain ⟨f, hf, hfi, hfr⟩ := (y (Fin.last a)).exists_circleMap
  -- The images of the first curves are the lower cores.
  have hx : T '' ⋃ i : Fin a, (y i.castSucc).range = (m.comingFrom p)ᶜ := by
    simp only [image_iUnion, hTy]
    rw [← B.compl_iUnion_core hp, compl_compl]
    exact iUnion_congr_of_surjective e e.surjective fun i => rfl
  have hmem : ∀ z, T (f z) ∈ m.comingFrom p := fun z => by
    by_contra h
    obtain ⟨w, hw, hwz⟩ := (hx.ge h : T (f z) ∈ T '' ⋃ i : Fin a, (y i.castSucc).range)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    exact disjoint_left.1 (hy.1 (Fin.castSucc_lt_last i).ne) (hTb.1 hwz ▸ hi)
      (hfr ▸ mem_range_self z)
  refine not_isConnected_compl_range_of_planar hg hfin
    (f := fun z => (⟨T (f z), hmem z⟩ : m.comingFrom p)) ((hTc.comp hf).subtype_mk _)
    (fun z z' h => hfi (hTb.1 (congrArg Subtype.val h))) ?_
  have himg : Subtype.val '' (range fun z => (⟨T (f z), hmem z⟩ : m.comingFrom p))ᶜ =
      T '' (⋃ i, (y i).range)ᶜ := by
    rw [image_compl_eq hTb, image_iUnion, compl_iUnion]
    ext w
    simp only [mem_image, mem_compl_iff, mem_iInter, Fin.forall_fin_succ', ← hfr]
    constructor
    · rintro ⟨⟨w, hw⟩, hne, rfl⟩
      refine ⟨fun i hi => ?_, ?_⟩
      · obtain ⟨v, hv, rfl⟩ := hi
        exact (hx.le ⟨v, mem_iUnion_of_mem i hv, rfl⟩) hw
      · rintro ⟨v, ⟨z, rfl⟩, rfl⟩
        exact hne ⟨z, rfl⟩
    · rintro ⟨h1, h2⟩
      have hw : w ∈ m.comingFrom p := by
        by_contra h
        obtain ⟨v, hv, rfl⟩ := (hx.ge h : w ∈ T '' ⋃ i : Fin a, (y i.castSucc).range)
        obtain ⟨i, hi⟩ := mem_iUnion.1 hv
        exact h1 i ⟨v, hi, rfl⟩
      exact ⟨⟨w, hw⟩, fun ⟨z, hz⟩ => h2 ⟨f z, ⟨z, rfl⟩, congrArg Subtype.val hz⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · exact (himg ▸ (hy.2.nonempty.image T) :
      (Subtype.val '' (range fun z => (⟨T (f z), hmem z⟩ : m.comingFrom p))ᶜ).Nonempty).of_image
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
    exact hy.2.isPreconnected.image T hTc.continuousOn

/-- If cut systems are carried to each other, there are as many saddles of index two as of index
one. -/
theorem card_zeros_two_eq
    (hT : ∀ (n : ℕ) (x y : Fin n → SimpleClosedCurve (𝓡 2) m.surface.carrier),
      IsCutSystem x → IsCutSystem y → ∃ T : m.surface.carrier → m.surface.carrier,
        Continuous T ∧ Bijective T ∧ ∀ i, T '' (y i).range = (x i).range) :
    (H.zeros 2).card = (H.zeros 1).card := by
  refine le_antisymm (m.card_zeros_two_le hT) ?_
  have h := m.reverse.card_zeros_two_le hT
  rwa [show H.reverse.zeros 2 = H.zeros 1 from H.toLinearZeroFlow.reverse_zeros (by norm_num),
    show H.reverse.zeros 1 = H.zeros 2 from H.toLinearZeroFlow.reverse_zeros (by norm_num)] at h

end Canon.HeegaardFlow.MiddleSurface
