import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.MorseDiagram
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.DefinesManifold
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.TransverseCores

/-!
# Every manifold has a diagram

A connected closed oriented manifold has a flow with one source and one sink whose cores are
transverse; with a point off the cores they are a diagram of the manifold with one base point.

## Main results

* `Floer.Heegaard.exists_diagram_definesManifold`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard

open HeegaardFlow HeegaardFlow.MiddleSurface

/-- A connected closed oriented manifold has a diagram with one base point. -/
theorem exists_diagram_definesManifold (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ D : PointedHeegaardDiagram, D.numBasepoints = 1 ∧ D.DefinesManifold M.carrier := by
  classical
  obtain ⟨H₀⟩ := exists_heegaardFlow M
  obtain ⟨m₀⟩ := H₀.nonempty_middleSurface
  obtain ⟨H, m, B, B', ht⟩ : ∃ (H : HeegaardFlow M) (m : H.MiddleSurface) (B : m.SaddleBands)
      (B' : m.reverse.SaddleBands), ∀ q q', (B.core q).IsTransverse (B'.core q') := by
    obtain ⟨Φ, hΦ, hΦ', h0, -, B, B', ht⟩ :=
      m₀.exists_isotopy_isTransverse_cores finite_empty (fun _ h => h.elim)
    exact ⟨_, _, B, B', ht⟩
  let e : Fin (H.zeros 1).card ≃ H.zeros 1 := (H.zeros 1).equivFin.symm
  let e' : Fin (H.zeros 1).card ≃ H.reverse.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans ((congrArg Finset.card
      (H.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega))).trans m.card_zeros_two))).symm
  set K : Set m.surface.carrier := ⋃ x : H.zeros 1 ⊕ H.reverse.zeros 1,
    x.elim (fun q => (B.core q).range) fun q => (B'.core q).range
  have hdense : Dense Kᶜ := interior_eq_empty_iff_dense_compl.1 <|
    interior_eq_empty_of_subset_curves (I := 𝓡 2)
      (γ := fun x : H.zeros 1 ⊕ H.reverse.zeros 1 =>
        x.elim (fun q => (B.core q).toFun) fun q => (B'.core q).toFun)
      (s := fun _ => univ) (by simp)
      (fun x t _ => by
        rcases x with q | q
        exacts [((B.core q).contMDiff_toFun t).of_le (by simp),
          ((B'.core q).contMDiff_toFun t).of_le (by simp)])
      (by
        refine iUnion_mono fun x => ?_
        rcases x with q | q <;> exact image_univ.ge)
  have := m.connectedSpace
  obtain ⟨w, hw⟩ := hdense.nonempty
  have hwa : ∀ i, w ∉ m.comingFrom (e i).1 := fun i h =>
    hw (mem_iUnion.2 ⟨.inl (e i), (B.range_core (e i)).ge h⟩)
  have hwb : ∀ j, w ∉ m.reverse.comingFrom (e' j).1 := fun j h =>
    hw (mem_iUnion.2 ⟨.inr (e' j), (B'.range_core (e' j)).ge h⟩)
  refine ⟨B.diagram B' e e' (fun i j => ht _ _) w hwa hwb, rfl, ?_⟩
  exact PointedHeegaardDiagram.definesManifold_of_middleSurface
    (B.diagram B' e e' (fun i j => ht _ _) w hwa hwb) m
    (Homeomorph.refl m.surface.carrier) e
    (fun i => (image_id _).trans (SaddleBands.diagram_alpha i)) e'
    fun j => (image_id _).trans (SaddleBands.diagram_beta j)

end Canon.Floer.Heegaard
