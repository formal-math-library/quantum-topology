import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Chord
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Grow
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree

/-!
# Tame trees of each A-degree

A disk-leaf joined to a leaf, or to a second disk-leaf, is a tree of A-degree one, or two, and
each growing raises the A-degree by two.

## Main results

* `Canon.GraphClasper.IsTree.aDegree_grow`
* `Canon.ClasperModels.exists_tame_tree_aDegree`
-/

noncomputable section

open Set Topology Module Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {G : GraphClasper o}

/-- The A-degree of a connected clasper counts its nodes and disk-leaves. -/
theorem IsConnected.aDegree_eq (h : G.IsConnected) :
    G.aDegree = Nat.card {w // G.kind w ≠ .leaf} := by
  have := Fin.pos_iff_nonempty.1 h.1
  have e : ∀ v, Nat.card {w // G.InSameComponent v w ∧ G.kind w ≠ .leaf} =
      Nat.card {w // G.kind w ≠ .leaf} := fun v =>
    Nat.card_congr (Equiv.subtypeEquivRight fun w => and_iff_right (h.2 v w))
  rw [aDegree, iInf_congr e, ciInf_const]

/-- Growing raises the A-degree of a tree by two. -/
theorem IsTree.aDegree_grow (hG : G.IsTree) {v : Fin G.numConstituents} {δ : ℝ}
    (h : G.GrowRoom v δ) : (GraphClasper.grow h).aDegree = G.aDegree + 2 := by
  classical
  rw [(hG.grow h).1.aDegree_eq, hG.1.aDegree_eq]
  show Nat.card {w // G.growKind v w ≠ .leaf} = _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  simp only [growKind_castAdd, growKind_natAdd]
  rw [Finset.sum_congr rfl (g := fun w => if G.kind w ≠ .leaf then 1 else 0) fun w _ => ?_]
  · simp
  · split_ifs with hw <;> simp_all [h.kind_eq]

end GraphClasper

namespace ClasperModels

/-- A clasper with one edge is a tree. -/
theorem isTree_chord (k : Fin 2 → Constituent) (hk : ∀ v, k v ≠ .node) : (chord k hk).IsTree :=
  ⟨⟨two_pos, fun v w => .single
    ⟨⟨0, by rw [show (chord k hk).kind v = k v from rfl, numEnds_eq_one (hk v)]; norm_num⟩,
      ⟨0, by rw [show (chord k hk).kind w = k w from rfl, numEnds_eq_one (hk w)]; norm_num⟩,
      rfl⟩⟩, rfl⟩

/-- For each positive `k` there is a tame admissible tree in space of A-degree `k`. -/
theorem exists_tame_tree_aDegree {k : ℕ} (hk : 1 ≤ k) :
    ∃ (G : GraphClasper (standardOrientation 3)) (φ : V → V),
      G.IsTree ∧ G.IsAdmissible ∧ G.aDegree = k ∧ G.IsTamingMap φ := by
  suffices ∃ G : GraphClasper (standardOrientation 3),
      G.IsTree ∧ (∃ v, G.kind v = .diskLeaf) ∧ G.aDegree = k by
    obtain ⟨G, hG, ⟨v, hv⟩, hdeg⟩ := this
    have hadm : G.IsAdmissible := fun w => ⟨v, hG.1.2 w v, hv⟩
    obtain ⟨φ, hφ⟩ := GraphClasper.exists_isTamingMap_of_isAdmissible hG hadm
    exact ⟨G, φ, hG, hadm, hdeg, hφ⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hchord : ∀ (c : Fin 2 → Constituent) (hc : ∀ v, c v ≠ .node), c 0 = .diskLeaf →
      Nat.card {w // c w ≠ .leaf} = k →
      ∃ G : GraphClasper (standardOrientation 3),
        G.IsTree ∧ (∃ v, G.kind v = .diskLeaf) ∧ G.aDegree = k := fun c hc h0 hcard =>
    ⟨chord c hc, isTree_chord c hc, ⟨(0 : Fin 2), h0⟩,
      (isTree_chord c hc).1.aDegree_eq.trans hcard⟩
  obtain rfl | rfl | hk3 : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  · exact hchord ![.diskLeaf, .leaf] (by decide) rfl
      (by rw [Nat.card_eq_fintype_card]; decide)
  · exact hchord (fun _ => .diskLeaf) (by decide) rfl
      (by rw [Nat.card_eq_fintype_card]; decide)
  · obtain ⟨G, hG, ⟨v, hv⟩, hdeg⟩ := ih (k - 2) (by omega) (by omega)
    obtain ⟨δ, hroom, -⟩ := G.exists_growRoom hv isOpen_univ (subset_univ _)
    exact ⟨GraphClasper.grow hroom, hG.grow hroom,
      ⟨Fin.natAdd _ (0 : Fin 2), show G.growKind v _ = _ from GraphClasper.growKind_natAdd 0⟩,
      by rw [hG.aDegree_grow hroom, hdeg]; omega⟩

end ClasperModels

end Canon
