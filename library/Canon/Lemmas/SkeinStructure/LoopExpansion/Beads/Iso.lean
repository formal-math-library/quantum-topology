/-
Beads and renamings of diagrams.
-/
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.TreeIso
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Expand

/-!
# Marked diagrams that differ by a renaming stand for the same series

## Main results

* `SkeinStructure.LoopExpansion.Beads.attachFun_natural`: attaching legs commutes with renaming.
* `SkeinStructure.LoopExpansion.Beads.iso_attach`: identified diagrams stay identified with the
  legs attached.
* `SkeinStructure.LoopExpansion.Beads.expand_iso`: their series agree.
-/

noncomputable section

open Jacobi Jacobi.Diagram

namespace SkeinStructure.LoopExpansion.Beads

variable {V L V' L' : Type*} (e : HalfEdge V L → HalfEdge V' L') (m : HalfEdge V' L' → ℕ)

/-- A map of half-edges extended to the graphs with legs attached at their images. -/
def embedHalf : BeadedHalfEdge (fun h => m (e h)) → BeadedHalfEdge m
  | Sum.inl (Sum.inl v, j) => oldHalf m (e (Sum.inl (v, j)))
  | Sum.inl (Sum.inr ⟨h, i⟩, j) => Sum.inl (Sum.inr ⟨e h, i⟩, j)
  | Sum.inr (Sum.inl l) => oldHalf m (e (Sum.inr l))
  | Sum.inr (Sum.inr ⟨h, i⟩) => Sum.inr (Sum.inr ⟨e h, i⟩)

/-- The old half-edges go to their images. -/
theorem embedHalf_oldHalf (h : HalfEdge V L) :
    embedHalf e m (oldHalf _ h) = oldHalf m (e h) := by
  rcases h with ⟨v, i⟩ | l <;> rfl

variable {G : Diagram V L} {G' : Diagram V' L'} (hG : ∀ h, G'.pair (e h) = e (G.pair h))
include hG

/-- What lies beyond the vertices of a half-edge goes to the corresponding half-edge. -/
theorem beyond_natural (h : HalfEdge V L) :
    embedHalf e m (beyond G (fun h => m (e h)) h) = beyond G' m (e h) := by
  by_cases hp : 0 < m (e (G.pair h))
  · rw [beyond, beyond, dif_pos hp, dif_pos (by rwa [hG]),
      lastBead_congr m (hG h) (by rwa [hG]) hp]
    rfl
  · rw [beyond, beyond, dif_neg hp, dif_neg (by rwa [hG]), embedHalf_oldHalf, hG]

/-- What is met on entering a half-edge goes to the corresponding half-edge. -/
theorem enter_natural (h : HalfEdge V L) :
    embedHalf e m (enter G (fun h => m (e h)) h) = enter G' m (e h) := by
  by_cases hh : 0 < m (e h)
  · rw [enter, enter, dif_pos hh, dif_pos hh]
    rfl
  · rw [enter, enter, dif_neg hh, dif_neg hh]
    exact beyond_natural e m hG h

/-- Attaching legs commutes with a map of half-edges that respects the edges. -/
theorem attachFun_natural (x : BeadedHalfEdge (fun h => m (e h))) :
    embedHalf e m (attachFun G (fun h => m (e h)) x) = attachFun G' m (embedHalf e m x) := by
  rcases x with ⟨v | ⟨h, i⟩, j⟩ | l | ⟨h, i⟩
  · exact (enter_natural e m hG (Sum.inl (v, j))).trans (attachFun_oldHalf G' m _).symm
  · fin_cases j
    · rfl
    · by_cases hi : i.1 + 1 < m (e h)
      · simp only [attachFun, embedHalf, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false,
          if_true, dif_pos hi]
      · simp only [attachFun, embedHalf, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false,
          if_true, dif_neg hi]
        exact beyond_natural e m hG h
    · by_cases hi : 0 < i.1
      · simp only [attachFun, embedHalf, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false,
          dif_pos hi]
      · simp only [attachFun, embedHalf, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false,
          dif_neg hi]
        exact embedHalf_oldHalf e m h
  · exact (enter_natural e m hG (Sum.inr l)).trans (attachFun_oldHalf G' m _).symm
  · rfl

end SkeinStructure.LoopExpansion.Beads

namespace SkeinStructure.LoopExpansion.Beads

variable {V L V' L' : Type*} (f : V ≃ V') (g : L ≃ L')

variable (m : HalfEdge V' L' → ℕ)

/-- The renaming of the new vertices. -/
def renameBead : Bead (fun h => m (isoEquiv f g h)) ≃ Bead m :=
  Equiv.sigmaCongrLeft (β := fun h => Fin (m h)) (isoEquiv f g)

/-- The renaming of all half-edges of the graph with the legs attached. -/
abbrev renameBeaded : BeadedHalfEdge (fun h => m (isoEquiv f g h)) ≃ BeadedHalfEdge m :=
  isoEquiv (f.sumCongr (renameBead f g m)) (g.sumCongr (renameBead f g m))

/-- A renaming extends as a map of half-edges does. -/
theorem renameBeaded_apply (x : BeadedHalfEdge (fun h => m (isoEquiv f g h))) :
    renameBeaded f g m x = embedHalf (isoEquiv f g) m x := by
  rcases x with ⟨v | ⟨h, i⟩, j⟩ | l | ⟨h, i⟩ <;> rfl

end SkeinStructure.LoopExpansion.Beads

namespace SkeinStructure.LoopExpansion.Beads

variable {S : Type} {k : Type*} [CommRing k] {κ : S → SiteKind} {D D' : TangleDiagram S}
  (f : D.V ≃ D'.V) (g : D.L ≃ D'.L)

/-- Identified diagrams stay identified when legs are attached along corresponding edges. -/
theorem iso_attach
    (hG : D'.graph = D.graph.map (isoEquiv f g))
    (hl : ∀ s, (κ s).SameLegs (D'.legs s) ((D.legs s).map g))
    (m : HalfEdge D'.V D'.L → ℕ) :
    TangleDiagram.Iso (withColour κ) (attach D fun h => m (isoEquiv f g h)) (attach D' m) := by
  have hG' : ∀ h, D'.graph.pair (isoEquiv f g h) = isoEquiv f g (D.graph.pair h) := fun h => by
    rw [hG, map_pair_apply]
  refine ⟨f.sumCongr (renameBead f g m), g.sumCongr (renameBead f g m), ?_, ?_⟩
  · refine Diagram.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (renameBeaded f g m).surjective y
    exact ((congrArg _ (renameBeaded_apply f g m x)).trans
      ((attachFun_natural _ m hG' x).symm.trans (renameBeaded_apply f g m _).symm)).trans
      (map_pair_apply (renameBeaded f g m) (attachGraph D.graph _) x).symm
  · rintro (_ | s)
    · change List.Perm _ _
      refine (List.perm_ext_iff_of_nodup ((attach D' m).legs_nodup none)
        (((attach D _).legs_nodup none).map (Equiv.injective _))).2 fun a => ?_
      change a ∈ (Finset.univ : Finset (Bead m)).toList.map Sum.inr ↔ a ∈ List.map
        (g.sumCongr (renameBead f g m)) ((Finset.univ : Finset (Bead _)).toList.map Sum.inr)
      constructor <;> intro ha
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
        exact List.mem_map.2 ⟨Sum.inr ((renameBead f g m).symm b),
          List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ _)),
          congrArg Sum.inr ((renameBead f g m).apply_symm_apply b)⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc
        exact List.mem_map.2 ⟨renameBead f g m b, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    · have key := hl s
      change (κ s).SameLegs ((D'.legs s).map Sum.inl)
        (((D.legs s).map Sum.inl).map (g.sumCongr (renameBead f g m)))
      rw [List.map_map, show (g.sumCongr (renameBead f g m) : _ → _) ∘ Sum.inl =
          Sum.inl ∘ g from rfl,
        ← List.map_map]
      exact key.map _

/-- The series of identified marked diagrams agree. -/
theorem expand_iso
    (hG : D'.graph = D.graph.map (isoEquiv f g))
    (hl : ∀ s, (κ s).SameLegs (D'.legs s) ((D.legs s).map g))
    (hd : D.degree = D'.degree) (F : HalfEdge D'.V D'.L → PowerSeries k) (d : ℕ) :
    expand k κ D (fun h => F (isoEquiv f g h)) d = expand k κ D' F d := by
  classical
  refine Finset.sum_equiv ((isoEquiv f g).arrowCongr (Equiv.refl ℕ)) (fun n => ?_) fun n _ => ?_
  · rw [mem_degreeSet, mem_degreeSet, ← hd]
    exact Eq.congr_left (congrArg _ (Fintype.sum_equiv (isoEquiv f g) _ _ fun h => by
      simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply,
          Equiv.refl_apply]))
  · set m : HalfEdge D'.V D'.L → ℕ := (isoEquiv f g).arrowCongr (Equiv.refl ℕ) n with hm
    have hn : n = fun h => m (isoEquiv f g h) := funext fun h => by
      simp only [hm, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply,
        Equiv.refl_apply]
    rw [hn, term, term, TangleSpace.of_iso (iso_attach f g hG hl m)]
    exact congrArg (· • _) (Fintype.prod_equiv (isoEquiv f g) _ _ fun h => rfl)

end SkeinStructure.LoopExpansion.Beads

end
