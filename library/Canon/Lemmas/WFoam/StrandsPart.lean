import Canon.Lemmas.WFoam.Eval.ValuePart
import Canon.Lemmas.WFoam.Symbol.OnOwnSkeleton
import Canon.Lemmas.WFoam.Unique.Append
import Canon.Lemmas.WFoam.Unique.StrandsOnto

/-!
# Arrow diagrams on strands in the circuit algebra of arrow diagrams

The arrow diagrams on `n` vertical strands are the part of the circuit algebra of arrow diagrams on
foam skeleta that belongs to the skeleton of `n` open parallel strands.

## Main result

* `WFoamB.ArrowAlgebra.exists_linearEquiv_strands`
-/

namespace WFoamB

open Diagram ArrowSpace StrandsPush

variable (K : Type*) [Field K] (o : Bool) (n : ℕ)

/-- **The arrow diagrams on strands as a part of the circuit algebra of arrow diagrams**
(`WFoamB.ArrowAlgebra`).  The arrow diagrams with `m` arrows on `n` vertical strands are the arrow
diagrams with `m` arrows on the skeleton of `n` open parallel strands in the circuit algebra of
arrow diagrams on foam skeleta (`WFoamB.ArrowSpace`): a diagram is drawn on these strands. -/
theorem ArrowAlgebra.exists_linearEquiv_strands :
    (∃ s : (foamSig o).Kind, IsOnSkeleton o s (strands false n)) ∧
      ∀ s : (foamSig o).Kind, IsOnSkeleton o s (strands false n) → ∀ m : ℕ,
        ∃ φ : ArrowAlgebra.degreePart K n m ≃ₗ[K] ArrowSpace K o s m,
          ∀ (D : StrandDiagram n) (h : ArrowAlgebra.of K D ∈ ArrowAlgebra.degreePart K n m),
            (φ ⟨ArrowAlgebra.of K D, h⟩).1 = ArrowSpace.of K o
              (StrandDiagram.place (strands false n) (fun i : Fin n => End.tangle i) D) := by
  set F := (parallel false n).frame
  have hv : (parallel false n).skeleton.Valid := by
    rw [skeleton_parallel]
    exact valid_strands false n
  have hF : F.IsFrame n := StrandShape.isFrame_frame _ hv
  have hw : F.WenFree := by
    intro h
    obtain ⟨w, hw, h1⟩ := List.mem_flatten.1 h
    obtain h2 | h2 := List.mem_append.1 hw
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h2
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
      cases List.mem_singleton.1 h1
    · cases h2
  have h1 (D : StrandDiagram n) : OnPart K o
      (StrandDiagram.place (strands false n) (fun i : Fin n => End.tangle i) D) D.degree := by
    have h := onPart_of_valid (K := K) (o := o) (StrandDiagram.valid_fillIn hF D)
      (Or.inr (StrandDiagram.wenFree_fillIn hw D))
    rwa [StrandDiagram.chords_fillIn, fillIn_frame, skeleton_parallel] at h
  have h2 (D : StrandDiagram n) {s : (foamSig o).Kind} : IsOnSkeleton o s
      (StrandDiagram.place (strands false n) (fun i : Fin n => End.tangle i) D) ↔
        IsOnSkeleton o s (strands false n) := by
    have h3 (D : StrandDiagram n) : ((StrandDiagram.place (strands false n)
        (fun i : Fin n => End.tangle i) D).skeleton : Diagram Bool) = F.skeleton := by
      rw [← StrandDiagram.skeleton_fillIn F D, fillIn_frame, skeleton_parallel]
    have h4 : ((strands false n).skeleton : Diagram Bool) = F.skeleton := by
      rw [← skeleton_parallel]
      simp only [F, Diagram.skeleton, StrandShape.frame, StrandShape.skeleton, strands_mk,
        List.map_map]
      rfl
    cases o <;> simp only [IsOnSkeleton, h3, h4]
  refine ⟨?_, fun s hs m => ?_⟩
  · obtain ⟨s, hs, -⟩ := h1 (.empty n)
    exact ⟨s, (h2 _).1 hs⟩
  have h3 : (ArrowAlgebra.degreePart K n m).map (strandsPlace K o n false) = part K o s m := by
    refine le_antisymm ?_ (part_le_map_placeMap_strands K o hs m)
    rw [ArrowAlgebra.degreePart, Submodule.map_span_le]
    rintro _ ⟨D, rfl, rfl⟩
    rw [strandsPlace_of]
    exact (h1 D).mem_part ((h2 D).2 hs)
  exact ⟨(Submodule.equivMapOfInjective _ (injective_placeMap_strands K o) _).trans
    (LinearEquiv.ofEq _ _ h3), fun D h => strandsPlace_of K o false D⟩

end WFoamB
