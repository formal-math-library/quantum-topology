import Canon.Lemmas.WFoam.Symbol.Induction
import Canon.Lemmas.WFoam.Symbol.Kept
import Canon.Lemmas.WFoam.PlaceWenMem
import Canon.Lemmas.WFoam.PlaceVertexMem

/-!
# Every valid arrow diagram is an arrow diagram on its own skeleton

Every valid arrow diagram, without wens for the orientable foams, is glued from the single
arrow, the vertices, the cap and the wen, so its class lies in the space of arrow diagrams on
its own skeleton in the degree given by its number of arrows
(`WFoamB.ArrowSpace.onPart_of_valid`).
-/

namespace WFoamB

open Diagram

/-- Wiring diagrams depend on their inputs only through all their ends in one list: a wiring
diagram acts as one with one input. -/
theorem exists_rewire_eq_one {σ : Type} {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) :
    ∃ D' : WiringDiagram [ins.flatten] out, ∀ d : Diagram σ, rewire D' d = rewire D d := by
  have hfl : [ins.flatten].flatten = ins.flatten := by simp
  have key : ∀ (w w' : List Bool) (pair : Fin w.length → Fin w.length), w = w' →
      IsWirePairing true w pair → ∃ pair' : Fin w'.length → Fin w'.length,
        IsWirePairing true w' pair' ∧
        ((List.finRange w'.length).filter fun p => !w'[p]).map
            (fun p => ((End.tangle p.1, [], End.tangle (pair' p).1) : Strand)) =
          ((List.finRange w.length).filter fun p => !w[p]).map
            fun p => ((End.tangle p.1, [], End.tangle (pair p).1) : Strand) := by
    rintro w _ pair rfl h
    exact ⟨pair, h, rfl⟩
  obtain ⟨pair', hp, he⟩ := key (wireStops ins out) (wireStops [ins.flatten] out) D.pair
    (by unfold wireStops; rw [hfl]) D.isPairing
  refine ⟨⟨pair', hp, D.circles⟩, fun d => ?_⟩
  have hw : (ofWiring ⟨pair', hp, D.circles⟩ : Diagram σ) = ofWiring D := by
    unfold ofWiring WiringDiagram.starts
    rw [he, show wireStops [ins.flatten] out = wireStops ins out by unfold wireStops; rw [hfl]]
  unfold rewire
  rw [hw, hfl]

/-- The skeleta of diagrams that are equal on a skeleton are equal on a skeleton. -/
theorem Diagram.Same.skeleton {σ τ : Type} {d d' : Diagram σ} (h : Same d d') :
    Same (d.skeleton : Diagram τ) d'.skeleton := by
  have h' := h.kept ∅
  rw [kept_empty, kept_empty] at h'
  exact ⟨h'.1, h'.2.1, h'.2.2.1, rfl, h'.2.2.2.2.1, h'.2.2.2.2.2⟩

namespace ArrowSpace

variable {K : Type*} [Field K] {o : Bool}

/-- The vertices, with all directions of their edges, are arrow diagrams without arrows on
their own skeleta. -/
theorem onPart_vertexOf (t a b c : Bool) : OnPart K o (vertexOf t a b c) 0 := by
  cases o
  · exact ⟨(wTF.gen (Sum.inl (Sum.inr (Sum.inl (t, a, b, c))))).1,
      mk_skeleton_eq_mk (M := WRel) (u := foamAux) (vertexOf t a b c)
        (by revert t a b c; decide),
      Submodule.mem_map_of_mem (gen_mem_combOn K _ _ _ _ _
        (Sum.inl (Sum.inr (Sum.inl (t, a, b, c)))))⟩
  · exact ⟨(wTFo.gen (Sum.inr (Sum.inl (t, a, b, c)))).1,
      mk_skeleton_eq_mk (M := ORel) (u := ofoamAux) (vertexOf t a b c)
        (by revert t a b c; decide),
      Submodule.mem_map_of_mem (gen_mem_combOn K _ _ _ _ _ (Sum.inr (Sum.inl (t, a, b, c))))⟩

/-- The cap is an arrow diagram without arrows on its own skeleton. -/
theorem onPart_cap : OnPart K o cap 0 := by
  cases o
  · exact ⟨(wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1,
      mk_skeleton_eq_mk (M := WRel) (u := foamAux) cap (by decide),
      Submodule.mem_map_of_mem (gen_mem_combOn K _ _ _ _ _ (Sum.inl (Sum.inr (Sum.inr ()))))⟩
  · exact ⟨(wTFo.gen (Sum.inr (Sum.inr ()))).1,
      mk_skeleton_eq_mk (M := ORel) (u := ofoamAux) cap (by decide),
      Submodule.mem_map_of_mem (gen_mem_combOn K _ _ _ _ _ (Sum.inr (Sum.inr ())))⟩

/-- The cap with its edge directed away from it is an arrow diagram without arrows on its own
skeleton. -/
theorem onPart_capOut : OnPart K o capOut 0 := by
  have hg : guard (cap : Diagram Unit)
      (ArrowOp.aux (Sum.inl (Sum.inl (End.cap 0))) cap) = [(1, capOut)] := by decide
  have h : auxLin K (Sum.inl (Sum.inl (End.cap 0))) (Finsupp.single (cap : Diagram Unit) 1) =
      Finsupp.single capOut 1 := by
    unfold auxLin
    rw [Finsupp.linearCombination_single, one_smul, hg]
    simp [ArrowRel.formalSum]
  cases o
  · refine ⟨skeletonSig.cod (@Sum.inr ((Σ (ins : List (List Bool)) (out : List Bool),
        WiringDiagram ins out) × List skeletonSig.Kind) (_ × skeletonSig.Kind)
        (Sum.inl (End.cap 0), (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1)), ?_, ?_⟩
    · exact congrArg (Quot.mk _) (show (capOut.skeleton : Diagram Bool) =
        properOp (foamAux (Sum.inl (End.cap 0))) cap by decide)
    · have h' := auxLin_mem_combOn K _ _ _ _ _ (Sum.inl (End.cap 0))
        (gen_mem_combOn K (fun g => (wTF.gen g).1) foamGen
          (fun D l => skeletonSig.cod
            (@Sum.inl (_ × List skeletonSig.Kind) ((End ⊕ End ⊕ End) × skeletonSig.Kind) (D, l)))
          (fun i s => skeletonSig.cod
            (@Sum.inr ((Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) ×
              List skeletonSig.Kind) (_ × skeletonSig.Kind) (i, s)))
          Sum.inl (Sum.inl (Sum.inr (Sum.inr ()))))
      rw [show ((foamGen (Sum.inl (Sum.inr (Sum.inr ())))).mapChords fun _ => ()) =
        (cap : Diagram Unit) by decide, h] at h'
      exact Submodule.mem_map_of_mem h'
  · refine ⟨oSkeletonSig.cod (@Sum.inr ((Σ (ins : List (List Bool)) (out : List Bool),
        WiringDiagram ins out) × List oSkeletonSig.Kind) (_ × oSkeletonSig.Kind)
        (Sum.inl (Sum.inl (End.cap 0)), (wTFo.gen (Sum.inr (Sum.inr ()))).1)), ?_, ?_⟩
    · exact congrArg (Quot.mk _) (show (capOut.skeleton : Diagram Bool) =
        properOp (ofoamAux (Sum.inl (Sum.inl (End.cap 0)))) cap by decide)
    · have h' := auxLin_mem_combOn K _ _ _ _ _ (Sum.inl (Sum.inl (End.cap 0)))
        (gen_mem_combOn K (fun g => (wTFo.gen g).1) (fun g => foamGen (Sum.inl g))
          (fun D l => oSkeletonSig.cod
            (@Sum.inl (_ × List oSkeletonSig.Kind) (((End ⊕ End ⊕ End) ⊕ Unit) × oSkeletonSig.Kind)
              (D, l)))
          (fun i s => oSkeletonSig.cod
            (@Sum.inr ((Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) ×
              List oSkeletonSig.Kind) (_ × oSkeletonSig.Kind) (i, s)))
          id (Sum.inr (Sum.inr ())))
      rw [show ((foamGen (Sum.inl (Sum.inr (Sum.inr ())))).mapChords fun _ => ()) =
        (cap : Diagram Unit) by decide, id_eq, h] at h'
      exact Submodule.mem_map_of_mem h'

/-- Being an arrow diagram on its own skeleton, in the degree given by the number of arrows,
is a property closed under gluing. -/
theorem closedUnderGluing_onPart :
    ClosedUnderGluing fun d : Diagram Unit => OnPart K o d d.chords.length where
  same d d' hd hd' h hp := by
    obtain ⟨r, hr, hmem⟩ := hp
    have hsk : Same (d.skeleton : Diagram Bool) d'.skeleton := h.skeleton
    refine ⟨r, ?_, ?_⟩
    · cases o
      · exact (Quot.sound (Cong.of _ _ (Or.inl (Or.inl ⟨hd.skeleton, hd'.skeleton,
          Or.inl hsk⟩)))).symm.trans hr
      · exact (Quot.sound (Cong.of _ _ (Or.inl ⟨hd.skeleton, hd'.skeleton,
          Or.inl hsk⟩))).symm.trans hr
    · rw [← of_eq_of_same K o hd hd' h, h.2.2.2.1]
      exact hmem
  juxt a b ha hb hpa hpb := by
    rw [chords_juxt, List.length_append]
    exact hpa.juxt hpb ha hb
  rewire ins out D d hd _ hp := by
    obtain ⟨D', hD'⟩ := exists_rewire_eq_one (σ := Unit) D
    rw [chords_rewire, ← hD']
    exact hp.rewire_one D' hd
  empty := by
    have hD : IsWirePairing true (wireStops [] []) (fun p => p) := fun p => p.elim0
    have h : Diagram.rewire (⟨fun p => p, hD, 0⟩ : WiringDiagram [] [])
        (Diagram.empty : Diagram Unit) = Diagram.empty := rfl
    exact Eq.mp (congrArg (OnPart K o · 0) h) (onPart_rewire_nil ⟨fun p => p, hD, 0⟩)
  crossing _ := onPart_crossing
  vertex := onPart_vertexOf
  cap := onPart_cap
  capOut := onPart_capOut

/-- **Every valid arrow diagram is an arrow diagram on its own skeleton**, with as many arrows
as it has, for the orientable foams when it has no wens. -/
theorem onPart_of_valid {d : Diagram Unit} (hd : d.Valid) (hw : o = false ∨ d.WenFree) :
    OnPart K o d d.chords.length :=
  closedUnderGluing_onPart.of_valid hd (hw.imp_left fun h => by subst h; exact onPart_wen)

end ArrowSpace

end WFoamB
