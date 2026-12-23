import Canon.Other.Proofs.Lemmas.Knot.Tangle.CloseUp
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Inside
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.SameArcs

/-!
# The arcs inside where passing arcs are matched

With the arcs that pass matched over the disc, the arcs inside the replacement of a column are
those of the pieces that are not passing. Where one piece has no crossing and is what erasing the
crossings of the other leaves, these are, on its side, one for each slot of the other by which an
arc comes in from the rim, and none on the other side.

## Main results

* `LinkCobordism.ColumnCut.natCard_unmatched_replacementWith`;
* `MarkingMatching.natCard_unmatched_sameArcs_of_isErasure`.
-/

noncomputable section

namespace Canon

namespace LinkHomology.KhovanovRozansky

namespace FilledMarking

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} {c : BarNatan.Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {hdir : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {c' : BarNatan.Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
  {hdir' : A.IsDirected (fun i => (T' i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {ν : ∀ i, Marking (T i)} {ν' : ∀ i, Marking (T' i)}
  (F : FilledMarking c hdir ν) (F' : FilledMarking c' hdir' ν')
  (hin : ∀ i, (T' i).isInward = (T i).isInward)
  (hl : (VirtualTangleDiagram.ofLinkDiagram D').isInward =
    (VirtualTangleDiagram.ofLinkDiagram D).isInward)
  (M : ∀ i, MarkingMatching (ν i) (ν' i))

/-- If the arcs of all other pieces are matched, the unmatched arcs are those of one piece. -/
lemma natCard_unmatched_arcs_lift {i₀ : Fin d}
    (h : ∀ i, i ≠ i₀ → ∀ r, (M i).arcs r ≠ none) :
    Nat.card {x // (F.lift F' hin hl M).arcs x = none} =
      Nat.card {r // (M i₀).arcs r = none} := by
  have key : ∀ x, (F.lift F' hin hl M).arcs x = none ↔
      ∃ r, (M i₀).arcs r = none ∧ F.arcEquiv (.inl ⟨i₀, r⟩) = x := fun x => by
    obtain ⟨n, rfl⟩ := F.arcEquiv.surjective x
    show congrPEquiv F.arcEquiv F'.arcEquiv _ _ = none ↔ _
    rw [congrPEquiv_apply, Option.map_eq_none_iff]
    rcases n with ⟨i, r⟩ | z | o
    · show (((M i).arcs r).map _).map _ = none ↔ _
      rw [Option.map_eq_none_iff, Option.map_eq_none_iff]
      refine ⟨fun hr => ?_, fun ⟨r', hr', he⟩ => ?_⟩
      · obtain rfl : i = i₀ := by_contra fun hi => h i hi r hr
        exact ⟨r, hr, rfl⟩
      · obtain ⟨rfl, he'⟩ := Sigma.mk.inj_iff.1 (Sum.inl_injective (F.arcEquiv.injective he))
        exact eq_of_heq he' ▸ hr'
    all_goals
      exact iff_of_false (Option.some_ne_none _) fun ⟨_, _, he⟩ =>
        Sum.inl_ne_inr (F.arcEquiv.injective he)
  refine (Nat.card_congr (Equiv.ofBijective
    (fun r : {r // (M i₀).arcs r = none} => (⟨_, (key _).2 ⟨r.1, r.2, rfl⟩⟩ :
      {x // (F.lift F' hin hl M).arcs x = none})) ⟨fun r r' he => ?_, fun ⟨x, hx⟩ => ?_⟩)).symm
  · exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1
      (Sum.inl_injective (F.arcEquiv.injective (congrArg Subtype.val he)))).2)
  · obtain ⟨r, hr, he⟩ := (key x).1 hx
    exact ⟨⟨r, hr⟩, Subtype.ext he⟩

end FilledMarking

namespace MarkingMatching

variable {b : ℕ} {T T' : VirtualTangleDiagram b} [IsEmpty (Fin T.numCrossings)]

/-- If erasing all crossings of `T'` leaves `T`, the arcs of `T` that do not pass are one for each
slot of `T'` by which an arc comes in from the rim, and all arcs of `T'` from end to end pass. -/
theorem natCard_unmatched_sameArcs_of_isErasure (hf : T.numFreeCircles = 0)
    (hf' : T'.numFreeCircles = 0) (hin : T'.isInward = T.isInward)
    {f : Fin T.numCrossings → Fin T'.numCrossings}
    (he : T'.IsErasure Finset.univ T.toUnorientedVirtualTangleDiagram f) :
    Nat.card {j // (sameArcs (Marking.minimal T) (Marking.minimal T')).arcs j = none} =
        Nat.card {z : Fin T'.numCrossings × Fin 4 //
          isSource T' (.inl z) = false ∧ (T'.edge (.inl z)).isRight} ∧
      Nat.card {j // (sameArcs (Marking.minimal T) (Marking.minimal T')).arcs.symm j = none} =
        0 := by
  have hT : ∀ o : Fin b, ∃ q, T.edge (.inr o) = .inr q := fun o => by
    rcases h : T.edge (.inr o) with y | q
    · exact isEmptyElim y.1
    · exact ⟨q, rfl⟩
  -- an arc from end to end passes
  have hsame : ∀ o o', T'.edge (.inr o) = .inr o' → T.edge (.inr o) = .inr o' := fun o o' h => by
    obtain ⟨q, hq⟩ := hT o
    have hmem := he.2.2.1 (.inr o)
    rw [show T.toUnorientedVirtualTangleDiagram.edge (.inr o) = T.edge (.inr o) from rfl, hq,
      mem_closureUnder_iff T'.edge.injective (T'.passThrough_involutive _).injective] at hmem
    let W : (Fin T'.numCrossings × Fin 4) ⊕ Fin b → Prop := fun x => x = .inr o ∨ x = .inr o'
    have hW : generatedSetoid T'.edge (T'.passThrough Finset.univ) ≤ Setoid.ker W := by
      have hstep : ∀ x, W x → W (T'.edge x) := by
        rintro x (rfl | rfl)
        · exact .inr h
        · exact .inl (by rw [← h, T'.edge_edge])
      refine Setoid.eqvGen_le ?_
      rintro u v (rfl | rfl)
      · exact propext ⟨hstep u, fun hu => T'.edge_edge u ▸ hstep _ hu⟩
      · rcases u with y | p
        · have : ∀ y, ¬ W (.inl y) := fun y => by rintro (e | e) <;> cases e
          exact propext (iff_of_false (this _) (by
            simp only [UnorientedVirtualTangleDiagram.passThrough, Sum.elim_inl,
              Finset.mem_univ, if_true]
            exact this _))
        · rfl
    rcases (iff_of_eq (Setoid.ker_def.1 (hW hmem))).1 (.inl rfl) with e | e
    · exact absurd (hq.trans (congrArg Sum.inr (Sum.inr_injective e))) (T.edge_ne _)
    · exact hq.trans (congrArg Sum.inr (Sum.inr_injective e))
  refine ⟨?_, ?_⟩
  · rw [natCard_unmatched_sameArcs hf hf' hin]
    have hz : ∀ o : {o : Fin b // isSource T (.inr o) = true ∧ (T.edge (.inr o)).isRight ∧
        Sum.map (fun _ => ()) id (T'.edge (.inr o)) ≠ Sum.map (fun _ => ()) id
          (T.edge (.inr o))}, ∃ z, T'.edge (.inr o.1) = .inl z := fun o => by
      rcases h : T'.edge (.inr o.1) with z | o'
      · exact ⟨z, rfl⟩
      · exact absurd (by rw [h, hsame _ _ h]; rfl) o.2.2.2
    choose z hz using hz
    refine Nat.card_congr (Equiv.ofBijective (fun o => ⟨z o, ?_, ?_⟩) ⟨fun o o' h => ?_,
      fun ⟨y, hy, hy'⟩ => ?_⟩)
    · rw [← hz o, isSource_edge, show isSource T' (.inr o.1) = T'.isInward o.1 from rfl, hin,
        show T.isInward o.1 = true from o.2.1]
      rfl
    · rw [← hz o, T'.edge_edge]
      rfl
    · exact Subtype.ext (Sum.inr_injective (T'.edge.injective
        ((hz o).trans ((congrArg (Sum.inl ∘ Subtype.val) h).trans (hz o').symm))))
    · obtain ⟨o, ho⟩ := Sum.isRight_iff.1 hy'
      have ho' : T'.edge (.inr o) = .inl y := by rw [← ho, T'.edge_edge]
      obtain ⟨q, hq⟩ := hT o
      have hs : isSource T (.inr o) = true := by
        have := isSource_edge T' (.inl y)
        rw [ho, hy] at this
        exact (congrFun hin o).symm.trans this
      refine ⟨⟨o, hs, by rw [hq]; rfl, by rw [ho', hq]; exact Sum.inl_ne_inr⟩, Subtype.ext ?_⟩
      exact Sum.inl_injective ((hz _).symm.trans ho')
  · rw [Nat.card_congr (Equiv.subtypeEquivRight sameArcs_arcs_symm_eq_none_iff),
      natCard_unmatched_sameArcs hf' hf hin.symm]
    have : IsEmpty {o : Fin b // isSource T' (.inr o) = true ∧ (T'.edge (.inr o)).isRight ∧
        Sum.map (fun _ => ()) id (T.edge (.inr o)) ≠ Sum.map (fun _ => ()) id
          (T'.edge (.inr o))} := ⟨fun o => by
      obtain ⟨o', h⟩ := Sum.isRight_iff.1 o.2.2.1
      exact o.2.2.2 (by rw [h, hsame _ _ h]; rfl)⟩
    exact Nat.card_of_isEmpty

end MarkingMatching

end LinkHomology.KhovanovRozansky

namespace LinkCobordism.ColumnCut

open LinkHomology.KhovanovRozansky

variable {L₀ L₁ L L' : Link} {S : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}
  (K : S.ColumnCut c r a b V V')
  (ν : Marking (K.tangle (Fin.castAdd K.numOutside 0)))
  (ν' : Marking (K.tangle' (Fin.castAdd K.numOutside 0)))
  (hν : ∀ f, 0 < ν.circleMarks f) (hν' : ∀ f, 0 < ν'.circleMarks f)

/-- The arcs inside the replacement of a column are those that are not matched over the disc. -/
theorem natCard_unmatched_replacementWith (M : MarkingMatching ν ν') :
    Nat.card {j // (K.replacementWith ν ν' hν hν' M).arcs j = none} =
        Nat.card {j // M.arcs j = none} ∧
      Nat.card {j // (K.replacementWith ν ν' hν hν' M).arcs.symm j = none} =
        Nat.card {j // M.arcs.symm j = none} := by
  have hfull : ∀ i, i ≠ Fin.castAdd K.numOutside 0 →
      (K.pieceMatchings ν ν' M i).IsFull ∧ (K.pieceMatchings ν ν' M i).symm.IsFull := fun i hi => by
    induction i using Fin.addCases with
    | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hi
    | right x =>
      rw [pieceMatchings, atDisc_outside]
      exact MarkingMatching.isFull_cast _ (atDisc_outside _ _ x) (atDisc_outside _ _ x) _
        (MarkingMatching.isFull_minimal _)
  refine ⟨(K.filling ν hν).natCard_unmatched_arcs_lift (K.filling' ν' hν') K.isInward_tangle_eq
    (funext fun o => o.elim0) (K.pieceMatchings ν ν' M) (i₀ := Fin.castAdd K.numOutside 0)
    fun i hi => (hfull i hi).1.2.2, ?_⟩
  show Nat.card {j // (K.matchingWith ν ν' hν hν' M).symm.arcs j = none} = _
  rw [matchingWith, FilledMarking.symm_lift]
  exact (K.filling' ν' hν').natCard_unmatched_arcs_lift (K.filling ν hν) _ _ _
    (i₀ := Fin.castAdd K.numOutside 0) fun i hi => (hfull i hi).2.2.2

end LinkCobordism.ColumnCut

end Canon

end
