import Canon.Lemmas.StrandChord.GlueLinear
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Closure
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Reverse

/-!
# Turned strands are reversed intervals

Turning strands of a chord diagram upside down, with the sign of the end points on them, is
reversing the intervals of its Jacobi diagram.

## Main results

* `SkeinStructure.LoopExpansion.strandClass_glue`: turning as reversal.
* `SkeinStructure.LoopExpansion.circleClass_closures_glue`: closing after turning is joining after
  reversal.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi StrandChord

variable {k : Type*} [CommRing k] {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The place of the end points of a diagram after turning the strands `r`. -/
def turnPoint (r : ι → Bool) (D : Diagram ι) (z : {z // z ∈ ChordDiagram.chordPoints D.chords}) :
    ι × ℕ :=
  Diagram.gluePt (fun a => (a, 0)) r (2 * D.degree) z.1

omit [Fintype ι] in
/-- An end point of a chord diagram is lower than the number of all end points. -/
theorem height_lt_two_mul_degree (D : Diagram ι)
    (z : {z // z ∈ ChordDiagram.chordPoints D.chords}) :
    z.1.2 < 2 * D.degree := by
  have h := (D.mem_points_iff z.1.1 z.1.2).1 z.2
  rw [← Diagram.card_points_eq_two_mul_degree]
  exact h.trans_le (Finset.card_filter_le _ _)

omit [Fintype ι] in
/-- Distinct end points stay distinct after turning. -/
theorem turnPoint_injective (r : ι → Bool) (D : Diagram ι) :
    Function.Injective (turnPoint r D) := fun x y h =>
  Subtype.ext (Diagram.gluePt_injOn (fun _ _ e => congrArg Prod.fst e) r
    (height_lt_two_mul_degree D x) (height_lt_two_mul_degree D y) h)

omit [Fintype ι] in
/-- The diagram turned at the strands `r` is the reversed diagram. -/
theorem of_strandTangle_turnPoint (r : ι → Bool) (D : Diagram ι) :
    TangleSpace.of k (fun _ : ι => SiteKind.interval) (strandTangle
        (ChordDiagram.partner D.chords) (isChordSet_of_isValid D.isValid_chords).partner_involutive
        (isChordSet_of_isValid D.isValid_chords).partner_ne (turnPoint r D)
        (turnPoint_injective r D)) =
      TangleSpace.of k _ (reverseDiagram r (strandTangle
        (ChordDiagram.partner D.chords) (isChordSet_of_isValid D.isValid_chords).partner_involutive
        (isChordSet_of_isValid D.isValid_chords).partner_ne Subtype.val
        Subtype.val_injective)) := by
  refine Eq.symm (TangleSpace.of_iso (TangleDiagram.Iso.of_pair
    (D := strandTangle (ChordDiagram.partner D.chords) _ _ (turnPoint r D) _)
    (E := reverseDiagram r (strandTangle (ChordDiagram.partner D.chords) _ _ _ _))
    (Equiv.refl (Fin 0)) (Equiv.refl _) (fun z => ?_)
    fun t => SiteKind.SameLegs.of_eq _ (Eq.trans ?_ (List.map_id _).symm)))
  · rcases z with ⟨v, -⟩ | l
    · exact v.elim0
    · rfl
  · refine IsStrandList.unique (pos := turnPoint r D) (i := t) ?_
      (isStrandList_strandList (turnPoint r D) (turnPoint_injective r D) t)
    have hl := isStrandList_strandList
      (fun z : {z // z ∈ ChordDiagram.chordPoints D.chords} => z.1) Subtype.val_injective t
    have horder : ∀ a b : {z // z ∈ ChordDiagram.chordPoints D.chords}, a.1.1 = t → b.1.1 = t →
        ((turnPoint r D b).2 < (turnPoint r D a).2 ↔
          if r t then a.1.2 < b.1.2 else b.1.2 < a.1.2) := by
      intro a b ha hb
      refine (Diagram.gluePt_lt_iff (fun u v e => congrArg Prod.fst e) r
        (height_lt_two_mul_degree D b) (height_lt_two_mul_degree D a) (hb.trans ha.symm)).trans ?_
      rw [hb]
      simp [ha]
    show IsStrandList (turnPoint r D) t (if r t then
        (strandList (fun z : {z // z ∈ ChordDiagram.chordPoints D.chords} => z.1)
          Subtype.val_injective t).reverse
      else strandList (fun z : {z // z ∈ ChordDiagram.chordPoints D.chords} => z.1)
          Subtype.val_injective t)
    by_cases hr : r t = true
    · rw [if_pos hr]
      refine ⟨fun a => List.mem_reverse.trans (hl.mem_iff a), List.pairwise_reverse.2 ?_⟩
      refine hl.sorted.imp_of_mem fun {a b} ha hb hab => ?_
      rw [horder _ _ ((hl.mem_iff b).1 hb) ((hl.mem_iff a).1 ha), if_pos hr]
      exact hab
    · rw [if_neg hr]
      refine ⟨hl.mem_iff, hl.sorted.imp_of_mem fun {a b} ha hb hab => ?_⟩
      rw [horder _ _ ((hl.mem_iff a).1 ha) ((hl.mem_iff b).1 hb), if_neg hr]
      exact hab

/-- **Turning is reversal.** -/
theorem strandClass_glue (r : ι → Bool) (x : ChordAlgebra k ι) :
    strandClass k (fun _ : ι => SiteKind.interval) (fun _ => Or.inl rfl)
        (ChordAlgebra.glue k (fun a => (a, 0)) r x) =
      reverseSites k (fun _ : ι => SiteKind.interval) r (fun _ => nofun)
        (strandClass k _ (fun _ => Or.inl rfl) x) := by
  have hp : Function.Injective fun a : ι => (a, 0) := fun a b e => congrArg Prod.fst e
  induction x using ChordAlgebra.induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of c D =>
    simp only [map_smul]
    refine congrArg (fun z => c • z) ?_
    have hU := isChordSet_of_isValid D.isValid_chords
    have hv : Raw.IsValid (D.chords.image (Sym2.map (Diagram.gluePt (fun a : ι => (a, 0)) r
        (2 * D.degree)))) :=
      D.isValid_chords.image fun x hx y hy h => Diagram.gluePt_injOn hp r
        (height_lt_two_mul_degree D ⟨x, hx⟩) (height_lt_two_mul_degree D ⟨y, hy⟩) h
    rw [ChordAlgebra.glue_of k hp, map_zsmul, strandClass_of, strandClass_of, diagramClass,
      StrandChord.Diagram.glue, chordTangleClass_ofRaw hv,
      chordTangleClass_eq hv (hτ := hU.partner_involutive)
        (hτ' := hU.partner_ne) (hpos := turnPoint_injective r D) (fun z => ?_) (fun z hz => ?_),
      of_strandTangle_turnPoint, diagramClass, chordTangleClass, dif_pos D.isValid_chords,
      reverseSites_of]
    · rw [← Int.cast_smul_eq_zsmul k]
      refine congrArg (fun s : k => s • _) ?_
      unfold Diagram.glueSign reversedLegs
      push_cast
      refine congrArg (fun n => (-1 : k) ^ n) ?_
      have hcount : ∀ t, (strandList (fun z : {z // z ∈ ChordDiagram.chordPoints D.chords} => z.1)
          Subtype.val_injective t).length =
            ((Raw.points D.chords).filter fun z => z.1 = t).card := by
        intro t
        have hl := isStrandList_strandList
          (fun z : {z // z ∈ ChordDiagram.chordPoints D.chords} => z.1) Subtype.val_injective t
        rw [← List.toFinset_card_of_nodup hl.nodup]
        refine Finset.card_bij (fun z _ => z.1) (fun z hz => ?_)
          (fun a _ b _ h => Subtype.ext h) fun z hz => ?_
        · exact Finset.mem_filter.2 ⟨z.2, (hl.mem_iff z).1 (List.mem_toFinset.1 hz)⟩
        · exact ⟨⟨z, (Finset.mem_filter.1 hz).1⟩,
            List.mem_toFinset.2 ((hl.mem_iff _).2 (Finset.mem_filter.1 hz).2), rfl⟩
      rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ι × ℕ => z.1)
        (t := Finset.univ) fun z _ => Finset.mem_univ _]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.filter_filter]
      show _ = if r t then (strandList _ Subtype.val_injective t).length else 0
      by_cases hr : r t = true
      · rw [if_pos hr, hcount]
        exact congrArg Finset.card (Finset.filter_congr fun z _ =>
          ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hr, h⟩⟩)
      · rw [if_neg hr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun z _ h => hr (h.2 ▸ h.1)
    · exact Finset.mem_image.2 ⟨_, ChordDiagram.mk_partner_mem D.chords z, Sym2.map_mk _ _ _⟩
    · rw [Raw.points_image] at hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨⟨y, hy⟩, rfl⟩

/-- **Closing turned strands**: the class on circles is the joined class of the reversed
intervals. -/
theorem circleClass_closures_glue {n : ℕ} {comp : ι → Fin n} {o : Fin n → List ι}
    (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    (hJ : IsJoining (fun _ : ι => SiteKind.interval) (fun _ : Fin n => SiteKind.circle) o)
    (r : ι → Bool) (x : ChordAlgebra k ι) :
    circleClass k n (ChordAlgebra.closures k comp o (ChordAlgebra.glue k (fun a => (a, 0)) r x)) =
      TangleSpace.join k _ _ o hJ
        (reverseSites k (fun _ : ι => SiteKind.interval) r (fun _ => nofun)
          (strandClass k _ (fun _ => Or.inl rfl) x)) := by
  rw [circleClass_closures hc ho hJ, strandClass_glue]

end SkeinStructure.LoopExpansion
