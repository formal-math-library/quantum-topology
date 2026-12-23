/-
Splitting chord diagrams on strands into components.
-/
import Canon.Lemmas.Jacobi.SplitMap
import Canon.Lemmas.StrandChord.Comul
import Canon.Lemmas.StrandChord.RationalPart
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Chords

/-!
# The coproduct of chord diagrams as splitting of Jacobi diagrams

A chord diagram on strands, read as a Jacobi diagram, has the chords as components, so the
splittings into two sets of components are the divisions of the chords: the map to Jacobi
diagrams carries the coproduct to the splitting.

## Main results

* `SkeinStructure.LoopExpansion.of_part_strandTangle`: a part is the class of some of the chords.
* `SkeinStructure.LoopExpansion.splitMap_strandClass`: the coproduct goes to the splitting.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleDiagram StrandChord
open scoped TensorProduct

variable {k : Type*} [CommRing k] {ι : Type} [DecidableEq ι] {κ : ι → SiteKind}
  {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)

/-- The Jacobi diagram of a valid set of chords. -/
abbrev chordsTangle : TangleDiagram ι :=
  strandTangle (ChordDiagram.partner T) (isChordSet_of_isValid hT).partner_involutive
    (isChordSet_of_isValid hT).partner_ne Subtype.val Subtype.val_injective

/-- The chords all of whose ends have the colour `i`. -/
def colourChords (c : (chordsTangle hT).V ⊕ (chordsTangle hT).L → Fin 2) (i : Fin 2) :
    Finset (Sym2 (ι × ℕ)) :=
  T.filter fun e => ∀ z : {z // z ∈ ChordDiagram.chordPoints T}, z.1 ∈ e → c (Sum.inr z) = i

variable {hT}

/-- The two ends of a chord have one colour. -/
theorem colour_partner {c : (chordsTangle hT).V ⊕ (chordsTangle hT).L → Fin 2}
    (hc : (chordsTangle hT).IsNodeColoring c) (z : {z // z ∈ ChordDiagram.chordPoints T}) :
    c (Sum.inr (ChordDiagram.partner T z)) = c (Sum.inr z) :=
  hc (Sum.inr z)

/-- A chord at an end has the colour of the end. -/
theorem mk_partner_mem_colourChords {c : (chordsTangle hT).V ⊕ (chordsTangle hT).L → Fin 2}
    (hc : (chordsTangle hT).IsNodeColoring c)
    (z : {z // z ∈ ChordDiagram.chordPoints T}) (i : Fin 2) :
    s(z.1, (ChordDiagram.partner T z).1) ∈ colourChords hT c i ↔ c (Sum.inr z) = i := by
  rw [colourChords, Finset.mem_filter]
  refine ⟨fun h => h.2 z (Sym2.mem_mk_left _ _), fun h => ⟨ChordDiagram.mk_partner_mem T z,
    fun w hw => ?_⟩⟩
  rcases Sym2.mem_iff.1 hw with e | e
  · rw [show w = z from Subtype.ext e]
    exact h
  · rw [show w = ChordDiagram.partner T z from Subtype.ext e, colour_partner hc]
    exact h

/-- A chord at an end is the chord to the partner. -/
theorem eq_mk_partner {e : Sym2 (ι × ℕ)} (he : e ∈ T) {z : {z // z ∈ ChordDiagram.chordPoints T}}
    (hz : z.1 ∈ e) (hT : Raw.IsValid T) : e = s(z.1, (ChordDiagram.partner T z).1) :=
  hT.eq_of_mem he (ChordDiagram.mk_partner_mem T z) hz (Sym2.mem_mk_left _ _)

/-- Every chord is the chord from an end to its partner. -/
theorem exists_eq_mk_partner {e : Sym2 (ι × ℕ)} (he : e ∈ T) (hT : Raw.IsValid T) :
    ∃ z : {z // z ∈ ChordDiagram.chordPoints T}, e = s(z.1, (ChordDiagram.partner T z).1) := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    exact ⟨⟨x, ChordDiagram.mem_chordPoints.2 ⟨_, he, Sym2.mem_mk_left _ _⟩⟩,
      eq_mk_partner he (Sym2.mem_mk_left _ _) hT⟩

/-- A part of the diagram of some chords is the class of the chords of its colour. -/
theorem of_part_strandTangle {c : (chordsTangle hT).V ⊕ (chordsTangle hT).L → Fin 2}
    (hc : (chordsTangle hT).IsNodeColoring c) (i : Fin 2) :
    TangleSpace.of k κ ((chordsTangle hT).part c hc i) =
      chordTangleClass k κ (colourChords hT c i) := by
  have hS : Raw.IsValid (colourChords hT c i) :=
    ⟨fun e he => hT.1 e (Finset.mem_filter.1 he).1, fun e he e' he' =>
      hT.2 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1⟩
  let L := {z : {z // z ∈ ChordDiagram.chordPoints T} // c (Sum.inr z) = i}
  let τ : L → L := fun z => ⟨ChordDiagram.partner T z.1, (colour_partner hc z.1).trans z.2⟩
  have hτ : Function.Involutive τ := fun z =>
    Subtype.ext ((isChordSet_of_isValid hT).partner_involutive z.1)
  have hτ' : ∀ z, τ z ≠ z := fun z h =>
    (isChordSet_of_isValid hT).partner_ne z.1 (congrArg Subtype.val h)
  have hpos : Function.Injective fun z : L => z.1.1 :=
    Subtype.val_injective.comp Subtype.val_injective
  rw [chordTangleClass_eq (L := L) (τ := τ) (hτ := hτ) (hτ' := hτ') (hpos := hpos) hS
    (fun z => (mk_partner_mem_colourChords hc z.1 i).2 z.2) (fun x hx => ?_)]
  · refine (TangleSpace.of_iso (TangleDiagram.Iso.of_pair
      (D := (chordsTangle hT).part c hc i) (E := strandTangle τ hτ hτ' _ hpos)
      (@Equiv.equivOfIsEmpty _ (Fin 0) ⟨fun v => v.1.elim0⟩ _)
      (show ((chordsTangle hT).part c hc i).L ≃ L from Equiv.refl L)
      (fun x => ?_) fun s => SiteKind.SameLegs.of_eq _ ?_)).symm
    · rcases x with ⟨v, j⟩ | z
      · exact v.1.elim0
      · have e := (chordsTangle hT).partIncl_restrictGraph_pair (fun a => c a = i) (hc.isPart i)
          (Sum.inr z)
        rcases h : ((chordsTangle hT).part c hc i).graph.pair (Sum.inr z) with ⟨w, j⟩ | w
        · exact w.1.elim0
        · rw [show ((chordsTangle hT).restrictGraph (fun a => c a = i) (hc.isPart i)).pair
            (Sum.inr z) = Sum.inr w from h] at e
          refine congrArg Sum.inr (Subtype.ext ?_)
          exact (Sum.inr_injective e).symm
    · refine Eq.trans ?_ (List.map_id _).symm
      refine (isStrandList_strandList _ hpos s).unique ?_
      have hl := isStrandList_strandList (Subtype.val : {z // z ∈ ChordDiagram.chordPoints T} → _)
        Subtype.val_injective s
      refine ⟨fun a => ?_, ?_⟩
      · refine ⟨fun ha => ?_, fun ha => List.mem_filterMap.2
          ⟨a.1, (hl.mem_iff a.1).2 ha, (dif_pos a.2).trans rfl⟩⟩
        obtain ⟨b, hb, hb'⟩ := List.mem_filterMap.1 ha
        split_ifs at hb' with h
        cases hb'
        exact (hl.mem_iff b).1 hb
      · refine List.Pairwise.filterMap _ (fun x y hxy x' hx' y' hy' => ?_) hl.sorted
        split_ifs at hx' with h
        split_ifs at hy' with h'
        cases hx'
        cases hy'
        exact hxy
  · obtain ⟨e, he, hxe⟩ := Raw.mem_points.1 hx
    obtain ⟨heT, hec⟩ := Finset.mem_filter.1 he
    exact ⟨⟨⟨x, ChordDiagram.mem_chordPoints.2 ⟨e, heT, hxe⟩⟩, hec _ hxe⟩, rfl⟩

/-- **The coproduct of chord diagrams goes to the splitting of Jacobi diagrams.** -/
theorem splitMap_strandClass {M : Type*} [AddCommGroup M] [Module k M]
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (hκ' : ∀ i, κ i ≠ SiteKind.circledAsterisk)
    (β : TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] M) (x : ChordAlgebra k ι) :
    TangleSpace.splitMap hκ' β (strandClass k κ hκ x) =
      TensorProduct.lift β (TensorProduct.map (strandClass k κ hκ) (strandClass k κ hκ)
        (ChordAlgebra.comul k ι x)) := by
  classical
  induction x using ChordAlgebra.induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of r D =>
    simp only [map_smul]
    refine congrArg (r • ·) ?_
    have hT : Raw.IsValid D.chords := D.isValid_chords
    rw [strandClass_of, diagramClass, chordTangleClass, dif_pos hT, TangleSpace.splitMap_of,
      ChordAlgebra.comul_of, map_sum, map_sum, splitSum,
      ← Finset.sum_subset (Finset.filter_subset (chordsTangle hT).IsNodeColoring Finset.univ)
        fun c _ hc => dif_neg fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)]
    let back : Finset (Sym2 (ι × ℕ)) → (chordsTangle hT).V ⊕ (chordsTangle hT).L → Fin 2 :=
      fun C => Sum.elim (fun v => v.elim0)
        fun z : {z // z ∈ ChordDiagram.chordPoints D.chords} => if ∃ e ∈ C, z.1 ∈ e then 0 else 1
    have hback : ∀ C, C ⊆ D.chords → ∀ z : {z // z ∈ ChordDiagram.chordPoints D.chords},
        (∃ e ∈ C, z.1 ∈ e) ↔ s(z.1, (ChordDiagram.partner D.chords z).1) ∈ C := fun C hC z =>
      ⟨fun ⟨e, he, hze⟩ => eq_mk_partner (hC he) hze hT ▸ he,
        fun h => ⟨_, h, Sym2.mem_mk_left _ _⟩⟩
    have hb : ∀ C, C ⊆ D.chords → ∀ z : {z // z ∈ ChordDiagram.chordPoints D.chords},
        back C (Sum.inr z) =
          if s(z.1, (ChordDiagram.partner D.chords z).1) ∈ C then 0 else 1 := fun C hC z =>
      if_congr (hback C hC z) rfl rfl
    have hnode : ∀ C, C ⊆ D.chords → (chordsTangle hT).IsNodeColoring (back C) := fun C hC x => by
      rcases x with ⟨v, j⟩ | z
      · exact v.elim0
      · change back C (Sum.inr (ChordDiagram.partner D.chords z)) = back C (Sum.inr z)
        have key : ∀ w : {z // z ∈ ChordDiagram.chordPoints D.chords},
            back C (Sum.inr (ChordDiagram.partner D.chords w)) = back C (Sum.inr w) := fun w => by
          refine (hb C hC _).trans (Eq.trans ?_ (hb C hC w).symm)
          rw [(isChordSet_of_isValid hT).partner_involutive w, Sym2.eq_swap]
        exact key z
    refine Finset.sum_bij' (fun c _ => colourChords hT c 0) (fun C _ => back C) (fun c _ => ?_)
      (fun C hC => ?_) (fun c hc => ?_) (fun C hC => ?_) fun c hc => ?_
    · exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hnode C (Finset.mem_powerset.1 hC)⟩
    · obtain ⟨-, hc⟩ := Finset.mem_filter.1 hc
      refine funext fun a => ?_
      rcases a with v | z
      · exact v.elim0
      · refine (hb _ (Finset.filter_subset _ _) z).trans ?_
        split_ifs with h
        · exact ((mk_partner_mem_colourChords hc z 0).1 h).symm
        · exact (Fin.eq_one_of_ne_zero _ fun h' =>
            h ((mk_partner_mem_colourChords hc z 0).2 h')).symm
    · have hC := Finset.mem_powerset.1 hC
      ext e
      refine ⟨fun he => ?_, fun he => ?_⟩
      · obtain ⟨z, rfl⟩ := exists_eq_mk_partner (Finset.mem_filter.1 he).1 hT
        have h := (mk_partner_mem_colourChords (hnode C hC) z 0).1 he
        rw [hb C hC] at h
        split_ifs at h with h'
        · exact h'
        · exact absurd h.symm Fin.zero_ne_one
      · obtain ⟨z, rfl⟩ := exists_eq_mk_partner (hC he) hT
        refine (mk_partner_mem_colourChords (hnode C hC) z 0).2 ?_
        rw [hb C hC, if_pos he]
    · obtain ⟨-, hc⟩ := Finset.mem_filter.1 hc
      have hval : ∀ C, C ⊆ D.chords → Raw.IsValid C := fun C hC =>
        ⟨fun e he => hT.1 e (hC he), fun e he e' he' => hT.2 e (hC he) e' (hC he')⟩
      have h1 : D.chords \ colourChords hT c 0 = colourChords hT c 1 := by
        ext e
        rw [Finset.mem_sdiff]
        refine ⟨fun ⟨he, h⟩ => ?_, fun h => ⟨(Finset.mem_filter.1 h).1, fun h' => ?_⟩⟩
        · obtain ⟨z, rfl⟩ := exists_eq_mk_partner he hT
          rw [mk_partner_mem_colourChords hc] at h ⊢
          exact Fin.eq_one_of_ne_zero _ h
        · obtain ⟨z, rfl⟩ := exists_eq_mk_partner (Finset.mem_filter.1 h).1 hT
          rw [mk_partner_mem_colourChords hc] at h h'
          exact Fin.zero_ne_one (h'.symm.trans h)
      rw [dif_pos hc, of_part_strandTangle hc, of_part_strandTangle hc, TensorProduct.map_tmul,
        TensorProduct.lift.tmul, strandClass_of, strandClass_of, h1, diagramClass, diagramClass,
        chordTangleClass_ofRaw (hval (colourChords hT c 0) (Finset.filter_subset _ _)),
        chordTangleClass_ofRaw (hval (colourChords hT c 1) (Finset.filter_subset _ _))]

end SkeinStructure.LoopExpansion

end
