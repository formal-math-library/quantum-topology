import Canon.StrandChord.Cabling
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Lift
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Product

/-!
# Cabling of chord diagrams is lifting of legs

A lifting of a chord diagram is the choice, for every end point, of a strand over its strand.
Hence the map to Jacobi diagrams on intervals carries cabling to the lifting of legs.

## Main results

* `SkeinStructure.LoopExpansion.strandClassHom_pull`: the two operations agree.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi StrandChord

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype κ] {f : κ → Option ι}
  {T : Finset (Sym2 (ι × ℕ))}

/-- The point chosen by `g` over an end point. -/
def liftPoint (g : {z // z ∈ ChordDiagram.chordPoints T} → κ)
    (z : {z // z ∈ ChordDiagram.chordPoints T}) : κ × ℕ :=
  (g z, z.1.2)

/-- The chords through the chosen points. -/
def liftChords (g : {z // z ∈ ChordDiagram.chordPoints T} → κ) : Finset (Sym2 (κ × ℕ)) :=
  Finset.univ.image fun z => s(liftPoint g z, liftPoint g (ChordDiagram.partner T z))

omit [DecidableEq κ] [Fintype κ] in
/-- A lifted point lies over its point. -/
theorem map_liftPoint {g : {z // z ∈ ChordDiagram.chordPoints T} → κ}
    (hg : ∀ z, f (g z) = some z.1.1) (z : {z // z ∈ ChordDiagram.chordPoints T}) :
    Prod.map f id (liftPoint g z) = Prod.map some id z.1 :=
  Prod.ext (hg z) rfl

omit [DecidableEq κ] [Fintype κ] in
/-- Distinct points have distinct lifts. -/
theorem liftPoint_injective {g : {z // z ∈ ChordDiagram.chordPoints T} → κ}
    (hg : ∀ z, f (g z) = some z.1.1) : Function.Injective (liftPoint g) := fun a b h =>
  Subtype.ext (Diagram.some_id_injective (by rw [← map_liftPoint hg, ← map_liftPoint hg, h]))

/-- Lifted chords are lifts of the chords. -/
theorem liftChords_mem_rawLifts (hT : Raw.IsValid T)
    {g : {z // z ∈ ChordDiagram.chordPoints T} → κ} (hg : ∀ z, f (g z) = some z.1.1) :
    liftChords g ∈ Diagram.rawLifts f T := by
  have himage : (liftChords g).image (Sym2.map (Prod.map f id)) =
      T.image (Sym2.map (Prod.map some id)) := by
    ext c
    simp only [liftChords, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, ChordDiagram.mk_partner_mem T z, by
        rw [Sym2.map_mk, Sym2.map_mk, map_liftPoint hg, map_liftPoint hg]⟩
    · rintro ⟨d, hd, rfl⟩
      induction d using Sym2.ind with
      | _ x y =>
        have hx : x ∈ ChordDiagram.chordPoints T :=
          ChordDiagram.mem_chordPoints.2 ⟨_, hd, Sym2.mem_mk_left x y⟩
        have hy : y ∈ ChordDiagram.chordPoints T :=
          ChordDiagram.mem_chordPoints.2 ⟨_, hd, Sym2.mem_mk_right x y⟩
        refine ⟨_, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
        rw [partner_eq_of_mk_mem hT (z := ⟨x, hx⟩) (z' := ⟨y, hy⟩) hd, Sym2.map_mk, Sym2.map_mk,
          map_liftPoint hg, map_liftPoint hg]
  refine (Diagram.mem_rawLifts f).2 ⟨?_, himage⟩
  have hinj : Set.InjOn (Sym2.map (Prod.map f id))
      (liftChords g : Set (Sym2 (κ × ℕ))) := by
    intro c hc c' hc' h
    simp only [liftChords, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hc hc'
    obtain ⟨z, rfl⟩ := hc
    obtain ⟨z', rfl⟩ := hc'
    rw [Sym2.map_mk, Sym2.map_mk, map_liftPoint hg, map_liftPoint hg, map_liftPoint hg,
      map_liftPoint hg, Sym2.eq_iff] at h
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [Subtype.ext (Diagram.some_id_injective h1)]
    · rw [Subtype.ext (Diagram.some_id_injective h1),
        (isChordSet_of_isValid hT).partner_involutive z', Sym2.eq_swap]
  rw [← Finset.card_image_of_injOn hinj, himage,
    Finset.card_image_of_injective _ Diagram.map_some_id_injective]

omit [Fintype κ] in
/-- A lifted point is an end of a lifted chord. -/
theorem liftPoint_mem_points (g : {z // z ∈ ChordDiagram.chordPoints T} → κ)
    (z : {z // z ∈ ChordDiagram.chordPoints T}) :
    liftPoint g z ∈ Raw.points (liftChords g) :=
  Raw.mem_points.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ z), Sym2.mem_mk_left _ _⟩

/-- A sum over the sets of chords over `T` is a sum over the choices of strands. -/
theorem sum_rawLifts_eq {M : Type*} [AddCommMonoid M] (hT : Raw.IsValid T)
    (F : Finset (Sym2 (κ × ℕ)) → M) :
    ∑ S ∈ Diagram.rawLifts f T, F S =
      ∑ g ∈ Finset.univ.filter (fun g : {z // z ∈ ChordDiagram.chordPoints T} → κ =>
        ∀ z, f (g z) = some z.1.1), F (liftChords g) := by
  symm
  refine Finset.sum_bij (fun g _ => liftChords g)
    (fun g hg => liftChords_mem_rawLifts hT (Finset.mem_filter.1 hg).2)
    (fun g hg g' hg' h => funext fun z => ?_) (fun S hS => ?_) fun g _ => rfl
  · have hg := (Finset.mem_filter.1 hg).2
    have hg' := (Finset.mem_filter.1 hg').2
    have h' : liftChords g = liftChords g' := h
    have m' := liftPoint_mem_points g' z
    rw [← h'] at m'
    exact congrArg Prod.fst (Diagram.injOn_points_of_mem_rawLifts f hT
      (liftChords_mem_rawLifts hT hg) (liftPoint_mem_points g z) m'
      (by rw [map_liftPoint hg, map_liftPoint hg']))
  · have hex : ∀ z : {z // z ∈ ChordDiagram.chordPoints T},
        ∃ u ∈ Raw.points S, Prod.map f id u = Prod.map some id z.1 := by
      intro z
      obtain ⟨c, hc, hcd⟩ := Diagram.exists_over_of_mem f hS (ChordDiagram.mk_partner_mem T z)
      have hm : Prod.map some id z.1 ∈ Sym2.map (Prod.map f id) c := by
        rw [hcd, Sym2.map_mk]
        exact Sym2.mem_mk_left _ _
      obtain ⟨u, hu, hue⟩ := Sym2.mem_map.1 hm
      exact ⟨u, Raw.mem_points.2 ⟨c, hc, hu⟩, hue⟩
    choose u hu hue using hex
    have hg : ∀ z, f (u z).1 = some z.1.1 := fun z => congrArg Prod.fst (hue z)
    have hpt : ∀ z, liftPoint (fun z => (u z).1) z = u z := fun z =>
      Prod.ext rfl (congrArg Prod.snd (hue z)).symm
    have hinj := Diagram.injOn_points_of_mem_rawLifts f hT hS
    refine ⟨fun z => (u z).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩, ?_⟩
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      simp only [liftChords, Finset.mem_image, Finset.mem_univ, true_and] at hc
      obtain ⟨z, rfl⟩ := hc
      obtain ⟨c, hc, hcd⟩ := Diagram.exists_over_of_mem f hS (ChordDiagram.mk_partner_mem T z)
      induction c using Sym2.ind with
      | _ a b =>
        have ha : a ∈ Raw.points S := Raw.mem_points.2 ⟨_, hc, Sym2.mem_mk_left a b⟩
        have hb : b ∈ Raw.points S := Raw.mem_points.2 ⟨_, hc, Sym2.mem_mk_right a b⟩
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hcd
        rw [hpt, hpt]
        rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [hinj (hu z) ha ((hue z).trans h1.symm),
            hinj (hu _) hb ((hue _).trans h2.symm)]
        · rwa [hinj (hu z) hb ((hue z).trans h2.symm),
            hinj (hu _) ha ((hue _).trans h1.symm), Sym2.eq_swap]
    · rw [((Diagram.mem_rawLifts f).1 hS).1,
        ((Diagram.mem_rawLifts f).1 (liftChords_mem_rawLifts hT hg)).1]

variable (k : Type*) [CommRing k]

/-- The homomorphism to Jacobi diagrams on a diagram. -/
theorem strandClassHom_of (D : Diagram ι) :
    strandClassHom k ι (ChordAlgebra.of k ι D) = diagramClass k _ D :=
  strandClass_of k _ (fun _ => Or.inl rfl) D

/-- Cabling of chord diagrams becomes lifting of the legs. -/
theorem strandClassHom_pull (f : κ → Option ι) (x : ChordAlgebra k ι) :
    strandClassHom k κ (ChordAlgebra.pull k f x) =
      liftSites k (fun _ : ι => SiteKind.interval) (fun _ : κ => SiteKind.interval) f
        (fun _ => Or.inl rfl) (fun _ _ _ => rfl) (strandClassHom k ι x) := by
  induction x using ChordAlgebra.induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of c D =>
    simp only [map_smul]
    refine congrArg (fun z => c • z) ?_
    have hD := isChordSet_of_isValid D.isValid_chords
    rw [strandClassHom_of, diagramClass, chordTangleClass, dif_pos D.isValid_chords,
      liftSites_of, ChordAlgebra.pull, ChordAlgebra.lift_of]
    show strandClassHom k κ (((D.lifts f).map (ChordAlgebra.of k κ)).sum) = _
    rw [Diagram.lifts, Multiset.map_map, map_multiset_sum, Multiset.map_map]
    show (∑ S ∈ Diagram.rawLifts f D.chords,
      strandClassHom k κ (ChordAlgebra.of k κ (Diagram.ofRaw S))) = _
    rw [sum_rawLifts_eq D.isValid_chords, Finset.sum_filter, liftSum]
    refine Finset.sum_congr rfl fun g _ => ?_
    let D₀ := strandTangle (ChordDiagram.partner D.chords) hD.partner_involutive hD.partner_ne
      Subtype.val Subtype.val_injective
    have hl := isStrandList_strandList (fun z : {z // z ∈ ChordDiagram.chordPoints D.chords} =>
      z.1) Subtype.val_injective
    have hiff : (∀ z, f (g z) = some z.1.1) ↔ IsSiteLift f D₀ g :=
      ⟨fun h s z hz => by rw [h z, ((hl s).mem_iff z).1 hz],
        fun h z => h z.1.1 z (((hl _).mem_iff z).2 rfl)⟩
    by_cases hg : ∀ z, f (g z) = some z.1.1
    · rw [if_pos hg, dif_pos (hiff.1 hg), strandClassHom_of, diagramClass,
        chordTangleClass_ofRaw (Diagram.isValid_of_mem_rawLifts f D.isValid_chords
          (liftChords_mem_rawLifts D.isValid_chords hg)),
        chordTangleClass_eq (Diagram.isValid_of_mem_rawLifts f D.isValid_chords
          (liftChords_mem_rawLifts D.isValid_chords hg))
          (hτ := hD.partner_involutive) (hτ' := hD.partner_ne)
          (hpos := liftPoint_injective hg)
          (fun z => Finset.mem_image_of_mem _ (Finset.mem_univ z)) (fun z hz => ?_)]
      · refine Eq.symm (TangleSpace.of_iso (TangleDiagram.Iso.of_pair
          (D := strandTangle (ChordDiagram.partner D.chords) hD.partner_involutive
            hD.partner_ne (liftPoint g) (liftPoint_injective hg))
          (E := liftDiagram f D₀ g (hiff.1 hg)) (Equiv.refl (Fin 0)) (Equiv.refl _)
          (fun z => ?_) fun t => SiteKind.SameLegs.of_eq _ (Eq.trans ?_ (List.map_id _).symm)))
        · rcases z with ⟨v, -⟩ | l
          · exact v.elim0
          · rfl
        · refine IsStrandList.unique (pos := liftPoint g) (i := t) ⟨fun z => ?_, ?_⟩
            (isStrandList_strandList (liftPoint g) (liftPoint_injective hg) t)
          · exact mem_liftedLegs (hiff.1 hg)
          · show (liftedLegs f D₀ g t).Pairwise _
            unfold liftedLegs
            refine List.Pairwise.filter _ ?_
            cases f t with
            | none => exact List.Pairwise.nil
            | some s => exact (hl s).sorted
      · obtain ⟨c, hc, hzc⟩ := Raw.mem_points.1 hz
        simp only [liftChords, Finset.mem_image, Finset.mem_univ, true_and] at hc
        obtain ⟨w, rfl⟩ := hc
        rcases Sym2.mem_iff.1 hzc with rfl | rfl <;> exact ⟨_, rfl⟩
    · rw [if_neg hg, dif_neg (mt hiff.2 hg)]

end SkeinStructure.LoopExpansion
