import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Chords
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.StrandChord.RationalPart
import Canon.Lemmas.StrandChord.TurnLine

/-!
# Stacking of chord diagrams and of Jacobi diagrams on strands

On intervals the map from chord diagrams to Jacobi diagrams is multiplicative: the diagram on top
comes first along every strand in both products.

## Main definitions and results

* `SkeinStructure.LoopExpansion.strandClassHom`: the map as a homomorphism of algebras.
* `SkeinStructure.LoopExpansion.strandClass_mem_degreePart`: it keeps degrees.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi StrandChord

variable {k : Type*} [CommRing k] {ι : Type} [DecidableEq ι] {κ : ι → SiteKind}

/-- The class of a product of chord diagrams is the class of the stacked Jacobi diagram. -/
theorem diagramClass_mul (D E : Diagram ι) :
    diagramClass k κ (D * E) = TangleSpace.of k κ
      ((strandTangle (ChordDiagram.partner D.chords)
        (isChordSet_of_isValid D.isValid_chords).partner_involutive
        (isChordSet_of_isValid D.isValid_chords).partner_ne Subtype.val
        Subtype.val_injective).stack
      (strandTangle (ChordDiagram.partner E.chords)
        (isChordSet_of_isValid E.isValid_chords).partner_involutive
        (isChordSet_of_isValid E.isValid_chords).partner_ne Subtype.val
        Subtype.val_injective)) := by
  have hD := isChordSet_of_isValid D.isValid_chords
  have hE := isChordSet_of_isValid E.isValid_chords
  let pos : {z // z ∈ ChordDiagram.chordPoints D.chords} ⊕
      {z // z ∈ ChordDiagram.chordPoints E.chords} → ι × ℕ :=
    Sum.elim (fun z => (z.1.1, z.1.2 + E.count z.1.1)) Subtype.val
  have hbelow : ∀ z : {z // z ∈ ChordDiagram.chordPoints E.chords}, z.1.2 < E.count z.1.1 :=
    fun z => (E.mem_points_iff _ _).1 z.2
  have hpos : Function.Injective pos := by
    rintro (a | a) (b | b) h <;> simp only [pos, Sum.elim_inl, Sum.elim_inr] at h
    · have h1 : a.1.1 = b.1.1 := (congrArg Prod.fst h :)
      have h2 : a.1.2 + E.count a.1.1 = b.1.2 + E.count b.1.1 := (congrArg Prod.snd h :)
      rw [h1] at h2
      exact congrArg Sum.inl (Subtype.ext (Prod.ext h1 (by omega)))
    · have h1 : a.1.1 = b.1.1 := (congrArg Prod.fst h :)
      have h2 : a.1.2 + E.count a.1.1 = b.1.2 := (congrArg Prod.snd h :)
      have := hbelow b
      rw [h1] at h2
      omega
    · have h1 : a.1.1 = b.1.1 := (congrArg Prod.fst h :)
      have h2 : a.1.2 = b.1.2 + E.count b.1.1 := (congrArg Prod.snd h :)
      have := hbelow a
      rw [h1] at this
      omega
    · exact congrArg Sum.inr (Subtype.ext h)
  have hτ : Function.Involutive (Sum.map (ChordDiagram.partner D.chords)
      (ChordDiagram.partner E.chords)) := by
    rintro (z | z)
    · exact congrArg Sum.inl (hD.partner_involutive z)
    · exact congrArg Sum.inr (hE.partner_involutive z)
  have hτ' : ∀ a, Sum.map (ChordDiagram.partner D.chords)
      (ChordDiagram.partner E.chords) a ≠ a := by
    rintro (z | z) h
    · exact hD.partner_ne z (Sum.inl_injective h)
    · exact hE.partner_ne z (Sum.inr_injective h)
  rw [diagramClass, chordTangleClass_eq (Diagram.isValid_chords _) (hτ := hτ) (hτ' := hτ')
    (hpos := hpos) (fun a => ?_) (fun z hz => ?_)]
  · refine Eq.symm (TangleSpace.of_iso (TangleDiagram.Iso.of_pair
      (D := strandTangle _ hτ hτ' pos hpos)
      (E := (strandTangle _ hD.partner_involutive hD.partner_ne _ _).stack
        (strandTangle _ hE.partner_involutive hE.partner_ne _ _))
      (@Equiv.equivOfIsEmpty (Fin 0) (Fin 0 ⊕ Fin 0) _ _) (Equiv.refl _) (fun z => ?_) fun s => ?_))
    · rcases z with ⟨v, -⟩ | l
      · exact v.elim0
      · rcases l with l | l <;> rfl
    · refine SiteKind.SameLegs.of_eq _ (Eq.trans ?_ (List.map_id _).symm)
      refine IsStrandList.unique (pos := pos) (i := s) ?_ (isStrandList_strandList pos hpos s)
      have h := isStrandList_strandList
        (fun z : {z // z ∈ ChordDiagram.chordPoints D.chords} => z.1) Subtype.val_injective s
      have h' := isStrandList_strandList
        (fun z : {z // z ∈ ChordDiagram.chordPoints E.chords} => z.1) Subtype.val_injective s
      show IsStrandList pos s ((strandList (fun z : {z // z ∈ ChordDiagram.chordPoints D.chords} =>
          z.1) Subtype.val_injective s).map
          (Sum.inl (β := {z // z ∈ ChordDiagram.chordPoints E.chords})) ++
        (strandList (fun z : {z // z ∈ ChordDiagram.chordPoints E.chords} =>
          z.1) Subtype.val_injective s).map
          (Sum.inr (α := {z // z ∈ ChordDiagram.chordPoints D.chords})))
      refine ⟨fun a => ?_, List.pairwise_append.2 ⟨?_, ?_, ?_⟩⟩
      · rcases a with a | a
        · exact ⟨fun hm => (h.mem_iff a).1 ((List.mem_append.1 hm).elim
              (fun hm => (List.mem_map_of_injective Sum.inl_injective).1 hm)
              fun hm => by obtain ⟨y, -, e⟩ := List.mem_map.1 hm; cases e),
            fun e => List.mem_append_left _ (List.mem_map.2 ⟨a, (h.mem_iff a).2 e, rfl⟩)⟩
        · exact ⟨fun hm => (h'.mem_iff a).1 ((List.mem_append.1 hm).elim
              (fun hm => by obtain ⟨y, -, e⟩ := List.mem_map.1 hm; cases e)
              fun hm => (List.mem_map_of_injective Sum.inr_injective).1 hm),
            fun e => List.mem_append_right _ (List.mem_map.2 ⟨a, (h'.mem_iff a).2 e, rfl⟩)⟩
      · refine List.pairwise_map.2 (h.sorted.imp_of_mem fun {a b} ha hb hab => ?_)
        have ea := (h.mem_iff a).1 ha
        have eb := (h.mem_iff b).1 hb
        show b.1.2 + E.count b.1.1 < a.1.2 + E.count a.1.1
        rw [ea, eb]
        omega
      · exact List.pairwise_map.2 h'.sorted
      · intro a ha b hb
        obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
        obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
        have ea := (h.mem_iff a').1 ha'
        have eb := (h'.mem_iff b').1 hb'
        have := hbelow b'
        show b'.1.2 < a'.1.2 + E.count a'.1.1
        rw [eb] at this
        rw [ea]
        omega
  · rw [Diagram.chords_mul]
    rcases a with a | a
    · exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨_, ChordDiagram.mk_partner_mem D.chords a, Sym2.map_mk _ _ _⟩)
    · exact Finset.mem_union_left _ (ChordDiagram.mk_partner_mem E.chords a)
  · rw [Diagram.chords_mul, Raw.points_union, Raw.points_image, Finset.mem_union] at hz
    rcases hz with hz | hz
    · exact ⟨Sum.inr ⟨z, hz⟩, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨Sum.inl ⟨y, hy⟩, rfl⟩

/-- The class of a chord diagram on strands has its number of chords as degree. -/
theorem diagramClass_mem_degreePart (D : Diagram ι) :
    diagramClass k κ D ∈ TangleSpace.degreePart k κ D.degree := by
  rw [diagramClass, chordTangleClass, dif_pos D.isValid_chords]
  have key : (strandTangle (ChordDiagram.partner D.chords)
      (isChordSet_of_isValid D.isValid_chords).partner_involutive
      (isChordSet_of_isValid D.isValid_chords).partner_ne Subtype.val
      Subtype.val_injective).degree = D.degree := by
    have h : (Raw.points D.chords).card = 2 * D.chords.card :=
      Diagram.card_points_eq_two_mul_degree D
    show (Fintype.card (Fin 0) + Fintype.card {z // z ∈ Raw.points D.chords}) / 2 = D.chords.card
    rw [Fintype.card_fin, Fintype.card_coe, h]
    omega
  rw [← key]
  exact TangleSpace.of_mem_degreePart k κ _

variable (k κ) in
/-- A chord diagram and its class have the same degree. -/
theorem strandClass_mem_degreePart (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    {n : ℕ} {x : ChordAlgebra k ι} (hx : x ∈ ChordAlgebra.degreePart k ι n) :
    strandClass k κ hκ x ∈ TangleSpace.degreePart k κ n := by
  refine (Submodule.span_le (p := (TangleSpace.degreePart k κ n).comap
    (strandClass k κ hκ))).2 ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, strandClass_of, ← hD]
  exact diagramClass_mem_degreePart D

variable (k ι) in
/-- The homomorphism from chord diagrams on strands to Jacobi diagrams on intervals. -/
def strandClassHom :
    ChordAlgebra k ι →ₐ[k] TangleSpace k (fun _ : ι => SiteKind.interval) :=
  AlgHom.ofLinearMap (strandClass k _ fun _ => Or.inl rfl)
    (by
      rw [← map_one (ChordAlgebra.of k ι), strandClass_of, diagramClass]
      refine (chordTangleClass_eq (L := Empty) (τ := id) (hτ := fun x => x.elim)
        (hτ' := fun x => x.elim) (pos := fun x => x.elim) (hpos := fun x => x.elim)
        (Diagram.isValid_chords _) (fun x => x.elim) (fun z hz => ?_)).trans ?_
      · simp at hz
      · refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair
          (@Equiv.equivOfIsEmpty Empty (Fin 0) _ _) (show Empty ≃ Empty from Equiv.refl _)
          (fun z => ?_) fun s => SiteKind.SameLegs.of_eq _ ?_)
        · rcases z with ⟨v, -⟩ | l
          · exact v.elim
          · exact l.elim
        · exact (List.eq_nil_iff_forall_not_mem.2 fun x => x.elim).trans
            (List.eq_nil_iff_forall_not_mem.2 fun x => x.elim).symm)
    (fun x y => by
      induction x using ChordAlgebra.induction_smul_of with
      | zero => rw [zero_mul, map_zero, zero_mul]
      | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
      | smul_of c D =>
        induction y using ChordAlgebra.induction_smul_of with
        | zero => rw [mul_zero, map_zero, mul_zero]
        | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
        | smul_of e E =>
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, ← map_mul,
            strandClass_of]
          refine congrArg (fun z => e • c • z) ((diagramClass_mul D E).trans ?_)
          rw [diagramClass, diagramClass, chordTangleClass, chordTangleClass,
            dif_pos D.isValid_chords, dif_pos E.isValid_chords]
          exact (TangleSpace.stack_of_of k _ _ _ _).symm)

end SkeinStructure.LoopExpansion
