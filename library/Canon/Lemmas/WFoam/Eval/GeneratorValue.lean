import Canon.Lemmas.WFoam.Eval.StandardFamily

/-!
# The values on the vertex and the cap

On the positive vertex the standard value is the vertex series placed on the two edges that merge
into the stem, and on the cap it is the cap series placed on the capped strand.

## Main results

* `WFoamB.ArrowSpace.value_vertex`, `WFoamB.ArrowSpace.value_cap`.
* `WFoamB.ArrowSpace.IsValueFamily.isVertexValue_foamValue`,
  `WFoamB.ArrowSpace.IsValueFamily.isPlacedOnStrands_capValue_foamValue`.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- Filling a frame that places is placing. -/
theorem fill_eq_placeMap (o : Bool) {F s : Diagram Unit} (hF : F.IsFrame n) {e : Fin n → End}
    (hs : s.Valid) (hb : ∀ x ∈ s.marks, x = Mark.wen) (he : ∀ i, ∃ t ∈ s.strands, t.1 = e i)
    (h : ∀ D : StrandDiagram n, D.fillIn F = StrandDiagram.place s e D) (x : ArrowAlgebra K n) :
    fill K o F x = placeMap K o s e hs hb he x := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb' => rw [map_add, map_add, ha, hb']
  | hof c D =>
    rw [map_smul, map_smul, fill_of K o hF, h]
    congr 1
    change _ = mk K o (Finsupp.mapDomain _ (MonoidAlgebra.single D (1 : K)).coeff)
    rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
    rfl

variable [CharZero K]

/-- The value on the positive vertex. -/
theorem value_vertex (o : Bool) (W : ℕ → Series K 2) (C : Series K 1) :
    value K o (BoxValues.standard W C) (WFoamB.vertex true) = fun m =>
      placeMap K o (WFoamB.vertex true) ![End.tangle 0, End.tangle 1] (by decide)
        (by decide) (by decide) (GradedCompletion.component (degreePart K 2) m (W 0)) := by
  let d : Diagram Bool := WFoamB.vertex true
  have : IsEmpty (Fin d.chords.length) := Fin.isEmpty'
  have : IsEmpty (Fin d.caps) := Fin.isEmpty'
  let e : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃ Fin 2 :=
    { toFun := fun x => x.elim (fun p => p.2) Fin.elim0
      invFun := fun j => Sum.inl (Sum.inr ⟨0, Nat.one_pos⟩, j)
      left_inv := by
        rintro (⟨c | v, j⟩ | k)
        · exact c.elim0
        · exact congrArg (fun v => Sum.inl (Sum.inr v, j)) (Fin.ext (Nat.lt_one_iff.1 v.2).symm)
        · exact k.elim0
      right_inv := fun j => rfl }
  have hd : d.Valid := by decide
  change value K o (BoxValues.standard W C) d = _
  rw [value, boxEval_eq K o _ _ hd.isLabelling_slotAt e]
  have hu : (Finset.univ : Finset ((Fin d.chords.length ⊕ Fin d.vertices.length) ⊕ Fin d.caps)) =
      {Sum.inl (Sum.inr ⟨0, Nat.one_pos⟩)} := by
    decide
  have hX : (BoxValues.standard W C).two d (Sum.inr ⟨0, Nat.one_pos⟩) = W 0 := by
    change switchSeries K ![false, false] (if true then W 0 else _) = W 0
    rw [if_pos rfl, show (![false, false] : Fin 2 → Bool) = fun _ => false from by decide,
      switchSeries_false]
  have hp : boxProd e.toEmbedding ((BoxValues.standard W C).two d)
      ((BoxValues.standard W C).one d) = W 0 := by
    unfold boxProd
    simp only [hu, Finset.noncommProd_singleton, boxTerm, hX]
    exact placeSeries_id _ _
  rw [hp]
  funext m
  refine fill_eq_placeMap o ((hd.isLabelling_slotAt.map e).isFrame) _ _ _ (fun D => ?_) _
  have hF : (d.frameWith fun x => (d.slotAt x).map e) = Diagram.mk 3 [true] 0
      [(End.tangle 0, [Mark.over 0], End.leg 0 2), (End.tangle 1, [Mark.over 1], End.leg 0 1),
        (End.leg 0 0, [], End.tangle 2)] [] (List.replicate 2 ()) := rfl
  rw [hF]
  unfold StrandDiagram.fillIn StrandDiagram.place Diagram.reword
  have f₀ : ((List.finRange 2).filter fun i =>
      ![End.tangle 0, End.tangle 1] i = End.tangle 0) = [0] := by decide
  have f₁ : ((List.finRange 2).filter fun i =>
      ![End.tangle 0, End.tangle 1] i = End.tangle 1) = [1] := by decide
  have f₂ : ((List.finRange 2).filter fun i =>
      ![End.tangle 0, End.tangle 1] i = End.leg 0 0) = [] := by decide
  simp [WFoamB.vertex, WFoamB.vertexOf, vertexEdge, slotWord, Diagram.setStrands,
    Diagram.setChords, f₀, f₁, f₂]
  rfl

/-- The value on the cap. -/
theorem value_cap (o : Bool) (W : ℕ → Series K 2) (C : Series K 1) :
    value K o (BoxValues.standard W C) WFoamB.cap = fun m =>
      placeMap K o (strands true 1) (fun j => End.tangle ((Function.Embedding.refl (Fin 1)) j))
        (valid_strands true 1) (bare_strands true 1) (strands_start true _)
        (GradedCompletion.component (degreePart K 1) m C) := by
  let d : Diagram Bool := WFoamB.cap
  have : IsEmpty (Fin d.chords.length) := Fin.isEmpty'
  have : IsEmpty (Fin d.vertices.length) := Fin.isEmpty'
  let e : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => Sum.inr ⟨0, Nat.one_pos⟩
      left_inv := by
        rintro (⟨c | v, j⟩ | k)
        · exact c.elim0
        · exact v.elim0
        · exact congrArg Sum.inr (Fin.ext (Nat.lt_one_iff.1 k.2).symm)
      right_inv := fun j => Subsingleton.elim _ _ }
  have hd : d.Valid := by decide
  change value K o (BoxValues.standard W C) d = _
  rw [value, boxEval_eq K o _ _ hd.isLabelling_slotAt e]
  have hu : (Finset.univ : Finset ((Fin d.chords.length ⊕ Fin d.vertices.length) ⊕ Fin d.caps)) =
      {Sum.inr ⟨0, Nat.one_pos⟩} := by
    decide
  have hX : (BoxValues.standard W C).one d ⟨0, Nat.one_pos⟩ = C := by
    change switchSeries K (fun _ => !d.isOut (End.cap 0)) C = C
    rw [show (fun _ : Fin 1 => !d.isOut (End.cap 0)) = fun _ => false from by decide,
      switchSeries_false]
  have hp : boxProd e.toEmbedding ((BoxValues.standard W C).two d)
      ((BoxValues.standard W C).one d) = C := by
    unfold boxProd
    simp only [hu, Finset.noncommProd_singleton, boxTerm, hX]
    exact (placeSeries_congr (f' := fun i : Fin 1 => i) _
      (funext fun _ => Subsingleton.elim _ _) _).trans (placeSeries_id _ _)
  rw [hp]
  funext m
  refine fill_eq_placeMap o ((hd.isLabelling_slotAt.map e).isFrame) _ _ _ (fun D => ?_) _
  have hF : (d.frameWith fun x => (d.slotAt x).map e) = Diagram.mk 1 [] 1
      [(End.tangle 0, [Mark.over 0], End.cap 0)] [] (List.replicate 1 ()) := rfl
  rw [hF]
  unfold StrandDiagram.fillIn StrandDiagram.place Diagram.reword
  simp [strands, slotWord, Diagram.setStrands, Diagram.setChords, List.finRange_succ]
  rfl

/-- The value of the family on the vertex is the vertex series. -/
theorem IsValueFamily.isVertexValue_foamValue {𝒳 : Set (BoxValues K)} (h : IsValueFamily 𝒳)
    {V : Series K 2} {C : Series K 1} (hX : BoxValues.standard (fun _ => V) C ∈ 𝒳) :
    IsVertexValue K true (foamValue (BoxValues.standard (fun _ => V) C)) V := by
  intro m
  obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective K _
    (GradedCompletion.component (degreePart K 2) m V)
  refine ⟨x, hx, ?_⟩
  change _ = (foamValue (BoxValues.standard (fun _ => V) C) _ (vertexGen true).2 m).1
  rw [h.coe_foamValue hX _ (show (WFoamB.vertex true : Diagram Bool).Valid by decide)
    (show (WFoamB.vertex true : Diagram Bool).WenFree by decide) rfl m, value_vertex]
  exact Eq.trans (by rfl) (congrArg (placeMap K true _ _ _ _ _) hx)

/-- The value of the family on the cap is the cap series. -/
theorem IsValueFamily.isPlacedOnStrands_capValue_foamValue {𝒳 : Set (BoxValues K)}
    (h : IsValueFamily 𝒳) {V : Series K 2} {C : Series K 1}
    (hX : BoxValues.standard (fun _ => V) C ∈ 𝒳) :
    IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) C
      (capValue K true (foamValue (BoxValues.standard (fun _ => V) C))) := by
  intro m
  change (foamValue (BoxValues.standard (fun _ => V) C) _ (capGen true).2 m).1 = _
  rw [h.coe_foamValue hX _ (show (WFoamB.cap : Diagram Bool).Valid by decide)
    (show (WFoamB.cap : Diagram Bool).WenFree by decide) rfl m, value_cap]

end ArrowSpace

end WFoamB
