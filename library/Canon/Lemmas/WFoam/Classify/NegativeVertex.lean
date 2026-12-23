import Canon.Lemmas.WFoam.Classify.Equations

/-!
# The value on the negative vertex

Lemma 4.13 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*: an
expansion of orientable w-tangled foams that commutes with the unzip of edges has the inverse
`V⁻¹` of its value `V` on the positive vertex as its value on the negative vertex, the vertex at
which the stem splits into two edges.

## Main results

* `WFoamB.IsHomomorphicExpansionOn.exists_isPlaced_negativeVertex`.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace FoamValue
open GradedCompletion (component)

variable {K : Type*} [Field K] [CharZero K]

namespace ArrowSpace

/-- The value on the negative vertex, at which two edges leave the stem. -/
theorem value_vertex_false (o : Bool) (W : ℕ → Series K 2) (C : Series K 1) :
    value K o (BoxValues.standard W C) (WFoamB.vertex false) = fun m =>
      placeMap K o (WFoamB.vertex false) ![End.leg 0 2, End.leg 0 1] (by decide)
        (by decide) (by decide)
        (component (degreePart K 2) m (vertexSeries K (W 0) false true true)) := by
  let d : Diagram Bool := WFoamB.vertex false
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
  have hX : (BoxValues.standard W C).two d (Sum.inr ⟨0, Nat.one_pos⟩) =
      vertexSeries K (W 0) false true true := rfl
  have hp : boxProd e.toEmbedding ((BoxValues.standard W C).two d)
      ((BoxValues.standard W C).one d) = vertexSeries K (W 0) false true true := by
    unfold boxProd
    simp only [hu, Finset.noncommProd_singleton, boxTerm, hX]
    exact placeSeries_id _ _
  rw [hp]
  funext m
  refine fill_eq_placeMap o ((hd.isLabelling_slotAt.map e).isFrame) _ _ _ (fun D => ?_) _
  have hF : (d.frameWith fun x => (d.slotAt x).map e) = Diagram.mk 3 [false] 0
      [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, [Mark.over 1], End.tangle 1),
        (End.leg 0 2, [Mark.over 0], End.tangle 2)] [] (List.replicate 2 ()) := rfl
  rw [hF]
  unfold StrandDiagram.fillIn StrandDiagram.place Diagram.reword
  have f₀ : ((List.finRange 2).filter fun i =>
      ![End.leg 0 2, End.leg 0 1] i = End.tangle 0) = [] := by decide
  have f₁ : ((List.finRange 2).filter fun i =>
      ![End.leg 0 2, End.leg 0 1] i = End.leg 0 1) = [1] := by decide
  have f₂ : ((List.finRange 2).filter fun i =>
      ![End.leg 0 2, End.leg 0 1] i = End.leg 0 2) = [0] := by decide
  simp [WFoamB.vertex, WFoamB.vertexOf, vertexEdge, slotWord, Diagram.setStrands,
    Diagram.setChords, f₀, f₁, f₂]
  rfl

end ArrowSpace

namespace ArrowAlgebra

omit [CharZero K] in
/-- A right inverse of a series of arrow diagrams is a left inverse: the terms without arrows are
scalars. -/
theorem series_mul_eq_one_comm {n : ℕ} {V X : Series K n} (h : V * X = 1) : X * V = 1 := by
  obtain ⟨c, hc⟩ :=
    exists_eq_smul_one_of_mem_degreePart_zero (GradedCompletion.component_mem 0 V)
  have h0 := congrArg (component (degreePart K n) 0) h
  rw [GradedCompletion.component_zero_mul, hc, GradedCompletion.component_zero_one] at h0
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul, zero_mul] at h0
    exact GradedCompletion.ext fun d => eq_of_zero_eq_one h0 _ _
  have hu : IsUnit (c⁻¹ • V) := GradedCompletion.isUnit_of_component_zero_eq_one _ (by
    rw [map_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul])
  exact hu.mul_left_cancel (by rw [smul_mul_assoc, ← mul_assoc, h, one_mul, mul_one])

end ArrowAlgebra

/-- **The value on the negative vertex is the inverse of the value on the positive one** (Lemma
4.13): there is the two-sided inverse of the value `V` on the positive vertex, and placed on the
two edges that leave the negative vertex it is the value on that vertex. -/
theorem IsHomomorphicExpansionOn.exists_isPlaced_negativeVertex
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z)
    {V : Series K 2} (hV : IsVertexValue K true Z V) :
    ∃ X : Series K 2, V * X = 1 ∧ X * V = 1 ∧
      IsPlaced K true (WFoamB.vertex false) ![End.leg 0 2, End.leg 0 1] X
        (Z _ (wTFo.gen (Sum.inr (Sum.inl (false, false, true, true)))).2) := by
  have h := hZ.unitary_of_isVertexValue hV
  refine ⟨_, h, ArrowAlgebra.series_mul_eq_one_comm h, fun m => ?_⟩
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
    (component (degreePart K 2) m (switchSeries K (fun _ => true)
      (tailSignSeries K (fun _ => true) V)))
  refine ⟨x, hx, Eq.symm ?_⟩
  have e := congrFun ((hasValue_gen (Z := fun β x m => (Z β x m).1)
    (Sum.inr (Sum.inl (false, false, true, true)))).unique
      (hZ.hasValue_vertexOf hV 1 false false true true)) m
  refine e.trans ((congrFun (value_vertex_false true (fun _ => V) 1) m).trans ?_)
  refine Eq.trans ?_ (congrArg (placeMap K true (WFoamB.vertex false) ![End.leg 0 2, End.leg 0 1]
    (by decide) (by decide) (by decide)) hx.symm)
  simp only [vertexSeries, Bool.false_eq_true, if_false,
    show (![true, true] : Fin 2 → Bool) = fun _ => true from by decide]

end WFoamB
