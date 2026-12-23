import Canon.Lemmas.WFoam.Classify.Equations
import Canon.Lemmas.WFoam.Wen.Generators

/-!
# Unitarity and the cap equation for w-tangled foams

For a homomorphic expansion of w-tangled foams the two diagrams of
`Canon.Lemmas.WFoam.Classify.Equations`, two vertices joined at their stems and a vertex with a
cap on its stem, unzip to two strands, open and capped. They give the equations (U) and (C) of
Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, Section 4.4, for the
series of the vertex and of the cap.

## Main results

* `WFoamB.IsHomomorphicExpansion.isVertexSeries_of_isVertexValue`.
* `WFoamB.IsHomomorphicExpansion.isCapSeries_of_isVertexValue`.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace FoamValue StrandsPush
open GradedCompletion (component)

namespace IsHomomorphicExpansion

open Classify

variable {K : Type*} [Field K] [CharZero K]
  {Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
  (hZ : IsHomomorphicExpansion K Z) {V : Series K 2}

include hZ

/-- The value on a wiring of two generators with standard values is standard. -/
theorem hasValue_rewire_juxt {C : Series K 1} {a b d : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    (hS : Same (Diagram.rewire W (Diagram.juxt a b)) d) (hd : d.Valid)
    (h : HasValueW Z a (value K false (BoxValues.standard (fun _ => V) C) a))
    (h' : HasValueW Z b (value K false (BoxValues.standard (fun _ => V) C) b)) :
    HasValueW Z d (value K false (BoxValues.standard (fun _ => V) C) d) := by
  have hop := isOpCompatible_wTF hZ.2.1
  have hj := ha.juxt hb
  have h2 := h.rewire_two hop W h'
  rw [properJuxt_of_valid ha hb, properOp_of_valid hj (hj.rewire W)] at h2
  have e : value K false (BoxValues.standard (fun _ => V) C) d = fun m =>
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ArrowSpace.rewire K false W
        (ArrowSpace.juxt K false (value K false (BoxValues.standard (fun _ => V) C) a p.1)
          (value K false (BoxValues.standard (fun _ => V) C) b p.2)) := by
    rw [← value_same K false _ (hj.rewire W) hd hS, value_rewire K false _ hj W]
    funext m
    rw [value_juxt K false _ ha hb, BoxValues.shift_standard]
    unfold juxtSeries
    rw [map_sum]
  rw [e]
  exact h2.congr (Cong.of _ _ (Or.inl ⟨hj.rewire W, hd, Or.inl hS⟩))

/-- **Unitarity from an expansion.** -/
theorem unitary_of_isVertexValue (hV : IsVertexValue K false Z V) :
    V * switchSeries K (fun _ => true) (tailSignSeries K (fun _ => true) V) = 1 := by
  set V' := switchSeries K (fun _ => true) (tailSignSeries K (fun _ => true) V)
  let C : Series K 1 := 1
  have hd : stemPair.Valid := by decide
  have h : HasValueW Z stemPair (value K false (BoxValues.standard (fun _ => V) C) stemPair) :=
    hZ.hasValue_rewire_juxt (a := vertexOf true true false false)
      (b := vertexOf false false true true) (by decide) (by decide) stemPairWiring (by decide) hd
      (hZ.hasValue_vertexOf hV C _ _ _ _) (hZ.hasValue_vertexOf hV C _ _ _ _)
  have hu := hZ.hasValue_aux h hd (Sum.inr (Sum.inl (End.leg 0 0)))
  have hfd : (foamAux (Sum.inr (Sum.inl (End.leg 0 0))) stemPair).Valid :=
    valid_ofoamAux hd (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
  -- two strands are left
  let D : Diagram Bool := Diagram.mk 4 [] 0
    [(End.tangle 0, [], End.tangle 2), (End.tangle 1, [], End.tangle 3)] [] []
  have hS : Same (foamAux (Sum.inr (Sum.inl (End.leg 0 0))) stemPair) D := by decide
  have hD := hu.congr (Cong.of _ _ (Or.inl ⟨hfd, by decide, Or.inl hS⟩))
  have hop := isOpCompatible_wTF hZ.2.1
  have hF : (parallel false 2).frame.IsFrame 2 :=
    (parallel false 2).isFrame_frame (by decide)
  have h1 : HasValueW Z D (fillSeries K false (parallel false 2).frame (1 : Series K 2)) := by
    have := hasValue_bare (M := WRel) (u := foamAux) (G := foamGen) hop hF
      pairWiring (by decide)
    rwa [properOp_of_valid valid_empty (by decide), rewire_pairWiring] at this
  have e := hD.unique h1
  rw [value_stemPair] at e
  refine GradedCompletion.ext fun m => injective_placeMap_strands K false (n := 2) ?_
  rw [← fill_frame_parallel, ← fill_frame_parallel]
  refine Eq.trans ?_ (congrFun e m)
  rw [mul_eq_rewordSeries_tensorSeries, component_rewordSeries,
    ← fill_regroup K false hF (isRewiring_mergeRewire 2)]
  simp only [fillSeries]
  rw [aux_unzip_fill K false (f := fun i : Fin 4 => i) (c₀ := fun i => i) (c₁ := fun i => i)
    (v := 0) (v' := 1) (w := []) (n := 4) (m := 4)
    (by refine ⟨?_, ?_, ?_⟩ <;> first | decide | (unfold HasSkeleton; decide))
    (by decide) (by decide) (fun i j => by simp [eq_comm])
    (fun i hi => absurd hi List.not_mem_nil) (fun i _ => rfl)
    (by refine ⟨?_, ?_, ?_⟩ <;> first | decide | (unfold HasSkeleton; decide)), cable_id]
  exact congrArg (fun F => fill K false F _) (by decide)

/-- **The cap equation from an expansion.** -/
theorem capEquation_of_isVertexValue (hV : IsVertexValue K false Z V) {C : Series K 1}
    (hC : IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1)) C (capValue K false Z))
    (d : ℕ) : component (degreePart K 2) d
      (V * cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) C -
        placeSeries K ![0] (by decide) C * placeSeries K ![1] (by decide) C) ∈ capKilled K 2 := by
  have hcap := hasValueW_cap (V := V) hC
  have hd : (cappedVertex true).Valid := by decide
  have h : HasValueW Z (cappedVertex true)
      (value K false (BoxValues.standard (fun _ => V) C) (cappedVertex true)) :=
    hZ.hasValue_rewire_juxt (a := vertexOf true true false false) (b := WFoamB.cap)
      (by decide) (by decide) cappedVertexWiring (by decide) hd
      (hZ.hasValue_vertexOf hV C _ _ _ _) hcap
  have hu := hZ.hasValue_aux h hd (Sum.inr (Sum.inl (End.leg 0 0)))
  have hfd : (foamAux (Sum.inr (Sum.inl (End.leg 0 0))) (cappedVertex true)).Valid :=
    valid_ofoamAux hd (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
  let T : Diagram Bool := twoCaps.skeleton.mapChords fun _ => true
  have hT : T.Valid := by decide
  have hS : Same (foamAux (Sum.inr (Sum.inl (End.leg 0 0))) (cappedVertex true)) T := by decide
  have hD := hu.congr (Cong.of _ _ (Or.inl ⟨hfd, hT, Or.inl hS⟩))
  have hT' := hZ.hasValue_rewire_juxt (d := T) (by decide) (by decide) twoCapsWiring (by decide)
    hT hcap hcap
  have e := hD.unique hT'
  rw [value_cappedVertex, vertexSeries_merge, if_pos rfl, value_twoCaps] at e
  have hv : twoCaps.skeleton.Valid := by decide
  obtain ⟨Φ, hΦ⟩ := exists_comp_placeMap K false twoCaps hv (capKilled K 2).mkQ (by
    rintro D ⟨j, k, u, a, -, e⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨D, j, u, a, e, rfl⟩))
  have hΦ' : ∀ x, Φ (fill K false twoCaps.frame x) = (capKilled K 2).mkQ x := fun x => by
    rw [fill_frame K false twoCaps hv]
    exact (hΦ 2 (Function.Embedding.refl _) x).trans
      (congrArg _ (placeHom_id (Function.Embedding.refl (Fin 2)).injective x))
  have e' : fill K false twoCaps.frame (component (degreePart K 2) d
      (V * cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) C)) =
      fill K false twoCaps.frame (component (degreePart K 2) d
        (placeSeries K ![0] (by decide) C * placeSeries K ![1] (by decide) C)) := by
    refine Eq.trans ?_ (congrFun e d)
    rw [mul_eq_rewordSeries_tensorSeries, component_rewordSeries,
      ← fill_regroup K false (twoCaps.isFrame_frame hv) (isRewiring_mergeRewire 2)]
    have hcable : tensorSeries V (cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) C) =
        cableSeries K (![0, 1, 2, 2] : Fin 4 → Fin 3) (tensorSeries V C) := by
      conv_lhs => rw [← cableSeries_id V]
      rw [← cableSeries_tensorSeries]
      exact congrArg (fun f => cableSeries K f (tensorSeries V C)) (by decide)
    rw [hcable, component_cableSeries]
    simp only [fillSeries]
    rw [aux_discUnzip_fill K false (c₀ := (![0, 1, 3] : Fin 3 → Fin 4))
      (c₁ := (![0, 1, 2] : Fin 3 → Fin 4)) (f := (![0, 1, 2, 2] : Fin 4 → Fin 3))
      (v := 0) (c := 0) (w := [Mark.over 2]) (n := 3) (m := 4)
      (by refine ⟨?_, ?_, ?_⟩ <;> first | decide | (unfold HasSkeleton; decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by refine ⟨?_, ?_, ?_⟩ <;> first | decide | (unfold HasSkeleton; decide))]
    exact congrArg (fun F => fill K false F _) (by decide)
  have e'' := congrArg Φ e'
  rw [hΦ', hΦ', Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at e''
  rwa [map_sub]

/-- **The exponential of wheels on the cap satisfies the equations of a cap series.** -/
theorem isCapSeries_of_isVertexValue (hV : IsVertexValue K false Z V) {g : KV.Ass K (Fin 1)}
    (hC : IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1))
      (GradedCompletion.exp (wheelsOfTr (KV.tr.mk g))) (capValue K false Z)) :
    IsCapSeries V (GradedCompletion.exp (wheelsOfTr (KV.tr.mk g))) where
  component_zero := GradedCompletion.component_zero_exp _
  commute := commute_crossingSeries_placeSeries_exp_wheelSum g
  equation := hZ.capEquation_of_isVertexValue hV hC

/-- **A v-small value on the vertex satisfies R4 and unitarity.** -/
theorem isVertexSeries_of_isVertexValue
    (hg : ∀ g, ArrowSpace.IsGroupLike K false (Z (wTF.gen g).1 (wTF.gen g).2))
    {b : KV.tr K (Fin 2)} {D : KV.tder K 2}
    (hV : IsVertexValue K false Z (GradedCompletion.exp (wheelsOfTr b + upper D 0))) :
    IsVertexSeries (GradedCompletion.exp (wheelsOfTr b + upper D 0)) where
  component_zero := GradedCompletion.component_zero_exp _
  r4 := hZ.vertex_r4 hg hV
  unitary := hZ.unitary_of_isVertexValue hV

end IsHomomorphicExpansion

end WFoamB
