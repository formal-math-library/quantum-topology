import Canon.Lemmas.WFoam.Classify.CappedStrand
import Canon.Lemmas.WFoam.Eval.CableFrame
import Canon.Lemmas.WFoam.StrandMap.CableSwitch
import Canon.Lemmas.WFoam.Classify.Generators
import Canon.Lemmas.WFoam.Translate.Cap
import Canon.Lemmas.WFoam.Unique.VertexEquation

/-!
# Unitarity and the cap equation from an expansion

The positive vertex wired stem to stem with the negative one unzips to two strands, and with a
cap on its stem it disc-unzips to two capped strands. For an expansion of orientable foams that
commutes with the operations of Theorem 4.23 of Bar-Natan and Dancso, *Finite type invariants of
w-knotted objects II*, these two diagrams give the equations (U) and (C) of Section 4.5 for the
series of the vertex and of the cap.

## Main results

* `WFoamB.IsHomomorphicExpansionOn.unitary_of_isVertexValue`: the equation (U), and
  `WFoamB.IsHomomorphicExpansionOn.isVertexSeries_of_isVertexValue`.
* `WFoamB.IsHomomorphicExpansionOn.capEquation_of_isVertexValue`: the equation (C), and
  `WFoamB.IsHomomorphicExpansionOn.isCapSeries_of_isVertexValue`.
-/

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace FoamValue StrandsPush
open GradedCompletion (component)

namespace Classify

/-- The positive vertex and the negative one, joined at their stems. -/
def stemPair : Diagram Bool :=
  Diagram.mk 4 [true, false] 0 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, [], End.leg 1 0), (End.leg 1 2, [], End.tangle 2),
    (End.leg 1 1, [], End.tangle 3)] [] []

/-- The wiring diagram that joins the stems of the two vertices. -/
def stemPairWiring :
    WiringDiagram [[false, false, true], [false, true, true]] [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 9, 8, 0, 1, 7, 6, 3, 2] 0 (by decide)

/-- The vertex of type `t` with a cap on its stem. -/
def cappedVertex (t : Bool) : Diagram Bool :=
  Diagram.mk 2 [t] 1 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, [], End.cap 0)] [] []

/-- The wiring diagram that caps the stem of a positive vertex. -/
def cappedVertexWiring : WiringDiagram [[false, false, true], [false]] [false, false] :=
  WiringDiagram.ofList [2, 3, 0, 1, 5, 4] 0 (by decide)

/-- The wiring diagram that caps the stem of a negative vertex, whose legs have the ends in the
other order. -/
def cappedNegativeVertexWiring : WiringDiagram [[true, false, false], [false]] [false, false] :=
  WiringDiagram.ofList [4, 3, 5, 1, 0, 2] 0 (by decide)

/-- Two capped strands, the cap of the first numbered last. -/
def twoCaps : StrandShape 2 where
  ends := 2
  caps := 2
  top := ![End.cap 1, End.cap 0]
  top_injective := by decide
  exists_top k hk := by
    rcases k with _ | _ | k
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · omega

/-- The wiring diagram of two caps on exchanged strands. -/
def twoCapsWiring : WiringDiagram [[false], [false]] [false, false] :=
  WiringDiagram.ofList [3, 2, 1, 0] 0 (by decide)

end Classify

namespace ArrowAlgebra

/-- At a vertex with edges merging into its stem no edge is switched. -/
theorem vertexSeries_merge {K : Type*} [Field K] [CharZero K] (V : Series K 2) (t : Bool) :
    vertexSeries K V t false false =
      if t then V else tailSignSeries K (fun _ => true) V := by
  rw [vertexSeries, show (![false, false] : Fin 2 → Bool) = fun _ => false from by decide,
    switchSeries_false]

end ArrowAlgebra

namespace ArrowSpace

open Classify

variable {K : Type*} [Field K] [CharZero K] (o : Bool)

/-- The value on the two vertices joined at their stems. -/
theorem value_stemPair (V : Series K 2) (C : Series K 1) :
    value K o (BoxValues.standard (fun _ => V) C) stemPair =
      fillSeries K o (Diagram.mk 4 [true, false] 0
        [(End.tangle 0, [Mark.over 0], End.leg 0 2), (End.tangle 1, [Mark.over 1], End.leg 0 1),
          (End.leg 0 0, [], End.leg 1 0), (End.leg 1 2, [Mark.over 2], End.tangle 2),
          (End.leg 1 1, [Mark.over 3], End.tangle 3)] [] (List.replicate 4 ()))
        (tensorSeries V (switchSeries K (fun _ => true) (tailSignSeries K (fun _ => true) V))) := by
  let d : Diagram Bool := stemPair
  have : IsEmpty (Fin d.chords.length) := Fin.isEmpty'
  have : IsEmpty (Fin d.caps) := Fin.isEmpty'
  let e : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃ Fin 4 :=
    ((Equiv.sumEmpty _ _).trans ((Equiv.emptySum _ _).prodCongr (Equiv.refl _))).trans
      finProdFinEquiv
  have hd : d.Valid := by decide
  change value K o (BoxValues.standard (fun _ => V) C) d = _
  rw [value, boxEval_eq K o _ _ hd.isLabelling_slotAt e]
  have hu : (Finset.univ : Finset ((Fin d.chords.length ⊕ Fin d.vertices.length) ⊕ Fin d.caps)) =
      insert (Sum.inl (Sum.inr ⟨0, by decide⟩)) {Sum.inl (Sum.inr ⟨1, by decide⟩)} := by
    decide
  have hX : (BoxValues.standard (fun _ => V) C).two d (Sum.inr ⟨0, by decide⟩) = V := by
    change switchSeries K ![false, false] (if true then V else _) = V
    rw [if_pos rfl, show (![false, false] : Fin 2 → Bool) = fun _ => false from by decide,
      switchSeries_false]
  have hX' : (BoxValues.standard (fun _ => V) C).two d (Sum.inr ⟨1, by decide⟩) =
      switchSeries K (fun _ => true) (tailSignSeries K (fun _ => true) V) := by
    change switchSeries K ![true, true] (if false then V else _) = _
    rw [if_neg Bool.false_ne_true,
      show (![true, true] : Fin 2 → Bool) = fun _ => true from by decide]
  have hp : boxProd e.toEmbedding ((BoxValues.standard (fun _ => V) C).two d)
      ((BoxValues.standard (fun _ => V) C).one d) =
      tensorSeries V (switchSeries K (fun _ => true) (tailSignSeries K (fun _ => true) V)) := by
    unfold boxProd
    simp only [hu]
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide), Finset.noncommProd_singleton]
    simp only [boxTerm, hX, hX', tensorSeries]
    exact congrArg₂ (· * ·) (placeSeries_congr _ (funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩) _)
      (placeSeries_congr _ (funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩) _)
  rw [hp]
  rfl

/-- The value on the vertex with a cap on its stem. -/
theorem value_cappedVertex (t : Bool) (V : Series K 2) (C : Series K 1) :
    value K o (BoxValues.standard (fun _ => V) C) (cappedVertex t) =
      fillSeries K o (Diagram.mk 2 [t] 1
        [(End.tangle 0, [Mark.over 0], End.leg 0 2), (End.tangle 1, [Mark.over 1], End.leg 0 1),
          (End.leg 0 0, [Mark.over 2], End.cap 0)] [] (List.replicate 3 ()))
        (tensorSeries (vertexSeries K V t false false) C) := by
  let d : Diagram Bool := cappedVertex t
  have : IsEmpty (Fin d.chords.length) := Fin.isEmpty'
  let e : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃ Fin 3 :=
    (Equiv.sumCongr (((Equiv.emptySum _ _).prodCongr (Equiv.refl _)).trans finProdFinEquiv)
      (Equiv.refl _)).trans finSumFinEquiv
  have hd : d.Valid := by cases t <;> decide
  change value K o (BoxValues.standard (fun _ => V) C) d = _
  rw [value, boxEval_eq K o _ _ hd.isLabelling_slotAt e]
  have hu : (Finset.univ : Finset ((Fin d.chords.length ⊕ Fin d.vertices.length) ⊕ Fin d.caps)) =
      insert (Sum.inl (Sum.inr ⟨0, Nat.one_pos⟩)) {Sum.inr ⟨0, Nat.one_pos⟩} := by
    change (Finset.univ : Finset ((Fin 0 ⊕ Fin 1) ⊕ Fin 1)) =
      insert (Sum.inl (Sum.inr 0)) {Sum.inr 0}
    decide
  have hX : (BoxValues.standard (fun _ => V) C).two d (Sum.inr ⟨0, Nat.one_pos⟩) =
      vertexSeries K V t false false := rfl
  have hX' : (BoxValues.standard (fun _ => V) C).one d ⟨0, Nat.one_pos⟩ = C := by
    change switchSeries K (fun _ => !d.isOut (End.cap 0)) C = C
    rw [show (fun _ : Fin 1 => !d.isOut (End.cap 0)) = fun _ => false from by cases t <;> decide,
      switchSeries_false]
  have hp : boxProd e.toEmbedding ((BoxValues.standard (fun _ => V) C).two d)
      ((BoxValues.standard (fun _ => V) C).one d) =
      tensorSeries (vertexSeries K V t false false) C := by
    unfold boxProd
    simp only [hu]
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp), Finset.noncommProd_singleton]
    simp only [boxTerm, hX, hX', tensorSeries]
    exact congrArg₂ (· * ·) (placeSeries_congr _ (funext <| Fin.forall_fin_two.2 ⟨rfl, rfl⟩) _)
      (placeSeries_congr _ (funext <| Fin.forall_fin_one.2 rfl) _)
  rw [hp]
  rfl

/-- The value on two capped strands. -/
theorem value_twoCaps (W : ℕ → Series K 2) (C : Series K 1) :
    value K o (BoxValues.standard W C) (twoCaps.skeleton.mapChords fun _ => true) =
      fillSeries K o twoCaps.frame (placeSeries K (![0] : Fin 1 → Fin 2) (by decide) C *
        placeSeries K (![1] : Fin 1 → Fin 2) (by decide) C) := by
  let d : Diagram Bool := twoCaps.skeleton.mapChords fun _ => true
  have : IsEmpty (Fin d.chords.length) := Fin.isEmpty'
  have : IsEmpty (Fin d.vertices.length) := Fin.isEmpty'
  let e : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) ≃ Fin 2 :=
    (Equiv.emptySum _ _).trans
      ((finCongr (show d.caps = 2 from rfl)).trans (Equiv.swap (0 : Fin 2) 1))
  have hd : d.Valid := by decide
  change value K o (BoxValues.standard W C) d = _
  rw [value, boxEval_eq K o _ _ hd.isLabelling_slotAt e]
  have hu : (Finset.univ : Finset ((Fin d.chords.length ⊕ Fin d.vertices.length) ⊕ Fin d.caps)) =
      insert (Sum.inr ⟨1, by decide⟩) {Sum.inr ⟨0, by decide⟩} := by
    decide
  have hX : ∀ k : Fin d.caps, (BoxValues.standard W C).one d k = C := fun k => by
    change switchSeries K (fun _ => !d.isOut (End.cap k.1)) C = C
    rw [show (fun _ : Fin 1 => !d.isOut (End.cap k.1)) = fun _ => false from by
      revert k; decide, switchSeries_false]
  have hp : boxProd e.toEmbedding ((BoxValues.standard W C).two d)
      ((BoxValues.standard W C).one d) =
      placeSeries K (![0] : Fin 1 → Fin 2) (by decide) C *
        placeSeries K (![1] : Fin 1 → Fin 2) (by decide) C := by
    unfold boxProd
    simp only [hu]
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide), Finset.noncommProd_singleton]
    simp only [boxTerm, hX]
    exact congrArg₂ (· * ·) (placeSeries_congr _ (funext <| Fin.forall_fin_one.2 rfl) _)
      (placeSeries_congr _ (funext <| Fin.forall_fin_one.2 rfl) _)
  rw [hp]
  rfl

end ArrowSpace

namespace IsHomomorphicExpansionOn

open Classify

variable {K : Type*} [Field K] [CharZero K]
  {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
  (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z) {V : Series K 2}

include hZ

/-- The value on a wiring of two generators with standard values is standard. -/
theorem hasValue_rewire_juxt {C : Series K 1} {a b d : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    (hS : Same (Diagram.rewire W (Diagram.juxt a b)) d) (hd : d.Valid)
    (h : HasValueO Z a (value K true (BoxValues.standard (fun _ => V) C) a))
    (h' : HasValueO Z b (value K true (BoxValues.standard (fun _ => V) C) b)) :
    HasValueO Z d (value K true (BoxValues.standard (fun _ => V) C) d) := by
  have hop := isOpCompatible_wTFo (Z := Z) (fun _ => False) fun β a hb => hZ.2 β a <| by
    rcases β with D | ⟨i, s⟩
    · exact wire_mem_capFreeWenjugationPositiveDiscOperations D
    · exact (hb i s rfl).elim
  have hj := ha.juxt hb
  have h2 := h.rewire_two hop W h'
  rw [properJuxt_of_valid ha hb, properOp_of_valid hj (hj.rewire W)] at h2
  have e : value K true (BoxValues.standard (fun _ => V) C) d = fun m =>
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ArrowSpace.rewire K true W
        (ArrowSpace.juxt K true (value K true (BoxValues.standard (fun _ => V) C) a p.1)
          (value K true (BoxValues.standard (fun _ => V) C) b p.2)) := by
    rw [← value_same K true _ (hj.rewire W) hd hS, value_rewire K true _ hj W]
    funext m
    rw [value_juxt K true _ ha hb, BoxValues.shift_standard]
    unfold juxtSeries
    rw [map_sum]
  rw [e]
  exact h2.congr (Cong.of _ _ ⟨hj.rewire W, hd, Or.inl hS⟩)

/-- **Unitarity from an expansion.** -/
theorem unitary_of_isVertexValue (hV : IsVertexValue K true Z V) :
    V * switchSeries K (fun _ => true) (tailSignSeries K (fun _ => true) V) = 1 := by
  set V' := switchSeries K (fun _ => true) (tailSignSeries K (fun _ => true) V)
  let C : Series K 1 := 1
  have hd : stemPair.Valid := by decide
  have h : HasValueO Z stemPair (value K true (BoxValues.standard (fun _ => V) C) stemPair) :=
    hZ.hasValue_rewire_juxt (a := vertexOf true true false false)
      (b := vertexOf false false true true) (by decide) (by decide) stemPairWiring (by decide) hd
      (hZ.hasValue_vertexOf hV C _ _ _ _) (hZ.hasValue_vertexOf hV C _ _ _ _)
  have hu := hZ.hasValue_aux h hd (i := Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) fun s hs =>
    ⟨fun _ e => absurd (Prod.mk.inj (Sum.inr.inj e)).1 Sum.inl_ne_inr, fun ε s' e hn => by
      obtain rfl : s = s' := (Prod.mk.inj (Sum.inr.inj e)).2
      obtain ⟨d', v, c, w, hd', hd'v, -, -, -, hc⟩ := hn
      have h0 : d'.caps = 0 := caps_eq_zero_of_isCapFree ⟨stemPair, by
        rw [← (hs : Quot.mk _ _ = s.1), skeleton_unit_skeleton, mk_skeleton_eq_mk _ hd], rfl⟩
        hd'v (by
          change Quot.mk _ _ = s.1
          rw [skeleton_unit_skeleton, mk_skeleton_eq_mk _ hd'v, hd'])
      have hlt : c < d'.caps := by
        refine lt_of_mem_skeletonEnds.2.2 (hd'v.1.mem_iff.1 ?_)
        rcases hc with hc | hc <;> exact List.mem_flatMap.2 ⟨_, hc, by simp⟩
      omega⟩
  -- two strands are left
  let D : Diagram Bool := Diagram.mk 4 [] 0
    [(End.tangle 0, [], End.tangle 2), (End.tangle 1, [], End.tangle 3)] [] []
  have hS : Same (ofoamAux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) stemPair) D := by decide
  have hD := hu.congr (Cong.of _ _ ⟨valid_ofoamAux hd _, by decide, Or.inl hS⟩)
  have hop := isOpCompatible_wTFo (Z := Z) (fun _ => False) fun β a hb => hZ.2 β a <| by
    rcases β with D | ⟨i, s⟩
    · exact wire_mem_capFreeWenjugationPositiveDiscOperations D
    · exact (hb i s rfl).elim
  have hF : (parallel false 2).frame.IsFrame 2 :=
    (parallel false 2).isFrame_frame (by decide)
  have h1 : HasValueO Z D (fillSeries K true (parallel false 2).frame (1 : Series K 2)) := by
    have := hasValue_bare (M := ORel) (u := ofoamAux) (G := fun g => foamGen (Sum.inl g)) hop hF
      pairWiring (by decide)
    rwa [properOp_of_valid valid_empty (by decide), rewire_pairWiring] at this
  have e := hD.unique h1
  rw [value_stemPair] at e
  refine GradedCompletion.ext fun m => injective_placeMap_strands K true (n := 2) ?_
  rw [← fill_frame_parallel, ← fill_frame_parallel]
  refine Eq.trans ?_ (congrFun e m)
  rw [mul_eq_rewordSeries_tensorSeries, component_rewordSeries,
    ← fill_regroup K true hF (isRewiring_mergeRewire 2)]
  simp only [fillSeries]
  rw [aux_unzip_fill K true (f := fun i : Fin 4 => i) (c₀ := fun i => i) (c₁ := fun i => i)
    (v := 0) (v' := 1) (w := []) (n := 4) (m := 4)
    (by refine ⟨?_, ?_, ?_⟩ <;> first | decide | (unfold HasSkeleton; decide))
    (by decide) (by decide) (fun i j => by simp [eq_comm])
    (fun i hi => absurd hi List.not_mem_nil) (fun i _ => rfl)
    (by refine ⟨?_, ?_, ?_⟩ <;> first | decide | (unfold HasSkeleton; decide)), cable_id]
  exact congrArg (fun F => fill K true F _) (by decide)

/-- **The cap equation at a vertex of type `t`**, if `Z` also commutes with the disc unzip of
the vertex of that type with a cap on its stem, as an operation in `P`. -/
theorem capEquation_of_discUnzip {P : Set oSkeletonSig.2.1} (hP : IsHomomorphicExpansionOn K P Z)
    (t : Bool) (hmem : ∀ s : oSkeletonSig.Kind, IsOnSkeleton true s (cappedVertex t).skeleton →
      Sum.inr (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))), s) ∈ P)
    (hV : IsVertexValue K true Z V) {C : Series K 1}
    (hC : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) C (capValue K true Z))
    (d : ℕ) : component (degreePart K 2) d
      (vertexSeries K V t false false * cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) C -
        placeSeries K ![0] (by decide) C * placeSeries K ![1] (by decide) C) ∈ capKilled K 2 := by
  have hcap : HasValueO Z WFoamB.cap
      (value K true (BoxValues.standard (fun _ => V) C) WFoamB.cap) := by
    refine ⟨(capGen true).1, (capGen true).2, rfl, funext fun m => ?_⟩
    rw [value_cap]
    exact hC m
  have hd : (cappedVertex t).Valid := by cases t <;> decide
  have h : HasValueO Z (cappedVertex t)
      (value K true (BoxValues.standard (fun _ => V) C) (cappedVertex t)) := by
    cases t
    · exact hZ.hasValue_rewire_juxt (a := vertexOf false true false false) (b := WFoamB.cap)
        (by decide) (by decide) cappedNegativeVertexWiring (by decide) hd
        (hZ.hasValue_vertexOf hV C _ _ _ _) hcap
    · exact hZ.hasValue_rewire_juxt (a := vertexOf true true false false) (b := WFoamB.cap)
        (by decide) (by decide) cappedVertexWiring (by decide) hd
        (hZ.hasValue_vertexOf hV C _ _ _ _) hcap
  have hu := hP.hasValue_aux h hd (i := Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) hmem
  let T : Diagram Bool := twoCaps.skeleton.mapChords fun _ => true
  have hT : T.Valid := by decide
  have hS : Same (ofoamAux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) (cappedVertex t)) T := by
    cases t <;> decide
  have hD := hu.congr (Cong.of _ _ ⟨valid_ofoamAux hd _, hT, Or.inl hS⟩)
  have hT' := hZ.hasValue_rewire_juxt (d := T) (by decide) (by decide) twoCapsWiring (by decide)
    hT hcap hcap
  have e := hD.unique hT'
  rw [value_cappedVertex, value_twoCaps] at e
  generalize vertexSeries K V t false false = X at e ⊢
  have hv : twoCaps.skeleton.Valid := by decide
  obtain ⟨Φ, hΦ⟩ := exists_comp_placeMap K true twoCaps hv (capKilled K 2).mkQ (by
    rintro D ⟨j, k, u, a, -, e⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨D, j, u, a, e, rfl⟩))
  have hΦ' : ∀ x, Φ (fill K true twoCaps.frame x) = (capKilled K 2).mkQ x := fun x => by
    rw [fill_frame K true twoCaps hv]
    exact (hΦ 2 (Function.Embedding.refl _) x).trans
      (congrArg _ (placeHom_id (Function.Embedding.refl (Fin 2)).injective x))
  have e' : fill K true twoCaps.frame (component (degreePart K 2) d
      (X * cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) C)) =
      fill K true twoCaps.frame (component (degreePart K 2) d
        (placeSeries K ![0] (by decide) C * placeSeries K ![1] (by decide) C)) := by
    refine Eq.trans ?_ (congrFun e d)
    rw [mul_eq_rewordSeries_tensorSeries, component_rewordSeries,
      ← fill_regroup K true (twoCaps.isFrame_frame hv) (isRewiring_mergeRewire 2)]
    have hcable : tensorSeries X (cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) C) =
        cableSeries K (![0, 1, 2, 2] : Fin 4 → Fin 3) (tensorSeries X C) := by
      conv_lhs => rw [← cableSeries_id X]
      rw [← cableSeries_tensorSeries]
      exact congrArg (fun f => cableSeries K f (tensorSeries X C)) (by decide)
    rw [hcable, component_cableSeries]
    simp only [fillSeries]
    rw [aux_discUnzip_fill K true (c₀ := (![0, 1, 3] : Fin 3 → Fin 4))
      (c₁ := (![0, 1, 2] : Fin 3 → Fin 4)) (f := (![0, 1, 2, 2] : Fin 4 → Fin 3))
      (v := 0) (c := 0) (w := [Mark.over 2]) (n := 3) (m := 4)
      (by cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
        first | decide | (unfold HasSkeleton; decide)) (by cases t <;> decide)
      (by cases t <;> decide) (by decide) (by decide) (by decide)
      (by cases t <;> refine ⟨?_, ?_, ?_⟩ <;> first | decide | (unfold HasSkeleton; decide))]
    exact congrArg (fun F => fill K true F _) (by cases t <;> decide)
  have e'' := congrArg Φ e'
  rw [hΦ', hΦ', Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at e''
  rwa [map_sub]

/-- **The cap equation from an expansion.** -/
theorem capEquation_of_isVertexValue (hV : IsVertexValue K true Z V) {C : Series K 1}
    (hC : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) C (capValue K true Z))
    (d : ℕ) : component (degreePart K 2) d
      (V * cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) C -
        placeSeries K ![0] (by decide) C * placeSeries K ![1] (by decide) C) ∈ capKilled K 2 := by
  have h := hZ.capEquation_of_discUnzip hZ true (fun s hs =>
    ⟨fun _ e => absurd (Prod.mk.inj (Sum.inr.inj e)).1 Sum.inl_ne_inr, fun ε s' e hn => by
      obtain rfl : s = s' := (Prod.mk.inj (Sum.inr.inj e)).2
      obtain ⟨d', v, c, w, hd', hd'v, -, -, ht, hc⟩ := hn
      have hd : (cappedVertex true).Valid := by decide
      have hv : d'.vertices = [true] := (Skeleton.same_skeleton_of_mk_eq_orientable hd'v hd
        (hd'.symm.trans (by
          rw [← (hs : Quot.mk _ _ = s.1), skeleton_unit_skeleton,
            mk_skeleton_eq_mk _ hd]))).2.1.symm
      rcases v with _ | v <;> simp [hv] at ht⟩) hV hC d
  rwa [vertexSeries_merge, if_pos rfl] at h

/-- **The exponential of wheels on the cap satisfies the equations of a cap series.** -/
theorem isCapSeries_of_isVertexValue (hV : IsVertexValue K true Z V) {g : KV.Ass K (Fin 1)}
    (hC : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
      (GradedCompletion.exp (wheelsOfTr (KV.tr.mk g))) (capValue K true Z)) :
    IsCapSeries V (GradedCompletion.exp (wheelsOfTr (KV.tr.mk g))) where
  component_zero := GradedCompletion.component_zero_exp _
  commute := commute_crossingSeries_placeSeries_exp_wheelSum g
  equation := hZ.capEquation_of_isVertexValue hV hC

/-- **A v-small value on the vertex satisfies R4 and unitarity.** -/
theorem isVertexSeries_of_isVertexValue (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Z α x))
    {b : KV.tr K (Fin 2)} {D : KV.tder K 2}
    (hV : IsVertexValue K true Z (GradedCompletion.exp (wheelsOfTr b + upper D 0))) :
    IsVertexSeries (GradedCompletion.exp (wheelsOfTr b + upper D 0)) where
  component_zero := GradedCompletion.component_zero_exp _
  r4 := hZ.vertex_r4 wire_mem_capFreeWenjugationPositiveDiscOperations (fun _ => hg _ _) hV
  unitary := hZ.unitary_of_isVertexValue hV

end IsHomomorphicExpansionOn

end WFoamB
