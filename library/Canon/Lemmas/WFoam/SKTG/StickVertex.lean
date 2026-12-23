import Canon.Lemmas.WFoam.SKTG.StickStub
import Canon.Lemmas.WFoam.SKTG.VertexDelete
import Canon.Lemmas.WFoam.Eval.GeneratorValue
import Canon.Lemmas.WFoam.Eval.CrossingEquations
import Canon.Lemmas.WFoam.Eval.VertexSlide
import Canon.Lemmas.WFoam.StrandMap.CableSwitch

/-!
# The box at the vertex of a stick-on leaves no trace

The stuck edge is one of the two edges of the new foam vertex with a slot. The terms of the box
with an arrow end on it give zero, and those without one are the box with this strand deleted,
which is `1`.

## Main results

* `WFoamB.StickShape.toOpened_stickRewire_vertex`.
-/

namespace WFoamB

open Diagram ArrowFlow ArrowAlgebra ArrowSpace

namespace ArrowAlgebra

open StrandDiagram

variable {K : Type*} [Field K]

/-- Deleting the strand other than `j` of a diagram on two strands. -/
theorem cable_single_of (j : Fin 2) (D : StrandDiagram 2) :
    ((∀ i, i ≠ j → D.1 i = []) → ∃ D' : StrandDiagram 1, D'.1 0 = D.1 j ∧
        D'.degree = D.degree ∧ cable K ![j] (ArrowAlgebra.of K D) = ArrowAlgebra.of K D') ∧
      (¬(∀ i, i ≠ j → D.1 i = []) → cable K ![j] (ArrowAlgebra.of K D) = 0) := by
  classical
  set L₀ : Fin D.degree ⊕ Fin D.degree → Fin 1 := fun _ => 0
  have hlift : ∀ z i, z ∈ D.1 i → liftAt L₀ z = some 0 := fun z i hz => by
    obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
    exact liftAt_endOf _ x
  have hval : ∀ i, (D.1 i).filter (fun z => decide (liftAt L₀ z = some 0)) = D.1 i := fun i =>
    List.filter_eq_self.2 fun z hz => decide_eq_true (hlift z i hz)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hL : IsLift (![j] : Fin 1 → Fin 2) L₀ D := fun i z hz => by
      obtain rfl : i = j := by
        by_contra hi
        rw [h i hi] at hz
        exact List.not_mem_nil hz
      rw [hlift z i hz]
      rfl
    refine ⟨liftTo ![j] L₀ D, ?_, degree_liftTo hL, ?_⟩
    · rw [liftTo_val hL]
      exact hval j
    · rw [cable_of _ D rfl, liftSum, Finset.sum_eq_single_of_mem L₀
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL⟩) fun L _ hne =>
          absurd (funext fun x => Subsingleton.elim _ _) hne]
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    have hnL : ∀ L : Fin D.degree ⊕ Fin D.degree → Fin 1,
        ¬IsLift (![j] : Fin 1 → Fin 2) L D := fun L hL => by
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
      obtain rfl : L = L₀ := funext fun x => Subsingleton.elim _ _
      have := hL i z hz
      rw [hlift z i hz] at this
      exact hi (Option.some.inj this).symm
    rw [cable_of _ D rfl, liftSum,
      Finset.filter_eq_empty_iff.2 fun L _ => hnL L, Finset.sum_empty]

end ArrowAlgebra

namespace StickShape

open ChordRel

variable {K : Type*} [Field K] (S : StickShape)

/-- The slot at a leg of the vertex. -/
def legSlot (l : Leg) : List Mark :=
  if l = 2 then [Mark.over 0] else if l = 1 then [Mark.over 1] else []

/-- The marks at a leg of the vertex in a term of its box. -/
def legWord (D : StrandDiagram 2) (l : Leg) : List Mark :=
  if l = 2 then (D.1 0).map endMark
  else if l = 1 then (D.1 1).map endMark else []

/-- The frame of the vertex. -/
def vertexSlots : Diagram Unit :=
  S.vertexDiagram (legSlot S.la) (legSlot S.lb) (legSlot S.lS) (List.replicate 2 ())

/-- A term in the frame of the vertex. -/
theorem fillIn_vertexSlots (D : StrandDiagram 2) :
    D.fillIn S.vertexSlots = S.vertexDiagram (legWord D S.la) (legWord D S.lb) (legWord D S.lS)
      (List.replicate D.degree ()) := by
  have hw : ∀ l, (legSlot l).flatMap
      (Diagram.slotWord fun i => (D.1 i).map endMark) = legWord D l := fun l => by
    unfold legSlot legWord
    split_ifs
    · exact (List.flatMap_singleton _ _).trans (slotWord_over _ (0 : Fin 2))
    · exact (List.flatMap_singleton _ _).trans (slotWord_over _ (1 : Fin 2))
    · rfl
  cases hb : S.β <;>
    simp [StrandDiagram.fillIn, vertexSlots, vertexDiagram, Diagram.reword, hb, hw]

variable [CharZero K]

/-- The value of the bare vertex fills its frame. -/
theorem value_bareVertex (W : ℕ → Series K 2) (C : Series K 1) (r : ℕ) :
    S.vertexSlots.IsFrame 2 ∧ value K true (BoxValues.standard W C)
        (S.vertexDiagram [] [] [] ([] : List Bool)) r =
      fill K true S.vertexSlots (GradedCompletion.component (degreePart K 2) r
        (vertexSeries K (W 0) S.tv
          (!(S.vertexDiagram [] [] [] ([] : List Bool)).isOut (End.leg 0 1))
          (!(S.vertexDiagram [] [] [] ([] : List Bool)).isOut (End.leg 0 2)))) := by
  set d : Diagram Bool := S.vertexDiagram [] [] [] [] with hdd
  have hd : d.Valid := S.valid_bareVertex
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
  have hsite : ∀ l : Leg, siteWord (fun x => (d.slotAt x).map e) (Sum.inr (End.leg 0 l)) =
      legSlot l := fun l => by
    have h1 : (0 : ℕ) < d.vertices.length := Nat.one_pos
    simp only [siteWord, Diagram.slotAt, dif_pos h1, legSlot]
    split_ifs <;> rfl
  have ht : ∀ i, siteWord (fun x => (d.slotAt x).map e) (Sum.inr (End.tangle i)) = [] :=
    fun i => rfl
  have hF : (d.frameWith fun x => (d.slotAt x).map e) = S.vertexSlots := by
    cases hb : S.β <;>
      simp [frameWith, hdd, vertexSlots, vertexDiagram, hb, strandSites, ← hsite] <;>
      simp [ht]
  refine ⟨hF ▸ (hd.isLabelling_slotAt.map e).isFrame, ?_⟩
  rw [value, boxEval_eq K true _ _ hd.isLabelling_slotAt e, hF]
  refine congrArg (fun s => fillSeries K true S.vertexSlots s r) ?_
  have hu : (Finset.univ : Finset ((Fin d.chords.length ⊕ Fin d.vertices.length) ⊕ Fin d.caps)) =
      {Sum.inl (Sum.inr ⟨0, Nat.one_pos⟩)} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, ?_⟩
    rintro ((c | v) | k) -
    · exact c.elim0
    · exact congrArg (fun v => Sum.inl (Sum.inr v)) (Fin.ext (Nat.lt_one_iff.1 v.2))
    · exact k.elim0
  unfold boxProd
  simp only [hu, Finset.noncommProd_singleton, boxTerm]
  exact placeSeries_id _ _

variable {A b : Diagram Unit} (hn : 0 < S.bd.length)

include hn

/-- **The box at the new vertex leaves no trace**, summed over the directions of the arrows of
the second diagram. -/
theorem toOpened_stickRewire_vertex (hstub : S.lS ≠ 0) (hA : A.Valid) (hAw : A.WenFree)
    (hAb : A.boundary = S.bdA) (hb : b.Valid) (hbc : b.caps = 0) (hbw : b.WenFree)
    (hbb : b.boundary = S.bdB) {W : ℕ → Series K 2}
    (hW : ∀ j : Fin 2, cableSeries K ![j] (W 0) = 1) (C : Series K 1) (r : ℕ) :
    toOpened K (S.stickRewire K (ArrowSpace.juxt K true
      (ArrowSpace.juxt K true (of K true A) (ArrowSpace.mk K true (Orientation.orientSum K b)))
      (value K true (BoxValues.standard W C) (S.vertexDiagram [] [] [] ([] : List Bool)) r))) =
    if r = 0 then S.stickMap K (ArrowSpace.juxt K true (of K true A)
      (ArrowSpace.mk K true (Orientation.orientSum K b))) else 0 := by
  classical
  obtain ⟨hF, hval⟩ := S.value_bareVertex W C r
  rw [hval]
  set Y := vertexSeries K (W 0) S.tv _ _ with hY
  set z := ArrowSpace.juxt K true (of K true A)
    (ArrowSpace.mk K true (Orientation.orientSum K b)) with hz
  set Φ : ArrowSpace.Raw K true →ₗ[K] Opened K :=
    toOpened K ∘ₗ S.stickRewire K ∘ₗ ArrowSpace.juxt K true z with hΦ
  show Φ (fill K true S.vertexSlots _) = _
  -- the strand of the other edge
  have hlegs : S.lS = 1 ∨ S.lS = 2 := by
    revert hstub
    generalize S.lS = l
    fin_cases l <;> simp
  obtain ⟨j, o, hjo, hlS, ho⟩ : ∃ (j : Fin 2) (o : Leg), (j = 0 ∧ o = 2 ∨ j = 1 ∧ o = 1) ∧
      (∀ D : StrandDiagram 2, legWord D S.lS = [] ↔ ∀ i, i ≠ j → D.1 i = []) ∧
      [S.la, S.lb].Perm [0, o] := by
    rcases hlegs with h | h
    · refine ⟨0, 2, Or.inl ⟨rfl, rfl⟩, fun D => ?_, ?_⟩
      · simp [legWord, h, Fin.forall_fin_two]
      · have := S.legs
        rw [h] at this
        revert this
        generalize S.la = a, S.lb = c
        revert a c
        decide
    · refine ⟨1, 1, Or.inr ⟨rfl, rfl⟩, fun D => ?_, ?_⟩
      · simp [legWord, h, Fin.forall_fin_two]
      · have := S.legs
        rw [h] at this
        revert this
        generalize S.la = a, S.lb = c
        revert a c
        decide
  let slot : Leg → List Mark := fun l => if l = o then [Mark.over 0] else []
  set F₁ : Diagram Unit :=
    S.vertexDiagram (slot S.la) (slot S.lb) [] (List.replicate 1 ()) with hF₁
  have hF1 : F₁.IsFrame 1 := by
    refine ⟨?_, by simp [hF₁, vertexDiagram], ?_⟩
    · have h0 := (S.valid_bareVertex (σ := Unit)).1
      show F₁.strandEnds.Perm F₁.skeletonEnds
      have e1 : F₁.strandEnds = (S.vertexDiagram [] [] [] ([] : List Unit)).strandEnds := by
        cases hb : S.β <;> simp [hF₁, vertexDiagram, hb, strandEnds]
      rw [e1]
      exact h0
    · have hm : F₁.marks = [S.la, S.lb].flatMap slot := by
        cases hb : S.β <;> simp [hF₁, vertexDiagram, hb, Diagram.marks, Diagram.words]
      rw [hm]
      refine ((ho.flatMap_right slot).filter _).trans ?_
      have he : [(0 : Leg), o].flatMap slot = [Mark.over 0] := by
        rcases hjo with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [slot]
      rw [he, List.filter_cons_of_pos (by simp [over_ne_wen]), List.filter_nil]
      exact List.Perm.refl _
  have key : ∀ x : ArrowAlgebra K 2, Φ (fill K true S.vertexSlots x) =
      Φ (fill K true F₁ (cable K ![j] x)) := by
    intro x
    induction x using ArrowAlgebra.induction_of with
    | h0 => simp
    | hadd u v hu hv => simp only [map_add, hu, hv]
    | hof c D =>
      simp only [map_smul]
      refine congrArg (c • ·) ?_
      obtain ⟨hyes, hno⟩ := ArrowAlgebra.cable_single_of (K := K) j D
      rw [fill_of K true hF]
      by_cases h : ∀ i, i ≠ j → D.1 i = []
      · obtain ⟨D', hD', hdeg, e⟩ := hyes h
        rw [e, fill_of K true hF1]
        refine congrArg (fun X => Φ (of K true X)) ?_
        have hsl : ∀ l, (slot l).flatMap
            (Diagram.slotWord fun i => (D'.1 i).map endMark) = legWord D l := by
          intro l
          show (if _ then _ else _ : List Mark).flatMap _ = _
          rw [apply_ite (List.flatMap _), List.flatMap_singleton, List.flatMap_nil,
            show Diagram.slotWord (fun i => (D'.1 i).map endMark) (Mark.over 0) =
              (D'.1 0).map endMark from slotWord_over _ (0 : Fin 1), hD']
          rcases hjo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold legWord <;>
            simp [Fin.forall_fin_two] at h <;> fin_cases l <;> simp [h]
        rw [fillIn_vertexSlots, (hlS D).2 h]
        cases hb : S.β <;>
          simp [StrandDiagram.fillIn, hF₁, vertexDiagram, Diagram.reword, hb, hsl, hdeg]
      · rw [hno h, map_zero, map_zero]
        have hv := StrandDiagram.valid_fillIn hF D
        have hFw : S.vertexSlots.WenFree := by
          intro hm
          have : ∀ l, Mark.wen ∉ legSlot l := fun l => by
            unfold legSlot
            split_ifs <;> simp [(over_ne_wen _).symm]
          cases hb : S.β <;>
            simp [vertexSlots, vertexDiagram, hb, Diagram.marks, Diagram.words, this] at hm
        have hw := StrandDiagram.wenFree_fillIn hFw D
        rw [fillIn_vertexSlots] at hv hw ⊢
        exact S.toOpened_stickRewire_stub hn hA hAw hAb hb hbc hbw hbb hv hw
          (fun e => h ((hlS D).1 e))
  rw [key, ← component_cableSeries]
  have hY1 : cableSeries K ![j] Y = 1 := by
    rw [hY]
    unfold vertexSeries
    rw [cableSeries_switchSeries]
    split_ifs
    · rw [hW, switchSeries_one]
    · rw [cableSeries_tailSignSeries, hW, map_one, switchSeries_one]
  rw [hY1]
  split_ifs with hr
  · subst hr
    rw [GradedCompletion.component_zero_one,
      show (1 : ArrowAlgebra K 1) = ArrowAlgebra.of K (1 : StrandDiagram 1) by
        rw [ArrowAlgebra.of, ← MonoidAlgebra.one_def, map_one],
      fill_of K true hF1]
    have e : (1 : StrandDiagram 1).fillIn F₁ = S.vertexDiagram [] [] [] [] := by
      have hd1 : (1 : StrandDiagram 1).degree = 0 := StrandDiagram.degree_empty 1
      have hs : ∀ l, (slot l).flatMap (Diagram.slotWord fun i : Fin 1 =>
          ((1 : StrandDiagram 1).1 i).map endMark) = [] := fun l => by
        show (if _ then _ else _ : List Mark).flatMap _ = _
        rw [apply_ite (List.flatMap _), List.flatMap_singleton, List.flatMap_nil,
          show Diagram.slotWord (fun i : Fin 1 => ((1 : StrandDiagram 1).1 i).map endMark)
            (Mark.over 0) = ((1 : StrandDiagram 1).1 0).map endMark from
              slotWord_over _ (0 : Fin 1)]
        exact ite_self _
      cases hb : S.β <;>
        simp [StrandDiagram.fillIn, hF₁, vertexDiagram, Diagram.reword, hb, hs, hd1]
    rw [e]
    rfl
  · rw [GradedCompletion.component_one, if_neg hr, map_zero, map_zero]

end StickShape

end WFoamB
