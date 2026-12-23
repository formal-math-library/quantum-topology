import Canon.Lemmas.WFoam.Eval.UnzipUnitary
import Canon.Lemmas.WFoam.Eval.Standard

/-!
# The value commutes with the unzip of an edge without marks

On an edge between the stems of two vertices with nothing on it, the unzip of the value cancels
the series of the two vertices by unitarity; what remains is the value of the unzipped diagram,
in which the other vertices have new numbers.

## Main results

* `WFoamB.ArrowSpace.exists_unzipFrames`: both sides as inserted series, for an edge with wens.
* `WFoamB.ArrowSpace.value_edgeUnzipFrom`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {d : Diagram Bool} {v v' : ℕ}

/-- The boxes of a diagram are those of the two vertices of an edge and those of the diagram with
this edge unzipped. -/
theorem exists_unzipBoxes (hv : v < d.vertices.length) (hv' : v' < d.vertices.length)
    (hvv : v ≠ v') {n' V' : ℕ} (hn : n' = d.chords.length)
    (hV : V' = d.vertices.length - 2) :
    ∃ r₂ : Fin 2 ⊕ (Fin n' ⊕ Fin V') ≃ Fin d.chords.length ⊕ Fin d.vertices.length,
      r₂ (Sum.inl 0) = Sum.inr ⟨v, hv⟩ ∧ r₂ (Sum.inl 1) = Sum.inr ⟨v', hv'⟩ ∧
      (∀ c : Fin n', r₂ (Sum.inr (Sum.inl c)) = Sum.inl (Fin.cast hn c)) ∧
      (∀ u : Fin d.vertices.length, u.1 ≠ v → u.1 ≠ v' → ∀ h,
        r₂ (Sum.inr (Sum.inr ⟨shiftDown [v, v'] u.1, h⟩)) = Sum.inr u) ∧
      ∀ u' : Fin V', ∃ u : Fin d.vertices.length, u.1 ≠ v ∧ u.1 ≠ v' ∧
        shiftDown [v, v'] u.1 = u'.1 ∧ r₂ (Sum.inr (Sum.inr u')) = Sum.inr u := by
  let f : Fin d.chords.length ⊕ Fin d.vertices.length → Fin 2 ⊕ (Fin n' ⊕ Fin V') :=
    Sum.elim (fun c => Sum.inr (Sum.inl (Fin.cast hn.symm c))) fun u =>
      if h : u.1 = v then Sum.inl 0
      else if h' : u.1 = v' then Sum.inl 1
      else Sum.inr (Sum.inr ⟨shiftDown [v, v'] u.1, hV ▸ shiftDown_pair_lt hv hv' u.2 hvv h h'⟩)
  have hu : ∀ u : Fin d.vertices.length, u.1 ≠ v → u.1 ≠ v' → ∀ h,
      f (Sum.inr u) = Sum.inr (Sum.inr ⟨shiftDown [v, v'] u.1, h⟩) := fun u h1 h2 h => by
    simp [f, h1, h2]
  have hinj : Function.Injective f := by
    rintro (c | u) (c' | u') h
    · simpa [f, Fin.ext_iff] using h
    · simp only [f, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h; simp at h
    · simp only [f, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h; simp at h
    · simp only [f, Sum.elim_inr] at h
      split_ifs at h <;> simp at h
      all_goals refine congrArg Sum.inr (Fin.ext ?_)
      all_goals first | omega | exact ArrowFlow.shiftDown_pair_inj hvv h ‹_› ‹_› ‹_› ‹_›
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hinj, by
      have : 2 ≤ d.vertices.length := by omega
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega⟩
  have key : ∀ a b, f a = b → (Equiv.ofBijective f hb).symm b = a := fun a b h =>
    (Equiv.symm_apply_eq _).2 h.symm
  refine ⟨(Equiv.ofBijective f hb).symm, key _ _ (by simp [f]), key _ _ ?_, fun c => key _ _ ?_,
    fun u h1 h2 h => key _ _ (hu u h1 h2 h), fun u' => ?_⟩
  · simp [f, Ne.symm hvv]
  · simp [f]
  · obtain ⟨(c | u), ha⟩ := hb.2 (Sum.inr (Sum.inr u'))
    · simp [f] at ha
    · have h1 : u.1 ≠ v := fun e => by simp [f, e] at ha
      have h2 : u.1 ≠ v' := fun e => by simp [f, e, Ne.symm hvv] at ha
      refine ⟨u, h1, h2, ?_, key _ _ ha⟩
      simp only [f, Sum.elim_inr, dif_neg h1, dif_neg h2, Sum.inr.injEq] at ha
      exact congrArg Fin.val ha

end Diagram

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] [CharZero K] (o : Bool)

/-- The slots of the unzipped diagram, read at the sites of the diagram. -/
private def oldSlots (d' : Diagram Bool) (v v' : ℕ) {r : ℕ}
    (e : BoxSlot (Fin d'.chords.length ⊕ Fin d'.vertices.length) (Fin d'.caps) → Fin r) :
    Site → List (Fin r)
  | Sum.inl m => (d'.slotAt (Sum.inl m)).map e
  | Sum.inr ε => if ∃ l, ε = End.leg v l ∨ ε = End.leg v' l then []
      else (d'.slotAt (Sum.inr (End.map id (shiftDown [v, v']) id ε))).map e

omit [CharZero K] in
/-- The boxes of the two sides of an unzip, when the edge carries wens only: the slots `0`, `1` at
the outer and inner leg of `v`, the slots `2`, `3` at those of `v'`, the others at the same sites
on both sides. -/
theorem exists_unzipFrames (X X' : BoxValues K) {d : Diagram Bool} (hd : d.Valid) {v v' : ℕ}
    {w : List Mark} (hwens : ∀ x ∈ w, x = Mark.wen)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hu : EdgeUnzippable v v' d) (hcr : X'.crossing = X.crossing) (hcap : X'.cap = X.cap)
    (hvx : ∀ u, u ≠ v → u ≠ v' → X'.vertex (shiftDown [v, v'] u) = X.vertex u) :
    ∃ (r : ℕ) (φ : Site → List (Fin (2 + 2 + r))) (χ : Site → List (Fin r)) (R : Series K r),
      φ (Sum.inr (End.leg v 2)) = [Fin.castAdd r 0] ∧
      φ (Sum.inr (End.leg v 1)) = [Fin.castAdd r 1] ∧
      φ (Sum.inr (End.leg v' 2)) = [Fin.castAdd r 2] ∧
      φ (Sum.inr (End.leg v' 1)) = [Fin.castAdd r 3] ∧
      (∀ x, x ≠ Sum.inr (End.leg v 2) → x ≠ Sum.inr (End.leg v 1) →
        x ≠ Sum.inr (End.leg v' 2) → x ≠ Sum.inr (End.leg v' 1) →
        φ x = (χ x).map (Fin.natAdd (2 + 2))) ∧
      (∀ l : Leg, χ (Sum.inr (End.leg v l)) = [] ∧ χ (Sum.inr (End.leg v' l)) = []) ∧
      (d.frameWith φ).IsFrame (2 + 2 + r) ∧
      (edgeUnzipWith v v' w w (d.frameWith χ)).IsFrame r ∧
      value K o X d = fillSeries K o (d.frameWith φ) (tensorSeries
        (tensorSeries (X.vertex v (d.vertices.getD v true) false false)
          (X.vertex v' (d.vertices.getD v' true) true true)) R) ∧
      value K o X' (edgeUnzipFrom v d) =
        fillSeries K o (edgeUnzipWith v v' w w (d.frameWith χ)) R := by
  classical
  have hvd' := valid_edgeUnzipFrom hd v
  rw [edgeUnzipFrom_of_wens hd hwens hs hu] at hvd' ⊢
  obtain ⟨hvv, h1, h2, h1', h2', -⟩ := id hu
  have hsm := List.mem_of_find?_eq_some hs
  have hv : v < d.vertices.length :=
    (lt_of_mem_skeletonEnds (d := d)).2.1 (hd.1.mem_iff.1 (List.mem_flatMap.2 ⟨_, hsm, by simp⟩)
      : End.leg v 0 ∈ d.skeletonEnds)
  have hv' : v' < d.vertices.length :=
    (lt_of_mem_skeletonEnds (d := d)).2.1 (hd.1.mem_iff.1 (List.mem_flatMap.2 ⟨_, hsm, by simp⟩)
      : End.leg v' 0 ∈ d.skeletonEnds)
  set Z := edgeRest v d with hZdef
  have hZ : EdgeCut v v' Z := EdgeCut.of_edgeUnzippable hd.1 hu
  have hZe : Z.vertices = d.vertices ∧ Z.caps = d.caps ∧
      ∀ ε, (∀ l, ε ≠ End.leg v l ∧ ε ≠ End.leg v' l) → Z.isOut ε = d.isOut ε := by
    rw [hZdef]
    unfold edgeRest
    rw [hs]
    refine ⟨rfl, rfl, fun ε hε => ?_⟩
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
    exact ((mem_erase_ends hd.1 hsm ε).2).trans (and_iff_left (hε 0).2)
  set d' := edgeUnzipWith v v' w w d with hd'def
  have hglue : d' = edgeGlue v v' w w Z :=
    edgeUnzipWith_eq_edgeGlue (by rw [hs]; rfl) v' w w
  have hn : d'.chords.length = d.chords.length := by rw [hd'def, chords_edgeUnzipWith]
  have hvs : d'.vertices = (d.vertices.eraseIdx (max v v')).eraseIdx (min v v') := by
    rw [hglue, vertices_edgeGlue, hZe.1]
  have hV : d'.vertices.length = d.vertices.length - 2 := by
    rw [hvs, List.length_eraseIdx_of_lt, List.length_eraseIdx_of_lt (by omega)]
    · omega
    · rw [List.length_eraseIdx_of_lt (by omega)]
      omega
  have hk : d'.caps = d.caps := by rw [hglue, caps_edgeGlue, hZe.2.1]
  obtain ⟨r₂, hr0, hr1, hrc, hru, hrv⟩ := exists_unzipBoxes hv hv' hvv hn hV
  set e' := Fintype.equivFin (BoxSlot (Fin d'.chords.length ⊕ Fin d'.vertices.length) (Fin d'.caps))
    with he'
  let eL : BoxSlot (Fin 2) Empty ≃ Fin (2 + 2) := (Equiv.sumEmpty _ _).trans finProdFinEquiv
  set eR : BoxSlot (Fin d'.chords.length ⊕ Fin d'.vertices.length) (Fin d.caps) ≃ _ :=
    (Equiv.sumCongr (Equiv.refl _) (finCongr hk.symm)).trans e' with heR
  set E := slotSplit r₂ eL eR with hE
  set φ : Site → List (Fin _) := fun x => (d.slotAt x).map E with hφdef
  set χ := oldSlots d' v v' e' with hχdef
  have hF : (d.frameWith φ).IsFrame _ := (hd.isLabelling_slotAt.map E).isFrame
  -- the two groups of boxes
  have hoff : ∀ e, e ∈ Z.starts ∨ e ∈ Z.stops → (∀ l, e ≠ End.leg v l ∧ e ≠ End.leg v' l) →
      (fun x => (d'.slotAt x).map e') (Sum.inr (End.map id (shiftDown [v, v']) id e)) =
        χ (Sum.inr e) := fun e _ he => by
    simp only [hχdef, oldSlots]
    rw [if_neg fun ⟨l, h⟩ => h.elim (he l).1 (he l).2]
  have hχ0 : ∀ l : Leg, χ (Sum.inr (End.leg v l)) = [] ∧ χ (Sum.inr (End.leg v' l)) = [] :=
    fun l => ⟨by simp only [hχdef, oldSlots]; rw [if_pos ⟨l, Or.inl rfl⟩],
      by simp only [hχdef, oldSlots]; rw [if_pos ⟨l, Or.inr rfl⟩]⟩
  have hG₀ : edgeUnzipWith v v' w w (d.frameWith χ) =
      d'.frameWith fun x => (d'.slotAt x).map e' := by
    rw [edgeUnzipWith_eq_edgeGlue (by rw [isSome_strandFrom_frameWith, hs]; rfl),
      edgeRest_frameWith]
    exact (frameWith_edgeGlue (ψ' := fun x => (d'.slotAt x).map e') hZ hwens hwens hχ0 hoff fun _ => rfl).symm.trans
      (congrArg (fun a : Diagram Bool => a.frameWith fun x => (d'.slotAt x).map e') hglue.symm)
  have hrest : ∀ x, x ≠ Sum.inr (End.leg v 2) → x ≠ Sum.inr (End.leg v 1) →
      x ≠ Sum.inr (End.leg v' 2) → x ≠ Sum.inr (End.leg v' 1) →
      φ x = (χ x).map (Fin.natAdd (2 + 2)) := by
    have hz : ∀ c (hc : c < d.chords.length) (hc' : c < d'.chords.length) (j : Fin 2),
        E (Sum.inl (Sum.inl ⟨c, hc⟩, j)) =
          Fin.natAdd (2 + 2) (e' (Sum.inl (Sum.inl ⟨c, hc'⟩, j))) := fun c hc hc' j => by
      rw [show (Sum.inl ⟨c, hc⟩ : Fin d.chords.length ⊕ Fin d.vertices.length) =
        r₂ (Sum.inr (Sum.inl ⟨c, hc'⟩)) from (hrc ⟨c, hc'⟩).symm, hE, slotSplit_right]
      rfl
    have hz' : ∀ u (hlt : u < d.vertices.length), u ≠ v → u ≠ v' →
        ∀ (h : shiftDown [v, v'] u < d'.vertices.length) (j : Fin 2),
        E (Sum.inl (Sum.inr ⟨u, hlt⟩, j)) =
          Fin.natAdd (2 + 2) (e' (Sum.inl (Sum.inr ⟨shiftDown [v, v'] u, h⟩, j))) := by
      intro u hlt hne hne' h j
      rw [← hru ⟨u, hlt⟩ hne hne' h, hE, slotSplit_right]
      rfl
    rintro (q | i | ⟨u, l⟩ | k) e1 e2 e3 e4
    · rcases ArrowFlow.mark_cases q with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
      · by_cases hc : c < d.chords.length
        · simp [hφdef, hχdef, oldSlots, slotAt, hc, hn, hz c hc (hn ▸ hc)]
        · simp [hφdef, hχdef, oldSlots, slotAt, hc, hn]
      · by_cases hc : c < d.chords.length
        · simp [hφdef, hχdef, oldSlots, slotAt, hc, hn, hz c hc (hn ▸ hc)]
        · simp [hφdef, hχdef, oldSlots, slotAt, hc, hn]
      · simp [hφdef, hχdef, oldSlots, slotAt]
    · have : ¬∃ l, (End.tangle i = End.leg v l ∨ End.tangle i = End.leg v' l) :=
        fun ⟨l, h⟩ => h.elim (fun h => by cases h) fun h => by cases h
      change φ (Sum.inr (End.tangle i)) = (χ (Sum.inr (End.tangle i))).map _
      simp only [hφdef, hχdef, oldSlots, if_neg this]
      rfl
    · change φ (Sum.inr (End.leg u l)) = (χ (Sum.inr (End.leg u l))).map _
      by_cases huv : u = v ∨ u = v'
      · have hl : l ≠ 1 ∧ l ≠ 2 := by
          rcases huv with rfl | rfl
          · exact ⟨fun h => e2 (by subst h; rfl), fun h => e1 (by subst h; rfl)⟩
          · exact ⟨fun h => e4 (by subst h; rfl), fun h => e3 (by subst h; rfl)⟩
        have h' : χ (Sum.inr (End.leg u l)) = [] := by
          rcases huv with rfl | rfl
          exacts [(hχ0 l).1, (hχ0 l).2]
        rw [h']
        simp [hφdef, slotAt, hl.1, hl.2]
      · obtain ⟨hne, hne'⟩ := not_or.1 huv
        have : ¬∃ m, (End.leg u l = End.leg v m ∨ End.leg u l = End.leg v' m) :=
          fun ⟨m, h⟩ => h.elim (fun h => hne (leg_inj.1 h).1) fun h => hne' (leg_inj.1 h).1
        simp only [hφdef, hχdef, oldSlots, if_neg this]
        change List.map _ (d.slotAt (Sum.inr (End.leg u l))) =
          ((d'.slotAt (Sum.inr (End.leg (shiftDown [v, v'] u) l))).map e').map _
        by_cases hlt : u < d.vertices.length
        · have hlt' : shiftDown [v, v'] u < d'.vertices.length :=
            hV ▸ shiftDown_pair_lt hv hv' hlt hvv hne hne'
          unfold slotAt
          simp only [dif_pos hlt, dif_pos hlt']
          split_ifs <;> simp [hz' u hlt hne hne' hlt']
        · have hlt' : ¬shiftDown [v, v'] u < d'.vertices.length := by
            rw [hV, shiftDown_pair]
            split_ifs <;> omega
          unfold slotAt
          simp only [dif_neg hlt, dif_neg hlt']
          rfl
    · have : ¬∃ l, (End.cap k = End.leg v l ∨ End.cap k = End.leg v' l) :=
        fun ⟨l, h⟩ => h.elim (fun h => by cases h) fun h => by cases h
      change φ (Sum.inr (End.cap k)) = (χ (Sum.inr (End.cap k))).map _
      simp only [hφdef, hχdef, oldSlots, if_neg this]
      change List.map _ (d.slotAt (Sum.inr (End.cap k))) =
        ((d'.slotAt (Sum.inr (End.cap k))).map e').map _
      by_cases hlt : k < d.caps
      · simp [slotAt, hk, hlt, hE, slotSplit_one, heR]
      · simp [slotAt, hk, hlt]
  -- the series of the boxes
  have hout : d.isOut (End.leg v' 1) = false ∧ d.isOut (End.leg v' 2) = false := by
    constructor <;>
      rw [(HasSkeleton.startsAt hd.1 _).isOut_eq (mem_strandEnds_leg hd.1 hv' _)] <;>
      simp [h1', h2']
  have hprod : boxProd E.toEmbedding (X.two d) (X.one d) =
      tensorSeries (tensorSeries (X.vertex v (d.vertices.getD v true) false false)
          (X.vertex v' (d.vertices.getD v' true) true true))
        (boxProd e'.toEmbedding (X'.two d') (X'.one d')) := by
    rw [hE, boxProd_split]
    refine congrArg₂ tensorSeries ?_ ?_
    · rw [boxProd_two _ _ (f₀ := ![0, 1]) (f₁ := ![2, 3]) (by decide) (by decide)
        (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl), tensorSeries]
      refine congrArg₂ (· * ·) ((congrArg _ ?_).trans (placeSeries_congr _ (by decide) _))
        ((congrArg _ ?_).trans (placeSeries_congr _ (by decide) _))
      · rw [hr0]
        simp [BoxValues.two, h1, h2, hv]
      · rw [hr1]
        simp [BoxValues.two, hout, hv']
    · have hb := boxProd_reindex (K := K) e'.toEmbedding (Equiv.refl _) (finCongr hk.symm)
        (X'.two d') (X'.one d')
      rw [← hb]
      refine congrArg₂ (boxProd _) (funext fun i => ?_) (funext fun k => ?_)
      · have hoff' : ∀ (u : ℕ) (l : Leg), u ≠ v → u ≠ v' →
            d'.isOut (End.leg (shiftDown [v, v'] u) l) = d.isOut (End.leg u l) := fun u l ha hb => by
          have hl : ∀ m, End.leg u l ≠ End.leg v m ∧ End.leg u l ≠ End.leg v' m :=
            fun m => ⟨fun e => ha (leg_inj.1 e).1, fun e => hb (leg_inj.1 e).1⟩
          rw [hglue]
          exact (isOut_edgeGlue hZ hl w w).trans (hZe.2.2 _ hl)
        rcases i with c | u'
        · rw [hrc]
          simp [BoxValues.two, hcr, hd'def, chords_edgeUnzipWith]
        · obtain ⟨u, ha, hb, hsh, hr⟩ := hrv u'
          rw [hr]
          change X.vertex u.1 d.vertices[u.1] (!d.isOut _) (!d.isOut _) =
            X'.vertex u'.1 d'.vertices[u'.1] (!d'.isOut _) (!d'.isOut _)
          have ht : d'.vertices[u'.1] = d.vertices[u.1] := by
            rw [← List.getD_eq_getElem _ true u'.2, ← List.getD_eq_getElem _ true u.2, ← hsh]
            rw [hvs]
            exact ArrowFlow.getD_eraseIdx_pair _ hvv ha hb
          rw [ht, ← hsh, hvx _ ha hb, hoff' _ _ ha hb, hoff' _ _ ha hb]
      · change X.cap (d.isOut (End.cap k.1)) = X'.cap (d'.isOut (End.cap k.1))
        have hl : ∀ m : Leg, End.cap k.1 ≠ End.leg v m ∧ End.cap k.1 ≠ End.leg v' m :=
          fun m => ⟨fun e => (by cases e), fun e => (by cases e)⟩
        rw [hcap, ← hZe.2.2 _ hl, ← isOut_edgeGlue hZ hl w w, ← hglue]
        rfl
  refine ⟨_, φ, χ, boxProd e'.toEmbedding (X'.two d') (X'.one d'), ?_, ?_, ?_, ?_, hrest, hχ0,
    hF, hG₀ ▸ (hvd'.isLabelling_slotAt.map e').isFrame, ?_, ?_⟩
  · simp only [hφdef, slotAt, dif_pos hv, List.map_cons, List.map_nil, hE, ← hr0, slotSplit_left,
      if_true]
    rfl
  · simp only [hφdef, slotAt, dif_pos hv, List.map_cons, List.map_nil, hE, ← hr0, slotSplit_left,
      show ((1 : Leg) = 2) = False by decide, if_false, if_true]
    rfl
  · simp only [hφdef, slotAt, dif_pos hv', List.map_cons, List.map_nil, hE, ← hr1, slotSplit_left,
      if_true]
    rfl
  · simp only [hφdef, slotAt, dif_pos hv', List.map_cons, List.map_nil, hE, ← hr1, slotSplit_left,
      show ((1 : Leg) = 2) = False by decide, if_false, if_true]
    rfl
  · unfold value
    rw [boxEval_eq K o _ _ hd.isLabelling_slotAt E, hprod]
  · rw [hG₀]
    rfl

/-- **The value commutes with the unzip of an edge without marks between two vertices.** The two
vertices carry the same series, and the series of every other vertex follows its number. -/
theorem value_edgeUnzipFrom {W W' : ℕ → Series K 2} (C : Series K 1) {d : Diagram Bool}
    (hd : d.Valid) {v v' : ℕ}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, [], End.leg v' 0))
    (hu : EdgeUnzippable v v' d) (hW : IsVertexSeries (W v)) (heq : W v' = W v)
    (hW' : ∀ u, u ≠ v → u ≠ v' → W' (shiftDown [v, v'] u) = W u) :
    value K o (BoxValues.standard W' C) (edgeUnzipFrom v d) = fun m =>
      aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (value K o (BoxValues.standard W C) d m) := by
  obtain ⟨r, φ, χ, R, e2, e1, e2', e1', hrest, hχ0, hF, h₀, hX, hX'⟩ :=
    exists_unzipFrames K o (BoxValues.standard W C) (BoxValues.standard W' C) hd
      (List.forall_mem_nil _) hs hu rfl rfl
      fun u ha hb => congrArg (vertexSeries K) (hW' u ha hb)
  obtain ⟨-, -, -, -, -, w, hw, hpar⟩ := id hu
  obtain rfl : w = [] := (Prod.mk.inj (Prod.mk.inj (Option.some.inj (hw.symm.trans hs))).2).1
  have htype : d.vertices.getD v' true = !d.vertices.getD v true := by
    revert hpar
    cases d.vertices.getD v true <;> cases d.vertices.getD v' true <;> simp [wenCount]
  funext m
  rw [hX, hX']
  refine (aux_unzip_of_mul_eq_one K o hd.1 hs hu e2 e1 e2' e1' hrest hχ0 hF h₀ ?_ R m).symm
  change vertexSeries K (W v) _ _ _ * vertexSeries K (W v') _ _ _ = 1
  rw [heq, htype]
  exact hW.vertexSeries_mul _

end ArrowSpace

end WFoamB
