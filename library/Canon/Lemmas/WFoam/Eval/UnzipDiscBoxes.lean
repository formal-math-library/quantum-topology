import Canon.Lemmas.WFoam.Eval.UnzipDiscFrames
import Canon.Lemmas.WFoam.Eval.CapPullOut

/-!
# The boxes of an unzipped capped edge

The boxes of a diagram with a capped edge at a vertex are the vertex, the cap and the rest; the
boxes of the diagram with this edge unzipped are the two caps and the same rest.

## Main results

* `WFoamB.ArrowSpace.exists_discFrames`: the values of both diagrams on numbered slots.
-/

namespace WFoamB

open Diagram

section Split

variable {ι₂ ι₁ L₂ L₁ R₂ R₁ : Type} {l r : ℕ}

/-- The slots numbered in two groups, boxes of both kinds split. -/
def slotSplitBoth (r₂ : L₂ ⊕ R₂ ≃ ι₂) (r₁ : L₁ ⊕ R₁ ≃ ι₁) (eL : BoxSlot L₂ L₁ ≃ Fin l)
    (eR : BoxSlot R₂ R₁ ≃ Fin r) : BoxSlot ι₂ ι₁ ≃ Fin (l + r) :=
  ((Equiv.sumCongr ((r₂.symm.prodCongr (Equiv.refl (Fin 2))).trans (Equiv.sumProdDistrib L₂ R₂ _))
    r₁.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
      ((Equiv.sumCongr eL eR).trans finSumFinEquiv)

variable (r₂ : L₂ ⊕ R₂ ≃ ι₂) (r₁ : L₁ ⊕ R₁ ≃ ι₁) (eL : BoxSlot L₂ L₁ ≃ Fin l)
  (eR : BoxSlot R₂ R₁ ≃ Fin r)

theorem slotSplitBoth_left (i : L₂) (j : Fin 2) :
    slotSplitBoth r₂ r₁ eL eR (Sum.inl (r₂ (Sum.inl i), j)) =
      Fin.castAdd r (eL (Sum.inl (i, j))) := by
  simp [slotSplitBoth]

theorem slotSplitBoth_right (i : R₂) (j : Fin 2) :
    slotSplitBoth r₂ r₁ eL eR (Sum.inl (r₂ (Sum.inr i), j)) =
      Fin.natAdd l (eR (Sum.inl (i, j))) := by
  simp [slotSplitBoth]

theorem slotSplitBoth_one_left (k : L₁) :
    slotSplitBoth r₂ r₁ eL eR (Sum.inr (r₁ (Sum.inl k))) = Fin.castAdd r (eL (Sum.inr k)) := by
  simp [slotSplitBoth]

theorem slotSplitBoth_one_right (k : R₁) :
    slotSplitBoth r₂ r₁ eL eR (Sum.inr (r₁ (Sum.inr k))) = Fin.natAdd l (eR (Sum.inr k)) := by
  simp [slotSplitBoth]

namespace ArrowAlgebra

variable {K : Type*} [Field K] [Fintype ι₂] [Fintype ι₁] [Fintype L₂] [Fintype L₁] [Fintype R₂]
  [Fintype R₁]

/-- The product of all boxes is the side by side union of the two groups. -/
theorem boxProd_splitBoth (X₂ : ι₂ → Series K 2) (X₁ : ι₁ → Series K 1) :
    boxProd (slotSplitBoth r₂ r₁ eL eR).toEmbedding X₂ X₁ =
      tensorSeries (boxProd eL.toEmbedding (fun i => X₂ (r₂ (Sum.inl i)))
          fun i => X₁ (r₁ (Sum.inl i)))
        (boxProd eR.toEmbedding (fun i => X₂ (r₂ (Sum.inr i))) fun i => X₁ (r₁ (Sum.inr i))) := by
  rw [← boxProd_reindex (slotSplitBoth r₂ r₁ eL eR).toEmbedding r₂ r₁]
  have h₂ : X₂ ∘ r₂ = Sum.elim (fun i => X₂ (r₂ (Sum.inl i))) fun i => X₂ (r₂ (Sum.inr i)) := by
    funext i
    rcases i with i | i <;> rfl
  have h₁ : X₁ ∘ r₁ = Sum.elim (fun i => X₁ (r₁ (Sum.inl i))) fun i => X₁ (r₁ (Sum.inr i)) := by
    funext i
    rcases i with i | i <;> rfl
  rw [h₂, h₁]
  refine boxProd_sum eL.toEmbedding eR.toEmbedding _ (fun i j => ?_) (fun i => ?_)
    (fun i j => ?_) (fun i => ?_) _ _ _ _ <;>
    simp [slotSplitBoth]

/-- The slots of two boxes with one slot each. -/
def twoCaps : BoxSlot Empty (Fin 2) ≃ Fin (1 + 1) :=
  (Equiv.sumCongr (Equiv.equivOfIsEmpty (Empty × Fin 2) Empty) (Equiv.refl _)).trans
    (Equiv.emptySum Empty (Fin 2))

theorem boxProd_twoCaps (X : Empty → Series K 2) (Y : Fin 2 → Series K 1) :
    boxProd twoCaps.toEmbedding X Y = tensorSeries (Y 0) (Y 1) := by
  unfold boxProd
  simp only [show (Finset.univ : Finset (Empty ⊕ Fin 2)) = insert (Sum.inr 0) {Sum.inr 1} by decide]
  rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide), Finset.noncommProd_singleton]
  simp only [boxTerm, tensorSeries]
  exact congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _) (placeSeries_congr _ (by decide) _)

end ArrowAlgebra

end Split

namespace Diagram

variable {d : Diagram Bool} {v c : ℕ}

/-- The new number of a vertex that stays is below the new number of vertices. -/
theorem shiftDown_single_lt_of_ne {n u : ℕ} (hv : v < n) (hu : u < n) (h : u ≠ v) :
    shiftDown [v] u < n - 1 := by
  rw [shiftDown_single]
  split_ifs <;> omega

/-- The boxes of a diagram are the vertex, and those of the diagram without it. -/
theorem exists_discBoxes (hv : v < d.vertices.length) {n' V' : ℕ} (hn : n' = d.chords.length)
    (hV : V' = d.vertices.length - 1) :
    ∃ r₂ : Fin 1 ⊕ (Fin n' ⊕ Fin V') ≃ Fin d.chords.length ⊕ Fin d.vertices.length,
      r₂ (Sum.inl 0) = Sum.inr ⟨v, hv⟩ ∧
      (∀ x : Fin n', r₂ (Sum.inr (Sum.inl x)) = Sum.inl (Fin.cast hn x)) ∧
      (∀ u : Fin d.vertices.length, u.1 ≠ v → ∀ h,
        r₂ (Sum.inr (Sum.inr ⟨shiftDown [v] u.1, h⟩)) = Sum.inr u) ∧
      ∀ u' : Fin V', ∃ u : Fin d.vertices.length, u.1 ≠ v ∧
        shiftDown [v] u.1 = u'.1 ∧ r₂ (Sum.inr (Sum.inr u')) = Sum.inr u := by
  let f : Fin d.chords.length ⊕ Fin d.vertices.length → Fin 1 ⊕ (Fin n' ⊕ Fin V') :=
    Sum.elim (fun x => Sum.inr (Sum.inl (Fin.cast hn.symm x))) fun u =>
      if h : u.1 = v then Sum.inl 0
      else Sum.inr (Sum.inr ⟨shiftDown [v] u.1, hV ▸ shiftDown_single_lt_of_ne hv u.2 h⟩)
  have hinj : Function.Injective f := by
    rintro (x | u) (x' | u') h
    · simpa [f, Fin.ext_iff] using h
    · simp only [f, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h; simp at h
    · simp only [f, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h; simp at h
    · simp only [f, Sum.elim_inr] at h
      split_ifs at h <;> simp at h
      all_goals refine congrArg Sum.inr (Fin.ext ?_)
      all_goals first | omega | exact ArrowFlow.shiftDown_one_inj h ‹_› ‹_›
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hinj, by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega⟩
  have key : ∀ a b, f a = b → (Equiv.ofBijective f hb).symm b = a := fun a b h =>
    (Equiv.symm_apply_eq _).2 h.symm
  refine ⟨(Equiv.ofBijective f hb).symm, key _ _ (by simp [f]), fun x => key _ _ ?_,
    fun u h1 h => key _ _ ?_, fun u' => ?_⟩
  · simp [f]
  · simp [f, h1]
  · obtain ⟨(x | u), ha⟩ := hb.2 (Sum.inr (Sum.inr u'))
    · simp [f] at ha
    · have h1 : u.1 ≠ v := fun e => by simp [f, e] at ha
      refine ⟨u, h1, ?_, key _ _ ha⟩
      simp only [f, Sum.elim_inr, dif_neg h1, Sum.inr.injEq] at ha
      exact congrArg Fin.val ha

end Diagram

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] (o : Bool)

/-- The boxes of the two sides of the unzip of a capped edge with wens only: the slots `0`, `1`
at the outer and inner leg of `v` and `2` at the cap, or `0` at the new and `1` at the old cap;
the others stand at the same sites `χ` on both sides. -/
theorem exists_discFrames (X X' : BoxValues K) {d : Diagram Bool} (hd : d.Valid) {v c : ℕ}
    {w : List Mark} (hwens : ∀ x ∈ w, x = Mark.wen)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hu : DiscUnzippable v c d) (hcr : X'.crossing = X.crossing) (hcap : X'.cap = X.cap)
    (hvx : ∀ u, u ≠ v → X'.vertex (shiftDown [v] u) = X.vertex u) :
    ∃ (r : ℕ) (φ : Site → List (Fin (2 + 1 + r))) (ψ : Site → List (Fin (1 + 1 + r)))
      (χ : Site → List (Fin r)) (R : Series K r),
      φ (Sum.inr (End.leg v 2)) = [Fin.castAdd r 0] ∧
      φ (Sum.inr (End.leg v 1)) = [Fin.castAdd r 1] ∧
      φ (Sum.inr (End.cap c)) = [Fin.castAdd r 2] ∧
      φ (Sum.inr (End.leg v 0)) = [] ∧
      ψ (Sum.inr (End.cap d.caps)) = [Fin.castAdd r 0] ∧
      ψ (Sum.inr (End.cap c)) = [Fin.castAdd r 1] ∧
      (∀ e, Away v c d.caps e → φ (Sum.inr e) = (χ (Sum.inr e)).map (Fin.natAdd (2 + 1)) ∧
        ψ (Sum.inr (End.map id (shiftDown [v]) id e)) =
          (χ (Sum.inr e)).map (Fin.natAdd (1 + 1))) ∧
      (∀ x, φ (Sum.inl x) = (χ (Sum.inl x)).map (Fin.natAdd (2 + 1)) ∧
        ψ (Sum.inl x) = (χ (Sum.inl x)).map (Fin.natAdd (1 + 1))) ∧
      (d.frameWith φ).IsFrame (2 + 1 + r) ∧
      ((discUnzipWith v c w w d).frameWith ψ).IsFrame (1 + 1 + r) ∧
      value K o X d = fillSeries K o (d.frameWith φ) (tensorSeries
        (tensorSeries (X.vertex v (d.vertices.getD v true) false false) (X.cap true)) R) ∧
      value K o X' (discUnzipFrom v d) = fillSeries K o ((discUnzipWith v c w w d).frameWith ψ)
        (tensorSeries (tensorSeries (X.cap true) (X.cap true)) R) := by
  classical
  have hvd' := valid_discUnzipFrom hd v
  rw [discUnzipFrom_of_wens hd hs hwens hu] at hvd' ⊢
  obtain ⟨y1, y2, h⟩ := exists_discFrame hd.1 hs hu
  obtain ⟨h1, h2, -⟩ := id hu
  have hsm := List.mem_of_find?_eq_some hs
  have hv : v < d.vertices.length :=
    (lt_of_mem_skeletonEnds (d := d)).2.1 (hd.1.mem_iff.1 (List.mem_flatMap.2 ⟨_, hsm, by simp⟩)
      : End.leg v 0 ∈ d.skeletonEnds)
  have hc : c < d.caps :=
    (lt_of_mem_skeletonEnds (d := d)).2.2 (hd.1.mem_iff.1 (List.mem_flatMap.2 ⟨_, hsm, by simp⟩)
      : End.cap c ∈ d.skeletonEnds)
  have hoc : d.isOut (End.cap c) = true := isOut_iff.2 (List.mem_map.2 ⟨_, hsm, rfl⟩)
  set d' := discUnzipWith v c w w d with hd'def
  have hglue : d' = discGlue v c y1 y2 w w d := h.discUnzipWith_eq w w
  have hn : d'.chords.length = d.chords.length := by rw [hd'def, chords_discUnzipWith]
  have hvs : d'.vertices = d.vertices.eraseIdx v := by rw [hglue]; rfl
  have hk : d'.caps = d.caps + 1 := by rw [hglue]; rfl
  have hV : d'.vertices.length = d.vertices.length - 1 := by
    rw [hvs, List.length_eraseIdx_of_lt hv]
  have hout : ∀ e, Away v c d.caps e →
      d'.isOut (End.map id (shiftDown [v]) id e) = d.isOut e := fun e he => by
    rw [hglue]
    exact h.isOut_discGlue w w he
  have hout' : ∀ k, k = c ∨ k = d.caps → d'.isOut (End.cap k) = true := fun k hk => by
    rw [isOut_iff, hglue]
    unfold Diagram.discGlue stops mapEnds setStrands setVertices
    rcases hk with rfl | rfl <;> simp [End.map]
  obtain ⟨r₂, hr0, hrc, hru, hrv⟩ := exists_discBoxes hv hn hV
  let r₁ : Fin 1 ⊕ {k : Fin d.caps // k.1 ≠ c} ≃ Fin d.caps :=
    { toFun := Sum.elim (fun _ => ⟨c, hc⟩) Subtype.val
      invFun := fun k => if h : k.1 = c then Sum.inl 0 else Sum.inr ⟨k, h⟩
      left_inv := by
        rintro (i | ⟨k, hk⟩)
        · simp [Fin.fin_one_eq_zero i]
        · simp [hk]
      right_inv := fun k => by
        by_cases h : k.1 = c
        · simp [h, Fin.ext_iff]
        · simp [h] }
  let r₁' : Fin 2 ⊕ {k : Fin d.caps // k.1 ≠ c} ≃ Fin d'.caps :=
    { toFun := Sum.elim ![⟨d.caps, by omega⟩, ⟨c, by omega⟩] fun k => ⟨k.1.1, by omega⟩
      invFun := fun k => if h : k.1 = d.caps then Sum.inl 0 else if h' : k.1 = c then Sum.inl 1
        else Sum.inr ⟨⟨k.1, by omega⟩, h'⟩
      left_inv := by
        rintro (i | ⟨⟨k, hlt⟩, hk⟩)
        · fin_cases i <;> simp [hc.ne]
        · have hne : k ≠ d.caps := by omega
          simp [hk, hne]
      right_inv := fun k => by
        by_cases h : k.1 = d.caps
        · simp [h, Fin.ext_iff]
        by_cases h' : k.1 = c
        · simp [h', hc.ne, Fin.ext_iff]
        · simp [h, h'] }
  set eR := Fintype.equivFin (BoxSlot (Fin d'.chords.length ⊕ Fin d'.vertices.length)
    {k : Fin d.caps // k.1 ≠ c}) with heR
  set E := slotSplitBoth r₂ r₁ capSlots eR with hE
  set E' := slotSplitBoth (Equiv.emptySum Empty _) r₁' twoCaps eR with hE'
  set χ : Site → List (Fin _) := fun x => (d.slotAt x).filterMap fun z =>
    (finSumFinEquiv.symm (E z)).getRight? with hχ
  have hE0 : ∀ j : Fin 2, E (Sum.inl (Sum.inr ⟨v, hv⟩, j)) =
      Fin.castAdd _ (capSlots (Sum.inl (0, j))) := fun j => by
    rw [← hr0, hE, slotSplitBoth_left]
  have hEc : E (Sum.inr ⟨c, hc⟩) = Fin.castAdd _ (capSlots (Sum.inr 0)) :=
    slotSplitBoth_one_left r₂ r₁ capSlots eR 0
  have hEn : E' (Sum.inr ⟨d.caps, by omega⟩) = Fin.castAdd _ (twoCaps (Sum.inr 0)) :=
    slotSplitBoth_one_left _ r₁' twoCaps eR 0
  have hEo : E' (Sum.inr ⟨c, by omega⟩) = Fin.castAdd _ (twoCaps (Sum.inr 1)) :=
    slotSplitBoth_one_left _ r₁' twoCaps eR 1
  have hzc : ∀ x (hx : x < d.chords.length) (hx' : x < d'.chords.length) (j : Fin 2),
      E (Sum.inl (Sum.inl ⟨x, hx⟩, j)) =
          Fin.natAdd _ (eR (Sum.inl (Sum.inl ⟨x, hx'⟩, j))) ∧
        E' (Sum.inl (Sum.inl ⟨x, hx'⟩, j)) =
          Fin.natAdd _ (eR (Sum.inl (Sum.inl ⟨x, hx'⟩, j))) := fun x hx hx' j => by
    refine ⟨?_, slotSplitBoth_right (Equiv.emptySum Empty _) r₁' twoCaps eR (Sum.inl ⟨x, hx'⟩) j⟩
    rw [show (Sum.inl ⟨x, hx⟩ : Fin d.chords.length ⊕ Fin d.vertices.length) =
      r₂ (Sum.inr (Sum.inl ⟨x, hx'⟩)) from (hrc ⟨x, hx'⟩).symm, hE, slotSplitBoth_right]
  have hzv : ∀ u (hu : u < d.vertices.length), u ≠ v →
      ∀ (h : shiftDown [v] u < d'.vertices.length) (j : Fin 2),
      E (Sum.inl (Sum.inr ⟨u, hu⟩, j)) =
          Fin.natAdd _ (eR (Sum.inl (Sum.inr ⟨shiftDown [v] u, h⟩, j))) ∧
        E' (Sum.inl (Sum.inr ⟨shiftDown [v] u, h⟩, j)) =
          Fin.natAdd _ (eR (Sum.inl (Sum.inr ⟨shiftDown [v] u, h⟩, j))) := fun u hu hne h j => by
    refine ⟨?_, slotSplitBoth_right (Equiv.emptySum Empty _) r₁' twoCaps eR (Sum.inr ⟨_, h⟩) j⟩
    rw [← hru ⟨u, hu⟩ hne h, hE, slotSplitBoth_right]
  have hzk : ∀ k (hk : k < d.caps) (hne : k ≠ c) (hk' : k < d'.caps),
      E (Sum.inr ⟨k, hk⟩) = Fin.natAdd _ (eR (Sum.inr ⟨⟨k, hk⟩, hne⟩)) ∧
        E' (Sum.inr ⟨k, hk'⟩) = Fin.natAdd _ (eR (Sum.inr ⟨⟨k, hk⟩, hne⟩)) :=
    fun k hk hne hk' => ⟨slotSplitBoth_one_right r₂ r₁ capSlots eR ⟨⟨k, hk⟩, hne⟩,
      slotSplitBoth_one_right _ r₁' twoCaps eR ⟨⟨k, hk⟩, hne⟩⟩
  refine ⟨_, fun x => (d.slotAt x).map E, fun x => (d'.slotAt x).map E', χ,
    boxProd eR.toEmbedding (fun i => X.two d (r₂ (Sum.inr i))) (fun i => X.one d (r₁ (Sum.inr i))),
    ?_, ?_, ?_, ?_, ?_, ?_, fun e he => ?_, fun x => ?_,
    (hd.isLabelling_slotAt.map E).isFrame, (hvd'.isLabelling_slotAt.map E').isFrame, ?_, ?_⟩
  · simp only [slotAt, dif_pos hv, if_true, List.map_cons, List.map_nil, hE0]
    rfl
  · simp only [slotAt, dif_pos hv, show ((1 : Leg) = 2) = False by decide, if_false, if_true,
      List.map_cons, List.map_nil, hE0]
    rfl
  · simp only [slotAt, dif_pos hc, List.map_cons, List.map_nil, hEc]
    rfl
  · simp [slotAt]
  · simp only [slotAt, dif_pos (show d.caps < d'.caps by omega), List.map_cons, List.map_nil, hEn]
    rfl
  · simp only [slotAt, dif_pos (show c < d'.caps by omega), List.map_cons, List.map_nil, hEo]
    rfl
  · obtain ⟨hl, hkc, hkn⟩ := he
    rcases e with i | ⟨u, l⟩ | k
    · exact ⟨rfl, rfl⟩
    · have hne : u ≠ v := fun e => hl l (by rw [e]; rfl)
      change List.map _ (d.slotAt (Sum.inr (End.leg u l))) = _ ∧
        List.map _ (d'.slotAt (Sum.inr (End.leg (shiftDown [v] u) l))) = _
      by_cases hlt : u < d.vertices.length
      · have hlt' : shiftDown [v] u < d'.vertices.length :=
          hV ▸ shiftDown_single_lt_of_ne hv hlt hne
        simp only [hχ]
        unfold slotAt
        simp only [dif_pos hlt, dif_pos hlt']
        split_ifs <;> simp [hzv u hlt hne hlt']
      · have hlt' : ¬shiftDown [v] u < d'.vertices.length := by
          rw [hV, shiftDown_single]
          split_ifs <;> omega
        simp only [hχ]
        unfold slotAt
        simp only [dif_neg hlt, dif_neg hlt']
        exact ⟨rfl, rfl⟩
    · change List.map _ (d.slotAt (Sum.inr (End.cap k))) = _ ∧
        List.map _ (d'.slotAt (Sum.inr (End.cap k))) = _
      have hne : k ≠ c := fun e => hkc (by rw [e]; rfl)
      have hne' : k ≠ d.caps := fun e => hkn (by rw [e]; rfl)
      simp only [hχ]
      unfold slotAt
      by_cases hlt : k < d.caps
      · simp [hlt, show k < d'.caps by omega, hzk k hlt hne]
      · simp [hlt, show ¬k < d'.caps by omega]
  · simp only [hχ]
    rcases ArrowFlow.mark_cases x with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
    · by_cases hj : j < d.chords.length
      · simp [slotAt, hj, hn, hzc j hj (hn ▸ hj)]
      · simp [slotAt, hj, hn]
    · by_cases hj : j < d.chords.length
      · simp [slotAt, hj, hn, hzc j hj (hn ▸ hj)]
      · simp [slotAt, hj, hn]
    · simp [slotAt]
  · unfold value
    rw [boxEval_eq K o _ _ hd.isLabelling_slotAt E, hE, boxProd_splitBoth, boxProd_capSlots, hr0]
    rw [List.getD_eq_getElem _ _ hv]
    simp [BoxValues.two, BoxValues.one, h1, h2, r₁, hoc]
  · unfold value
    rw [boxEval_eq K o _ _ hvd'.isLabelling_slotAt E', hE', boxProd_splitBoth, boxProd_twoCaps]
    refine congrArg (fillSeries K o _) (congrArg₂ tensorSeries (congrArg₂ tensorSeries ?_ ?_) ?_)
    · simp [BoxValues.one, r₁', hout' _ (Or.inr rfl), hcap]
    · simp [BoxValues.one, r₁', hout' _ (Or.inl rfl), hcap]
    · refine congrArg₂ (boxProd _) (funext fun i => ?_) (funext fun k => ?_)
      · rcases i with x | u'
        · rw [hrc]
          simp [BoxValues.two, hd'def, chords_discUnzipWith, hcr]
        · obtain ⟨u, ha, hsh, hr⟩ := hrv u'
          rw [hr]
          change X'.vertex u'.1 d'.vertices[u'.1] (!d'.isOut _) (!d'.isOut _) =
            X.vertex u.1 d.vertices[u.1] (!d.isOut _) (!d.isOut _)
          have hl : ∀ l, Away v c d.caps (End.leg u.1 l) := fun l =>
            ⟨fun m e => ha (leg_inj.1 e).1, leg_ne_cap _ _ _, leg_ne_cap _ _ _⟩
          have ht : d'.vertices[u'.1] = d.vertices[u.1] := by
            rw [← List.getD_eq_getElem _ true u'.2, ← List.getD_eq_getElem _ true u.2, ← hsh, hvs]
            exact ArrowFlow.getD_eraseIdx_single _ ha
          rw [ht, ← hsh, hvx _ ha]
          exact congrArg₂ (fun a b => X.vertex u.1 _ (!a) (!b)) (hout _ (hl 1)) (hout _ (hl 2))
      · obtain ⟨k, hk'⟩ := k
        have hA : Away v c d.caps (End.cap k.1) :=
          ⟨fun l e => leg_ne_cap v l k.1 e.symm, fun e => hk' (by cases e; rfl),
            fun e => k.2.ne (Sum.inr.inj (Sum.inr.inj e))⟩
        change X'.cap (d'.isOut (End.map id (shiftDown [v]) id (End.cap k.1))) =
          X.cap (d.isOut (End.cap k.1))
        rw [hout _ hA, hcap]

end ArrowSpace

end WFoamB
