/-
The parts of a resolved drawing as moved resolved drawings.
-/
import Canon.Lemmas.Skein.SLnCounit.PartDrawings
import Canon.Lemmas.Skein.SLnCounit.StackStages

/-!
# Parts of a resolved drawing

The placement that moves nothing, with the slots of the whole, carries the resolved drawing of a
part onto its ribbons in the resolved drawing of the whole.  So the pair of two parts that make
up the whole has the figure and the end points of the resolved diagram of the whole.

## Main results

* `Skein.SLnCounit.Net.Part.movedEdge_stage₀`: the ribbons of a part.
* `Skein.SLnCounit.Net.Part.Cover.figure_eq`: the figure of the pair of the parts.
* `Skein.SLnCounit.Net.Part.Cover.topBoundary_pts`: its end points.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein Placement

variable {n : ℕ} [NeZero n] {N N' M : Net n}

omit [NeZero n] in
/-- The track of the placement that moves nothing is the continuation to the given slot. -/
theorem stage₀_track (D : Drawing N) (η : ℝ) (w : Fin N.ends → ℝ) (i : Fin N.ends)
    (hw : (D.away (N.freeEnd i)).2.2 ≠ 0) (u : ℝ) :
    (stage₀ D η w).track i (1 / 2 + u * (D.away (N.freeEnd i)).2.2) =
      ((collarPoint η (D.reading.pos (N.freeEnd i)) (D.away (N.freeEnd i)) (w i) u).1,
        (collarPoint η (D.reading.pos (N.freeEnd i)) (D.away (N.freeEnd i)) (w i) u).2.1) := by
  simp [stage₀, stagePlacement, collarBase, collarPoint, mul_div_assoc, div_self hw]

omit [NeZero n] in
/-- The placement that moves nothing. -/
theorem stage₀_space (D : Drawing N) (η : ℝ) (w : Fin N.ends → ℝ) (p q : ℝ × ℝ × ℝ) :
    (stage₀ D η w).space p = p ∧ (stage₀ D η w).spaceDeriv p q = q := by
  constructor <;> simp [stage₀, stagePlacement, Placement.space, Placement.spaceDeriv]

omit [NeZero n] in
/-- The placement that moves nothing ends in the slots. -/
theorem stage₀_top (D : Drawing N) (η : ℝ) (w : Fin N.ends → ℝ) (i : Fin N.ends) :
    (stage₀ D η w).track i 1 = (1 / 2, w i) := by
  simp (disch := norm_num) [stage₀, stagePlacement, smoothStep_of_ge]

namespace Net.Part

variable (ι : N.Part M) {D : Drawing M} {C : Choice M} {η δ : ℝ} {r : Fin N.vertices → ℝ}

/-- **The ribbons of a part**, carried to the slots of the whole. -/
theorem movedEdge_stage₀ (hC : C.IsAdapted D)
    (h : SLnCounit.Fits (ι.pullDrawing D) (ι.pullChoice C) η δ r)
    (hP : (stage₀ (ι.pullDrawing D) η (slot M.ends ∘ ι.ends)).IsAdmissible (ι.pullDrawing D) η)
    (j : Fin N.edges) (σ : ℝ) :
    (stage₀ (ι.pullDrawing D) η (slot M.ends ∘ ι.ends)).movedEdge (ι.pullDrawing D) η
        (ι.pullChoice C) j σ = resolvedEdge D C η (ι.edges j) (edgeTime D (ι.edges j) σ) ∧
      (stage₀ (ι.pullDrawing D) η (slot M.ends ∘ ι.ends)).movedFraming (ι.pullDrawing D) η
        (ι.pullChoice C) j σ = resolvedFraming D η (ι.edges j) (edgeTime D (ι.edges j) σ) := by
  set P := stage₀ (ι.pullDrawing D) η (slot M.ends ∘ ι.ends)
  have hη := h.pos
  have hm : 2 * η ≤ 1 / 3 := h.margin.trans h.margin_le
  have hframe : ∀ x s, P.frameShift (ι.pullDrawing D) x s = 0 := fun x s => by
    unfold Placement.frameShift
    cases N.attach x <;> simp [P, stage₀, stagePlacement]
  constructor
  · have hzero : ∀ b s, 0 ≤ intoTime b s → P.shift (ι.pullDrawing D) η (j, b) s = 0 :=
      fun b s hu => (shift_eq_zero hP fun i hi => by
        have := h.away_neg hi
        rw [endLevel]
        nlinarith).1
    have hpiece : ∀ b u,
        endPiece (ι.pullDrawing D) (ι.pullChoice C) η (j, b) u +
            P.shift (ι.pullDrawing D) η (j, b) (intoTime b u) =
          endPiece D C η (ι.edges j, b) u := by
      intro b u
      cases hx : N.attach (j, b) with
      | inr c =>
        rw [ι.endPiece_pull hC η hx]
        simp [Placement.shift, hx]
      | inl i =>
        have hw := (h.away_neg hx).ne
        obtain hfe := (N.attach_eq_inl _ i).1 hx
        rw [endPiece_of_inl _ _ η hx, endPiece_of_inl _ _ η ((ι.attach_inl_iff (j, b) i).2 hx)]
        simp only [Placement.shift, hx, endLevel, intoTime_intoTime]
        simp only [P, ← hfe] at hw ⊢
        rw [stage₀_track _ _ _ i hw, collarTrack, add_sub_cancel_left,
          mul_div_assoc, div_self hw, mul_one]
        show _ = collarPoint η ((ι.pullDrawing D).reading.pos (j, b))
          ((ι.pullDrawing D).away (j, b)) _ u
        rw [← hfe]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [stage₀, stagePlacement, collarPoint]
    simp only [Placement.movedEdge, (stage₀_space _ _ _ _ (0 : ℝ × ℝ × ℝ)).1, ι.edgeTime_pull, P]
    set s := edgeTime D (ι.edges j) σ
    by_cases h1 : s < 2 * η
    · have e := hpiece false s
      rw [intoTime_false] at e
      rw [hzero true s (by rw [intoTime_true]; linarith)]
      simpa [resolvedEdge, h1] using e
    · rw [hzero false s (by rw [intoTime_false]; linarith), add_zero]
      by_cases h2 : 1 - 2 * η < s
      · have e := hpiece true (1 - s)
        rw [intoTime_true, sub_sub_cancel] at e
        simpa [resolvedEdge, h1, h2] using e
      · rw [hzero true s (by rw [intoTime_true]; linarith), add_zero]
        simp [resolvedEdge, h1, h2, Net.Part.pullDrawing]
  · simp only [Placement.movedFraming, (stage₀_space _ _ _ _ _).2, hframe, add_zero,
      ι.edgeTime_pull, ι.resolvedFraming_pull, P]

namespace Cover

variable {R : Type u} [CommRing R] (v : Rˣ) {ι : N.Part M} {κ : N'.Part M}

omit [NeZero n] in
/-- **The end points of the whole** are those of the parts, in the slots of the whole. -/
theorem topBoundary_pts (hc : ι.Cover κ) (D : Drawing M) (η η' : ℝ) :
    (topBoundary (R := R) v M).pts =
      (stage₀ (ι.pullDrawing D) η (slot M.ends ∘ ι.ends)).targetPts v ∪
        (stage₀ (κ.pullDrawing D) η' (slot M.ends ∘ κ.ends)).targetPts v := by
  refine Set.ext fun a => ⟨?_, ?_⟩
  · rintro ⟨e, rfl⟩
    rcases (hc.ends.sup_eq_top.ge (mem_univ e) : e ∈ range ι.ends ∪ range κ.ends) with
      ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨i, by simp [stage₀_top, ι.freeEnd_eq]⟩
    · exact Or.inr ⟨i, by simp [stage₀_top, κ.freeEnd_eq]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨ι.ends i, by simp [stage₀_top, ι.freeEnd_eq]⟩
    · exact ⟨κ.ends i, by simp [stage₀_top, κ.freeEnd_eq]⟩

/-- The colours of the coupons of a part are those of the whole. -/
theorem arrow_coupon (ι : N.Part M) (C : Choice M) (c : Fin N.vertices) :
    Arrow.mk ((resolvedColouring (R := R) v (ι.pullChoice C)).coupon c) =
      Arrow.mk ((resolvedColouring (R := R) v C).coupon (ι.vertices c)) := by
  refine (arrow_mk_eqToHom_comp (baseColour_resolvedGraph v _ c) _).trans
    (Eq.trans ?_ (arrow_mk_eqToHom_comp (baseColour_resolvedGraph v C (ι.vertices c)) _).symm)
  exact congrArg (fun b => Arrow.mk ((listPowIso n v (!b) n).hom ≫ vertexColour v (!b)))
    (ι.kind_eq c).symm

/-- **The pair of the parts has the figure of the whole.** -/
theorem figure_eq (hc : ι.Cover κ) {D : Drawing M} {C : Choice M} (hD : D.IsShaped)
    (hC : C.IsAdapted D) {η δ δ' : ℝ} {r : Fin N.vertices → ℝ} {r' : Fin N'.vertices → ℝ}
    (h : SLnCounit.Fits (ι.pullDrawing D) (ι.pullChoice C) η δ r)
    (h' : SLnCounit.Fits (κ.pullDrawing D) (κ.pullChoice C) η δ' r')
    (hP : (stage₀ (ι.pullDrawing D) η (slot M.ends ∘ ι.ends)).IsAdmissible (ι.pullDrawing D) η)
    (hP' : (stage₀ (κ.pullDrawing D) η (slot M.ends ∘ κ.ends)).IsAdmissible (κ.pullDrawing D) η)
    {B : Boundary (VectorCat R n v)} {T : Diagram (∅ : Boundary (VectorCat R n v)) B}
    (hT : T.shape = pairShape v (stage₀ (ι.pullDrawing D) η (slot M.ends ∘ ι.ends))
      (stage₀ (κ.pullDrawing D) η (slot M.ends ∘ κ.ends)) (ι.pullDrawing D) (ι.pullChoice C) η
      (κ.pullDrawing D) (κ.pullChoice C) η)
    {T' : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v M)}
    (hT' : T'.shape = resolvedShape v D C η) : T.figure = T'.figure := by
  rw [← T.ofShape_eq _ hT, ← T'.ofShape_eq _ hT']
  let lift : ∀ {K : Net n}, K.Part M → Fin (K.loops + K.edges) → Fin (M.loops + M.edges) :=
    fun φ => Fin.addCases (fun i => Fin.castAdd M.edges (φ.loops i))
      fun j => Fin.natAdd M.loops (φ.edges j)
  let ribbon : Fin (N.loops + N.edges + (N'.loops + N'.edges)) → Fin (M.loops + M.edges) :=
    Fin.addCases (lift ι) (lift κ)
  let coupon : Fin (N.vertices + N'.vertices) → Fin M.vertices :=
    Fin.addCases ι.vertices κ.vertices
  have hpart : ∀ {K : Net n} (φ : K.Part M) {δ : ℝ} {r : Fin K.vertices → ℝ},
      SLnCounit.Fits (φ.pullDrawing D) (φ.pullChoice C) η δ r →
      (stage₀ (φ.pullDrawing D) η (slot M.ends ∘ φ.ends)).IsAdmissible (φ.pullDrawing D) η →
      ∀ a : Fin (K.loops + K.edges),
        ((movedShape v (stage₀ (φ.pullDrawing D) η (slot M.ends ∘ φ.ends)) (φ.pullDrawing D)
            (φ.pullChoice C) η).strand a = (resolvedShape v D C η).strand (lift φ a)) ∧
        (movedShape v (stage₀ (φ.pullDrawing D) η (slot M.ends ∘ φ.ends)) (φ.pullDrawing D)
            (φ.pullChoice C) η).framing a = (resolvedShape v D C η).framing (lift φ a) := by
    intro K φ δ r hf ha a
    constructor <;> funext s
    · induction a using Fin.addCases with
      | left i =>
        simp [lift, movedShape, resolvedShape, Shape.mk, Shape.strand,
          (stage₀_space _ _ _ _ (0 : ℝ × ℝ × ℝ)).1, Net.Part.pullDrawing]
      | right j =>
        simp [lift, movedShape, resolvedShape, Shape.mk, Shape.strand,
          (φ.movedEdge_stage₀ hC hf ha j s).1]
    · induction a using Fin.addCases with
      | left i =>
        simp [lift, movedShape, resolvedShape, Shape.mk, Shape.framing,
          (stage₀_space _ _ _ _ _).2, Net.Part.pullDrawing]
      | right j =>
        simp [lift, movedShape, resolvedShape, Shape.mk, Shape.framing,
          (φ.movedEdge_stage₀ hC hf ha j s).2]
  have hs : ∀ a, (pairShape v (stage₀ (ι.pullDrawing D) η (slot M.ends ∘ ι.ends))
      (stage₀ (κ.pullDrawing D) η (slot M.ends ∘ κ.ends)) (ι.pullDrawing D) (ι.pullChoice C) η
      (κ.pullDrawing D) (κ.pullChoice C) η).strand a =
        (resolvedShape v D C η).strand (ribbon a) ∧
      (pairShape v (stage₀ (ι.pullDrawing D) η (slot M.ends ∘ ι.ends))
      (stage₀ (κ.pullDrawing D) η (slot M.ends ∘ κ.ends)) (ι.pullDrawing D) (ι.pullChoice C) η
      (κ.pullDrawing D) (κ.pullChoice C) η).framing a =
        (resolvedShape v D C η).framing (ribbon a) := by
    intro (a : Fin (N.loops + N.edges + (N'.loops + N'.edges)))
    induction a using Fin.addCases with
    | left a =>
      obtain ⟨e1, e2⟩ := hpart ι h hP a
      simp only [pairShape, Shape.mk, Shape.strand, Shape.framing, ribbon]
      erw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
      exact ⟨e1, e2⟩
    | right a =>
      obtain ⟨e1, e2⟩ := hpart κ h' hP' a
      simp only [pairShape, Shape.mk, Shape.strand, Shape.framing, ribbon]
      erw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
      exact ⟨e1, e2⟩
  have hdir : ∀ a : Fin (N.loops + N.edges + (N'.loops + N'.edges)),
      ((resolvedGraph (ι.pullChoice C)).sum (resolvedGraph (κ.pullChoice C))).dir a = true ∧
        ((resolvedColouring (R := R) v (ι.pullChoice C)).sum
          (resolvedColouring v (κ.pullChoice C))).ribbon a = colour v := by
    intro a
    induction a using Fin.addCases with
    | left a => simp [resolvedGraph, resolvedColouring, Colouring.sum]
    | right a => simp [resolvedGraph, resolvedColouring, Colouring.sum]
  have hsurj : Function.Surjective ribbon := by
    intro x
    induction x using Fin.addCases with
    | left i =>
      rcases (hc.loops.sup_eq_top.ge (mem_univ i) : i ∈ range ι.loops ∪ range κ.loops) with
        ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨Fin.castAdd _ (Fin.castAdd _ a), by simp [ribbon, lift]⟩
      · exact ⟨Fin.natAdd _ (Fin.castAdd _ a), by simp [ribbon, lift]⟩
    | right j =>
      rcases (hc.edges.sup_eq_top.ge (mem_univ j) : j ∈ range ι.edges ∪ range κ.edges) with
        ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨Fin.castAdd _ (Fin.natAdd _ a), by simp [ribbon, lift]⟩
      · exact ⟨Fin.natAdd _ (Fin.natAdd _ a), by simp [ribbon, lift]⟩
  have hk : ∀ c : Fin (N.vertices + N'.vertices),
      (unitSquare.domRestrict ((pairShape v (stage₀ (ι.pullDrawing D) η (slot M.ends ∘ ι.ends))
        (stage₀ (κ.pullDrawing D) η (slot M.ends ∘ κ.ends)) (ι.pullDrawing D) (ι.pullChoice C) η
        (κ.pullDrawing D) (κ.pullChoice C) η).plaque c),
        Arrow.mk (((resolvedColouring (R := R) v (ι.pullChoice C)).sum
          (resolvedColouring v (κ.pullChoice C))).coupon c)) =
      (unitSquare.domRestrict (resolvedPlaque D C η (coupon c)),
        Arrow.mk ((resolvedColouring (R := R) v C).coupon (coupon c))) := by
    intro c
    induction c using Fin.addCases with
    | left c =>
      refine Prod.ext ?_ ((Colouring.sum_coupon_castAdd
        (resolvedColouring (R := R) v (ι.pullChoice C))
        (resolvedColouring v (κ.pullChoice C)) c).trans ?_)
      · funext q
        simp only [pairShape, movedShape, Shape.mk, Shape.plaque, coupon, Set.domRestrict_apply]
        erw [Fin.addCases_left, Fin.addCases_left]
        simp [(stage₀_space _ _ _ _ (0 : ℝ × ℝ × ℝ)).1, ι.resolvedPlaque_pull hD]
      · refine (arrow_coupon v ι C c).trans ?_
        exact congrArg (fun x => Arrow.mk ((resolvedColouring (R := R) v C).coupon x))
          (show ι.vertices c = coupon _ by simp [coupon])
    | right c =>
      refine Prod.ext ?_ ((Colouring.sum_coupon_natAdd
        (resolvedColouring (R := R) v (ι.pullChoice C))
        (resolvedColouring v (κ.pullChoice C)) c).trans ?_)
      · funext q
        simp only [pairShape, movedShape, Shape.mk, Shape.plaque, coupon, Set.domRestrict_apply]
        erw [Fin.addCases_right, Fin.addCases_right]
        simp [(stage₀_space _ _ _ _ (0 : ℝ × ℝ × ℝ)).1, κ.resolvedPlaque_pull hD]
      · refine (arrow_coupon v κ C c).trans ?_
        exact congrArg (fun x => Arrow.mk ((resolvedColouring (R := R) v C).coupon x))
          (show κ.vertices c = coupon _ by simp [coupon])
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨a, s, hs', α, hα, β, hβ, γ, rfl⟩
    refine ⟨ribbon a, s, hs', α, hα, β, hβ, γ, ?_⟩
    simp only [Diagram.ofShape, (hs a).1, (hs a).2]
    exact Prod.ext rfl (Prod.ext
      (congrArg (fun b => (α * outward b) • _) (hdir a).1) (Prod.ext rfl (hdir a).2))
  · rintro ⟨x, s, hs', α, hα, β, hβ, γ, rfl⟩
    obtain ⟨a, rfl⟩ := hsurj x
    refine ⟨a, s, hs', α, hα, β, hβ, γ, ?_⟩
    simp only [Diagram.ofShape, (hs a).1, (hs a).2]
    exact Prod.ext rfl (Prod.ext
      (congrArg (fun b => (α * outward b) • _) (hdir a).1.symm) (Prod.ext rfl (hdir a).2.symm))
  · rintro ⟨c, rfl⟩
    exact ⟨coupon c, (hk c).symm⟩
  · rintro ⟨x, rfl⟩
    rcases (hc.vertices.sup_eq_top.ge (mem_univ x) : x ∈ range ι.vertices ∪ range κ.vertices) with
      ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨Fin.castAdd N'.vertices c, (hk _).trans (congrArg (fun x => (unitSquare.domRestrict
        (resolvedPlaque D C η x), Arrow.mk ((resolvedColouring (R := R) v C).coupon x)))
          (show coupon (Fin.castAdd N'.vertices c) = ι.vertices c by simp [coupon]))⟩
    · exact ⟨Fin.natAdd N.vertices c, (hk _).trans (congrArg (fun x => (unitSquare.domRestrict
        (resolvedPlaque D C η x), Arrow.mk ((resolvedColouring (R := R) v C).coupon x)))
          (show coupon (Fin.natAdd N.vertices c) = κ.vertices c by simp [coupon]))⟩

end Cover

end Net.Part

end Skein.SLnCounit

end
