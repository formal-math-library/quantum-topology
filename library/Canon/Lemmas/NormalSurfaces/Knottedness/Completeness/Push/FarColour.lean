/-
The colour of a trivial side at the far sheet of a product part.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.ColourPotential
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetedEnds
import Canon.Lemmas.NormalSurfaces.Knottedness.Unglue

/-!
# A trivial side away from the bands

A surface that misses the verticals at the sides where a product part is to be unglued, with a
trivial side away from one sheet there, is as far away at the other sheet: the parity of the
vertices is one at the four corners of each such side. The side can then be taken false on every
segment of these regions, as only its values in the lakes matter.

## Main results

* `PatternedComplex.Pattern.IsTrivialSide.congr`: only the colours in the lakes matter.
* `PatternedComplex.IsSheetedEnds.exists_isTrivialSide_false`: false at the ends of all band
  sides.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

/-- **A trivial side depends on its colours in the lakes only**, as long as segments keep one
colour. -/
theorem Pattern.IsTrivialSide.congr {P : C.Pattern} {col col' : Place P.count → Bool}
    (h : P.IsTrivialSide col) (hlake : ∀ x : Place P.count, C.kind x.1 = .lake → col' x = col x)
    (hseg : ∀ x y, P.gapSetoid x y → col' x = col' y) : P.IsTrivialSide col' := by
  have hiff : ∀ x : Place P.count, (C.kind x.1 = .lake ∧ col' x = true) =
      (C.kind x.1 = .lake ∧ col x = true) := fun x =>
    propext (and_congr_right fun hx => by rw [hlake x hx])
  have htail : P.IsMarkedTail col' = P.IsMarkedTail col := funext fun d =>
    propext (and_congr_right fun _ => Iff.of_eq (hiff ⟨d, 0⟩))
  refine ⟨⟨hseg, fun d hd => ?_, fun p hp => ?_, fun p hp => ?_⟩, ?_, ?_, ?_⟩
  · rw [hlake _ ((C.kind_next d).trans hd), hlake ⟨d, Fin.last _⟩ hd]
    exact h.isColouring.corner d hd
  · rw [hlake p.place hp, hlake (P.gapBefore p) hp]
    exact h.isColouring.point p hp
  · rw [hlake (P.arc p).place ((P.kind_arc p).trans hp), hlake (P.gapBefore p) hp]
    exact h.isColouring.arc p hp
  · have := h.isDiscSide
    simp only [Pattern.IsDiscSide, Pattern.sideGaps] at this ⊢
    rw [show (fun d => C.kind d = .lake ∧ col' ⟨d, 0⟩ = true) =
      fun d => C.kind d = .lake ∧ col ⟨d, 0⟩ = true from funext fun d => hiff ⟨d, 0⟩, funext hiff]
    exact this
  · simpa only [Pattern.IsBranch, htail] using h.branch_unique
  · simpa only [htail] using h.no_circle

/-- A dart and the next one of its region are of one component. -/
theorem componentSetoid_apply_next (d : Fin C.size) : C.componentSetoid d (C.next d) :=
  Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
    (Relation.EqvGen.rel _ _ (Or.inl (C.next_apply d)))

/-- A parity of vertices is alike on a flipped dart and on the next one. -/
theorem vertexParity_flip {g : Fin C.size → ZMod 2}
    (hgv : ∀ d e, C.vertexSetoid d e → g d = g e) (d : Fin C.size) :
    g (C.flip d) = g (C.next d) ∧ g (C.next (C.flip d)) = g d :=
  ⟨hgv _ _ (Relation.EqvGen.rel _ _ (Or.inl (C.next_apply d))),
    (hgv _ _ (Relation.EqvGen.rel d _ (Or.inl (C.next_flip d)))).symm⟩

/-- **An untouched edge whose vertices see no colour in the lakes has none on its copies.** -/
theorem Pattern.IsColouring.apply_eq_false_of_vertexParity {R : C.Pattern}
    {col : Place R.count → Bool} (hR : R.IsColouring col) {g : Fin C.size → ZMod 2}
    (hgv : ∀ d e, C.vertexSetoid d e → g d = g e)
    (hgn : ∀ d, g (C.next d) = g d + R.count d) {v : Fin C.size} (h0 : R.count v = 0)
    (hfalse : ∀ x, C.kind x = .lake → C.componentSetoid v x → g x = g v → col ⟨x, 0⟩ = false)
    (i : Fin (R.count v + 1)) {y : Place R.count} (hy : R.gapSetoid ⟨v, i⟩ y)
    (hk : C.kind y.1 = .lake) : col ⟨v, i⟩ = false := by
  let K : Place R.count → Prop := fun y =>
    C.componentSetoid v y.1 ∧ g y.1 = g v ∧ R.count y.1 = 0
  have hle : R.gapSetoid ≤ Setoid.ker K := by
    have hf : ∀ y : Place R.count, K y → K (R.reverseGap C.flip R.count_flip y) :=
      fun y ⟨h₁, h₂, h₃⟩ => by
        refine ⟨Setoid.trans' _ h₁ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))), ?_,
          (R.count_flip _).trans h₃⟩
        show g (C.flip y.1) = g v
        rw [(vertexParity_flip hgv _).1, hgn, h₃, h₂]
        simp
    have hg : ∀ y : Place R.count, C.glue y.1 ≠ y.1 → K y →
        K (R.reverseGap C.glue R.count_glue y) := fun y hy ⟨h₁, h₂, h₃⟩ => by
      refine ⟨Setoid.trans' _ h₁ (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))), ?_,
        (R.count_glue _).trans h₃⟩
      show g (C.glue y.1) = g v
      rw [hgv (C.glue y.1) (C.next y.1) (Relation.EqvGen.rel _ _ (Or.inr
        ⟨(C.kind_glue _).trans ((C.glue_ne_iff _).1 hy), by rw [C.glue_glue]⟩)), hgn, h₃, h₂]
      simp
    refine Setoid.eqvGen_le fun x y hxy => ?_
    show K x = K y
    rcases hxy with rfl | ⟨hne, rfl⟩
    · refine propext ⟨hf x, fun hy => ?_⟩
      have := hf _ hy
      rwa [show R.reverseGap C.flip R.count_flip (R.reverseGap C.flip R.count_flip x) = x from
        Place.ext_val (C.flip_flip _) (by
          have := x.2.2
          simp only [Pattern.reverseGap, R.count_flip]
          omega)] at this
    · refine propext ⟨hg x hne, fun hy => ?_⟩
      have := hg _ (show C.glue (C.glue x.1) ≠ C.glue x.1 by
        rw [C.glue_glue]; exact hne.symm) hy
      rwa [show R.reverseGap C.glue R.count_glue (R.reverseGap C.glue R.count_glue x) = x from
        Place.ext_val (C.glue_glue _) (by
          have := x.2.2
          simp only [Pattern.reverseGap, R.count_glue]
          omega)] at this
  obtain ⟨hvy, hgy, hy0⟩ : K y :=
    (hle hy : K ⟨v, i⟩ = K y).mp ⟨Setoid.refl' _ v, rfl, h0⟩
  rw [hR.segment _ _ hy,
    show y = ⟨y.1, 0⟩ from Place.ext_val rfl (by have := y.2.2; simp; omega)]
  exact hfalse y.1 hk hvy hgy

namespace IsSheetedEnds

variable {V : Finset (Fin C.size)} {S : Bool → Finset (Fin C.size)} (h : C.IsSheetedEnds V S)

include h in
/-- **The four corners of a band side have one parity**, and the lakes there that see it are
uncoloured, as at the sheet given. -/
theorem parity_band_side (hV : C.IsProductSet V) {W : Finset (Fin C.size)}
    (hW : C.IsUngluable W) {R : C.Pattern} {col : Place R.count → Bool}
    (hR : R.IsColouring col) {g : Fin C.size → ZMod 2}
    (hgv : ∀ d e, C.vertexSetoid d e → g d = g e)
    (hgn : ∀ d, g (C.next d) = g d + R.count d)
    (hgc : ∀ d e, C.kind d = .lake → C.kind e = .lake → C.componentSetoid d e →
      g d + (col ⟨d, 0⟩).toNat = g e + (col ⟨e, 0⟩).toNat) {b : Bool}
    (hcount : ∀ v ∈ V, v ∈ W → R.count v = 0)
    (hend : ∀ v ∈ V, v ∈ W → C.flip (C.next v) ∈ S b →
      col ⟨C.flip (C.next v), 0⟩ = false ∧ col ⟨C.flip (C.next v), Fin.last _⟩ = false)
    {v : Fin C.size} (hv : v ∈ V) (hvW : v ∈ W) :
    g (C.next (C.next v)) = g v ∧
      ∀ x, C.kind x = .lake → C.componentSetoid v x → g x = g v → col ⟨x, 0⟩ = false := by
  have hnear : ∀ v ∈ V, v ∈ W → C.flip (C.next v) ∈ S b →
      g (C.next (C.next v)) = g v ∧ g (C.flip (C.next v)) = g v := fun v hv hvW hb => by
    obtain ⟨h₀, h₁⟩ := hend v hv hvW hb
    have hk := h.lake b _ hb
    have hk' : C.kind (C.next (C.flip (C.next v))) = .lake := (C.kind_next _).trans hk
    rw [← hR.corner _ hk] at h₁
    have e := hgc _ _ hk hk' (componentSetoid_apply_next _)
    rw [h₀, h₁, (vertexParity_flip hgv _).1, (vertexParity_flip hgv _).2, hgn v,
      hcount v hv hvW] at e
    exact ⟨by simpa using e, by rw [(vertexParity_flip hgv _).1]; simpa using e⟩
  suffices ∃ e, g (C.next (C.next v)) = g v ∧ C.kind e = .lake ∧ C.componentSetoid v e ∧
      g e = g v ∧ col ⟨e, 0⟩ = false by
    obtain ⟨e, h₂, he, hve, hge, hce⟩ := this
    refine ⟨h₂, fun x hx hvx hgx => ?_⟩
    have := hgc x e hx he (Setoid.trans' _ (Setoid.symm' _ hvx) hve)
    rw [hgx, hge, hce] at this
    cases hcx : col ⟨x, 0⟩
    · rfl
    · rw [hcx] at this
      simp at this
  obtain ⟨c, hc, -⟩ := h.ends v hv
  have hlink : C.componentSetoid v (C.flip (C.next v)) :=
    Setoid.trans' _ (componentSetoid_apply_next v) (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
  by_cases hcb : c = b
  · subst hcb
    obtain ⟨h₂, he⟩ := hnear v hv hvW hc
    exact ⟨_, h₂, h.lake c _ hc, hlink, he, (hend v hv hvW hc).1⟩
  · obtain rfl : b = !c := by cases b <;> cases c <;> simp_all
    have hb := h.mem_opposite hV hv hc
    have hv' := hV.next_next_mem v hv
    have hvW' : C.next (C.next v) ∈ W := hW.next_mem _ (hW.next_mem v hvW)
    obtain ⟨h₂, he⟩ := hnear _ hv' hvW' hb
    rw [hV.rim v hv] at h₂
    refine ⟨_, h₂.symm, h.lake _ _ hb, ?_, he.trans h₂.symm, (hend _ hv' hvW' hb).1⟩
    exact Setoid.trans' _
      (Setoid.trans' _ (componentSetoid_apply_next v) (componentSetoid_apply_next _))
      (Setoid.trans' _ (componentSetoid_apply_next _)
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))))

include h in
open Classical in
/-- **A trivial side false at the bands of one sheet can be false on all band regions.** -/
theorem exists_isTrivialSide_false (hV : C.IsProductSet V)
    {W : Finset (Fin C.size)} (hW : C.IsUngluable W)
    (hWspec : ∀ d, d ∈ W ↔
      C.kind d = .glued ∧ ¬(d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V))
    (hexact : C.IsExact (ZMod 2)) (hsph : C.IsSpherical) (hsep : C.HasSeparateCaps)
    (hreg : C.HasRegularVertices) (hconn : C.HasConnectedBoundary) {R : C.Pattern}
    {col : Place R.count → Bool} (hR : R.IsTrivialSide col) {b : Bool}
    (hcount : ∀ v ∈ V, v ∈ W → R.count v = 0)
    (hend : ∀ v ∈ V, v ∈ W → C.flip (C.next v) ∈ S b →
      col ⟨C.flip (C.next v), 0⟩ = false ∧ col ⟨C.flip (C.next v), Fin.last _⟩ = false) :
    ∃ col', R.IsTrivialSide col' ∧
      ∀ w ∈ W, col' ⟨w, 0⟩ = false ∧ col' ⟨w, Fin.last _⟩ = false := by
  obtain ⟨g, hgv, hgn, hgc⟩ :=
    hR.isColouring.exists_vertexParity hexact hsph hsep hreg hconn
  let col' : Place R.count → Bool := fun x =>
    col x && decide (∃ y, R.gapSetoid x y ∧ C.kind y.1 = .lake)
  have hseg : ∀ x y, R.gapSetoid x y → col' x = col' y := fun x y hxy => by
    simp only [col', hR.isColouring.segment x y hxy]
    exact congrArg _ (decide_eq_decide.2
      ⟨fun ⟨z, hz, hk⟩ => ⟨z, Setoid.trans' _ (Setoid.symm' _ hxy) hz, hk⟩,
        fun ⟨z, hz, hk⟩ => ⟨z, Setoid.trans' _ hxy hz, hk⟩⟩)
  have hside : ∀ v ∈ V, v ∈ W → g (C.next (C.next v)) = g v ∧
      ∀ x, C.kind x = .lake → C.componentSetoid v x → g x = g v → col ⟨x, 0⟩ = false :=
    fun v hv hvW => h.parity_band_side hV hW hR.isColouring hgv hgn hgc hcount hend hv hvW
  -- a vertical has no coloured segment in a lake
  have hvert : ∀ v ∈ V, v ∈ W → ∀ i, col' ⟨v, i⟩ = false := fun v hv hvW i => by
    by_contra hne
    simp only [col', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
    obtain ⟨hc, y, hy, hk⟩ := hne
    rw [hR.isColouring.apply_eq_false_of_vertexParity hgv hgn (hcount v hv hvW)
      (hside v hv hvW).2 i hy hk] at hc
    cases hc
  -- the two other edges of a band side
  have hrim : ∀ v ∈ V, v ∈ W →
      col' ⟨C.next v, 0⟩ = false ∧ col' ⟨C.next v, Fin.last _⟩ = false := fun v hv hvW => by
    have hk := hV.kind_end v hv
    have hlink : C.componentSetoid v (C.flip (C.next v)) :=
      Setoid.trans' _ (componentSetoid_apply_next v) (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
    have h₀ := (hside v hv hvW).2 _ hk hlink
      (by rw [(vertexParity_flip hgv _).1]; exact (hside v hv hvW).1)
    have h₁ := (hside v hv hvW).2 (C.next (C.flip (C.next v))) ((C.kind_next _).trans hk)
      (Setoid.trans' _ hlink (componentSetoid_apply_next _))
      (by rw [(vertexParity_flip hgv _).2, hgn, hcount v hv hvW]; simp)
    rw [hR.isColouring.corner _ hk] at h₁
    have hrev : ∀ j, col ⟨C.next v, j⟩ =
        col (R.reverseGap C.flip R.count_flip ⟨C.next v, j⟩) := fun j =>
      hR.isColouring.segment _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
    have e₀ : R.reverseGap C.flip R.count_flip ⟨C.next v, 0⟩ =
        ⟨C.flip (C.next v), Fin.last _⟩ :=
      Place.ext_val rfl (by simp [Pattern.reverseGap, R.count_flip])
    have e₁ : R.reverseGap C.flip R.count_flip ⟨C.next v, Fin.last _⟩ =
        ⟨C.flip (C.next v), 0⟩ :=
      Place.ext_val rfl (by simp [Pattern.reverseGap])
    refine ⟨?_, ?_⟩ <;> simp only [col', hrev, e₀, e₁, h₀, h₁, Bool.false_and]
  have hmain : ∀ w ∈ W, w ∈ C.productDarts V →
      col' ⟨w, 0⟩ = false ∧ col' ⟨w, Fin.last _⟩ = false := fun w hw hwp => by
    simp only [productDarts, Finset.mem_union, Finset.mem_image] at hwp
    rcases hwp with (hv | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
    · exact ⟨hvert w hv hw _, hvert w hv hw _⟩
    · have hu := hV.flip_mem v hv
      rw [← C.next_flip v] at hw ⊢
      refine hrim _ hu ?_
      have := hW.next_mem _ (hW.next_mem _ (hW.next_mem _ hw))
      rwa [hV.rim _ hu] at this
    · exfalso
      have e : C.rot (C.rot v) = C.flip (C.next (C.next (C.next v))) := by
        refine (C.flip_flip _).symm.trans (congrArg C.flip (C.next.injective ?_))
        rw [C.next_flip, C.rot_rot_rot, hV.rim v hv]
      have := hW.kind _ hw
      rw [e, hV.kind_end _ (hV.next_next_mem v hv)] at this
      cases this
  refine ⟨col', hR.congr (fun x hx => ?_) hseg, fun w hw => ?_⟩
  · simp only [col', decide_eq_true (⟨x, Setoid.refl' _ _, hx⟩ :
      ∃ y, R.gapSetoid x y ∧ C.kind y.1 = .lake), Bool.and_true]
  by_cases hwp : w ∈ C.productDarts V
  · exact hmain w hw hwp
  obtain ⟨hk, hne⟩ := (hWspec w).1 hw
  have hgp : C.glue w ∈ C.productDarts V := by
    by_contra e
    exact hne (iff_of_false hwp e)
  obtain ⟨h₀, h₁⟩ := hmain _ (hW.glue_mem w hw) hgp
  have hrev : ∀ j, col' ⟨w, j⟩ = col' (R.reverseGap C.glue R.count_glue ⟨w, j⟩) := fun j =>
    hseg _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨(C.glue_ne_iff w).2 hk, rfl⟩))
  rw [hrev, hrev, show R.reverseGap C.glue R.count_glue ⟨w, 0⟩ = ⟨C.glue w, Fin.last _⟩ from
      Place.ext_val rfl (by simp [Pattern.reverseGap, R.count_glue]),
    show R.reverseGap C.glue R.count_glue ⟨w, Fin.last _⟩ = ⟨C.glue w, 0⟩ from
      Place.ext_val rfl (by simp [Pattern.reverseGap])]
  exact ⟨h₁, h₀⟩

end IsSheetedEnds

end NormalSurfaces.Knottedness.PatternedComplex
