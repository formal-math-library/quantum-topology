/-
Crossings at the frontier of untouched lakes in a sheet.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.CircleSeam
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanSideVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetExits
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.RimParity
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.UnglueVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.PatternGraph
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Stage

/-!
# The frontier of untouched lakes in a sheet

Untouched lakes on the side carried back from the fan meet the product part in rims between
crossed verticals.  Where their frontier changes between rims and seams the seam goes on to a
crossed marked end, so there are at most as many changes as crossings, and a vertex at which marks
leave the seams branches in the side of the fan.

## Main results

* `PatternedComplex.IsSheetedEnds.card_changes_le`, `branch_unique`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset StateCircles

variable {C : PatternedComplex} {V W A : Finset (Fin C.size)}

/-- Beside lakes outside the product part, an edge whose other side is among them is off the
frontier of the part. -/
theorem flip_notMem_of_boundaryMate_mem (hV : C.IsProductSet V)
    (hspec : ∀ d, d ∈ W ↔ C.kind d = .glued ∧
      ¬ (d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V))
    (hs : C.HasSteadyBridges) (hlake : ∀ d ∈ A, C.kind d = .lake)
    (hprod : ∀ d ∈ A, d ∉ C.productDarts V) {z : Fin C.size} (hz : z ∈ A)
    (hmate : C.boundaryMate z ∈ A) : C.flip z ∉ W := fun hf => by
  obtain ⟨hk, hiff⟩ := (hspec _).1 hf
  have hkz : C.kind z ≠ .glued := by rw [hlake z hz]; decide
  have he := hs.boundaryMate_eq_flip_glue_flip hkz hk
  refine hprod _ hmate ?_
  rw [he, hV.flip_mem_productDarts_iff]
  by_contra hg
  exact hiff (iff_of_false (fun e => hprod z hz ((hV.flip_mem_productDarts_iff z).1 e)) hg)

/-- Round such a lake the vertices are those after ungluing. -/
theorem vertexSetoid_unglue_turn (hV : C.IsProductSet V) {hW : C.IsUngluable W}
    (hspec : ∀ d, d ∈ W ↔ C.kind d = .glued ∧
      ¬ (d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V))
    (hs : C.HasSteadyBridges) (hlake : ∀ d ∈ A, C.kind d = .lake)
    (hprod : ∀ d ∈ A, d ∉ C.productDarts V) {z : Fin C.size} (hz : z ∈ A)
    (hmate : C.boundaryMate z ∈ A) : (C.unglue hW).vertexSetoid z (C.turn z) := by
  have hf := flip_notMem_of_boundaryMate_mem hV hspec hs hlake hprod hz hmate
  obtain ⟨hmW, hm⟩ := (boundaryMate_unglue_cases hW hs (hlake z hz)).2 hf
  have hk : (C.unglue hW).kind z = .lake :=
    (kind_unglue_of_not_mem hW (hW.not_mem (by rw [hlake z hz]; decide))).trans (hlake z hz)
  rw [turn_apply, ← hm]
  exact vertexSetoid_next_boundaryMate (C := C.unglue hW) (d := z) (by rw [hk]; decide)

/-- A step round the frontier keeps to one vertex of the unglued complex and is found again from
its end. -/
theorem IsRimStep.vertexSetoid_unglue (hV : C.IsProductSet V) {hW : C.IsUngluable W}
    (hspec : ∀ d, d ∈ W ↔ C.kind d = .glued ∧
      ¬ (d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V))
    (hs : C.HasSteadyBridges) (hlake : ∀ d ∈ A, C.kind d = .lake)
    (hprod : ∀ d ∈ A, d ∉ C.productDarts V) (hnext : ∀ d ∈ A, C.next d ∈ A) {d e : Fin C.size}
    (hd : d ∈ A) (h : C.IsRimStep (C.IsExitOf A) d e) :
    (C.unglue hW).vertexSetoid (C.next d) e := by
  obtain ⟨n, hn, -, hmin⟩ := h
  suffices key : ∀ m ≤ n, (⇑C.turn)^[m] (C.next d) ∈ A ∧
      (C.unglue hW).vertexSetoid (C.next d) ((⇑C.turn)^[m] (C.next d)) from hn ▸ (key n le_rfl).2
  intro m hm
  induction m with
  | zero => exact ⟨hnext d hd, Setoid.refl' _ _⟩
  | succ m ih =>
    obtain ⟨hz, hv⟩ := ih (by omega)
    have hmate : C.boundaryMate ((⇑C.turn)^[m] (C.next d)) ∈ A := by
      by_contra hne
      exact hmin m (by omega) ⟨hz, hne⟩
    rw [Function.iterate_succ_apply']
    exact ⟨turn_apply (C := C) _ ▸ hnext _ hmate,
      Setoid.trans' _ hv (vertexSetoid_unglue_turn hV hspec hs hlake hprod hz hmate)⟩

/-- A vertex without darts of the product part stays one after ungluing. -/
theorem vertexSetoid_unglue_of_outside {hW : C.IsUngluable W}
    (hV : C.IsProductSet V)
    (hspec : ∀ d, d ∈ W ↔ C.kind d = .glued ∧
      ¬ (d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V))
    {d x : Fin C.size} (hout : ∀ y, C.vertexSetoid d y → y ∉ C.productDarts V)
    (h : C.vertexSetoid d x) : (C.unglue hW).vertexSetoid d x := by
  let S : Fin C.size → Prop := fun y => (C.unglue hW).vertexSetoid d y
  suffices hle : C.vertexSetoid ≤ Setoid.ker S from
    (show S d = S x from hle h).mp (Setoid.refl' _ _)
  refine Setoid.eqvGen_le fun a z haz => propext ?_
  rcases haz with rfl | ⟨hk, rfl⟩
  · have : (C.unglue hW).vertexSetoid a (C.rot a) := Relation.EqvGen.rel _ _ (Or.inl rfl)
    exact ⟨fun g => Setoid.trans' _ g this, fun g => Setoid.trans' _ g (Setoid.symm' _ this)⟩
  · by_cases ha : a ∈ W
    · refine iff_of_false (fun g => ?_) fun g => ?_
      · have hX := hW.vertexSetoid_of_unglue g
        refine ((hspec a).1 ha).2 (iff_of_false (hout a hX) fun hg => ?_)
        exact hout _ (Setoid.trans' _ hX (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩)))
          ((hV.next_mem_productDarts_iff _).2 hg)
      · have hX := hW.vertexSetoid_of_unglue g
        refine ((hspec a).1 ha).2 (iff_of_false (hout a (Setoid.trans' _ hX (Setoid.symm' _
          (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩))))) fun hg => ?_)
        exact hout _ hX ((hV.next_mem_productDarts_iff _).2 hg)
    · have : (C.unglue hW).vertexSetoid a (C.next (C.glue a)) := Relation.EqvGen.rel _ _
        (Or.inr ⟨(kind_unglue_of_not_mem hW ha).trans hk, by
          show C.next (C.glue a) = C.next ((C.unglue hW).glue a)
          rw [glue_unglue, if_neg ha]⟩)
      exact ⟨fun g => Setoid.trans' _ g this, fun g => Setoid.trans' _ g (Setoid.symm' _ this)⟩

namespace IsSheetedEnds

variable {X : PatternedComplex} {V : Finset (Fin X.size)} {S : Bool → Finset (Fin X.size)}
  {W : Finset (Fin X.size)} {hW : X.IsUngluable W} (h : X.IsSheetedEnds V S)
  (hV : X.IsProductSet V)
  (hspec : ∀ d, d ∈ W ↔ X.kind d = .glued ∧
    ¬ (d ∈ X.productDarts V ↔ X.glue d ∈ X.productDarts V))
  (hs : X.HasSteadyBridges) (hc : X.IsVertexCapped) (hsep : X.HasSeparateCaps)
  (hseam : ∀ d, X.mark d = true → X.kind d = .lake ∧ X.kind (X.flip d) = .lake)
  (b : Bool) (Q : (X.unglue hW).Pattern) (hcr : Q.crossings ≤ 3)
  (hQP : ∀ d : Fin X.size, d ∈ X.productDarts V → Q.count d = 0)
  (hfar : ∀ v ∈ V, v ∈ W → X.flip (X.next v) ∈ S (!b) → Q.count (X.glue (X.next v)) = 0)
  {colT : Place ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).count → Bool}
  (hside : ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).IsTrivialSide colT)
  (hfalse : ∀ w : Fin X.size, w ∈ W → colT ⟨w, 0⟩ = false ∧ colT ⟨w, Fin.last _⟩ = false)

include h hseam in
/-- Where a sheet ends across an edge, the edge is marked and its other side is off the sheet. -/
theorem mark_of_seam {d : Fin X.size} (hd : d ∈ S b) (hm : X.boundaryMate d ∉ S b) :
    X.mark d = true ∧ X.flip d ∉ S b := by
  have hmk := h.seam b d hd hm
  have := (hseam d hmk).2
  rw [boundaryMate_eq_flip (by rw [h.lake b d hd]; decide) (by rw [this]; decide)] at hm
  exact ⟨hmk, hm⟩

include h hV hspec hs hc hsep hQP hfar hside hfalse in
/-- A rim of the frontier of untouched lakes of the side lies along a seam of the product part,
whose ends are crossed oddly. -/
private theorem exists_rim_seam (hzero : ∀ x ∈ S b, Q.count x = 0) {r : Fin X.size}
    (hr : r ∈ S b)
    (htrue : (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT ⟨r, 0⟩ = true)
    (hrW : X.flip r ∈ W) : ∃ v ∈ V, v ∈ W ∧ X.flip r = X.glue (X.next v) ∧
      Odd (Q.count (X.glue v)) ∧ Odd (Q.count (X.glue (X.next (X.next v)))) := by
  have hU := h.isFanEnds_bandEnds hV hspec hs hc hsep b Q
  have hcol₀ := hU.isColouring_fanColour Q hside.isColouring
  have hkind : (X.unglue hW).kind r = .lake := h.kind_unglue hW hr
  have h0 : Q.count (X.flip r) = 0 := (Q.count_flip r).trans (hzero r hr)
  have hkr : (X.unglue hW).kind ((X.unglue hW).flip r) = .lake :=
    kind_unglue_of_mem hW hrW
  have hm : (X.unglue hW).boundaryMate r = (X.unglue hW).flip r :=
    boundaryMate_eq_flip (by rw [hkind]; decide) (by rw [hkr]; decide)
  have hgap := Pattern.gapSetoid_boundaryMate (C := X.unglue hW) (P := Q) (d := r)
    (by rw [hkind]; decide) 0
  have hcr' : (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT
      ⟨X.flip r, 0⟩ = true := by
    rw [← htrue, hcol₀.segment _ _ hgap]
    refine congrArg _ (Place.ext_val hm.symm ?_)
    show 0 = Q.count r - 0
    rw [hzero r hr]
  obtain ⟨v, hv, hvW, -, hrv, ho⟩ := h.exists_seam_of_true hV hspec hs hc hsep b Q hQP hfar
    hside.isColouring hfalse hrW h0 hcr'
  exact ⟨v, hv, hvW, hrv, ho⟩

include h hV hspec hs hsep in
/-- Crossed marked ends near one sheet come with their other darts, which lead to the other
sheet, so there are no more of them than crossings. -/
private theorem card_le_crossings {ι : Type*} [Fintype ι] (a : ι → Fin X.size)
    (hinj : Function.Injective a) (hbe : ∀ i, X.IsBandEnd V (a i))
    (hcount : ∀ i, Q.count (a i) ≠ 0) (hmark : ∀ i, (X.unglue hW).mark (a i) = true)
    (hk : ∀ i, (X.unglue hW).kind (a i) = .lake)
    (hnear : ∀ i, ∃ y ∈ S b, X.vertexSetoid (a i) y) : Fintype.card ι ≤ Q.crossings := by
  classical
  have hcap : ∀ d ∈ W, X.kind (X.flip d) ≠ .cap := fun d hd =>
    hV.kind_flip_frontier_ne_cap hs (fun v hv => hV.kind_ne_cap hsep hv) hspec hd
  have hsep₁ : (X.unglue hW).HasSeparateCaps :=
    hW.hasSeparateCaps_unglue hs (fun d => hsep.kind_flip_ne_cap) hcap
  let m : Fin X.size → Fin X.size := fun z => (X.unglue hW).boundaryMate z
  have hfarEnd : ∀ d, ∃ y ∈ S (!b), X.vertexSetoid (m (a d)) y := fun d => by
    obtain ⟨-, v, hv, hav⟩ := hbe d
    obtain ⟨c, ⟨e, he, hve⟩, e', he', hfe⟩ := h.exists_mem_ends hv
    obtain ⟨y, hy, hay⟩ := hnear d
    obtain ⟨hv₁, hv₂⟩ := vertexSetoid_ends_of_endSetoid hav
    obtain rfl := h.sheet_unique hy he hay (Setoid.trans' _ hv₁ hve)
    refine ⟨e', he', ?_⟩
    have h₁ := vertexSetoid_next_of_line (C := X.unglue hW) (d := a d) ⟨hmark d, hk d⟩
    exact Setoid.trans' _ (hW.vertexSetoid_of_unglue (Setoid.trans' _ h₁ (Setoid.symm' _
      (vertexSetoid_next (C := X.unglue hW) (a d))))) (Setoid.trans' _ hv₂ hfe)
  have hminj : Function.Injective fun d => m (a d) := fun d d' hdd => hinj (by
    exact (boundaryMate_boundaryMate (C := X.unglue hW) (a d)).symm.trans
      ((congrArg m hdd).trans (boundaryMate_boundaryMate (C := X.unglue hW) (a d'))))
  have hdisj : Disjoint (univ.image a) (univ.image fun d => m (a d)) :=
    disjoint_left.2 fun z hz hz' => by
      obtain ⟨d, -, rfl⟩ := mem_image.1 hz
      obtain ⟨d', -, hdd⟩ := mem_image.1 hz'
      obtain ⟨y, hy, hay⟩ := hnear d
      obtain ⟨y', hy', hmy⟩ := hfarEnd d'
      exact absurd (h.sheet_unique hy hy' hay (hdd ▸ hmy)) (by simp)
  let F : Finset (Fin X.size) := univ.image a ∪ univ.image fun d => m (a d)
  have hF : ∀ z ∈ F, ((X.unglue hW).mark z = true ∧ (X.unglue hW).kind z = .lake) ∧
      1 ≤ Q.count z := fun z hz => by
    simp only [F, mem_union, mem_image, mem_univ, true_and] at hz
    rcases hz with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · exact ⟨⟨hmark d, hk d⟩, Nat.one_le_iff_ne_zero.2 (hcount d)⟩
    · exact ⟨⟨(mark_boundaryMate (C := X.unglue hW) (a d)).trans (hmark d), hsep₁ _ (hk d)⟩,
        Nat.one_le_iff_ne_zero.2 fun g => hcount d ((Q.count_boundaryMate (a d)).symm.trans g)⟩
  have hsum : F.card ≤ 2 * Q.crossings := by
    rw [Q.two_mul_crossings, card_eq_sum_ones]
    refine (sum_le_sum fun z hz => (hF z hz).2).trans ?_
    refine (sum_le_sum_of_subset (t := univ.filter fun z : Fin X.size =>
      (X.unglue hW).mark z = true ∧ (X.unglue hW).kind z = .lake)
      fun z hz => mem_filter.2 ⟨mem_univ _, (hF z hz).1⟩).trans
      (le_of_eq (sum_congr (by congr) fun _ _ => rfl))
  have hcard : F.card = 2 * Fintype.card ι := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj,
      card_image_of_injective _ hminj, card_univ, two_mul]
  omega

include h hV hspec hs hc hsep hseam hcr hQP hfar hside hfalse in
/-- **Untouched lakes of the side change between rims and seams at most three times.** -/
theorem card_changes_le (hzero : ∀ x ∈ S b, Q.count x = 0) {A : Finset (Fin X.size)}
    (hsub : A ⊆ S b) (hnext : ∀ d ∈ A, X.next d ∈ A)
    (hprod : ∀ d ∈ A, d ∉ X.productDarts V)
    (htrue : ∀ d ∈ A,
      (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT ⟨d, 0⟩ = true)
    (hexit : ∀ d, X.IsExitOf A d → X.flip d ∈ W ∨ X.boundaryMate d ∉ S b) :
    Nat.card {d // X.IsExitOf A d ∧ ∃ e, X.IsRimStep (X.IsExitOf A) d e ∧
        ¬ (X.flip d ∈ W ↔ X.flip e ∈ W)} ≤ 3 := by
  classical
  have hlake : ∀ d ∈ A, X.kind d = .lake := fun d hd => h.lake b d (hsub hd)
  have hne : ∀ d ∈ A, X.kind d ≠ .glued := fun d hd => by rw [hlake d hd]; decide
  have hseamEdge : ∀ d, X.IsExitOf A d → X.flip d ∉ W → X.mark d = true ∧ X.flip d ∉ S b :=
    fun d hd hf => h.mark_of_seam hseam b (hsub hd.1) ((hexit d hd).resolve_left hf)
  -- the seam at a change goes on to a crossed end
  let T : Fin X.size → Fin X.size → Prop := fun d x =>
    (X.flip d ∉ W ∧ x = X.flip d) ∨
      (X.flip d ∈ W ∧ X.IsRimStep (X.IsExitOf A) d x ∧ X.flip x ∉ W)
  have hend : ∀ d : {d // X.IsExitOf A d ∧ ∃ e, X.IsRimStep (X.IsExitOf A) d e ∧
      ¬ (X.flip d ∈ W ↔ X.flip e ∈ W)}, ∃ a x : Fin X.size, X.IsBandEnd V a ∧ Q.count a ≠ 0 ∧
        (X.unglue hW).mark a = true ∧ (X.unglue hW).kind a = .lake ∧
        (∃ y ∈ S b, X.vertexSetoid a y) ∧
        (x = if X.kind a = .glued then X.rot a else X.rot (X.rot a)) ∧ T d.1 x := by
    rintro ⟨d, hd, e, hde, hne'⟩
    have hvde : (X.unglue hW).vertexSetoid (X.next d) e :=
      hde.vertexSetoid_unglue hV hspec hs hlake hprod hnext hd.1
    have heA : X.IsExitOf A e := hde.choose_spec.2.1
    have hrim : ∀ r ∈ A, X.flip r ∈ W → ∃ v ∈ V, v ∈ W ∧ X.flip r = X.glue (X.next v) ∧
        Odd (Q.count (X.glue v)) ∧ Odd (Q.count (X.glue (X.next (X.next v)))) := fun r hr =>
      exists_rim_seam h hV hspec hs hc hsep b Q hQP hfar hside hfalse hzero (hsub hr) (htrue r hr)
    obtain ⟨a, x, hae, hodd, hax, hT, hx0, hxm, y, hy, hxy⟩ :
        ∃ a x, X.IsBandEnd V a ∧ Odd (Q.count a) ∧ (X.unglue hW).vertexSetoid a x ∧ T d x ∧
          Q.count x = 0 ∧ X.mark x = true ∧
          ∃ y ∈ S b, X.vertexSetoid x y := by
      by_cases hfd : X.flip d ∈ W
      · have hfe : X.flip e ∉ W := fun g => hne' (iff_of_true hfd g)
        obtain ⟨v, hv, hvW, hrv, -, ho⟩ := hrim d hd.1 hfd
        have hv2W : X.next (X.next v) ∈ W := hW.next_mem _ (hW.next_mem v hvW)
        refine ⟨_, e, (hV.isBandEnd_glue hspec (hV.next_next_mem v hv) hv2W).2,
          (Q.count_flip (X.glue (X.next (X.next v)))).symm ▸ ho, ?_, .inr ⟨hfd, hde, hfe⟩,
          hzero e (hsub heA.1), (hseamEdge e heA hfe).1, e, hsub heA.1, Setoid.refl' _ _⟩
        have e₁ : X.next (X.glue (X.next (X.next v))) = X.flip d := by
          rw [hrv]
          exact X.next_glue_next _ ((X.kind_next v).trans (hW.kind v hvW))
        exact Setoid.trans' _ (e₁ ▸ vertexSetoid_next (C := X.unglue hW)
          (X.glue (X.next (X.next v))))
          (Setoid.trans' _ (vertexSetoid_next (C := X.unglue hW) d) hvde)
      · have hfe : X.flip e ∈ W := by
          by_contra g
          exact hne' (iff_of_false hfd g)
        obtain ⟨v, hv, hvW, hrv, ho, -⟩ := hrim e heA.1 hfe
        refine ⟨_, X.flip d, (hV.isBandEnd_glue hspec hv hvW).1, ho, ?_, .inl ⟨hfd, rfl⟩,
          (Q.count_flip d).trans (hzero d (hsub hd.1)),
          (X.mark_flip d).trans (hseamEdge d hd hfd).1, X.next d, hsub (hnext d hd.1),
          vertexSetoid_next d⟩
        have e₁ : X.next (X.flip e) = X.glue v := by
          rw [hrv]
          exact X.next_glue_next v (hW.kind v hvW)
        have h₁ : (X.unglue hW).vertexSetoid (X.flip (X.flip e)) (X.glue v) :=
          e₁ ▸ vertexSetoid_next (C := X.unglue hW) (X.flip e)
        rw [X.flip_flip] at h₁
        exact Setoid.trans' _ (Setoid.symm' _ h₁) (Setoid.trans' _ (Setoid.symm' _ hvde)
          (Setoid.symm' _ (vertexSetoid_next (C := X.unglue hW) d)))
    have hne₀ : Q.count a ≠ 0 := fun g => by
      rw [g] at hodd
      exact Nat.not_odd_zero hodd
    obtain ⟨hma, hka, hxa⟩ := IsBandEnd.mark_end hV hW hspec hs hc hae hxm (hseam x hxm).1
      (hseam x hxm).2 (fun hb => hne₀ (by
        rw [Q.count_eq_of_endSetoid (IsBandEnd.endSetoid_of_vertexSetoid hV hW hspec hs hc hae hb
          hax)]
        exact hx0)) hax
    exact ⟨a, x, hae, hne₀, hma, hka,
      ⟨y, hy, Setoid.trans' _ (hW.vertexSetoid_of_unglue hax) hxy⟩, hxa, hT⟩
  choose a x hbe hcount hmark hk hnear hxa hT using hend
  have hinj : Function.Injective a := fun d d' hdd => by
    have hxx : x d = x d' := by rw [hxa, hxa, hdd]
    have hexitA : ∀ {d y}, X.IsRimStep (X.IsExitOf A) d y → y ∈ A :=
      fun hy => hy.choose_spec.2.1.1
    refine Subtype.ext ?_
    rcases hT d with ⟨hf, e⟩ | ⟨-, hst, -⟩ <;> rcases hT d' with ⟨hf', e'⟩ | ⟨-, hst', -⟩
    · exact X.flip.injective (e.symm.trans (hxx.trans e'))
    · exact absurd (hsub (hexitA (hxx.symm ▸ hst')))
        (e ▸ (hseamEdge d.1 d.2.1 hf).2)
    · exact absurd (hsub (hexitA (hxx ▸ hst)))
        (e' ▸ (hseamEdge d'.1 d'.2.1 hf').2)
    · exact eq_of_exitStep hnext d.2.1 d'.2.1 hst (hxx ▸ hst')
  rw [Nat.card_eq_fintype_card]
  exact (card_le_crossings h hV hspec hs hsep b Q a hinj hbe hcount hmark hk hnear).trans hcr

include h hV hspec hs hc hsep hseam hside in
/-- **Marks leave the seams of untouched lakes of the side at one vertex at most.** -/
theorem branch_unique (hzero : ∀ x ∈ S b, Q.count x = 0) {A : Finset (Fin X.size)}
    (hsub : A ⊆ S b)
    (htrue : ∀ d ∈ A,
      (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fanColour Q colT ⟨d, 0⟩ = true)
    (hexit : ∀ d, X.IsExitOf A d → X.flip d ∈ W ∨ X.boundaryMate d ∉ S b) :
    ∀ d e, X.IsSeamBranch V W A d → X.IsSeamBranch V W A e → X.vertexSetoid d e := by
  classical
  have hU := h.isFanEnds_bandEnds hV hspec hs hc hsep b Q
  have hcap : ∀ d ∈ W, X.kind (X.flip d) ≠ .cap := fun d hd =>
    hV.kind_flip_frontier_ne_cap hs (fun v hv => hV.kind_ne_cap hsep hv) hspec hd
  have hsep₁ : (X.unglue hW).HasSeparateCaps :=
    hW.hasSeparateCaps_unglue hs (fun d => hsep.kind_flip_ne_cap) hcap
  have hreg₁ := hW.hasRegularVertices_unglue hs hc
  have hkind : ∀ d ∈ A, (X.unglue hW).kind d = .lake := fun d hd => h.kind_unglue hW (hsub hd)
  have hseamEdge : ∀ d, X.IsExitOf A d → X.flip d ∉ W → X.mark d = true ∧ X.flip d ∉ S b :=
    fun d hd hf => h.mark_of_seam hseam b (hsub hd.1) ((hexit d hd).resolve_left hf)
  intro d e hd he
  -- a branch of the seams branches in the side of the fan
  have hbranch : ∀ d, X.IsSeamBranch V W A d →
      ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).IsBranch colT d := by
    rintro d ⟨hd, hf, hout, h3⟩
    have hlev : fanLevel (C := X.unglue hW) (X.bandEnds V (S b) Q.count) Q.count d = 0 :=
      IsFanEnds.fanLevel_eq_zero Q fun u hu hdu => by
        obtain ⟨-, v, hv, huv⟩ := (mem_bandEnds.1 hu).1
        exact hout v (Setoid.trans' _ (hW.vertexSetoid_of_unglue hdu)
          (vertexSetoid_ends_of_endSetoid huv).1)
          (mem_union_left _ (mem_union_left _ hv))
    have hfree : ¬ IsFanLost (C := X.unglue hW) (X.bandEnds V (S b) Q.count) d := by
      rintro (g | g)
      · exact (mem_bandEnds.1 g).2.1 (hzero d (hsub hd.1))
      · exact (mem_bandEnds.1 g).2.1 ((Q.count_flip d).trans (hzero d (hsub hd.1)))
    have hcd : colT ⟨d, 0⟩ = true := by
      rw [← hU.fanColour_of_level_eq_zero Q hfree hlev colT]
      exact htrue d hd.1
    have hturn : ∀ y : Fin X.size, (X.unglue hW).kind y = .lake →
        colT ⟨(X.unglue hW).turn y, 0⟩ = colT ⟨y, 0⟩ := fun y hy => by
      show colT ⟨(X.unglue hW).next ((X.unglue hW).boundaryMate y), 0⟩ = colT ⟨y, 0⟩
      rw [hside.isColouring.corner _ (hsep₁ y hy)]
      refine Eq.trans ?_ (hside.isColouring.segment _ _
        (Pattern.gapSetoid_boundaryMate _ (by rw [hy]; decide) 0)).symm
      exact congrArg colT (Place.ext_val rfl (by
        simp only [Fin.val_last, Fin.val_zero, Nat.sub_zero]
        exact Pattern.count_boundaryMate _ _))
    have hall : ∀ y : Fin X.size, (X.unglue hW).kind y = .lake →
        (X.unglue hW).vertexSetoid d y → colT ⟨y, 0⟩ = true := fun y hy hv => by
      obtain ⟨n, rfl⟩ := ((sameCycle_turn_iff_vertexSetoid hreg₁
        (by rw [hkind d hd.1]; decide) (by rw [hy]; decide)).2 hv).exists_nat_pow_eq
      suffices key : ∀ k, (X.unglue hW).kind (((X.unglue hW).turn ^ k) d) = .lake ∧
          colT ⟨((X.unglue hW).turn ^ k) d, 0⟩ = true from (key n).2
      intro k
      induction k with
      | zero => exact ⟨hkind d hd.1, hcd⟩
      | succ k ih =>
        rw [pow_succ']
        exact ⟨((X.unglue hW).kind_next _).trans (hsep₁ _ ih.1), (hturn _ ih.1).trans ih.2⟩
    refine ⟨⟨mark_unglue_of_mark hW (hseamEdge d hd hf).1, hkind d hd.1, hcd⟩, h3.trans ?_⟩
    refine Nat.card_le_card_of_injective (fun x => ⟨x.1, ?_⟩)
      fun x y e => Subtype.ext (Subtype.mk.inj e)
    obtain ⟨hkx, hmx, hvx⟩ := x.2
    have hv := vertexSetoid_unglue_of_outside (hW := hW) hV hspec hout hvx
    have hk1 : (X.unglue hW).kind x.1 = .lake :=
      (kind_unglue_of_not_mem hW (hW.not_mem (by rw [hkx]; decide))).trans hkx
    exact ⟨⟨mark_unglue_of_mark hW hmx, hk1, hall _ hk1 hv⟩, hv⟩
  exact hW.vertexSetoid_of_unglue (hside.branch_unique d e (hbranch d hd) (hbranch e he))

end IsSheetedEnds

end NormalSurfaces.Knottedness.PatternedComplex
