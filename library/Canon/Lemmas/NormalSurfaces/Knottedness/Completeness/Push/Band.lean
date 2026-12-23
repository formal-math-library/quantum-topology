/-
Surfaces pushed off the bands of a product part.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.BandShape
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanGaps
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.Mirror
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetedEnds
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.VertexDisc

/-!
# Pushing off bands

A surface of the unglued complex that misses the product part and crosses no rims at one sheet is
fanned out at the other sheet's ends of the verticals it crosses. The fan crosses the bands in
rims at that sheet alone, so it may be mirrored, and it crosses the old pattern no more often
than the surface crossed the pattern of the unglued complex.

## Main definitions

* `PatternedComplex.bandEnds`: the ends chosen for the fan.

## Main results

* `IsSheetedEnds.isFanEnds_bandEnds`, `IsSheetedEnds.exists_bandEnds_corner`,
  `IsSheetedEnds.exists_lake_bandEnds`: the fan is that of a disc.
* `IsSheetedEnds.isMirrorable_fan`: the fan may be mirrored.
* `IsSheetedEnds.sum_fan_le`: the crossings of the fan with the old pattern.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset StateCircles

variable {C : PatternedComplex} {V : Finset (Fin C.size)} {S : Bool → Finset (Fin C.size)}
  {W : Finset (Fin C.size)} {hW : C.IsUngluable W}

variable (C V) in
open scoped Classical in
/-- The ends of crossed verticals at one sheet, seen from outside the product part. -/
noncomputable def bandEnds (A : Finset (Fin C.size)) (count : Fin C.size → ℕ) :
    Finset (Fin C.size) :=
  univ.filter fun d => C.IsBandEnd V d ∧ count d ≠ 0 ∧ ∃ e ∈ A, C.vertexSetoid d e

/-- The members of the chosen ends. -/
theorem mem_bandEnds {A : Finset (Fin C.size)} {count : Fin C.size → ℕ} {d : Fin C.size} :
    d ∈ C.bandEnds V A count ↔
      C.IsBandEnd V d ∧ count d ≠ 0 ∧ ∃ e ∈ A, C.vertexSetoid d e := by
  classical
  simp [bandEnds]

/-- A vertex after ungluing lies in one before. -/
theorem IsUngluable.vertexSetoid_of_unglue (hW : C.IsUngluable W) {d e : Fin C.size}
    (h : (C.unglue hW).vertexSetoid d e) : C.vertexSetoid d e := by
  induction h with
  | rel a b hab =>
    rcases hab with rfl | ⟨(hk : C.unglueKind W a = .glued), rfl⟩
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · have haW : a ∉ W := fun h => by simp [unglueKind, h] at hk
      refine Relation.EqvGen.rel _ _ (Or.inr ⟨by simpa [unglueKind, haW] using hk, ?_⟩)
      rw [glue_unglue, if_neg haW]
      rfl
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- The far ends of the darts of one end are at one vertex, and so are the near ones. -/
theorem vertexSetoid_ends_of_endSetoid {d e : Fin C.size} (h : C.endSetoid d e) :
    C.vertexSetoid d e ∧ C.vertexSetoid (C.flip d) (C.flip e) := by
  induction h with
  | rel a b hab =>
    obtain ⟨hk, rfl⟩ := hab
    refine ⟨?_, ?_⟩
    · have h := vertexSetoid_glue_flip (d := C.glue a) ((C.kind_glue a).trans hk)
      rwa [C.glue_glue] at h
    · rw [C.flip_flip]
      exact Setoid.symm' _ (vertexSetoid_glue_flip hk)
  | refl => exact ⟨Setoid.refl' _ _, Setoid.refl' _ _⟩
  | symm _ _ _ ih => exact ⟨Setoid.symm' _ ih.1, Setoid.symm' _ ih.2⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨Setoid.trans' _ ih.1 ih'.1, Setoid.trans' _ ih.2 ih'.2⟩

/-- The darts of the product part in the frontier are verticals or follow verticals. -/
theorem IsProductSet.cases_of_mem_frontier (hV : C.IsProductSet V) (hW : C.IsUngluable W)
    {d : Fin C.size} (hd : d ∈ W) (hP : d ∈ C.productDarts V) :
    d ∈ V ∨ ∃ v ∈ V, v ∈ W ∧ d = C.next v := by
  simp only [productDarts, mem_union, mem_image] at hP
  rcases hP with (hP | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · exact .inl hP
  · refine .inr ⟨C.flip v, hV.flip_mem v hv, ?_, (C.next_flip v).symm⟩
    exact (hW.flip_mem_iff_rot_mem v).2 hd
  · have := hW.kind _ hd
    rw [hV.kind_rot_rot hv] at this
    cases this

namespace IsSheetedEnds

variable (h : C.IsSheetedEnds V S) (hV : C.IsProductSet V)
  (hspec : ∀ d, d ∈ W ↔ C.kind d = .glued ∧
    ¬ (d ∈ C.productDarts V ↔ C.glue d ∈ C.productDarts V))
  (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped) (hsep : C.HasSeparateCaps)
  (b : Bool) (Q : (C.unglue hW).Pattern)

include h hV hspec hs hc hsep in
/-- **The chosen ends are ends of a fan.** -/
theorem isFanEnds_bandEnds :
    IsFanEnds (C := C.unglue hW) (C.bandEnds V (S b) Q.count) := by
  refine
    { glue_mem := fun (d : Fin C.size) hk => ?_
      unique := fun (d : Fin C.size) hd (e : Fin C.size) he hde => ?_
      far := fun (d : Fin C.size) hd (e : Fin C.size) he hde => ?_
      corner := fun (d : Fin C.size) hd hr => ?_
      not_cap := fun (d : Fin C.size) hd (e : Fin C.size) hde => ?_ }
  · set g : Fin C.size := (C.unglue hW).flip ((C.unglue hW).glue d)
    have hend : (C.unglue hW).endSetoid d g := Relation.EqvGen.rel _ _ ⟨hk, rfl⟩
    obtain ⟨hiff, hend'⟩ := IsBandEnd.iff_of_endSetoid hW hV hspec hend
    have hv := (vertexSetoid_ends_of_endSetoid hend').1
    refine mem_bandEnds.trans (Iff.trans ?_ mem_bandEnds.symm)
    exact and_congr hiff.symm (and_congr (by rw [← Q.count_eq_of_endSetoid hend])
      (exists_congr fun x => and_congr_right fun _ =>
        ⟨Setoid.trans' _ hv, Setoid.trans' _ (Setoid.symm' _ hv)⟩))
  · exact IsBandEnd.endSetoid_of_vertexSetoid hV hW hspec hs hc (mem_bandEnds.1 hd).1
      (mem_bandEnds.1 he).1 hde
  · obtain ⟨⟨-, v, hv, hdv⟩, -, x, hx, hdx⟩ := mem_bandEnds.1 hd
    obtain ⟨-, -, y, hy, hey⟩ := mem_bandEnds.1 he
    obtain ⟨hdv₁, hdv₂⟩ := vertexSetoid_ends_of_endSetoid hdv
    obtain ⟨c, ⟨x', hx', hvx⟩, y', hy', hvy⟩ := h.exists_mem_ends hv
    obtain rfl := h.sheet_unique hx' hx hvx (Setoid.trans' _ (Setoid.symm' _ hdv₁) hdx)
    refine absurd (h.sheet_unique hy' hy hvy ?_) (by simp)
    exact Setoid.trans' _ (Setoid.symm' _ hdv₂)
      (Setoid.trans' _ (hW.vertexSetoid_of_unglue hde) hey)
  · exact IsBandEnd.not_isBandEnd_rot hV hW hspec hs hc (mem_bandEnds.1 hd).1
      (mem_bandEnds.1 hr).1
  · obtain ⟨-, -, x, hx, hdx⟩ := mem_bandEnds.1 hd
    have hne := kind_ne_cap_of_vertexSetoid hsep (hs.hasRegularVertices hc) (h.lake b x hx)
      (Setoid.trans' _ (Setoid.symm' _ hdx) (hW.vertexSetoid_of_unglue hde))
    show C.unglueKind W e ≠ .cap
    by_cases he : e ∈ W
    · simp [unglueKind, he]
    · simpa [unglueKind, he] using hne

include hV hspec hs hc in
/-- **Every corner at a chosen end's vertex holds one.** -/
theorem exists_bandEnds_corner {x d : Fin C.size} (hd : d ∈ C.bandEnds V (S b) Q.count)
    (hx : (C.unglue hW).vertexSetoid d x) :
    ∃ a : Fin C.size, a ∈ C.bandEnds V (S b) Q.count ∧ C.rot.SameCycle x a ∧
      (C.unglue hW).endSetoid d a := by
  obtain ⟨hb, hn, y, hy, hdy⟩ := mem_bandEnds.1 hd
  obtain ⟨a, hxa, ha, hda⟩ := IsBandEnd.exists_corner hV hW hspec hs hc hb hx
  refine ⟨a, mem_bandEnds.2 ⟨ha, ?_, y, hy, ?_⟩, hxa, hda⟩
  · rwa [← Q.count_eq_of_endSetoid hda]
  · exact Setoid.trans' _ (Setoid.symm' _ (vertexSetoid_ends_of_endSetoid
      (IsBandEnd.iff_of_endSetoid hW hV hspec hda).2).1) hdy

include hV hspec hs hc in
/-- The third dart at a chosen end is free. -/
theorem unglueKind_third {d : Fin C.size} (hd : d ∈ C.bandEnds V (S b) Q.count) :
    C.unglueKind W (C.rot (C.rot d)) ≠ .glued :=
  IsBandEnd.unglueKind_rot_rot_ne hV hW hspec hs hc (mem_bandEnds.1 hd).1

include h hV hspec hs hc hsep in
/-- **A chosen end reaches a lake.** -/
theorem exists_lake_bandEnds {d : Fin C.size} (hd : d ∈ C.bandEnds V (S b) Q.count) :
    ∃ u ∈ C.bandEnds V (S b) Q.count,
      (C.unglue hW).endSetoid d u ∧ (C.unglue hW).kind u = .lake := by
  have hU := h.isFanEnds_bandEnds hV hspec hs hc hsep b Q
  obtain ⟨⟨hdP, v, hv, hdv⟩, hn, y, hy, hdy⟩ := mem_bandEnds.1 hd
  suffices h' : ∃ u : Fin C.size, (C.unglue hW).endSetoid d u ∧
      (C.unglue hW).kind u = .lake by
    obtain ⟨u, hu, hk⟩ := h'
    have hu' := IsBandEnd.iff_of_endSetoid hW hV hspec hu
    exact ⟨u, mem_bandEnds.2 ⟨hu'.1.1 (mem_bandEnds.1 hd).1,
      Q.count_eq_of_endSetoid hu ▸ hn, y, hy, Setoid.trans' _
        (Setoid.symm' _ (vertexSetoid_ends_of_endSetoid hu'.2).1) hdy⟩, hu, hk⟩
  by_cases hb : C.IsBridge d
  swap
  · refine ⟨d, Setoid.refl' _ _, ?_⟩
    rcases IsBandEnd.cases hV hW hspec hs (mem_bandEnds.1 hd).1 hb with
      ⟨-, h₁, -⟩ | ⟨h₁, h₂, -⟩
    · exact kind_unglue_of_mem hW h₁
    · refine (kind_unglue_of_not_mem hW (hW.not_mem h₁)).trans (kind_eq_lake_of_ne h₁ ?_)
      exact kind_ne_cap_of_vertexSetoid hsep (hs.hasRegularVertices hc) (h.lake b y hy)
        (Setoid.symm' _ hdy)
  -- an end that goes on over bridges meets the frontier
  let P := C.productDarts V
  obtain ⟨a, hda, ha⟩ : ∃ a : Fin C.size, (C.unglue hW).endSetoid d a ∧
      (a ∈ W ∨ C.flip a ∈ W) := by
    by_contra hne
    push Not at hne
    have hcl : C.endSetoid ≤ Setoid.ker fun a => (C.unglue hW).endSetoid d a := by
      refine Setoid.eqvGen_le ?_
      rintro a _ ⟨hk, rfl⟩
      refine propext ⟨fun g => ?_, fun g => ?_⟩
      · refine Setoid.trans' _ g (Relation.EqvGen.rel _ _
          ⟨(kind_unglue_of_not_mem hW (hne a g).1).trans hk, ?_⟩)
        rw [glue_unglue, if_neg (hne a g).1]
        rfl
      · have haW : a ∉ W := fun haW => (hne _ g).2 (by rw [C.flip_flip]; exact hW.glue_mem a haW)
        refine Setoid.trans' _ g (Setoid.symm' _ (Relation.EqvGen.rel _ _
          ⟨(kind_unglue_of_not_mem hW haW).trans hk, ?_⟩))
        rw [glue_unglue, if_neg haW]
        rfl
    have hv' : (C.unglue hW).endSetoid d v :=
      Iff.mp (Iff.of_eq (hcl hdv)) (Setoid.refl' _ _)
    exact ((IsBandEnd.iff_of_endSetoid hW hV hspec hv').1.1 (mem_bandEnds.1 hd).1).1
      (mem_union_left _ (mem_union_left _ hv))
  rcases ha with ha | ha
  · exact ⟨a, hda, kind_unglue_of_mem hW ha⟩
  let σ : Perm (Fin C.size) := C.flip * hW.keptGlue
  have hσ : σ (C.flip a) = a := by
    show C.flip (hW.keptGlue (C.flip a)) = a
    rw [hW.keptGlue_apply, if_pos ha, C.flip_flip]
  obtain ⟨n, hn⟩ := (show σ.SameCycle a (C.flip a) from
    (Perm.SameCycle.symm ⟨1, by simpa using hσ⟩)).exists_nat_pow_eq
  have key : ∀ m, (∃ u : Fin C.size, (C.unglue hW).endSetoid d u ∧ u ∈ W) ∨
      (C.unglue hW).endSetoid d ((σ ^ m) a) := by
    intro m
    induction m with
    | zero => exact .inr hda
    | succ m ih =>
      refine ih.elim .inl fun g => ?_
      by_cases hm : (σ ^ m) a ∈ W
      · exact .inl ⟨_, g, hm⟩
      refine .inr (Setoid.trans' _ g (Relation.EqvGen.rel _ _ ⟨?_, ?_⟩))
      · have hbm : C.IsBridge ((σ ^ m) a) :=
          (hs.isBridge_iff_of_endSetoid (IsBandEnd.iff_of_endSetoid hW hV hspec g).2).1 hb
        exact (kind_unglue_of_not_mem hW hm).trans hbm.1
      · rw [pow_succ', Perm.mul_apply]
        rfl
  rcases key n with ⟨u, hu, huW⟩ | g
  · exact ⟨u, hu, kind_unglue_of_mem hW huW⟩
  · rw [hn] at g
    exact ⟨_, g, kind_unglue_of_mem hW ha⟩

variable (hQP : ∀ d : Fin C.size, d ∈ C.productDarts V → Q.count d = 0)

include hV hspec hs hc hQP in
/-- The fan misses the product part. -/
theorem fanCount_product {d : Fin C.size} (hd : d ∈ C.productDarts V) :
    fanCount (C := C.unglue hW) (C.bandEnds V (S b) Q.count) Q.count d = 0 := by
  have hlev : ∀ x : Fin C.size, x ∈ C.productDarts V →
      fanLevel (C := C.unglue hW) (C.bandEnds V (S b) Q.count) Q.count x = 0 := fun x hx =>
    IsFanEnds.fanLevel_eq_zero Q fun (u : Fin C.size) hu hxu => by
      obtain ⟨a, ha, hxa, -⟩ := exists_bandEnds_corner hV hspec hs hc b Q hu (Setoid.symm' _ hxu)
      refine (mem_bandEnds.1 ha).1.1 ?_
      rcases sameCycle_rot_iff.1 hxa with rfl | rfl | rfl
      exacts [hx, (IsProductSet.rot_mem_productDarts_iff _).2 hx,
        (IsProductSet.rot_mem_productDarts_iff _).2
          ((IsProductSet.rot_mem_productDarts_iff _).2 hx)]
  by_cases hl : IsFanLost (C := C.unglue hW) (C.bandEnds V (S b) Q.count) d
  · exact if_pos hl
  · refine (IsFanEnds.fanCount_of_free Q hl).trans ?_
    have h₁ := hlev d hd
    have h₂ := hlev (C.flip d) ((hV.flip_mem_productDarts_iff d).2 hd)
    have h₀ := hQP d hd
    change fanLevel (C := C.unglue hW) _ _ d + Q.count d +
      fanLevel (C := C.unglue hW) _ _ (C.flip d) = 0
    omega

variable (hfar : ∀ v ∈ V, v ∈ W → C.flip (C.next v) ∈ S (!b) → Q.count (C.glue (C.next v)) = 0)

include h hV hspec hs hc in
/-- The fan misses the verticals of the frontier. -/
theorem fanCount_vertical {x : Fin C.size} (hxW : x ∈ W) (hxP : x ∉ C.productDarts V)
    (hv : C.glue x ∈ V) :
    fanCount (C := C.unglue hW) (C.bandEnds V (S b) Q.count) Q.count x = 0 := by
  have hk := hW.kind x hxW
  have hfP : C.flip x ∉ C.productDarts V := fun e => hxP ((hV.flip_mem_productDarts_iff x).1 e)
  have hx : C.IsBandEnd V x :=
    ⟨hxP, _, hV.flip_mem _ hv, Relation.EqvGen.rel _ _ ⟨hk, rfl⟩⟩
  have hend : C.endSetoid (C.glue x) (C.flip x) :=
    Relation.EqvGen.rel _ _ ⟨(C.kind_glue x).trans hk, by rw [C.glue_glue]⟩
  have hfx : C.IsBandEnd V (C.flip x) := ⟨hfP, _, hv, Setoid.symm' _ hend⟩
  obtain ⟨hv₁, -⟩ := vertexSetoid_ends_of_endSetoid hend
  have hv₂ : C.vertexSetoid x (C.flip (C.glue x)) :=
    (vertexSetoid_ends_of_endSetoid (Relation.EqvGen.rel _ _ ⟨hk, rfl⟩)).1
  by_cases hl : IsFanLost (C := C.unglue hW) (C.bandEnds V (S b) Q.count) x
  · exact if_pos hl
  refine (IsFanEnds.fanCount_of_free Q hl).trans ?_
  simp only [IsFanLost, not_or] at hl
  have hcount : Q.count x = 0 := by
    by_contra hne
    obtain ⟨c, ⟨e, he, hce⟩, e', he', hce'⟩ := h.exists_mem_ends hv
    by_cases hcb : c = b
    · subst hcb
      exact hl.2 (mem_bandEnds.2 ⟨hfx, fun g => hne ((Q.count_flip x).symm.trans g), e, he,
        Setoid.trans' _ (Setoid.symm' _ hv₁) hce⟩)
    · obtain rfl : b = !c := by cases b <;> cases c <;> simp_all
      exact hl.1 (mem_bandEnds.2 ⟨hx, hne, e', he', Setoid.trans' _ hv₂ hce'⟩)
  have hlev : ∀ z : Fin C.size, C.IsBandEnd V z → Q.count z = 0 →
      fanLevel (C := C.unglue hW) (C.bandEnds V (S b) Q.count) Q.count z = 0 := fun z hz hz0 =>
    IsFanEnds.fanLevel_eq_zero Q fun (u : Fin C.size) hu hzu => (mem_bandEnds.1 hu).2.1 <| by
      rw [← Q.count_eq_of_endSetoid (IsBandEnd.endSetoid_of_vertexSetoid hV hW hspec hs hc hz
        (mem_bandEnds.1 hu).1 hzu), hz0]
  have h₁ := hlev x hx hcount
  have h₂ := hlev (C.flip x) hfx ((Q.count_flip x).trans hcount)
  change fanLevel (C := C.unglue hW) _ _ x + Q.count x +
    fanLevel (C := C.unglue hW) _ _ (C.flip x) = 0
  omega

include h hfar in
/-- The fan misses the rims at the other sheet. -/
theorem fanCount_rim {v : Fin C.size} (hv : v ∈ V) (hvW : v ∈ W)
    (hb : C.flip (C.next v) ∈ S (!b)) :
    fanCount (C := C.unglue hW) (C.bandEnds V (S b) Q.count) Q.count (C.glue (C.next v)) = 0 := by
  have hk : C.kind (C.next v) = .glued := (C.kind_next v).trans (hW.kind v hvW)
  have hlev : ∀ z e : Fin C.size, e ∈ S (!b) → C.vertexSetoid z e →
      fanLevel (C := C.unglue hW) (C.bandEnds V (S b) Q.count) Q.count z = 0 := fun z e he hze =>
    IsFanEnds.fanLevel_eq_zero Q fun (u : Fin C.size) hu hzu => by
      obtain ⟨-, -, y, hy, huy⟩ := mem_bandEnds.1 hu
      exact absurd (h.sheet_unique hy he
        (Setoid.trans' _ (hW.vertexSetoid_of_unglue hzu) huy) hze) (by simp)
  obtain ⟨e, he, hve⟩ := h.exists_mem_head hb
  have h₁ := hlev _ _ hb (vertexSetoid_glue_flip hk)
  have h₂ := hlev (C.flip (C.glue (C.next v))) e he (by
    refine Setoid.trans' _ ?_ hve
    refine Setoid.trans' _ (Setoid.symm' _ ?_) (Setoid.symm' _ (vertexSetoid_next v))
    exact (vertexSetoid_ends_of_endSetoid (Relation.EqvGen.rel _ _ ⟨hk, rfl⟩)).1)
  have h₀ := hfar v hv hvW hb
  by_cases hl : IsFanLost (C := C.unglue hW) (C.bandEnds V (S b) Q.count) (C.glue (C.next v))
  · exact if_pos hl
  · refine (IsFanEnds.fanCount_of_free Q hl).trans ?_
    change fanLevel (C := C.unglue hW) _ _ (C.glue (C.next v)) + Q.count (C.glue (C.next v)) +
      fanLevel (C := C.unglue hW) _ _ (C.flip (C.glue (C.next v))) = 0
    omega

include h hV hspec hs hc hsep hQP hfar in
/-- **The fan may be mirrored.** -/
theorem isMirrorable_fan :
    ((h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q).IsMirrorable := by
  set T := (h.isFanEnds_bandEnds hV hspec hs hc hsep b Q).fan Q
  have hcnt : ∀ d : Fin C.size,
      T.count d = fanCount (C := C.unglue hW) (C.bandEnds V (S b) Q.count) Q.count d :=
    fun _ => rfl
  have hrim : ∀ d : Fin C.size, d ∈ W → T.count d ≠ 0 → ∃ v ∈ V, v ∈ W ∧
      d = C.glue (C.next v) ∧ C.flip (C.next v) ∈ S b := by
    intro d hdW hd
    have hdP : d ∉ C.productDarts V := fun e =>
      hd ((hcnt d).trans (fanCount_product hV hspec hs hc b Q hQP e))
    have hgP : C.glue d ∈ C.productDarts V := by
      by_contra hg
      exact ((hspec d).1 hdW).2 (iff_of_false hdP hg)
    rcases hV.cases_of_mem_frontier hW (hW.glue_mem d hdW) hgP with hg | ⟨v, hv, hvW, e⟩
    · exact absurd ((hcnt d).trans (h.fanCount_vertical hV hspec hs hc b Q hdW hdP hg)) hd
    obtain rfl : d = C.glue (C.next v) := by rw [← e, C.glue_glue]
    refine ⟨v, hv, hvW, rfl, ?_⟩
    obtain ⟨c, hc', -⟩ := h.ends v hv
    by_cases hcb : c = b
    · exact hcb ▸ hc'
    · refine absurd ((hcnt _).trans (h.fanCount_rim b Q hfar hv hvW ?_)) hd
      obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
      exact hc'
  refine ⟨fun d hdW hd => ?_, fun p (hp : p.1 ∈ W) => ?_⟩
  · obtain ⟨v, hv, -, rfl, -⟩ := hrim d hdW hd
    rw [C.glue_glue]
    refine ⟨(hcnt _).trans (fanCount_product hV hspec hs hc b Q hQP ?_), hV.kind_end v hv⟩
    exact (hV.next_mem_productDarts_iff v).2 (mem_union_left _ (mem_union_left _ hv))
  · have hpos : ∀ q : Point T.count, T.count q.1 ≠ 0 := fun q => by have := q.2.2; omega
    obtain ⟨v, hv, hvW, hp₀, hb⟩ := hrim p.1 hp (hpos p)
    have hsame : C.SameRegion p.1 (T.arc p).1 := T.sameRegion_arc p
    have hqW : (T.arc p).1 ∈ W := by
      obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
      rw [← hn]
      clear hn
      induction n with
      | zero => exact hp
      | succ n ih =>
        rw [pow_succ']
        exact hW.next_mem _ ih
    obtain ⟨v', hv', hv'W, hq₀, hb'⟩ := hrim _ hqW (hpos _)
    by_contra hne
    have step : ∀ x : Fin C.size, C.kind x = .glued →
        C.next (C.glue (C.next x)) = C.glue x := fun x hx => C.next_glue_next x hx
    have hk := hW.kind v hvW
    set g₁ := C.glue (C.next v)
    have hw₂ : C.next (C.next v) ∈ V := hV.next_next_mem v hv
    have hk₂ : C.kind (C.next (C.next v)) = .glued :=
      (C.kind_next _).trans ((C.kind_next v).trans hk)
    have hk₃ : C.kind (C.next (C.next (C.next v))) = .glued := (C.kind_next _).trans hk₂
    have e₁ : C.next g₁ = C.glue v := step v hk
    have e₂ : C.next (C.glue v) = C.glue (C.next (C.next (C.next v))) := by
      have := step (C.next (C.next (C.next v))) hk₃
      rwa [hV.rim v hv] at this
    have e₃ : C.next (C.glue (C.next (C.next (C.next v)))) = C.glue (C.next (C.next v)) :=
      step _ hk₂
    have e₄ : C.next (C.glue (C.next (C.next v))) = g₁ := step _ ((C.kind_next v).trans hk)
    have hall : ∀ n : ℕ, (C.next ^ n) g₁ = g₁ ∨ (C.next ^ n) g₁ = C.glue v ∨
        (C.next ^ n) g₁ = C.glue (C.next (C.next (C.next v))) ∨
          (C.next ^ n) g₁ = C.glue (C.next (C.next v)) := by
      intro n
      induction n with
      | zero => exact .inl rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with e | e | e | e <;> rw [e]
        exacts [.inr (.inl e₁), .inr (.inr (.inl e₂)), .inr (.inr (.inr e₃)), .inl e₄]
    obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
    rw [hp₀] at hn hne
    rw [hq₀] at hn hne
    have hvv : ∀ x : Fin C.size, x ∈ V → C.next v' ≠ x := fun x hx e =>
      hV.next_not_mem v' hv' (e ▸ hx)
    rcases hall n with e | e | e | e <;> rw [hn] at e
    · exact hne e
    · exact hvv v hv (C.glue.injective e)
    · have e' := C.next.injective (C.glue.injective e)
      rw [e'] at hb'
      exact absurd (h.sheet_unique hb' (h.mem_opposite hV hv hb) (Setoid.refl' _ _)
        (Setoid.refl' _ _)) (by simp)
    · exact hvv _ hw₂ (C.glue.injective e)

/-- After ungluing the mate of a dart keeps the old mark. -/
private theorem mark_boundaryMate_unglue (d : Fin C.size) :
    C.mark ((C.unglue hW).boundaryMate d) = C.mark d := by
  have hle : circleSetoid (C.unglue hW).flip (C.unglue hW).glue ≤
      Setoid.ker fun x : Fin C.size => C.mark x :=
    circleSetoid_le (fun x => (C.mark_flip x).symm) fun (x : Fin C.size) => by
      show C.mark x = C.mark ((C.unglue hW).glue x)
      rw [glue_unglue]
      split_ifs
      exacts [rfl, (C.mark_glue x).symm]
  exact (hle (circleSetoid_boundaryMate (C := C.unglue hW) d)).symm

include h hV hspec hs hc hsep in
/-- A free old mark at a level goes on to a marked chosen end. -/
private theorem exists_end_of_level
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    {d : Fin C.size} (hm : C.mark d = true)
    (hfree : ¬ IsFanLost (C := C.unglue hW) (C.bandEnds V (S b) Q.count) d)
    (hl : fanLevel (C := C.unglue hW) (C.bandEnds V (S b) Q.count) Q.count d ≠ 0) :
    ∃ u, ((C.unglue hW).mark u = true ∧ (C.unglue hW).kind u = .lake) ∧
      u ∈ C.bandEnds V (S b) Q.count ∧
      (if C.kind u = .glued then C.rot u else C.rot (C.rot u)) = d ∧
      fanLevel (C := C.unglue hW) (C.bandEnds V (S b) Q.count) Q.count d = Q.count u := by
  classical
  have hU := h.isFanEnds_bandEnds hV hspec hs hc hsep b Q
  obtain ⟨u, hu, hdu⟩ : ∃ u ∈ C.bandEnds V (S b) Q.count, (C.unglue hW).vertexSetoid d u := by
    by_contra hno
    push Not at hno
    exact hl (IsFanEnds.fanLevel_eq_zero Q hno)
  have hub := (mem_bandEnds.1 hu).1
  obtain ⟨hkd, hkf⟩ := hseam d hm
  have hnb : ¬ C.IsBandEnd V d := fun hb => hfree (.inl (by
    obtain ⟨-, hn, y, hy, huy⟩ := mem_bandEnds.1 hu
    refine mem_bandEnds.2 ⟨hb, ?_, y, hy,
      Setoid.trans' _ (hW.vertexSetoid_of_unglue hdu) huy⟩
    rwa [Q.count_eq_of_endSetoid
      (IsBandEnd.endSetoid_of_vertexSetoid hV hW hspec hs hc hb hub hdu)]))
  obtain ⟨g₁, g₂, g₃⟩ := IsBandEnd.mark_end hV hW hspec hs hc hub hm hkd hkf hnb
    (Setoid.symm' _ hdu)
  exact ⟨u, ⟨g₁, g₂⟩, hu, g₃.symm, hU.fanLevel_eq Q hu hdu⟩

include h hV hspec hs hc hsep in
/-- **The fan crosses the old pattern no more.** -/
theorem sum_fan_le (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hsep₁ : (C.unglue hW).HasSeparateCaps) :
    ∑ d : Fin C.size with C.mark d ∧ C.unglueKind W d = .lake,
      fanCount (C := C.unglue hW) (C.bandEnds V (S b) Q.count) Q.count d ≤
        2 * Q.crossings := by
  classical
  have hU := h.isFanEnds_bandEnds hV hspec hs hc hsep b Q
  let U : Finset (Fin C.size) := C.bandEnds V (S b) Q.count
  let lev : Fin C.size → ℕ := fun d => fanLevel (C := C.unglue hW) U Q.count d
  let qc : Fin C.size → ℕ := fun d => Q.count d
  let mate : Fin C.size → Fin C.size := fun d => (C.unglue hW).boundaryMate d
  let lost : Fin C.size → Prop := fun d => IsFanLost (C := C.unglue hW) U d
  let M₁ : Finset (Fin C.size) :=
    univ.filter fun d => (C.unglue hW).mark d = true ∧ (C.unglue hW).kind d = .lake
  let D : Finset (Fin C.size) :=
    univ.filter fun d => (C.mark d = true ∧ C.unglueKind W d = .lake) ∧ ¬ lost d
  let M : Finset (Fin C.size) := M₁.filter fun d => d ∈ U
  have hne : ∀ {d : Fin C.size}, C.unglueKind W d = .lake → (C.unglue hW).kind d ≠ .glued :=
    fun {d} hd => by show C.unglueKind W d ≠ _; rw [hd]; decide
  have hlake : ∀ d : Fin C.size, C.unglueKind W d = .lake →
      C.unglueKind W (mate d) = .lake := hsep₁
  have hmark : ∀ d, C.mark (mate d) = C.mark d := mark_boundaryMate_unglue
  have hmate : ∀ d, mate (mate d) = d := fun d => boundaryMate_boundaryMate _
  have hlost : ∀ d, C.unglueKind W d = .lake → lost d → lost (mate d) := fun d hd hl =>
    hl.elim (fun h₁ => .inr (hU.flip_boundaryMate_mem (hne hd) h₁))
      fun h₁ => .inl (hU.boundaryMate_mem (hne hd) h₁)
  have hD : ∀ d ∈ D, mate d ∈ D := fun d hd => by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (mem_filter.1 hd).2
    exact mem_filter.2 ⟨mem_univ _, ⟨(hmark d).trans h₁, hlake d h₂⟩,
      fun e => h₃ (hmate d ▸ hlost _ (hlake d h₂) e)⟩
  -- only free old marks count, and the levels are the same at both ends
  have hsplit : ∑ d : Fin C.size with C.mark d ∧ C.unglueKind W d = .lake,
      fanCount (C := C.unglue hW) U Q.count d =
        ∑ d ∈ D, (lev d + qc d + lev (C.flip d)) := by
    refine (sum_subset (s₁ := D) (fun d hd => ?_) fun d hd hdD => ?_).symm.trans ?_
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hd).2.1⟩
    · exact if_pos (not_not.1 fun hl => hdD (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hd).2, hl⟩))
    · exact sum_congr rfl fun d hd => IsFanEnds.fanCount_of_free Q (mem_filter.1 hd).2.2
  have hflip : ∑ d ∈ D, lev (C.flip d) = ∑ d ∈ D, lev d := by
    refine sum_nbij' mate mate hD hD (fun d _ => hmate d) (fun d _ => hmate d) fun d hd => ?_
    exact (hU.fanLevel_boundaryMate Q (hne (mem_filter.1 hd).2.1.2)).1.symm
  -- a free old mark at a level goes on to a marked chosen end
  let next' : Fin C.size → Fin C.size := fun u =>
    if C.kind u = .glued then C.rot u else C.rot (C.rot u)
  have hkey : ∀ d ∈ D, lev d ≠ 0 → ∃ u ∈ M, next' u = d ∧ lev d = qc u := fun d hd hl => by
    obtain ⟨u, g, hu, he⟩ := exists_end_of_level h hV hspec hs hc hsep b Q hseam
      (mem_filter.1 hd).2.1.1 (mem_filter.1 hd).2.2 hl
    exact ⟨u, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, g⟩, hu⟩, he⟩
  have hlev : ∑ d ∈ D, lev d ≤ ∑ u ∈ M, qc u := by
    choose f hfM hfd hfl using hkey
    calc ∑ d ∈ D, lev d = ∑ d ∈ D.filter (fun d => lev d ≠ 0), lev d :=
          (sum_filter_ne_zero _).symm
      _ = ∑ x : {d // d ∈ D.filter fun d => lev d ≠ 0}, qc (f x.1 (mem_filter.1 x.2).1
            (mem_filter.1 x.2).2) := by
          rw [← sum_attach]
          exact sum_congr rfl fun x _ => hfl _ _ _
      _ = ∑ u ∈ univ.image (fun x : {d // d ∈ D.filter fun d => lev d ≠ 0} =>
            f x.1 (mem_filter.1 x.2).1 (mem_filter.1 x.2).2), qc u := by
          rw [sum_image]
          intro x _ y _ e
          exact Subtype.ext ((hfd _ _ _).symm.trans ((congrArg next' e).trans (hfd _ _ _)))
      _ ≤ ∑ u ∈ M, qc u := sum_le_sum_of_subset fun u hu => by
          obtain ⟨x, -, rfl⟩ := mem_image.1 hu
          exact hfM _ _ _
  -- the marks of the unglued complex
  let M' : Finset (Fin C.size) := M.image mate
  have hM' : ∑ u ∈ M', qc u = ∑ u ∈ M, qc u := by
    rw [sum_image fun x _ y _ e => by rw [← hmate x, ← hmate y]; exact congrArg mate e]
    exact sum_congr rfl fun u _ => Q.count_boundaryMate u
  have hDM : Disjoint D M := disjoint_left.2 fun d hd hdM =>
    (mem_filter.1 hd).2.2 (.inl (mem_filter.1 hdM).2)
  have hM'f : ∀ d ∈ M', (C.unglue hW).flip d ∈ U := fun d hd => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hd
    obtain ⟨hu₁, hu₂⟩ := mem_filter.1 hu
    exact hU.flip_boundaryMate_mem (hne (mem_filter.1 hu₁).2.2) hu₂
  have hMM' : Disjoint (D ∪ M) M' := disjoint_left.2 fun d hd hdM => by
    rcases mem_union.1 hd with hd | hd
    · exact (mem_filter.1 hd).2.2 (.inr (hM'f d hdM))
    · exact hU.flip_notMem (mem_filter.1 hd).2 (hM'f d hdM)
  have hsub : D ∪ M ∪ M' ⊆ M₁ := fun d hd => by
    simp only [mem_union] at hd
    rcases hd with (hd | hd) | hd
    · obtain ⟨h₁, h₂⟩ := (mem_filter.1 hd).2.1
      exact mem_filter.2 ⟨mem_univ _, mark_unglue_of_mark hW h₁, h₂⟩
    · exact (mem_filter.1 hd).1
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hd
      obtain ⟨-, h₁, h₂⟩ := mem_filter.1 (mem_filter.1 hu).1
      exact mem_filter.2 ⟨mem_univ _, (mark_boundaryMate (C := C.unglue hW) u).trans h₁,
        hlake u h₂⟩
  have hbound : ∑ d ∈ D, qc d + 2 * ∑ u ∈ M, qc u ≤ ∑ d ∈ M₁, qc d := by
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset hsub)
    rw [sum_union hMM', sum_union hDM, hM']
    omega
  have hcr : 2 * Q.crossings = ∑ d ∈ M₁, qc d := by
    rw [Q.two_mul_crossings]
    exact sum_congr (by simp only [M₁]; congr) fun _ _ => rfl
  rw [hsplit, sum_add_distrib, sum_add_distrib, hflip]
  omega

end IsSheetedEnds

end NormalSurfaces.Knottedness.PatternedComplex
