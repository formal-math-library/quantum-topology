/-
The test of the rest component that receives the ball over a layer.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LayerBase
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LayerGaps
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.NodeTest
import Canon.Lemmas.NormalSurfaces.Knottedness.LeastRun

/-!
# The test beside a layer

Outside a band disc let a least surface run parallel above, with the same orientation. When the
ball over the disc is collapsed into the product parts above the rest of the surface, these parts
and the plate of the ball are one component of the rest. Its base is the surface with a polygon in
place of the disc: the verticals above the points outside the disc and those of the plate, whose
sides follow one another as the corners of the disc do. So it passes the test of the purge.

## Main results

* `PatternedComplex.Pattern.IsDouble.baseEuler_layer`: the Euler characteristic of such a base.
* `PatternedComplex.Pattern.IsDouble.le_verticalMarks_layer`: its marks.
* `PatternedComplex.Pattern.IsDouble.isUsefulBase_restComponent`: that component passes the test.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles Finset

namespace PlateData.IsNumbering

variable {C : PatternedComplex} {D : C.PlateData} {r : C.CapRecord}
  {e : Fin (r.out.length + (r.lakes : ℕ)) → Fin D.sides} {W : Finset (Fin (C.plated D).size)}
  {hW : (C.plated D).IsUngluable W} {K : Finset (Fin ((C.plated D).unglue hW).size)}

/-- The verticals of the numbered sides in a product set are on one circle of its base. -/
theorem circleSetoid_sides (hnum : D.IsNumbering r e)
    (hK : ((C.plated D).unglue hW).IsProductSet K)
    (hsK : ∀ k (j : Fin 4), (j = 1 ∨ j = 3) → D.dartNumber (.side (e k, j)) ∈ K)
    (k l : Fin (r.out.length + (r.lakes : ℕ))) {i j : Fin 4} (hi : i = 1 ∨ i = 3)
    (hj : j = 1 ∨ j = 3) :
    circleSetoid hK.sidePerm hK.endPerm ⟨_, hsK k i hi⟩ ⟨_, hsK l j hj⟩ := by
  let z : _ → {u // u ∈ K} := fun k => ⟨_, hsK k 1 (.inl rfl)⟩
  let z' : _ → {u // u ∈ K} := fun k => ⟨_, hsK k 3 (.inr rfl)⟩
  have hz' : ∀ k, circleSetoid hK.sidePerm hK.endPerm (z k) (z' k) := fun k => by
    have := circleSetoid_left hK.sidePerm hK.endPerm (z k)
    rwa [show hK.sidePerm (z k) = z' k from Subtype.ext <| by
      refine (IsProductSet.coe_sidePerm hK _).trans ?_
      show (C.plated D).next ((C.plated D).next (D.dartNumber _)) = _
      rw [PlateData.plated_next_apply, PlateData.plated_next_apply]
      rfl] at this
  have hall : ∀ n : ℕ, ∀ l, e l = (D.succ ^ n) (e k) →
      circleSetoid hK.sidePerm hK.endPerm (z k) (z l) := by
    intro n
    induction n with
    | zero => exact fun l hl => hnum.injective hl ▸ Setoid.refl' _ _
    | succ n ih =>
      intro l hl
      obtain ⟨m, hm⟩ := (hnum.sameCycle_iff k _).1
        (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl D.succ (e k)) :
          D.succ.SameCycle (e k) ((D.succ ^ n) (e k)))
      have he : hK.endPerm (z m) = z' l := Subtype.ext <| by
        refine (IsProductSet.coe_endPerm hK _).trans ((PlateData.plated_flip_apply _).trans ?_)
        show D.dartNumber (.side (D.succ (e m), 3)) = D.dartNumber (.side (e l, 3))
        rw [hl, pow_succ', Perm.mul_apply, hm]
      have hr' := circleSetoid_right hK.sidePerm hK.endPerm (z m)
      rw [he] at hr'
      exact Setoid.trans' _ (Setoid.trans' _ (ih m hm.symm) hr') (Setoid.symm' _ (hz' l))
  obtain ⟨n, hn⟩ := ((hnum.sameCycle_iff k (e l)).2 ⟨l, rfl⟩).exists_nat_pow_eq
  have h₁ := hall n l hn.symm
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  exacts [h₁, Setoid.trans' _ h₁ (hz' l), Setoid.trans' _ (Setoid.symm' _ (hz' k)) h₁,
    Setoid.trans' _ (Setoid.symm' _ (hz' k)) (Setoid.trans' _ h₁ (hz' l))]

end PlateData.IsNumbering

namespace Pattern

variable {C : PatternedComplex} {P Q : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

namespace IsDouble

section
variable (h : Q.IsDouble P)
  (hlayer : ∀ p, ¬ A p → P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p)
  {r : (C.cut P).CapRecord} {D : (C.cut Q).PlateData}
  {e : Fin ((r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ)) →
    Fin D.sides} (hnum : D.IsNumbering (r.mapDarts h.dartMap) e)
  {W : Finset (Fin ((C.cut Q).plated D).size)} (hW : ((C.cut Q).plated D).IsUngluable W)
include h hlayer hnum hW

/-- The gluing in the component at a layer: above the points outside the disc it is that of the
surface, and it carries the verticals of the plate to themselves or there. -/
private theorem glue_layer (hA : P.IsBallRim s A) (hN : P.IsNormal) (hr : P.IsRimRecord s A r)
    (hWspec : ∀ d, d ∈ W ↔ ((C.cut Q).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut Q).plated D).productDarts
            ((D.verticals (Q.bundleVerticals Q.parallelGaps) ((C.cut Q).productDarts
              (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding) ↔
          ((C.cut Q).plated D).glue d ∈ ((C.cut Q).plated D).productDarts
            ((D.verticals (Q.bundleVerticals Q.parallelGaps) ((C.cut Q).productDarts
              (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding)))
    (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    (hR : Q.HasBundlePlates D) {x : Place Q.count} (hx : Q.IsParallelGap x)
    (hinto : ∀ k, Q.IsPlateInto D x (e k))
    (hclass : ∀ y, Q.plateSetoid D x y ↔ ∃ p, ¬ A p ∧ h.outerGap (P.upperGap s p) = y)
    {K : Finset (Fin (((C.cut Q).plated D).unglue hW).size)}
    (hmem : ∀ u, u ∈ K ↔
      (∃ p, ¬ A p ∧ ∃ hy,
        u = D.dartNumber (.old ⟨cutEquiv Q (.seg (h.outerGap (P.upperGap s p))), hy⟩)) ∨
      ∃ k j, (j = 1 ∨ j = 3) ∧ u = D.dartNumber (.side (e k, j)))
    (hsdk : ∀ p, ¬ A p → cutEquiv Q (.seg (h.outerGap (P.upperGap s p))) ∈ D.kept) :
    (∀ p, ∀ hp : ¬ A p, ∀ hgp : ¬ A (P.gluePoint p),
      (((C.cut Q).plated D).unglue hW).glue (D.dartNumber (.old ⟨_, hsdk p hp⟩)) =
        D.dartNumber (.old ⟨_, hsdk (P.gluePoint p) hgp⟩)) ∧
    (∀ k (j : Fin 4), (j = 1 ∨ j = 3) →
      (D.side (e k) = none ∧ (((C.cut Q).plated D).unglue hW).glue
        (D.dartNumber (.side (e k, j))) = D.dartNumber (.side (e k, j))) ∨
      ∃ q, ∃ hq : ¬ A q, D.side (e k) ≠ none ∧ (((C.cut Q).plated D).unglue hW).glue
        (D.dartNumber (.side (e k, j))) = D.dartNumber (.old ⟨_, hsdk q hq⟩)) ∧
    ∀ d ∈ K, (((C.cut Q).plated D).unglue hW).glue d ∈ K := by
  classical
  have hs := hA.coorient
  have hV := (isBundleClosed_parallelGaps (P := Q)).isProductSet hedge
  let X := ((C.cut Q).plated D).unglue hW
  let sd : Point P.count → Fin (C.cut Q).size := fun p =>
    cutEquiv Q (.seg (h.outerGap (P.upperGap s p)))
  have hsK : ∀ k (j : Fin 4), (j = 1 ∨ j = 3) → D.dartNumber (.side (e k, j)) ∈ K := fun k j hj =>
    (hmem _).2 (.inr ⟨k, j, hj, rfl⟩)
  have hold : ∀ p, ∀ hp : ¬ A p, D.dartNumber (.old ⟨sd p, hsdk p hp⟩) ∈ K := fun p hp =>
    (hmem _).2 (.inl ⟨_, hp, _, rfl⟩)
  -- the gluing in the component
  have hin' : ∀ p, ∀ hp : ¬ A p, ∀ hgp : ¬ A (P.gluePoint p),
      X.glue (D.dartNumber (.old ⟨sd p, hsdk p hp⟩)) =
        D.dartNumber (.old ⟨sd (P.gluePoint p), hsdk _ hgp⟩) := fun p hp hgp => by
    have hp' := h.seg_mem_productDarts hA hlayer hN hp
    have hgV : (C.cut Q).glue (sd p) ∈
        (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) := by
      rw [h.glue_seg_upperGap hs]
      exact h.seg_mem_productDarts hA hlayer hN hgp
    obtain ⟨hin, -⟩ := PlateData.glue_unglue_of_mem hV hW hWspec (hsdk p hp) hp'
      fun ⟨c, hc⟩ => glue_notMem_of_isCorner hedge hR hc hp' hgV
    obtain ⟨hk, ek⟩ := hin hgV
    exact ek.trans (PlateData.dartNumber_old_congr _ _ (h.glue_seg_upperGap hs p))
  have hcorX : ∀ {p} {i : Fin D.sides} {j : Fin 4}, ∀ hp : ¬ A p, D.IsCorner (i, j) (sd p) →
      X.glue (D.dartNumber (.old ⟨sd p, hsdk p hp⟩)) = D.dartNumber (.side (i, j)) :=
    fun hp hc =>
      glue_unglue_of_isCorner hedge hW hWspec hc (h.seg_mem_productDarts hA hlayer hN hp)
  have hsideX : ∀ k (j : Fin 4), (j = 1 ∨ j = 3) →
      (D.side (e k) = none ∧
        X.glue (D.dartNumber (.side (e k, j))) = D.dartNumber (.side (e k, j))) ∨
      ∃ q, ∃ hq : ¬ A q, D.side (e k) ≠ none ∧
        X.glue (D.dartNumber (.side (e k, j))) = D.dartNumber (.old ⟨sd q, hsdk q hq⟩) := by
    intro k j hj
    rcases glue_unglue_side hedge hR hW hWspec hx (hinto k) hj with he | ⟨y, hxy, hy, hne, ee⟩
    · exact .inl he
    · obtain ⟨q, hq, rfl⟩ := (hclass y).1 hxy
      exact .inr ⟨q, hq, hne, ee⟩
  have hglueK : ∀ d ∈ K, X.glue d ∈ K := by
    intro d hd
    obtain ⟨p, hp, _, rfl⟩ | ⟨k, j, hj, rfl⟩ := (hmem d).1 hd
    · by_cases hgp : A (P.gluePoint p)
      · obtain ⟨k, f, -, -, -, ⟨-, hc⟩ | ⟨-, hc⟩⟩ :=
          h.exists_isCorner hA hlayer hN hr hnum hp hgp
        · exact (hcorX hp hc).symm ▸ hsK k 1 (.inl rfl)
        · exact (hcorX hp hc).symm ▸ hsK k 3 (.inr rfl)
      · exact (hin' p hp hgp).symm ▸ hold _ hgp
    · rcases hsideX k j hj with ⟨-, ee⟩ | ⟨q, hq, -, ee⟩
      · exact ee.symm ▸ hsK k j hj
      · exact ee.symm ▸ hold q hq
  exact ⟨hin', hsideX, hglueK⟩

/-- At a corner of the rim two verticals go to two sides of the plate that follow one another. -/
private theorem flip_glue_corner_layer (hA : P.IsBallRim s A) (hN : P.IsNormal)
    (hr : P.IsRimRecord s A r) (hG : C.IsGoodStage)
    (hchain : ((C.cut P).unglue hA.isUngluable_rimRegions).IsOuterChain r.out
      (decide ((r.lakes : ℕ) = 0)))
    (hWspec : ∀ d, d ∈ W ↔ ((C.cut Q).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut Q).plated D).productDarts
            ((D.verticals (Q.bundleVerticals Q.parallelGaps) ((C.cut Q).productDarts
              (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding) ↔
          ((C.cut Q).plated D).glue d ∈ ((C.cut Q).plated D).productDarts
            ((D.verticals (Q.bundleVerticals Q.parallelGaps) ((C.cut Q).productDarts
              (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding)))
    (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    (hsdk : ∀ p, ¬ A p → cutEquiv Q (.seg (h.outerGap (P.upperGap s p))) ∈ D.kept)
    {p q : {p // ¬ A p}} (hgp : A (P.gluePoint p.1)) (hgq : A (P.gluePoint q.1)) (hne : p ≠ q)
    (hc : P.rimCornerSetoid A (P.gluePoint p.1) (P.gluePoint q.1)) :
    (((C.cut Q).plated D).unglue hW).flip ((((C.cut Q).plated D).unglue hW).glue
        (D.dartNumber (.old ⟨_, hsdk p.1 p.2⟩))) =
      (((C.cut Q).plated D).unglue hW).glue (D.dartNumber (.old ⟨_, hsdk q.1 q.2⟩)) := by
  let X := ((C.cut Q).plated D).unglue hW
  let sd : Point P.count → Fin (C.cut Q).size := fun p =>
    cutEquiv Q (.seg (h.outerGap (P.upperGap s p)))
  have hflipX : ∀ w, X.flip (D.dartNumber w) = D.dartNumber (D.plateFlip w) := fun w =>
    PlateData.plated_flip_apply w
  have hcorX : ∀ {p} {i : Fin D.sides} {j : Fin 4}, ∀ hp : ¬ A p, D.IsCorner (i, j) (sd p) →
      X.glue (D.dartNumber (.old ⟨sd p, hsdk p hp⟩)) = D.dartNumber (.side (i, j)) :=
    fun hp hc =>
      glue_unglue_of_isCorner hedge hW hWspec hc (h.seg_mem_productDarts hA hlayer hN hp)
  have hfp : P.IsFrontier A (P.gluePoint p.1) :=
    ⟨hgp, by rw [P.gluePoint_gluePoint]; exact p.2⟩
  have hfq : P.IsFrontier A (P.gluePoint q.1) :=
    ⟨hgq, by rw [P.gluePoint_gluePoint]; exact q.2⟩
  have main : ∀ {p q : Point P.count}, ∀ (hp : ¬ A p) (hq : ¬ A q),
      P.IsFrontier A (P.gluePoint p) → P.IsFrontier A (P.gluePoint q) → p ≠ q →
      P.rimCornerSetoid A (P.gluePoint p) (P.gluePoint q) → s (P.gluePoint p) = false →
      X.flip (X.glue (D.dartNumber (.old ⟨sd p, hsdk p hp⟩))) =
        X.glue (D.dartNumber (.old ⟨sd q, hsdk q hq⟩)) := by
    intro p q hp hq hfp hfq hne hc hsp
    obtain ⟨k, k', hck, hck', hsucc⟩ :=
      h.exists_isCorner_succ hA hlayer hN hr hnum hG hchain hp hq hfp hfq hne hc hsp
    rw [hcorX hp hck, hcorX hq hck', hflipX]
    show D.dartNumber (.side (D.succ (e k), 3)) = D.dartNumber (.side (e k', 3))
    rw [hsucc]
  cases hsp : s (P.gluePoint p.1)
  · exact main p.2 q.2 hfp hfq (fun e' => hne (Subtype.ext e')) hc hsp
  · have hsq : s (P.gluePoint q.1) = false := by
      rw [hA.apply_eq_not_of_rimCornerSetoid ⟨hgp, .inr hfp⟩ ⟨hgq, .inr hfq⟩ hc
        (fun e' => hne (Subtype.ext (P.gluePoint.injective e').symm)), hsp]
      rfl
    have hm := congrArg X.flip (main q.2 p.2 hfq hfp (fun e' => hne (Subtype.ext e'.symm))
      (Setoid.symm' _ hc) hsq)
    rw [X.flip_flip] at hm
    exact hm.symm

open scoped Classical in
/-- **The base of the component at a layer has the Euler characteristic of the surface**: its
verticals are those above the points outside the disc and those of one plate. -/
theorem baseEuler_layer (hA : P.IsBallRim s A) (hN : P.IsNormal) (hr : P.IsRimRecord s A r)
    (hG : C.IsGoodStage)
    (hchain : ((C.cut P).unglue hA.isUngluable_rimRegions).IsOuterChain r.out
      (decide ((r.lakes : ℕ) = 0)))
    (hWspec : ∀ d, d ∈ W ↔ ((C.cut Q).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut Q).plated D).productDarts
            ((D.verticals (Q.bundleVerticals Q.parallelGaps) ((C.cut Q).productDarts
              (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding) ↔
          ((C.cut Q).plated D).glue d ∈ ((C.cut Q).plated D).productDarts
            ((D.verticals (Q.bundleVerticals Q.parallelGaps) ((C.cut Q).productDarts
              (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding)))
    (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    (hR : Q.HasBundlePlates D) {x : Place Q.count} (hx : Q.IsParallelGap x)
    (hinto : ∀ k, Q.IsPlateInto D x (e k))
    (hclass : ∀ y, Q.plateSetoid D x y ↔ ∃ p, ¬ A p ∧ h.outerGap (P.upperGap s p) = y)
    {K : Finset (Fin (((C.cut Q).plated D).unglue hW).size)}
    (hK : (((C.cut Q).plated D).unglue hW).IsProductSet K)
    (hmem : ∀ u, u ∈ K ↔
      (∃ p, ¬ A p ∧ ∃ hy,
        u = D.dartNumber (.old ⟨cutEquiv Q (.seg (h.outerGap (P.upperGap s p))), hy⟩)) ∨
      ∃ k j, (j = 1 ∨ j = 3) ∧ u = D.dartNumber (.side (e k, j)))
    (hsdk : ∀ p, ¬ A p → cutEquiv Q (.seg (h.outerGap (P.upperGap s p))) ∈ D.kept) :
    PatternedComplex.baseEuler hK = P.eulerChar := by
  classical
  have hs := hA.coorient
  let X := ((C.cut Q).plated D).unglue hW
  let sd : Point P.count → Fin (C.cut Q).size := fun p =>
    cutEquiv Q (.seg (h.outerGap (P.upperGap s p)))
  have hflipX : ∀ w, X.flip (D.dartNumber w) = D.dartNumber (D.plateFlip w) := fun w =>
    PlateData.plated_flip_apply w
  have hnextX : ∀ w, X.next (D.dartNumber w) = D.dartNumber (D.plateNext w) := fun w =>
    PlateData.plated_next_apply w
  let ι : {p // ¬ A p} → {u // u ∈ K} := fun p =>
    ⟨D.dartNumber (.old ⟨sd p.1, hsdk p.1 p.2⟩), (hmem _).2 (.inl ⟨_, p.2, _, rfl⟩)⟩
  have hι : Function.Injective ι := fun p q e' => by
    have := congrArg Subtype.val
      (PlateData.PlateDart.old.inj (D.dartNumber.injective (congrArg Subtype.val e')))
    exact (Subtype.ext (IsBallRim.eq_of_upperGap_eq_of_notMem hlayer p.2 (h.outerGap_injective
      (CutDart.seg.inj ((cutEquiv Q).injective this))))).symm
  have hsK : ∀ k (j : Fin 4), (j = 1 ∨ j = 3) → D.dartNumber (.side (e k, j)) ∈ K := fun k j hj =>
    (hmem _).2 (.inr ⟨k, j, hj, rfl⟩)
  have hrest : ∀ z : {u // u ∈ K}, z ∉ Set.range ι →
      ∃ k, ∃ j : Fin 4, (j = 1 ∨ j = 3) ∧ z.1 = D.dartNumber (.side (e k, j)) := fun z hz =>
    ((hmem z.1).1 z.2).resolve_left fun ⟨p, hp, _, ez⟩ => hz ⟨⟨p, hp⟩, Subtype.ext ez.symm⟩
  have hnotι : ∀ (z : {u // u ∈ K}) (i : Fin D.sides) (j : Fin 4),
      z.1 = D.dartNumber (.side (i, j)) → z ∉ Set.range ι := by
    rintro z i j ez ⟨p, rfl⟩
    cases D.dartNumber.injective ez
  obtain ⟨hin', hsideX, hglueK⟩ :=
    h.glue_layer hlayer hnum hW hA hN hr hWspec hedge hR hx hinto hclass hmem hsdk
  have hcorX : ∀ {p} {i : Fin D.sides} {j : Fin 4}, ∀ hp : ¬ A p, D.IsCorner (i, j) (sd p) →
      X.glue (D.dartNumber (.old ⟨sd p, hsdk p hp⟩)) = D.dartNumber (.side (i, j)) :=
    fun hp hc =>
      glue_unglue_of_isCorner hedge hW hWspec hc (h.seg_mem_productDarts hA hlayer hN hp)
  have hcoe : ∀ v, (hK.gluePerm v).1 = X.glue v.1 := IsProductSet.coe_gluePerm hglueK
  refine IsProductSet.baseEuler_eq_eulerChar.trans
    (hA.disc.eulerChar_eq_of_plate (IsProductSet.isBorderedSurface_base hglueK) hι
      (fun p hp => Subtype.ext ?_) (fun p hp => Subtype.ext ?_) (fun p hp => Subtype.ext ?_)
      (fun p hgp => ?_) (fun z hz => ?_) ?_ (fun p q hgp hgq hne hc => Subtype.ext ?_)
      (fun p hgp w hw hwk hc => Subtype.ext ?_))
  · refine (IsProductSet.coe_sidePerm hK _).trans ?_
    rw [hnextX, hnextX]
    exact PlateData.dartNumber_old_congr _ _
      (h.next_next_seg_upperGap hs (hA.isParallelGap_of_notMem hlayer hN p.2))
  · refine (IsProductSet.coe_endPerm hK _).trans ?_
    rw [hflipX]
    exact PlateData.dartNumber_old_congr _ _ (h.flip_seg_upperGap hs p.1)
  · rw [hcoe]
    exact hin' p.1 p.2 hp
  · obtain ⟨k, f, -, -, -, ⟨-, hc⟩ | ⟨-, hc⟩⟩ :=
      h.exists_isCorner hA hlayer hN hr hnum p.2 hgp
    all_goals exact hnotι _ _ _ ((hcoe _).trans (hcorX p.2 hc))
  · obtain ⟨k, j, hj, ez⟩ := hrest z hz
    rcases hsideX k j hj with ⟨-, ee⟩ | ⟨q, hq, -, ee⟩
    · exact .inl (Subtype.ext (by rw [hcoe, ez, ee]))
    · exact .inr ⟨⟨q, hq⟩, Subtype.ext (by rw [hcoe, ez, ee])⟩
  · -- the plate is one polygon
    obtain ⟨f₀, hf₀⟩ := hA.disc.exists_frontier
    obtain ⟨k₀, -⟩ := h.exists_isCorner hA hlayer hN hr hnum hf₀.2
      (by rw [P.gluePoint_gluePoint]; exact hf₀.1)
    refine ⟨⟨_, hsK k₀ 1 (.inl rfl)⟩, hnotι _ _ _ rfl, fun w hw => ?_⟩
    obtain ⟨k, j, hj, ew⟩ := hrest w hw
    rw [show w = ⟨_, hsK k j hj⟩ from Subtype.ext ew]
    exact hnum.circleSetoid_sides hK hsK k₀ k (.inl rfl) hj
  · -- one corner, two sides of the plate
    rw [IsProductSet.coe_endPerm, hcoe, hcoe]
    exact h.flip_glue_corner_layer hlayer hnum hW hA hN hr hG hchain hWspec hedge hsdk hgp hgq
      hne hc
  · -- where the disc runs into a lake the plate has one
    rw [hcoe, IsProductSet.coe_endPerm, hcoe]
    have hfixed : ∀ i (j : Fin 4), (∃ l, i = e l) → (j = 1 ∨ j = 3) → D.side i = none →
        X.glue (D.dartNumber (.side (i, j))) = D.dartNumber (.side (i, j)) := by
      rintro i j ⟨l, rfl⟩ hj hn
      rcases hsideX l j hj with ⟨-, ee⟩ | ⟨_, _, hne, -⟩
      exacts [ee, absurd hn hne]
    obtain ⟨k, f, hk, -, -, ⟨rfl, hck⟩ | ⟨rfl, hck⟩⟩ :=
      h.exists_isCorner hA hlayer hN hr hnum p.2 hgp
    · rw [hcorX p.2 hck, hflipX]
      exact hfixed _ 3 ((hnum.sameCycle_iff k _).1 (Perm.SameCycle.refl _ _).apply_right)
        (.inr rfl) (h.side_succ_eq_none hA hr hnum hchain hk hw hwk hc)
    · rw [hcorX p.2 hck, hflipX]
      exact hfixed _ 1 ((hnum.sameCycle_iff k _).1 (Perm.SameCycle.refl _ _).symm_apply_right)
        (.inl rfl) (h.side_symm_eq_none hA hr hnum hchain hk hw hwk (by rwa [P.arc_arc]))

open scoped Classical in
/-- **The marks of the base at a layer**: those outside the disc, and two on the plate if it has
two sides that are lakes. -/
theorem le_verticalMarks_layer (hmarks : P.innerMarks A ≤ (r.lakes : ℕ) - 1)
    {K : Finset (Fin (((C.cut Q).plated D).unglue hW).size)}
    (hold : ∀ p, ¬ A p → ∃ hy,
      D.dartNumber (.old ⟨cutEquiv Q (.seg (h.outerGap (P.upperGap s p))), hy⟩) ∈ K)
    (hside : ∀ k j, (j = 1 ∨ j = 3) →
      D.dartNumber (.side (e k, j)) ∈ K ∧ D.dartNumber (.side (e k, j)) ∉ W) :
    Nat.card {p // ¬ A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} + 2 * P.innerMarks A ≤
      (((C.cut Q).plated D).unglue hW).verticalMarks K := by
  classical
  let X := ((C.cut Q).plated D).unglue hW
  have hcount : ∀ T : Finset (Fin X.size),
      (∀ d ∈ T, d ∈ K ∧ X.kind d = .lake ∧ X.mark d = true) → T.card ≤ X.verticalMarks K := by
    intro T hT
    refine card_le_card fun d hd => ?_
    simp only [Finset.mem_filter]
    exact hT d hd
  choose hy hyK using hold
  let ι : {p // ¬ A p} → Fin ((C.cut Q).plated D).size := fun p =>
    D.dartNumber (.old ⟨cutEquiv Q (.seg (h.outerGap (P.upperGap s p.1))), hy p.1 p.2⟩)
  have hι : Function.Injective ι := fun p q e' => by
    have := congrArg Subtype.val (PlateData.PlateDart.old.inj (D.dartNumber.injective e'))
    exact (Subtype.ext (IsBallRim.eq_of_upperGap_eq_of_notMem hlayer p.2 (h.outerGap_injective
      (CutDart.seg.inj ((cutEquiv Q).injective this))))).symm
  let S : Finset (Fin ((C.cut Q).plated D).size) :=
    (univ.filter fun p : {p // ¬ A p} => C.kind p.1.1 = .lake ∧ C.mark p.1.1 = true).image ι
  have hScard : S.card = Nat.card {p // ¬ A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true} := by
    rw [show S.card = _ from card_image_of_injective _ hι, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _
      fun p : Point P.count => C.kind p.1 = .lake ∧ C.mark p.1 = true)
  have hS : ∀ d ∈ S, d ∈ K ∧ X.kind d = .lake ∧ X.mark d = true := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
    obtain ⟨-, hk, hm⟩ := mem_filter.1 hp
    have hsk : D.plateKind (.old ⟨_, hy p.1 p.2⟩) = .lake ∧
        D.plateMark (.old ⟨_, hy p.1 p.2⟩) = true := by
      show (C.cut Q).kind _ = .lake ∧ (C.cut Q).mark _ = true
      rw [cut_kind, cut_mark]
      simp [cutKind, cutMark, outerGap, fst_upperGap, hk, hm]
    have hnW : ι p ∉ W := fun hm' => by
      have := (PlateData.plated_kind_apply _).symm.trans (hW.kind _ hm')
      rw [hsk.1] at this
      cases this
    exact ⟨hyK p.1 p.2, (kind_unglue_of_not_mem hW hnW).trans
      ((PlateData.plated_kind_apply _).trans hsk.1),
      mark_unglue_of_mark hW ((PlateData.plated_mark_apply _).trans hsk.2)⟩
  rw [← hScard]
  rcases Nat.eq_zero_or_pos (P.innerMarks A) with h0 | h0
  · rw [h0]
    exact hcount S hS
  have hl2 : (r.lakes : ℕ) = 2 := by have := r.lakes.2; omega
  have hlen : (r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ) =
      r.out.length + 2 := by simp [CapRecord.mapDarts, hl2]
  let a : Fin ((r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ)) :=
    ⟨r.out.length, by omega⟩
  have hnone : D.side (e a) = none := by
    rw [hnum.side_eq]
    simp [CapRecord.mapDarts, a]
  obtain ⟨b, hab⟩ := (hnum.sameCycle_iff a _).1
    (Perm.SameCycle.refl D.succ (e a)).apply_right
  have hbnone : D.side (e b) = none := by
    rw [← hab, hnum.succ_eq, hnum.side_eq]
    simp only [hlen, a]
    rw [Nat.mod_eq_of_lt (by omega)]
    simp [CapRecord.mapDarts]
  have hline : D.line (e a) = true := by
    rw [hnum.line_eq]
    simp [CapRecord.mapDarts, hl2, a]
  have hmark : ∀ k j, (j = 1 ∨ j = 3) → D.side (e k) = none →
      D.plateMark (.side (e k, j)) = true → D.dartNumber (.side (e k, j)) ∈ K ∧
        X.kind (D.dartNumber (.side (e k, j))) = .lake ∧
        X.mark (D.dartNumber (.side (e k, j))) = true := by
    intro k j hj hn hm
    obtain ⟨hK', hnW⟩ := hside k j hj
    refine ⟨hK', ?_, mark_unglue_of_mark hW ((PlateData.plated_mark_apply _).trans hm)⟩
    rw [kind_unglue_of_not_mem hW hnW, PlateData.plated_kind_apply]
    simp [PlateData.plateKind, hn]
  have hdisj : Disjoint S
      {D.dartNumber (.side (e a, 1)), D.dartNumber (.side (e b, 3))} := by
    refine Finset.disjoint_left.2 fun d hd hd' => ?_
    obtain ⟨p, -, rfl⟩ := mem_image.1 hd
    rcases Finset.mem_insert.1 hd' with e' | e'
    · cases D.dartNumber.injective e'
    · cases D.dartNumber.injective (Finset.mem_singleton.1 e')
  calc S.card + 2 * P.innerMarks A
      ≤ S.card + ({D.dartNumber (.side (e a, 1)), D.dartNumber (.side (e b, 3))} :
          Finset _).card := by
        rw [card_pair fun e' => by
          have := congrArg (fun y : Fin D.sides × Fin 4 => y.2)
            (PlateData.PlateDart.side.inj (D.dartNumber.injective e'))
          simp at this]
        omega
    _ = _ := (card_union_of_disjoint hdisj).symm
    _ ≤ _ := hcount _ fun d hd => by
        rcases Finset.mem_union.1 hd with hd | hd
        · exact hS d hd
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact hmark a 1 (.inl rfl) hnone hline
        obtain rfl := Finset.mem_singleton.1 hd
        refine hmark b 3 (.inr rfl) hbnone ?_
        show D.line (D.succ.symm (e b)) = true
        rw [D.succ.symm_apply_eq.2 hab.symm, hline]

end

open scoped Classical in
/-- **The rest component that receives the ball over a layer passes the test.** -/
theorem isUsefulBase_restComponent (h : Q.IsDouble P) (hG : C.IsGoodStage) (hP : P.IsLeastSurface)
    (hA : P.IsBallRim s A)
    (hlayer : ∀ p, ¬ A p → P.HasParallelAbove s p ∧ s (P.upperMate s p) = s p)
    {r : (C.cut P).CapRecord} (hr : P.IsRimRecord s A r)
    (hchain : ((C.cut P).unglue hA.isUngluable_rimRegions).IsOuterChain r.out
      (decide ((r.lakes : ℕ) = 0)))
    (hmarks : P.innerMarks A ≤ (r.lakes : ℕ) - 1)
    (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    {D : (C.cut Q).PlateData} (hR : Q.HasBundlePlates D)
    {e : Fin ((r.mapDarts h.dartMap).out.length + ((r.mapDarts h.dartMap).lakes : ℕ)) →
      Fin D.sides} (hnum : D.IsNumbering (r.mapDarts h.dartMap) e)
    (honly : ∀ i a, D.side i = some a →
      a ∈ (C.cut Q).productDarts (Q.bundleVerticals Q.parallelGaps) →
      ∃ o ∈ r.out, (C.cut Q).glue (h.dartMap o) = a)
    {W : Finset (Fin ((C.cut Q).plated D).size)} (hW : ((C.cut Q).plated D).IsUngluable W)
    (hWspec : ∀ d, d ∈ W ↔ ((C.cut Q).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut Q).plated D).productDarts
            ((D.verticals (Q.bundleVerticals Q.parallelGaps) ((C.cut Q).productDarts
              (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding) ↔
          ((C.cut Q).plated D).glue d ∈ ((C.cut Q).plated D).productDarts
            ((D.verticals (Q.bundleVerticals Q.parallelGaps) ((C.cut Q).productDarts
              (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding)))
    {x : Place Q.count} (hx : Q.IsParallelGap x) (hxk : cutEquiv Q (.seg x) ∈ D.kept)
    (hrec : ∃ o ∈ r.out, (C.cut Q).glue (h.dartMap o) ∈ (C.cut Q).productDarts
      (Q.bundleVerticals (univ.filter fun y => Q.bundleSetoid x y))) :
    ∃ hK : (((C.cut Q).plated D).unglue hW).IsProductSet (baseComponent
        (C := ((C.cut Q).plated D).unglue hW)
        ((D.verticals (Q.bundleVerticals Q.parallelGaps) ((C.cut Q).productDarts
          (Q.bundleVerticals Q.parallelGaps))).map D.dartNumber.toEmbedding)
        (D.dartNumber (.old ⟨_, hxk⟩))), IsUsefulBase _ _ hK := by
  classical
  have hN := hP.isNormal hG
  obtain ⟨o, ho, hox⟩ := hrec
  obtain ⟨f₀, hf₀, hd₀, rfl⟩ := (hr.mem_out o).1 ho
  have hgap := h.dartGap_receiver hA hlayer hN hr hnum hR hf₀ hd₀ hedge
  have hx₀ : Q.plateSetoid D x (h.outerGap (P.upperGap s (P.gluePoint f₀))) :=
    hgap ▸ plateSetoid_of_bundleSetoid (mem_filter.1
      (((isBundleClosed_of_mem_bundleClasses (P := Q) (mem_image.2 ⟨x, mem_filter.2
        ⟨mem_univ _, hx⟩, rfl⟩)).mem_productDarts_iff _).1 hox)).2
  have hclass : ∀ y, Q.plateSetoid D x y ↔
      ∃ p, ¬ A p ∧ h.outerGap (P.upperGap s p) = y := fun y =>
    ⟨fun hy => (h.plateSetoid_iff_exists hA hlayer hN hr hnum hR hedge hP.isConnected honly
        hf₀ hd₀ y).1 ((Q.plateSetoid D).trans' ((Q.plateSetoid D).symm' hx₀) hy),
      fun hy => (Q.plateSetoid D).trans' hx₀ ((h.plateSetoid_iff_exists hA hlayer hN hr hnum hR
        hedge hP.isConnected honly hf₀ hd₀ y).2 hy)⟩
  obtain ⟨k₀, -, -, hk₀⟩ := h.exists_side_eq hr hnum hf₀ hd₀
  have hinto : ∀ k, Q.IsPlateInto D x (e k) := fun k =>
    ⟨e k₀, (hnum.sameCycle_iff k _).2 ⟨k₀, rfl⟩, _, hk₀, by rw [hgap]; exact hx₀⟩
  have hblock : ∀ i, Q.IsPlateInto D x i → ∃ k, e k = i := by
    rintro i ⟨l, hil, a, ha, hxa⟩
    obtain ⟨o, ho', rfl⟩ := honly l a ha ((isBundleClosed_parallelGaps.mem_productDarts_iff _).2
      (mem_parallelGaps.2 (isParallelGap_of_plateSetoid hx hxa)))
    obtain ⟨f, hf, hd, rfl⟩ := (hr.mem_out o).1 ho'
    obtain ⟨k, -, -, hk⟩ := h.exists_side_eq hr hnum hf hd
    have hl : e k = l := congrArg Prod.fst (D.corner_injective (e k, 0) (l, 0) _ _ hk ha rfl)
    obtain ⟨k', hk'⟩ := (hnum.sameCycle_iff k i).1 (hl ▸ hil.symm)
    exact ⟨k', hk'.symm⟩
  obtain ⟨hkept, hmem₀⟩ := exists_restComponent hedge hR hW hWspec hx hxk
  obtain ⟨hK, hfull⟩ := exists_isProductSet_restComponent hedge hR hW hWspec hx hxk
  have hsdk : ∀ p, ¬ A p → cutEquiv Q (.seg (h.outerGap (P.upperGap s p))) ∈ D.kept := fun p hp =>
    hkept _ ((hclass _).2 ⟨p, hp, rfl⟩)
  refine ⟨hK, isBaseConnected_baseComponent _ _, hfull, ?_⟩
  refine hA.disc.eulerChar_of_plate_test hG hP
    (h.baseEuler_layer hlayer hnum hW hA hN hr hG hchain hWspec hedge hR hx hinto hclass hK
      (fun u => (hmem₀ u).trans (or_congr ?_ ?_)) hsdk)
    (h.le_verticalMarks_layer hlayer hnum hW hmarks
      (fun p hp => ⟨hsdk p hp, (hmem₀ _).2 (.inl ⟨_, (hclass _).2 ⟨p, hp, rfl⟩, _, rfl⟩)⟩)
      fun k j hj => ⟨(hmem₀ _).2 (.inr ⟨_, j, hinto k, hj, rfl⟩),
        side_notMem_of_isPlateInto hedge hR hWspec hx (hinto k) j⟩)
  · constructor
    · rintro ⟨y, hxy, hy, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (hclass y).1 hxy
      exact ⟨p, hp, hy, rfl⟩
    · rintro ⟨p, hp, hy, rfl⟩
      exact ⟨_, (hclass _).2 ⟨p, hp, rfl⟩, hy, rfl⟩
  · constructor
    · rintro ⟨i, j, hi, hj, rfl⟩
      obtain ⟨k, rfl⟩ := hblock i hi
      exact ⟨k, j, hj, rfl⟩
    · rintro ⟨k, j, hj, rfl⟩
      exact ⟨_, j, hinto k, hj, rfl⟩

end IsDouble

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
