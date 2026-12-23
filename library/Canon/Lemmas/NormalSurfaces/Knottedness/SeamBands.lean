/-
A least surface banded to the disc round a vertex at a seam.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Least
import Canon.Lemmas.NormalSurfaces.Knottedness.NearBand
import Canon.Lemmas.NormalSurfaces.Knottedness.Separation
import Canon.Lemmas.NormalSurfaces.Knottedness.ShoreDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.ShoreSettle

/-!
# Bands at a corner of a rim

Suppose that the first point `c` on the lake side of an edge from a glued region and the first
point `t` on the seam at that tail are on one curve of a least surface, joined by one arc seen
from the other side of the seam. Bands in that lake and at the seam between the surface and the
disc round the vertex leave `c` and `t` paired with the points of the disc next to them.

## Main definitions

* `PatternedComplex.Pattern.IsSeamBanded`.

## Main results

* `PatternedComplex.Pattern.exists_isSeamBanded`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles FlagMove

variable {C : PatternedComplex} {P : C.Pattern} {x : Fin C.size}

/-- A surface `W` made of `P` and the disc round the vertex at the head of `x`, banded so that
the first points `c` and `t` are paired with `q` and `u`; `n` is the point of the disc at the
tail of the next dart. -/
structure IsSeamBanded (P : C.Pattern) (h : C.IsShoreCorner x) (c t : Point P.count)
    (W : C.Pattern) (σ : Point W.count → Bool) (ι : Point P.count → Point W.count)
    (q u n : Point W.count) : Prop where
  /-- The numbers add up. -/
  count_eq : ∀ e, W.count e = P.count e + h.disc.count e
  /-- The signs are a coorientation. -/
  isCoorientation : W.IsCoorientation σ
  /-- The class is not zero. -/
  notNull : ¬ C.IsNull (W.signedCount σ)
  /-- The cost has grown by that of the disc at most. -/
  cost_le : W.cost ≤ P.cost + h.disc.cost
  /-- The points of the surface stay different. -/
  injective : Injective ι
  /-- They stay on their darts. -/
  fst_ι : ∀ p, (ι p).1 = p.1
  /-- They are seen alike from the other side. -/
  flip_ι : ∀ p, W.flipPoint (ι p) = ι (P.flipPoint p)
  /-- They are seen alike from the glued region. -/
  glue_ι : ∀ p, W.gluePoint (ι p) = ι (P.gluePoint p)
  /-- The point paired with `c` is new. -/
  ne_q : ∀ p, ι p ≠ q
  /-- The point paired with `t` is new. -/
  ne_u : ∀ p, ι p ≠ u
  /-- The point at the next dart is new. -/
  ne_n : ∀ p, ι p ≠ n
  /-- Its dart is the next one. -/
  fst_n : n.1 = C.next x
  /-- The new point on the edge is the first. -/
  fst_q : q.1 = C.flip x ∧ q.2.1 = 0 ∧ (ι c).2.1 = 1
  /-- The new point on the seam is the first. -/
  fst_u : u.1 = C.rot (C.next x)
  /-- The pair on the edge is joined in the lake. -/
  arc_q : W.arc q = ι c
  /-- The pair on the seam is joined. -/
  arc_u : W.arc u = ι t
  /-- So is the pair seen from the other side of the seam. -/
  arc_flip_u : W.arc (W.flipPoint u) = ι (P.flipPoint t)
  /-- In the glued region the old arc at `c` is kept. -/
  arc_rim : ∃ p, W.arc (ι (P.flipPoint c)) = ι p
  /-- Some curves of new points only pass the glued copy of the point paired with `c`. -/
  exists_new : ∃ T : Point W.count → Prop, (∀ z, T (W.arc z) ↔ T z) ∧
    (∀ z, T (W.flipPoint z) ↔ T z) ∧ T (W.gluePoint (W.flipPoint q)) ∧ ∀ p, ¬ T (ι p)
  /-- The curve of the new point at the next dart takes up that of `c`. -/
  sameCurve : ∀ w, P.SameCurve c w → w ≠ t → w ≠ P.flipPoint t → W.SameCurve n (ι w)

/-- The disc is outer. -/
private theorem isOuter_disc (h : C.IsShoreCorner x) :
    h.disc.IsOuter (vertexLow (C.rot (C.next x))) :=
  isOuter_vertexDisc h.good.separateCaps h.good.regular h.kind_seam

/-- The point of the disc at an end at the vertex, beside the surface. -/
private noncomputable abbrev discPoint (P : C.Pattern) (h : C.IsShoreCorner x) {e : Fin C.size}
    (he : C.vertexSetoid (C.rot (C.next x)) e) : Point (P.count + h.disc.count) :=
  outerPoint (P := P) (isOuter_disc h)
    (vertexPoint h.good.separateCaps h.good.regular h.kind_seam he)

/-- The copy of a point of the surface. -/
private noncomputable abbrev oldCopy (P : C.Pattern) (h : C.IsShoreCorner x) (p : Point P.count) :
    Point (P.count + h.disc.count) :=
  innerPoint (isOuter_disc h) p

/-- The copies of the surface are none of the disc. -/
private theorem oldCopy_ne (h : C.IsShoreCorner x) (p : Point P.count) (o : Point h.disc.count) :
    innerPoint (isOuter_disc h) p ≠ outerPoint (P := P) (isOuter_disc h) o := fun e =>
  Sum.inl_ne_inr ((besideEquiv (isOuter_disc h)).injective (e : _))

/-- A disc has a null coorientation with either sign at a given point. -/
private theorem exists_sign (h : C.IsShoreCorner x) (o : Point h.disc.count) (b : Bool) :
    ∃ σ, h.disc.IsCoorientation σ ∧ C.IsNull (h.disc.signedCount σ) ∧ σ o ≠ b := by
  have h₁ : h.disc.IsCoorientation markSide :=
    isCoorientation_vertexDisc h.good.separateCaps h.good.regular h.kind_seam
  have h₂ : C.IsNull (h.disc.signedCount markSide) :=
    isNull_signedCount_vertexDisc h.good.separateCaps h.good.regular h.kind_seam
  by_cases e : markSide o = b
  · refine ⟨_, h₁.not, ?_, ?_⟩
    · rw [show h.disc.signedCount (fun p => !markSide p) = -h.disc.signedCount markSide from
        signedCount_not h.disc markSide]
      exact h₂.neg
    · show (!markSide o) ≠ b
      rw [e]
      exact Bool.not_ne_self _
  · exact ⟨_, h₁, h₂, e⟩

variable {c t : Point P.count}

open Classical in
/-- The curves of the triangle at the glued copy of the dart are new after both bands. -/
private theorem exists_newCurves (h : C.IsShoreCorner x)
    (hva : C.vertexSetoid (C.rot (C.next x)) (C.flip x))
    (hvT : C.vertexSetoid (C.rot (C.next x)) (C.rot (C.next x)))
    (hvn : C.vertexSetoid (C.rot (C.next x)) (C.next x))
    (hve : C.vertexSetoid (C.rot (C.next x)) (C.glue x))
    (hb₁ : (beside (isOuter_disc h) P).IsBandable (discPoint P h hva) (oldCopy P h c))
    (hkq : C.kind (discPoint P h hva).1 ≠ .glued)
    (hb₂ : (band hb₁).IsBandable (discPoint P h hvT) (oldCopy P h t))
    (hkY : C.kind (discPoint P h hvT).1 ≠ .glued) :
    ∃ T : Point (P.count + h.disc.count) → Prop, (∀ z, T ((band hb₂).arc z) ↔ T z) ∧
      (∀ z, T ((band hb₂).flipPoint z) ↔ T z) ∧
      T ((band hb₂).gluePoint ((band hb₂).flipPoint (discPoint P h hva))) ∧
      ∀ p, ¬ T (oldCopy P h p) := by
  have hsep := h.good.separateCaps
  have hreg := h.good.regular
  have hv := h.kind_seam
  have hO := isOuter_disc h
  have hio := oldCopy_ne (P := P) h
  have hlow : ∀ {e}, C.vertexSetoid (C.rot (C.next x)) e →
      vertexLow (C.rot (C.next x)) e = 1 := fun he => if_pos he
  let vA : Point h.disc.count := vertexPoint hsep hreg hv hva
  let vT : Point h.disc.count := vertexPoint hsep hreg hv hvT
  let vE : Point h.disc.count := vertexPoint hsep hreg hv hve
  let T₂ : Point (P.count + h.disc.count) → Prop := fun z =>
    ∃ o, z = outerPoint hO o ∧ h.IsTriangle (C.glue x) o
  have hT₂io : ∀ p, ¬ T₂ (innerPoint hO p) := fun p ⟨o, e, _⟩ => hio p o e
  have hT₂oo : ∀ o, T₂ (outerPoint hO o) ↔ h.IsTriangle (C.glue x) o := fun o =>
    ⟨fun ⟨o', e, ho⟩ => (Sum.inr.inj ((besideEquiv hO).injective
      (a₁ := Sum.inr o) (a₂ := Sum.inr o') e)) ▸ ho, fun ho => ⟨o, rfl, ho⟩⟩
  have htail : ∀ {e} (he : C.vertexSetoid (C.rot (C.next x)) e),
      T₂ (outerPoint hO (vertexPoint hsep hreg hv he)) ↔ C.rot.SameCycle (C.glue x) e :=
    fun {e} he => by
      refine (hT₂oo _).trans ?_
      show C.rot.SameCycle _ (if 0 < vertexLow _ e then _ else _) ↔ _
      rw [if_pos (by rw [hlow he]; omega)]
      rfl
  have hnot₁ : ∀ {e}, C.rot.SameCycle (C.next x) e → ¬ C.rot.SameCycle (C.glue x) e :=
    fun he e' => h.not_sameCycle_glue (he.trans e'.symm)
  have hfT : ∀ z, T₂ ((beside hO P).flipPoint z) ↔ T₂ z := fun z => by
    obtain ⟨p | o, rfl⟩ := (besideEquiv hO).surjective z
    · show T₂ ((beside hO P).flipPoint (innerPoint hO p)) ↔ T₂ (innerPoint hO p)
      rw [(flipPoint_beside hO).1]
      exact iff_of_false (hT₂io _) (hT₂io _)
    · show T₂ ((beside hO P).flipPoint (outerPoint hO o)) ↔ T₂ (outerPoint hO o)
      rw [(flipPoint_beside hO).2, hT₂oo, hT₂oo]
      exact (h.isTriangle_step _ o).2
  have haT : ∀ z, T₂ ((beside hO P).arc z) ↔ T₂ z := fun z => by
    obtain ⟨p | o, rfl⟩ := (besideEquiv hO).surjective z
    · show T₂ (besideArc hO (innerPoint hO p)) ↔ T₂ (innerPoint hO p)
      rw [besideArc_innerPoint]
      exact iff_of_false (hT₂io _) (hT₂io _)
    · show T₂ (besideArc hO (outerPoint hO o)) ↔ T₂ (outerPoint hO o)
      rw [besideArc_outerPoint, hT₂oo, hT₂oo]
      exact (h.isTriangle_step _ o).1
  refine ⟨T₂, fun z => ?_, hfT, ?_, hT₂io⟩
  · have e₁ : ∀ z, T₂ ((band hb₁).arc z) ↔ T₂ z := fun z => by
      rw [show (band hb₁).arc = _ from band_eq_repair_of_lake hb₁ hkq]
      refine repair_iff (beside hO P).arc_arc (beside hO P).arc_ne
        (fun e => hio c vA e.symm) haT ?_ z
      exact iff_of_false (fun e => hnot₁
        (sameCycle_rot_iff.2 (Or.inr (Or.inr (rot_rot_next x).symm))) ((htail hva).1 e))
        (hT₂io c)
    rw [show (band hb₂).arc = _ from band_eq_repair_of_lake hb₂ hkY]
    refine repair_iff (band hb₁).arc_arc (band hb₁).arc_ne (fun e => hio t vT e.symm) e₁ ?_ z
    exact iff_of_false (fun e => hnot₁ (sameCycle_rot_iff.2 (Or.inr (Or.inl rfl)))
      ((htail hvT).1 e)) (hT₂io t)
  · have hh : IsVertexHead (C.rot (C.next x)) x := hvn
    have e₁ : h.disc.flipPoint vA = headPoint hh := by
      obtain ⟨hh', e₂⟩ := flipPoint_vertexPoint hsep hreg hv hva
      exact e₂.trans (headPoint_congr (C.flip_flip x) hh' hh)
    have e₂ : h.disc.gluePoint vE = headPoint hh := by
      have hh' : IsVertexHead (C.rot (C.next x)) (C.glue (C.glue x)) := by
        rw [C.glue_glue]; exact hh
      refine (reversePoint_tailPoint C.glue C.glue_glue
        (isRunMarking_vertex hsep hreg hv).markCount_glue
        ((C.glue_ne_iff _).2 h.kind_glue.1) hve hh').trans ?_
      exact headPoint_congr (C.glue_glue x) hh' hh
    show T₂ ((beside hO P).gluePoint ((beside hO P).flipPoint (outerPoint hO vA)))
    rw [(flipPoint_beside hO).2, (gluePoint_beside hO).2, e₁, ← e₂,
      h.disc.gluePoint_gluePoint]
    exact (htail hve).2 (Perm.SameCycle.refl _ _)

/-- The curve of the point at the next dart takes up the curve of `c`. -/
private theorem sameCurve_seamBands (h : C.IsShoreCorner x)
    (hvT : C.vertexSetoid (C.rot (C.next x)) (C.rot (C.next x)))
    (hva : C.vertexSetoid (C.rot (C.next x)) (C.flip x))
    (hvn : C.vertexSetoid (C.rot (C.next x)) (C.next x))
    (ht1 : t.1 = C.rot (C.next x))
    (hb₁ : (beside (isOuter_disc h) P).IsBandable (discPoint P h hva) (oldCopy P h c))
    (hkq : C.kind (discPoint P h hva).1 ≠ .glued)
    (hb₂ : (band hb₁).IsBandable (discPoint P h hvT) (oldCopy P h t))
    (hkY : C.kind (discPoint P h hvT).1 ≠ .glued)
    (hfY : (band hb₁).arc (outerPoint (isOuter_disc h) (h.disc.flipPoint
      (vertexPoint h.good.separateCaps h.good.regular h.kind_seam hvT))) =
        oldCopy P h (P.flipPoint t))
    (hYarc : (band hb₁).arc (discPoint P h hvT) = outerPoint (isOuter_disc h) (h.disc.arc
      (vertexPoint h.good.separateCaps h.good.regular h.kind_seam hvT)))
    {w : Point P.count} (hw : P.SameCurve c w) (hwt : w ≠ t) (hwf : w ≠ P.flipPoint t) :
    (band hb₂).SameCurve (discPoint P h hvn) (oldCopy P h w) := by
  have hsep := h.good.separateCaps
  have hreg := h.good.regular
  have hv := h.kind_seam
  have hO := isOuter_disc h
  have hio := oldCopy_ne (P := P) h
  let vA : Point h.disc.count := vertexPoint hsep hreg hv hva
  let vT : Point h.disc.count := vertexPoint hsep hreg hv hvT
  let vN : Point h.disc.count := vertexPoint hsep hreg hv hvn
  have hcyc₁ : ∀ {d}, C.rot.SameCycle (C.next x) d → C.vertexSetoid (C.rot (C.next x)) d :=
    fun hd => h.vertexSetoid_iff.2 (Or.inl hd)
  obtain ⟨-, hkeep₁⟩ := sameCurve_band_of_not hb₁ hkq fun e =>
    not_flagSetoid_beside (P := P) hO c vA (flagSetoid_of_sameCurve e)
  have hLL : ¬ C.SameRegion (C.flip x) (C.rot (C.next x)) := fun e =>
    h.not_sameRegion (e.trans (sameRegion_seam_next x).1.symm)
  have hfl : C.SameRegion (C.flip x) (C.flip (C.rot (C.next x))) :=
    (sameRegion_seam_next x).2.symm
  have hflY : (band hb₁).flipPoint (outerPoint hO vT) = outerPoint hO (h.disc.flipPoint vT) :=
    (flipPoint_beside hO).2 vT
  have hflt : (band hb₁).flipPoint (innerPoint hO t) = innerPoint hO (P.flipPoint t) :=
    (flipPoint_beside hO).1 t
  have hfstA : (outerPoint (P := P) hO (h.disc.flipPoint vT)).1 = C.flip (C.rot (C.next x)) :=
    fst_flipPoint h.disc vT
  have hva' : C.vertexSetoid (C.rot (C.next x)) (C.rot (C.rot (C.next x))) :=
    hcyc₁ (Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)))
  have hDsame : h.disc.SameCurve vN vA := by
    refine (sameCurve_vertexPoint_rot hsep hreg hv hvn hvT).trans
      ((sameCurve_vertexPoint_rot hsep hreg hv hvT hva').trans ?_)
    rw [show vertexPoint hsep hreg hv hva' = vA from Point.ext_val (rot_rot_next x) rfl]
    exact SameCurve.refl _
  have e₁ : (band hb₁).SameCurve (outerPoint hO vN) (innerPoint hO w) :=
    (hkeep₁ (sameCurve_outerPoint hO hDsame)).trans ((sameCurve_band_self hb₁ hkq).trans
      (hkeep₁ (sameCurve_innerPoint hO hw)))
  have hf : ∀ {z : Point (P.count + h.disc.count)}, C.SameRegion (C.rot (C.next x)) z.1 →
      ∀ {y : Point (P.count + h.disc.count)}, C.SameRegion (C.flip x) y.1 → z ≠ y :=
    fun {z} hz {y} hy e => hLL (hy.trans (e ▸ hz).symm)
  have hu : C.SameRegion (C.rot (C.next x)) ((band hb₁).arc (outerPoint hO vT)).1 :=
    (band hb₁).sameRegion_arc (outerPoint hO vT)
  have ht' : C.SameRegion (C.rot (C.next x)) ((band hb₁).arc (innerPoint hO t)).1 :=
    ((show (innerPoint hO t).1 = _ from ht1) ▸ (band hb₁).sameRegion_arc (innerPoint hO t) :)
  have hf₁ : C.SameRegion (C.flip x)
      ((band hb₁).flipPoint (outerPoint hO vT)).1 := by
    rw [hflY, hfstA]; exact hfl
  have hf₂ : C.SameRegion (C.flip x) ((band hb₁).flipPoint (innerPoint hO t)).1 := by
    rw [hflt, show (innerPoint hO (P.flipPoint t)).1 = _ from fst_flipPoint P t, ht1]; exact hfl
  show circleSetoid (band hb₂).arc (band hb₁).flipPoint _ _
  rw [show (band hb₂).arc = _ from band_eq_repair_of_lake hb₂ hkY]
  refine circleSetoid_repair_of_pinched (band hb₁).arc_arc (band hb₁).arc_ne
    (band hb₁).flipPoint_flipPoint (fun e => hio t vT e.symm) (by rw [hflY, hflt]; exact hfY)
    ⟨by rw [hYarc]; exact fun e => hio _ _ e.symm, hf hu hf₁, hf hu hf₂⟩
    ⟨hf ht' hf₁, hf ht' hf₂⟩ e₁ ⟨fun e => ?_, fun e => hio t vN e.symm, fun e => ?_, fun e => ?_⟩
    ⟨hio w vT, fun e => hwt ?_, ?_, fun e => hwf ?_⟩
  · have h₁ : C.next x = C.rot (C.next x) := congrArg Sigma.fst e
    exact C.rot_ne _ h₁.symm
  · rw [hflY] at e
    have h₁ : C.kind (C.next x) = C.kind (C.flip (C.rot (C.next x))) :=
      congrArg C.kind ((congrArg Sigma.fst e).trans hfstA)
    rw [h.glued_next, C.kind_eq_of_sameRegion hfl, h.lake₀] at h₁
    exact absurd h₁ (by decide)
  · rw [hflt] at e
    exact hio _ _ e.symm
  · exact Sum.inl.inj ((besideEquiv hO).injective (a₁ := Sum.inl w) (a₂ := Sum.inl t) e)
  · rw [hflY]; exact hio w _
  · rw [hflt] at e
    exact Sum.inl.inj ((besideEquiv hO).injective (a₁ := Sum.inl w) (a₂ := Sum.inl _) e)

/-- The disc runs from the edge to the other side of the seam. -/
private theorem arc_discPoint (h : C.IsShoreCorner x)
    (hva : C.vertexSetoid (C.rot (C.next x)) (C.flip x))
    (hvT : C.vertexSetoid (C.rot (C.next x)) (C.rot (C.next x))) :
    h.disc.arc (vertexPoint h.good.separateCaps h.good.regular h.kind_seam hva) =
      h.disc.flipPoint (vertexPoint h.good.separateCaps h.good.regular h.kind_seam hvT) := by
  obtain ⟨hh, e₁⟩ := arc_vertexPoint h.good.separateCaps h.good.regular h.kind_seam hva
  obtain ⟨hh', e₂⟩ := flipPoint_vertexPoint h.good.separateCaps h.good.regular h.kind_seam hvT
  refine e₁.trans ((headPoint_congr ?_ hh hh').trans e₂.symm)
  rw [Equiv.symm_apply_eq, next_flip]
  exact (rot_rot_next x).symm

/-- In the glued region both bands keep the old arc at `c`. -/
private theorem arc_band_rim (h : C.IsShoreCorner x) (hc1 : c.1 = C.flip x)
    {hva : C.vertexSetoid (C.rot (C.next x)) (C.flip x)}
    {hvT : C.vertexSetoid (C.rot (C.next x)) (C.rot (C.next x))}
    (hb₁ : (beside (isOuter_disc h) P).IsBandable (discPoint P h hva) (oldCopy P h c))
    (hkq : C.kind (discPoint P h hva).1 ≠ .glued)
    (hb₂ : (band hb₁).IsBandable (discPoint P h hvT) (oldCopy P h t))
    (hkY : C.kind (discPoint P h hvT).1 ≠ .glued) :
    (band hb₂).arc (oldCopy P h (P.flipPoint c)) = oldCopy P h (P.arc (P.flipPoint c)) := by
  have hr : (P.flipPoint c).1 = x := by rw [fst_flipPoint, hc1, C.flip_flip]
  have hk : ∀ {d}, C.kind d = .lake → ¬ C.SameRegion d (oldCopy P h (P.flipPoint c)).1 :=
    fun {d} hd e => by
      have := (C.kind_eq_of_sameRegion e).trans hd
      rw [show (oldCopy P h (P.flipPoint c)).1 = x from hr, h.glued] at this
      exact absurd this (by decide)
  exact ((band_arc_of_not_sameRegion hb₂ hkY (hk h.kind_seam)).trans
    (band_arc_of_not_sameRegion hb₁ hkq (hk h.lake₀))).trans (besideArc_innerPoint _ _)

open Classical in
/-- **The bands at a seam exist.** -/
theorem exists_isSeamBanded (h : C.IsShoreCorner x) {s : Point P.count → Bool}
    (hs : P.IsCoorientation s) (hn : ¬ C.IsNull (P.signedCount s)) {c t : Point P.count}
    (hc1 : c.1 = C.flip x) (hc0 : c.2.1 = 0) (ht1 : t.1 = C.rot (C.next x)) (ht0 : t.2.1 = 0)
    (harcc : P.arc c = P.flipPoint t) :
    ∃ W σ ι q u n, P.IsSeamBanded h c t W σ ι q u n := by
  have hC := h.good
  have hsep := hC.separateCaps
  have hreg := hC.regular
  have hv := h.kind_seam
  have hcyc₁ : ∀ {d}, C.rot.SameCycle (C.next x) d → C.vertexSetoid (C.rot (C.next x)) d :=
    fun hd => h.vertexSetoid_iff.2 (Or.inl hd)
  have hva : C.vertexSetoid (C.rot (C.next x)) (C.flip x) :=
    hcyc₁ (sameCycle_rot_iff.2 (Or.inr (Or.inr (rot_rot_next x).symm)))
  have hvT : C.vertexSetoid (C.rot (C.next x)) (C.rot (C.next x)) := Setoid.refl' _ _
  have hvn : C.vertexSetoid (C.rot (C.next x)) (C.next x) := hcyc₁ (Perm.SameCycle.refl _ _)
  have hlow : ∀ {e}, C.vertexSetoid (C.rot (C.next x)) e →
      vertexLow (C.rot (C.next x)) e = 1 := fun he => if_pos he
  have hO := isOuter_disc h
  let vA : Point h.disc.count := vertexPoint hsep hreg hv hva
  let vT : Point h.disc.count := vertexPoint hsep hreg hv hvT
  let vN : Point h.disc.count := vertexPoint hsep hreg hv hvn
  have hAT := arc_discPoint h hva hvT
  have hio := oldCopy_ne (P := P) h
  have hLL : ¬ C.SameRegion (C.flip x) (C.rot (C.next x)) := fun e =>
    h.not_sameRegion (e.trans (sameRegion_seam_next x).1.symm)
  have hfl : C.SameRegion (C.flip x) (C.flip (C.rot (C.next x))) :=
    (sameRegion_seam_next x).2.symm
  have hq0 : (outerPoint (P := P) hO vA).2.1 = 0 :=
    if_pos (show 0 < vertexLow _ (C.flip x) by rw [hlow hva]; omega)
  have hu0 : (outerPoint (P := P) hO vT).2.1 = 0 :=
    if_pos (show 0 < vertexLow _ (C.rot (C.next x)) by rw [hlow hvT]; omega)
  have hc'1 : (innerPoint hO c).2.1 = 1 := by
    show vertexLow _ c.1 + c.2.1 = 1
    rw [hc0, congrArg (vertexLow _) hc1, hlow hva]
  have ht'1 : (innerPoint hO t).2.1 = 1 := by
    show vertexLow _ t.1 + t.2.1 = 1
    rw [ht0, congrArg (vertexLow _) ht1, hlow hvT]
  have hkq : C.kind (outerPoint (P := P) hO vA).1 ≠ .glued := by
    show C.kind (C.flip x) ≠ _
    rw [h.lake₀]; decide
  have hb₁ : (beside hO P).IsBandable (outerPoint hO vA) (innerPoint hO c) :=
    (beside hO P).isBandable_of_succ hc1.symm (by rw [hq0, hc'1]) (by
      rw [show (beside hO P).arc (outerPoint hO vA) = _ from besideArc_outerPoint hO vA]
      exact fun e => hio _ _ e.symm)
  obtain ⟨σ, hσ, hσn, hσc⟩ := exists_sign h vA (s c)
  have hsign₁ : besideSign hO s σ (outerPoint hO vA) ≠ besideSign hO s σ (innerPoint hO c) := by
    rw [(besideSign_apply hO s σ).2 vA, (besideSign_apply hO s σ).1 c]
    exact hσc
  have hapart := not_flagSetoid_beside (P := P) hO c vA
  have hcost₁ := cost_band_le_of_not_connected hb₁ hkq hapart
  have hs₁ := isCoorientation_band (isCoorientation_beside hO hs hσ) hb₁ hsign₁
  obtain ⟨v₁, -, v₃, -, -⟩ := band_arc_apply hb₁ hkq
  have hfY : (band hb₁).arc (outerPoint hO (h.disc.flipPoint vT)) =
      innerPoint hO (P.flipPoint t) := by
    rw [show (beside hO P).arc (outerPoint hO vA) = _ from besideArc_outerPoint hO vA,
      show (beside hO P).arc (innerPoint hO c) = _ from besideArc_innerPoint hO c, hAT, harcc]
      at v₃
    exact v₃
  have hYarc : (band hb₁).arc (outerPoint hO vT) = outerPoint hO (h.disc.arc vT) :=
    (band_arc_of_not_sameRegion hb₁ hkq (x := outerPoint hO vT) hLL).trans
      (besideArc_outerPoint hO vT)
  have hkY : C.kind (outerPoint (P := P) hO vT).1 ≠ .glued := by
    show C.kind (C.rot (C.next x)) ≠ _
    rw [hv]; decide
  have hb₂ : (band hb₁).IsBandable (outerPoint hO vT) (innerPoint hO t) :=
    (band hb₁).isBandable_of_succ ht1.symm (by rw [hu0, ht'1])
      (by rw [hYarc]; exact fun e => hio _ _ e.symm)
  have hflY : (band hb₁).flipPoint (outerPoint hO vT) = outerPoint hO (h.disc.flipPoint vT) :=
    (flipPoint_beside hO).2 vT
  have hflt : (band hb₁).flipPoint (innerPoint hO t) = innerPoint hO (P.flipPoint t) :=
    (flipPoint_beside hO).1 t
  have hsame₂ : (band hb₁).SameCurve (outerPoint hO vT) (innerPoint hO t) := by
    have e₁ := (band hb₁).sameCurve_flipPoint (outerPoint hO vT)
    have e₂ := (band hb₁).sameCurve_arc (outerPoint hO (h.disc.flipPoint vT))
    have e₃ := (band hb₁).sameCurve_flipPoint (innerPoint hO t)
    rw [hflY] at e₁
    rw [hflt] at e₃
    rw [hfY] at e₂
    exact e₁.trans (e₂.trans e₃.symm)
  have hsign₂ := sign_ne_of_sameCurve hC.spherical hs₁ (p := outerPoint hO vT)
    (q := innerPoint hO t) ht1.symm (by rw [hu0, ht'1]) hsame₂
  have hcost₂ := cost_band_le_of_sameCurve hs₁ hb₂ hsame₂ hsign₂
  have hWout : ∀ z : Point (P.count + h.disc.count), ¬ C.SameRegion (C.rot (C.next x)) z.1 →
      (band hb₂).arc z = (band hb₁).arc z := fun z hz => band_arc_of_not_sameRegion hb₂ hkY hz
  have hfstA : (outerPoint (P := P) hO (h.disc.flipPoint vT)).1 = C.flip (C.rot (C.next x)) :=
    fst_flipPoint h.disc vT
  refine ⟨band hb₂, besideSign hO s σ, innerPoint hO, outerPoint hO vA, outerPoint hO vT,
    outerPoint hO vN, fun e => rfl, isCoorientation_band hs₁ hb₂ hsign₂, fun e => hn ?_, ?_,
    fun p p' e => Sum.inl.inj ((besideEquiv hO).injective (a₁ := Sum.inl p) (a₂ := Sum.inl p') e),
    fun p => rfl, (flipPoint_beside hO).1, (gluePoint_beside hO).1, fun p => hio p _,
    fun p => hio p _, fun p => hio p _, rfl, ⟨rfl, hq0, hc'1⟩, rfl,
    (hWout (outerPoint hO vA) fun e => hLL e.symm).trans v₁, (arc_band_of_lake hb₂ hkY).1,
    ?_, ?_, ?_, ?_⟩
  · have e' : C.IsNull (P.signedCount s + h.disc.signedCount σ) :=
      signedCount_beside hO s σ ▸ e
    simpa using e'.sub hσn
  · have e₁ : (beside hO P).cost = P.cost + h.disc.cost := cost_beside hO
    change (band hb₁).cost ≤ (beside hO P).cost at hcost₁
    omega
  · show (band hb₂).arc ((band hb₁).flipPoint (outerPoint hO vT)) = _
    rw [hflY]
    refine (hWout _ fun e => hLL ?_).trans hfY
    exact (hfstA.symm ▸ hfl : C.SameRegion (C.flip x) _).trans e.symm
  · exact ⟨_, arc_band_rim h hc1 hb₁ hkq hb₂ hkY⟩
  · exact exists_newCurves h (c := c) (t := t) hva hvT hvn
      (h.vertexSetoid_iff.2 (Or.inr (Perm.SameCycle.refl _ _))) hb₁ hkq hb₂ hkY
  · exact fun w => sameCurve_seamBands h hvT hva hvn ht1 hb₁ hkq hb₂ hkY hfY hYarc

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
