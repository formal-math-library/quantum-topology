/-
Faces of the flow of a labelling as band discs.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Gaps.Sheets
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.Flow

/-!
# Faces of the flow of a labelling as band discs

The flow of a labelling cuts a two-sided surface into faces. A face that is a disc with no
negative value, at most one arc in the lakes and at most one mark inside it has a strip above
each frontier side. The sheet above its rim is apart from it when each component of inward gaps
has Euler characteristic at least one, at most one in the lakes, and a gap without strip: the two
sheets at such a component are then told apart, and the gaps without strip of one sheet that lie
in a face are all or none. So such a face is a band disc.

## Main definitions

* `PatternedComplex.Pattern.labelCut`, `InLabelFace`, `IsLabelFace`: the cut surface and faces.
* `PatternedComplex.Pattern.HasGapDiscs`: the hypothesis on the components of inward gaps.

## Main results

* `PatternedComplex.Pattern.IsLabelling.eq_of_upperGap_eq_of_face`: the sheet above is apart.
* `PatternedComplex.Pattern.IsLabelling.isBandDisc`: a positive face is a band disc.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} (P : C.Pattern) (s ℓ : Point P.count → Bool)

/-- The change of the polygon off the support of the flow. -/
abbrev labelCut : Perm (Point P.count) :=
  cutPerm P.gluePoint P.gluePoint_gluePoint (P.labelFlow s ℓ)

/-- The point is in the face of the first. -/
abbrev InLabelFace (p₀ p : Point P.count) : Prop :=
  flagSetoid P.arc P.flipPoint (P.labelCut s ℓ) p₀ p

/-- The face of a point is a signed face of the flow, marks being the marked lake darts. -/
abbrev IsLabelFace (p₀ : Point P.count) : Prop :=
  IsSignedFace P.arc P.flipPoint P.gluePoint P.gluePoint_gluePoint (P.labelFlow s ℓ)
    (fun p => C.mark p.1 = true) p₀

/-- Every component of inward gaps has Euler characteristic at least one, at most one in the
lakes, and a gap without strip. -/
def HasGapDiscs : Prop :=
  ∀ x₀ (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀),
    1 ≤ gapEuler hs hx₀ ∧ lakeSegmentCount hs hx₀ ≤ lakeStripCount hs hx₀ + 1 ∧
      ∃ x : P.InwardGaps s x₀, ¬ P.IsStrip x.1

variable {P s ℓ} {p₀ p : Point P.count}

/-- The point is glued to one of a glued region just when it is moved. -/
theorem gluePoint_ne_iff : P.gluePoint p ≠ p ↔ C.kind p.1 = .glued := by
  refine ⟨fun h => by_contra fun hk => h (P.gluePoint_eq_self hk), fun hk e => ?_⟩
  exact (C.glue_ne_iff p.1).2 hk ((P.fst_gluePoint p).symm.trans (congrArg Sigma.fst e))

/-- Seen from the other side of a side the flow is negated. -/
theorem IsLabelling.labelFlow_gluePoint (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    (hs : P.IsCoorientation s) (hk : C.kind p.1 = .glued) :
    P.labelFlow s ℓ (P.gluePoint p) = -P.labelFlow s ℓ p := by
  have hne := gluePoint_ne_iff.2 hk
  have h₁ := (h.isFlowOn hA hs).jump p hne
  have h₂ := (h.isFlowOn hA hs).jump (P.gluePoint p)
    (by rw [P.gluePoint_gluePoint]; exact hne.symm)
  rw [P.gluePoint_gluePoint] at h₂
  omega

/-- Off the support the cut is the gluing, on it nothing moves. -/
theorem IsLabelling.labelCut_apply (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    (hs : P.IsCoorientation s) (p : Point P.count) :
    P.labelCut s ℓ p = if P.labelFlow s ℓ p = 0 then P.gluePoint p else p := by
  rw [labelCut, cutPerm_apply]
  by_cases hk : C.kind p.1 = .glued
  · simp [h.labelFlow_gluePoint hA hs hk]
  · simp [P.gluePoint_eq_self hk]

/-- A face follows the arcs. -/
theorem inLabelFace_arc : P.InLabelFace s ℓ p₀ (P.arc p) ↔ P.InLabelFace s ℓ p₀ p :=
  FlagMove.apply_mem_class_iff (flagSetoid_apply₀ P.arc P.flipPoint (P.labelCut s ℓ)) p₀ p

/-- A face follows the flips. -/
theorem inLabelFace_flipPoint :
    P.InLabelFace s ℓ p₀ (P.flipPoint p) ↔ P.InLabelFace s ℓ p₀ p :=
  FlagMove.apply_mem_class_iff (flagSetoid_apply₁ P.arc P.flipPoint (P.labelCut s ℓ)) p₀ p

/-- A face follows the gluing off the support. -/
theorem IsLabelling.inLabelFace_gluePoint (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    (hs : P.IsCoorientation s) (hp : P.labelFlow s ℓ p = 0) :
    P.InLabelFace s ℓ p₀ (P.gluePoint p) ↔ P.InLabelFace s ℓ p₀ p := by
  have e : P.labelCut s ℓ p = P.gluePoint p := by rw [h.labelCut_apply hA hs, if_pos hp]
  rw [← e]
  exact FlagMove.apply_mem_class_iff (flagSetoid_apply₂ P.arc P.flipPoint (P.labelCut s ℓ)) p₀ p

/-- In a face without negative values the other side of a point is in it just off the support. -/
theorem IsLabelling.inLabelFace_gluePoint_iff (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    (hs : P.IsCoorientation s)
    (hpos : ∀ q, P.InLabelFace s ℓ p₀ q → 0 ≤ P.labelFlow s ℓ q)
    (hp : P.InLabelFace s ℓ p₀ p) :
    P.InLabelFace s ℓ p₀ (P.gluePoint p) ↔ P.labelFlow s ℓ p = 0 := by
  refine ⟨fun hg => by_contra fun hne => ?_, fun h0 => (h.inLabelFace_gluePoint hA hs h0).2 hp⟩
  have hk : C.kind p.1 = .glued := by_contra fun hk => hne (labelFlow_eq_zero hk)
  have h₁ := hpos _ hg
  have h₂ := hpos _ hp
  rw [h.labelFlow_gluePoint hA hs hk] at h₁
  omega

/-- What the three steps of the cut surface keep holds throughout a face. -/
theorem IsLabelling.forall_inLabelFace (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    (hs : P.IsCoorientation s) {Q : Point P.count → Prop}
    (harc : ∀ q, P.InLabelFace s ℓ p₀ q → Q q → Q (P.arc q))
    (hflip : ∀ q, P.InLabelFace s ℓ p₀ q → Q q → Q (P.flipPoint q))
    (hglue : ∀ q, P.InLabelFace s ℓ p₀ q → P.labelFlow s ℓ q = 0 → Q q → Q (P.gluePoint q))
    {a : Point P.count} (ha : P.InLabelFace s ℓ p₀ a) (hQ : Q a)
    (hp : P.InLabelFace s ℓ p₀ p) : Q p := by
  have hcut : ∀ q, P.InLabelFace s ℓ p₀ q → Q q → Q (P.labelCut s ℓ q) := fun q hq hQ => by
    rw [h.labelCut_apply hA hs]
    split
    next h0 => exact hglue q hq h0 hQ
    next => exact hQ
  let T : Setoid (Point P.count) := Setoid.ker fun q => P.InLabelFace s ℓ p₀ q ∧ Q q
  have step : ∀ r : Perm (Point P.count), (∀ q, r (r q) = q) →
      (∀ q, flagSetoid P.arc P.flipPoint (P.labelCut s ℓ) q (r q)) →
      (∀ q, P.InLabelFace s ℓ p₀ q → Q q → Q (r q)) → ∀ q, T q (r q) := by
    intro r hr hrel hQ q
    refine propext ⟨fun ⟨hq, hQq⟩ => ⟨Setoid.trans' _ hq (hrel q), hQ q hq hQq⟩,
      fun ⟨hq, hQq⟩ => ⟨Setoid.trans' _ hq (Setoid.symm' _ (hrel q)), ?_⟩⟩
    simpa only [hr] using hQ (r q) hq hQq
  have hle : flagSetoid P.arc P.flipPoint (P.labelCut s ℓ) ≤ T := flagSetoid_le
    (step P.arc P.arc_arc (flagSetoid_apply₀ _ _ _) harc)
    (step P.flipPoint P.flipPoint_flipPoint (flagSetoid_apply₁ _ _ _) hflip)
    (step (P.labelCut s ℓ) (cutPerm P.gluePoint P.gluePoint_gluePoint _).symm_apply_apply
      (flagSetoid_apply₂ _ _ _) hcut)
  have hap : flagSetoid P.arc P.flipPoint (P.labelCut s ℓ) a p :=
    Setoid.trans' _ (Setoid.symm' _ ha) hp
  exact (cast (hle hap) ⟨ha, hQ⟩ : _ ∧ _).2

/-- **The gaps without strip of a component are linked**: a property kept round edges, across
strips and across the gluing at gaps without strip holds at all of them or at none. -/
theorem iff_of_not_isStrip {x₀ : Place P.count} (hs : P.IsCoorientation s)
    (hx₀ : P.IsInwardGap s x₀) (hA : IsArcSystem P.arc) (hchi : 1 ≤ gapEuler hs hx₀)
    (hlake : lakeSegmentCount hs hx₀ ≤ lakeStripCount hs hx₀ + 1)
    (hfix : ∃ x : P.InwardGaps s x₀, ¬ P.IsStrip x.1) {Z : P.InwardGaps s x₀ → Prop}
    (hflip : ∀ z, Z (gapFlip hs hx₀ z) ↔ Z z) (hmate : ∀ z, Z (gapMate hs hx₀ z) ↔ Z z)
    (hglue : ∀ z, ¬ P.IsStrip z.1 → (Z (gapGlue hs hx₀ z) ↔ Z z))
    {z₁ z₂ : P.InwardGaps s x₀} (h₁ : ¬ P.IsStrip z₁.1) (h₂ : ¬ P.IsStrip z₂.1) :
    Z z₁ ↔ Z z₂ := by
  classical
  obtain ⟨σ, hσf, hσm, hσg⟩ := exists_sheet hs hx₀ hA hchi hlake hfix
  let Y₀ : P.InwardGaps s x₀ → ℤ := fun z => if Z z then (if σ z then 1 else -1) else 0
  have hY₀m : ∀ z, P.IsStrip z.1 → Y₀ (gapMate hs hx₀ z) = -Y₀ z := fun z hst => by
    simp only [Y₀, hmate, hσm z hst]
    cases σ z <;> by_cases hh : Z z <;> simp [hh]
  obtain ⟨Y, e₁, e₂, e₃⟩ := exists_agreeing hs hx₀ hA hchi hlake hfix (fun _ => 0) Y₀
    (fun z => by
      simp only [Y₀, hflip, hσf]
      cases σ z <;> by_cases hh : Z z <;> simp [hh]) (fun _ => rfl) (fun z hk => by
    by_cases hst : P.IsStrip z.1
    · have hst' : P.IsStrip (gapGlue hs hx₀ z).1 := coe_gapGlue hs hx₀ hk ▸ hst.glueGap hk
      rw [hY₀m z hst, ← gapMate_gapGlue, hY₀m _ hst']
      ring
    · rw [gapMate_of_not hs hx₀ hst]
      simp only [Y₀, hglue z hst, hσg z hk]
      cases σ z <;> by_cases hh : Z z <;> simp [hh])
  let g : P.InwardGaps s x₀ → ℤ := fun z => if σ z then Y z else -Y z
  have hconst := Gaps.forall_of_connected (flagSetoid_gaps hs hx₀) (P := fun z => g z = g z₁)
    (fun z => by
      have := e₁ z
      simp only [g, hσf]
      cases σ z <;> simp <;> omega)
    (fun z => by
      by_cases hst : P.IsStrip z.1
      · have := e₂ z
        rw [hY₀m z hst] at this
        simp only [g, hσm z hst]
        cases σ z <;> simp <;> omega
      · rw [gapMate_of_not hs hx₀ hst])
    (fun z => by
      by_cases hk : C.kind z.1.1 = .glued
      · have := e₃ z hk
        simp only [g, hσg z hk]
        cases σ z <;> simp <;> omega
      · rw [gapGlue_of_not hs hx₀ hk]) (x₀ := z₁) rfl z₂
  have v₁ := e₂ z₁
  have v₂ := e₂ z₂
  rw [gapMate_of_not hs hx₀ h₁] at v₁
  rw [gapMate_of_not hs hx₀ h₂] at v₂
  simp only [Y₀] at v₁ v₂
  simp only [g] at hconst
  by_cases hh₁ : Z z₁ <;> by_cases hh₂ : Z z₂
  · exact iff_of_true hh₁ hh₂
  · revert hconst v₁ v₂
    simp only [if_pos hh₁, if_neg hh₂]
    cases σ z₁ <;> cases σ z₂ <;> simp <;> omega
  · revert hconst v₁ v₂
    simp only [if_neg hh₁, if_pos hh₂]
    cases σ z₁ <;> cases σ z₂ <;> simp <;> omega
  · exact iff_of_false hh₁ hh₂

section Sheet

variable {x₀ : Place P.count}

/-- The point is on the sheet `b` at its gap in the component. -/
private def OnSheet (σ : P.InwardGaps s x₀ → Bool) (b : Bool) (a : Point P.count) : Prop :=
  ∃ z : P.InwardGaps s x₀, z.1 = P.upperGap s a ∧ (σ z ^^ s a) = b

variable {σ : P.InwardGaps s x₀ → Bool} {b : Bool} {u v : Point P.count}

/-- Two points at one gap on one sheet are one point. -/
private theorem OnSheet.eq (hu : OnSheet σ b u) (hv : OnSheet σ b v)
    (e : P.upperGap s u = P.upperGap s v) : u = v := by
  obtain ⟨z, hz, hb⟩ := hu
  obtain ⟨w, hw, hb'⟩ := hv
  obtain rfl : z = w := Subtype.ext (hz.trans (e.trans hw.symm))
  refine eq_of_upperGap e ?_
  revert hb hb'
  cases σ z <;> cases s u <;> cases s v <;> cases b <;> simp

/-- A point at one gap with a point on the sheet, on the other side, is on the other sheet. -/
private theorem OnSheet.eq_not (hu : OnSheet σ true u) (hv : OnSheet σ false v)
    (e : P.upperGap s u = P.upperGap s v) : s v = !s u := by
  obtain ⟨z₁, hz₁, hb₁⟩ := hu
  obtain ⟨z₂, hz₂, hb₂⟩ := hv
  obtain rfl : z₁ = z₂ := Subtype.ext (hz₁.trans (e.trans hz₂.symm))
  revert hb₁ hb₂
  cases σ z₁ <;> cases s u <;> cases s v <;> simp

/-- A flip keeps the sheet. -/
private theorem OnSheet.flip (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀)
    (hσ : ∀ x, σ (gapFlip hs hx₀ x) = !σ x) (hu : OnSheet σ b u) :
    OnSheet σ b (P.flipPoint u) := by
  obtain ⟨z, hz, hb⟩ := hu
  refine ⟨gapFlip hs hx₀ z, ?_, ?_⟩
  · rw [coe_gapFlip, upperGap_flipPoint hs, hz]
  · rw [hσ, hs.flip, ← hb]
    cases σ z <;> cases s u <;> rfl

/-- The gluing keeps the sheet. -/
private theorem OnSheet.glue (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀)
    (hσ : ∀ x, C.kind x.1.1 = .glued → σ (gapGlue hs hx₀ x) = !σ x) (hu : OnSheet σ b u) :
    OnSheet σ b (P.gluePoint u) := by
  obtain ⟨z, hz, hb⟩ := hu
  by_cases hk : C.kind u.1 = .glued
  · have hkz : C.kind z.1.1 = .glued := by rw [hz, fst_upperGap, hk]
    refine ⟨gapGlue hs hx₀ z, ?_, ?_⟩
    · rw [coe_gapGlue hs hx₀ hkz, upperGap_gluePoint hs hk, hz]
    · rw [hσ z hkz, hs.glue u hk, ← hb]
      cases σ z <;> cases s u <;> rfl
  · rw [P.gluePoint_eq_self hk]
    exact ⟨z, hz, hb⟩

/-- An arc at a strip keeps the sheet. -/
private theorem OnSheet.arc (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀)
    (hσ : ∀ x, P.IsStrip x.1 → σ (gapMate hs hx₀ x) = !σ x) (hu : OnSheet σ b u)
    (hst : P.IsStrip (P.upperGap s u)) : OnSheet σ b (P.arc u) := by
  obtain ⟨z, hz, hb⟩ := hu
  have hstz : P.IsStrip z.1 := hz ▸ hst
  refine ⟨gapMate hs hx₀ z, ?_, ?_⟩
  · rw [coe_gapMate hs hx₀ hstz, upperGap_arc hs hst, hz]
  · rw [hσ z hstz, hs.arc, ← hb]
    cases σ z <;> cases s u <;> rfl

variable (ℓ p₀) in
/-- The point of the sheet at the gap is in the face. -/
private def SheetMeets (σ : P.InwardGaps s x₀ → Bool) (b : Bool) (z : P.InwardGaps s x₀) : Prop :=
  ∃ u, P.InLabelFace s ℓ p₀ u ∧ OnSheet σ b u ∧ P.upperGap s u = z.1

/-- Flips keep the gaps where a sheet is in the face. -/
private theorem sheetMeets_flip_iff (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀)
    (hσ : ∀ x, σ (gapFlip hs hx₀ x) = !σ x) (z : P.InwardGaps s x₀) :
    SheetMeets ℓ p₀ σ b (gapFlip hs hx₀ z) ↔ SheetMeets ℓ p₀ σ b z := by
  have : ∀ z, SheetMeets ℓ p₀ σ b z → SheetMeets ℓ p₀ σ b (gapFlip hs hx₀ z) :=
    fun z ⟨u, hu, hb, e⟩ => ⟨P.flipPoint u, inLabelFace_flipPoint.2 hu, hb.flip hs hx₀ hσ,
      by rw [coe_gapFlip, upperGap_flipPoint hs, e]⟩
  exact ⟨fun e => (gapFlip hs hx₀).symm_apply_apply z ▸ this _ e, this z⟩

/-- Strips keep the gaps where a sheet is in the face. -/
private theorem sheetMeets_mate_iff (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀)
    (hσ : ∀ x, P.IsStrip x.1 → σ (gapMate hs hx₀ x) = !σ x) (z : P.InwardGaps s x₀) :
    SheetMeets ℓ p₀ σ b (gapMate hs hx₀ z) ↔ SheetMeets ℓ p₀ σ b z := by
  have : ∀ z, SheetMeets ℓ p₀ σ b z → SheetMeets ℓ p₀ σ b (gapMate hs hx₀ z) := by
    rintro z ⟨u, hu, hb, e⟩
    by_cases hst : P.IsStrip z.1
    · exact ⟨P.arc u, inLabelFace_arc.2 hu, hb.arc hs hx₀ hσ (e ▸ hst),
        by rw [coe_gapMate hs hx₀ hst, upperGap_arc hs (e ▸ hst), e]⟩
    · rw [gapMate_of_not hs hx₀ hst]
      exact ⟨u, hu, hb, e⟩
  exact ⟨fun e => (gapMate hs hx₀).symm_apply_apply z ▸ this _ e, this z⟩

end Sheet

/-- Facing points on opposite sides, both without negative flow, have no flow. -/
private theorem labelFlow_eq_zero_of_facing {u v : Point P.count}
    (hu : 0 ≤ P.labelFlow s ℓ u) (hv : 0 ≤ P.labelFlow s ℓ v)
    (e : P.upperGap s u = P.upperGap s v) (es : s v = !s u) : P.labelFlow s ℓ u = 0 := by
  have hd : u.1 = v.1 := by rw [← fst_upperGap (s := s) u, e, fst_upperGap]
  simp only [labelFlow, e, hd, es, sideSign_not] at hu hv ⊢
  split_ifs at hu hv ⊢
  · linarith
  · rfl

/-- **The sheet above a face is apart from it**: of two facing points one cannot be on the rim
and the other in the face, when the face has no negative value. -/
theorem IsLabelling.eq_of_upperGap_eq_of_face (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    (hs : P.IsCoorientation s) (hK : P.HasGapDiscs s)
    (hpos : ∀ q, P.InLabelFace s ℓ p₀ q → 0 ≤ P.labelFlow s ℓ q) {p q : Point P.count}
    (hp : P.IsRim (P.InLabelFace s ℓ p₀) p) (hq : P.InLabelFace s ℓ p₀ q)
    (he : P.upperGap s p = P.upperGap s q) : q = p := by
  by_contra hne
  have hx₀ : P.IsInwardGap s (P.upperGap s p) :=
    by_contra fun hx => hne (eq_of_upperGap_eq hx he)
  obtain ⟨hchi, hlake, hfix⟩ := hK _ hs hx₀
  obtain ⟨σ, hσf, hσm, hσg⟩ := exists_sheet hs hx₀ hA hchi hlake hfix
  -- a point with its gap in the component, on one of the two sheets
  let On : Bool → Point P.count → Prop := OnSheet σ
  let z₀ : P.InwardGaps s (P.upperGap s p) := ⟨_, Setoid.refl' _ _⟩
  have onFlip : ∀ b u, On b u → On b (P.flipPoint u) := fun _ _ hu => hu.flip hs hx₀ hσf
  have onGlue : ∀ b u, On b u → On b (P.gluePoint u) := fun _ _ hu => hu.glue hs hx₀ hσg
  have onArc : ∀ b u, On b u → P.IsStrip (P.upperGap s u) → On b (P.arc u) :=
    fun _ _ hu => hu.arc hs hx₀ hσm
  have invGlue : ∀ z, gapGlue hs hx₀ (gapGlue hs hx₀ z) = z := fun z =>
    (gapGlue hs hx₀).symm_apply_apply z
  -- the gaps whose point on one sheet is in the face
  let Z : Bool → P.InwardGaps s (P.upperGap s p) → Prop := SheetMeets ℓ p₀ σ
  have zFlip : ∀ b z, Z b (gapFlip hs hx₀ z) ↔ Z b z := fun _ => sheetMeets_flip_iff hs hx₀ hσf
  have zMate : ∀ b z, Z b (gapMate hs hx₀ z) ↔ Z b z := fun _ => sheetMeets_mate_iff hs hx₀ hσm
  have zGlue : ∀ b z, (∀ u, P.InLabelFace s ℓ p₀ u → P.upperGap s u = z.1 →
      P.labelFlow s ℓ u = 0) → Z b z → Z b (gapGlue hs hx₀ z) := by
    rintro b z hzero ⟨u, hu, hb, e⟩
    by_cases hk : C.kind u.1 = .glued
    · refine ⟨P.gluePoint u, (h.inLabelFace_gluePoint hA hs (hzero u hu e)).2 hu, onGlue b u hb, ?_⟩
      rw [coe_gapGlue hs hx₀ (by rw [← e, fst_upperGap, hk]), upperGap_gluePoint hs hk, e]
    · rw [gapGlue_of_not hs hx₀ (by rwa [← e, fst_upperGap])]
      exact ⟨u, hu, hb, e⟩
  have zGlue' : ∀ b z, ¬ P.IsStrip z.1 → Z b z → Z b (gapGlue hs hx₀ z) := fun b z hst =>
    zGlue b z fun u _ e => by_contra fun hne => hst (e ▸ h.isStrip_of_labelFlow_ne hA hne)
  -- all gaps without strip or none
  have zGlue'' : ∀ b z, ¬ P.IsStrip z.1 → (Z b (gapGlue hs hx₀ z) ↔ Z b z) := by
    refine fun b z hst => ⟨fun e => ?_, zGlue' b z hst⟩
    by_cases hk : C.kind z.1.1 = .glued
    · have hst' : ¬ P.IsStrip (gapGlue hs hx₀ z).1 := fun hh => hst <| by
        rw [coe_gapGlue hs hx₀ hk] at hh
        exact P.glueGap_glueGap z.1 ▸ hh.glueGap ((C.kind_glue _).trans hk)
      simpa only [invGlue] using zGlue' b _ hst' e
    · rwa [gapGlue_of_not hs hx₀ hk] at e
  -- the face meets both sheets
  obtain ⟨⟨a, hpa, ha⟩, c, hpc, hc⟩ := hp
  have onClass : ∀ u, circleSetoid P.flipPoint P.gluePoint p u → On (σ z₀ ^^ s p) u := by
    intro u hu
    let T : Setoid (Point P.count) := Setoid.ker (On (σ z₀ ^^ s p))
    have hle : circleSetoid P.flipPoint P.gluePoint ≤ T := circleSetoid_le
      (fun v => propext ⟨onFlip _ v, fun hv => by
        simpa only [P.flipPoint_flipPoint] using onFlip _ _ hv⟩)
      (fun v => propext ⟨onGlue _ v, fun hv => by
        simpa only [P.gluePoint_gluePoint] using onGlue _ _ hv⟩)
    exact cast (hle hu) ⟨z₀, rfl, rfl⟩
  have hqp : s q = !s p := by
    have := fun e => hne (eq_of_upperGap he.symm e)
    cases hsq : s q <;> cases hsp : s p <;> simp_all
  have hmeet : ∀ b, ∃ u, P.InLabelFace s ℓ p₀ u ∧ On b u := by
    intro b
    by_cases hb : b = (σ z₀ ^^ s p)
    · exact ⟨a, ha, hb ▸ onClass a hpa⟩
    · refine ⟨q, hq, z₀, he, ?_⟩
      rw [hqp]
      revert hb
      cases b <;> cases σ z₀ <;> cases s p <;> simp
  have hrim : ∀ b z, ¬ P.IsStrip z.1 → Z b z := by
    intro b z hz
    suffices ∃ z', ¬ P.IsStrip z'.1 ∧ Z b z' from
      let ⟨z', h₁, h₂⟩ := this
      (iff_of_not_isStrip hs hx₀ hA hchi hlake hfix (zFlip b) (zMate b) (zGlue'' b) h₁ hz).1 h₂
    by_contra hno
    push Not at hno
    obtain ⟨u, hu, hbu⟩ := hmeet b
    obtain ⟨v, hv, hbv⟩ := hmeet (!b)
    have hin : On b v := h.forall_inLabelFace hA hs (Q := On b)
      (fun w hw hb => by
        obtain ⟨z', hz', -⟩ := id hb
        exact onArc b w hb (hz' ▸ by_contra fun hst => hno z' hst ⟨w, hw, hb, hz'.symm⟩))
      (fun w _ => onFlip b w) (fun w _ _ => onGlue b w) hu hbu hv
    obtain ⟨z₁, hz₁, hb₁⟩ := hin
    obtain ⟨z₂, hz₂, hb₂⟩ := hbv
    obtain rfl : z₁ = z₂ := Subtype.ext (hz₁.trans hz₂.symm)
    rw [hb₁] at hb₂
    cases b <;> simp at hb₂
  -- so every gap of the component has both points in the face
  have hall : ∀ z, ∀ b, Z b z := by
    obtain ⟨zf, hzf⟩ := hfix
    have gl : ∀ z, (∀ b, Z b z) → ∀ b, Z b (gapGlue hs hx₀ z) := by
      intro z hz b
      obtain ⟨u, hu, hbu, eu⟩ := hz true
      obtain ⟨v, hv, hbv, ev⟩ := hz false
      refine zGlue b z (fun w hw ew => ?_) (hz b)
      have hsuv : s v = !s u := hbu.eq_not hbv (eu.trans ev.symm)
      by_cases hwu : s w = s u
      · rw [eq_of_upperGap (ew.trans eu.symm) hwu]
        exact labelFlow_eq_zero_of_facing (hpos u hu) (hpos v hv) (eu.trans ev.symm) hsuv
      · rw [eq_of_upperGap (ew.trans ev.symm) (by
          rw [hsuv]; revert hwu; cases s w <;> cases s u <;> simp)]
        exact labelFlow_eq_zero_of_facing (hpos v hv) (hpos u hu) (ev.trans eu.symm)
          (by rw [hsuv, Bool.not_not])
    intro z
    refine Gaps.forall_of_connected (flagSetoid_gaps hs hx₀) (P := fun z => ∀ b, Z b z)
      (fun z => forall_congr' fun b => zFlip b z) (fun z => forall_congr' fun b => zMate b z)
      (fun z => ⟨fun hz => ?_, gl z⟩) (fun b => hrim b zf hzf) z
    simpa only [invGlue] using gl _ hz
  obtain ⟨z, hz, hb⟩ := onClass c hpc
  obtain ⟨u, hu, hbu, eu⟩ := hall z (σ z₀ ^^ s p)
  exact hc (hbu.eq ⟨z, hz, hb⟩ (eu.trans hz) ▸ hu)

/-- A circle of the cut surface without flow is a circle of the surface. -/
private theorem IsLabelling.circle_of_uncut (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    (hs : P.IsCoorientation s) {u v : Point P.count}
    (hu : ∀ x, circleSetoid P.flipPoint (P.labelCut s ℓ) u x → P.labelFlow s ℓ x = 0)
    (huv : circleSetoid P.flipPoint P.gluePoint u v) :
    circleSetoid P.flipPoint (P.labelCut s ℓ) u v := by
  let T : Setoid (Point P.count) :=
    Setoid.ker fun x => circleSetoid P.flipPoint (P.labelCut s ℓ) u x
  have hle : circleSetoid P.flipPoint P.gluePoint ≤ T := circleSetoid_le
    (fun x => propext ⟨fun e => Setoid.trans' _ e (circleSetoid_left _ _ x),
      fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left _ _ x))⟩)
    (fun x => propext ⟨fun e => ?_, fun e => ?_⟩)
  · exact cast (hle huv) (Setoid.refl' _ u)
  · have := circleSetoid_right P.flipPoint (P.labelCut s ℓ) x
    rw [h.labelCut_apply hA hs, if_pos (hu x e)] at this
    exact Setoid.trans' _ e this
  · have := circleSetoid_right P.flipPoint (P.labelCut s ℓ) (P.gluePoint x)
    rw [h.labelCut_apply hA hs, if_pos (hu _ e), P.gluePoint_gluePoint] at this
    exact Setoid.trans' _ e this

/-- **A face without negative values is a band disc.** -/
theorem IsLabelling.isBandDisc (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    (hs : P.IsCoorientation s) (hK : P.HasGapDiscs s) (hf : P.IsLabelFace s ℓ p₀)
    (hpos : ∀ q, P.InLabelFace s ℓ p₀ q → 0 ≤ P.labelFlow s ℓ q) :
    P.IsBandDisc s (P.InLabelFace s ℓ p₀) := by
  classical
  set A := P.InLabelFace s ℓ p₀ with hA'
  have hglue : ∀ q, A q → (A (P.gluePoint q) ↔ P.labelFlow s ℓ q = 0) := fun q hq =>
    h.inLabelFace_gluePoint_iff hA hs hpos hq
  have hcut : ∀ q, A q → P.labelCut s ℓ q = if A (P.gluePoint q) then P.gluePoint q else q := by
    intro q hq
    rw [h.labelCut_apply hA hs]
    simp only [hglue q hq]
  have hfixed : ∀ q : Point P.count, C.kind q.1 = .lake →
      P.gluePoint q = q ∧ P.labelFlow s ℓ q = 0 ∧ P.labelCut s ℓ q = q := fun q hq => by
    have hk : C.kind q.1 ≠ .glued := by rw [hq]; decide
    refine ⟨P.gluePoint_eq_self hk, labelFlow_eq_zero hk, ?_⟩
    rw [h.labelCut_apply hA hs, if_pos (labelFlow_eq_zero hk), P.gluePoint_eq_self hk]
  have hinA : ∀ u v, circleSetoid P.flipPoint (P.labelCut s ℓ) u v → A u → A v := fun u v huv hu =>
    Setoid.trans' _ hu ((circleSetoid_le (flagSetoid_apply₁ _ _ _) (flagSetoid_apply₂ _ _ _)) huv)
  have hclosed : ∀ u, (∀ x, circleSetoid P.flipPoint (P.labelCut s ℓ) u x →
      P.labelFlow s ℓ x = 0) → ∀ v, circleSetoid P.flipPoint P.gluePoint u v →
      circleSetoid P.flipPoint (P.labelCut s ℓ) u v := fun _ hu _ => h.circle_of_uncut hA hs hu
  have hr : ∀ x, P.labelCut s ℓ (P.labelCut s ℓ x) = x :=
    fun x => (cutPerm P.gluePoint P.gluePoint_gluePoint _).symm_apply_apply x
  refine ⟨fun q => inLabelFace_arc, fun q => inLabelFace_flipPoint, ?_, fun a b ha hb => ?_, ?_,
    fun q hq => ?_, fun a b ha hb e => h.eq_of_upperGap_eq_of_face hA hs hK hpos ha hb e, ?_⟩
  · obtain ⟨x, hx, hne⟩ := hf.exists_ne
    exact ⟨x, hx, fun hg => hne ((hglue x hx).1 hg)⟩
  · exact h.forall_inLabelFace hA hs (Q := Relation.EqvGen (P.IsPieceStep A) a)
      (fun u hu e => .trans _ _ _ e (.rel _ _ ⟨hu, inLabelFace_arc.2 hu, .inl rfl⟩))
      (fun u hu e => .trans _ _ _ e (.rel _ _ ⟨hu, inLabelFace_flipPoint.2 hu, .inr (.inl rfl)⟩))
      (fun u hu h0 e => .trans _ _ _ e (.rel _ _ ⟨hu, (hglue u hu).2 h0, .inr (.inr rfl)⟩))
      ha (.refl a) hb
  · rw [openEuler_eq_eulerChar (fun q => inLabelFace_arc) (fun q => inLabelFace_flipPoint)
      (FlagMove.componentPerm₀ P.arc P.flipPoint (P.labelCut s ℓ) p₀)
      (FlagMove.componentPerm₁ P.arc P.flipPoint (P.labelCut s ℓ) p₀)
      (FlagMove.componentPerm₂ P.arc P.flipPoint (P.labelCut s ℓ) p₀)
      (fun _ => rfl) (fun _ => rfl) fun q => hcut q.1 q.2]
    exact hf.eulerChar
  · exact h.isStrip_of_labelFlow_ne hA fun h0 => hq.2 ((hglue q hq.1).2 h0)
  · have hends : P.lakeEnds A ≤ 2 := by
      refine le_trans ?_ hf.ends
      have key : ∀ q : {q // A q ∧ C.kind q.1 = .lake ∧ P.IsRim A q},
          ∃ y, circleSetoid P.flipPoint (P.labelCut s ℓ) q.1 y ∧ P.labelFlow s ℓ y ≠ 0 := by
        rintro ⟨q, hq, -, hr'⟩
        refine by_contra fun hno => ?_
        simp only [not_exists, not_and, not_not] at hno
        obtain ⟨-, b, hb, hb'⟩ := hr'
        exact hb' (hinA q b (hclosed q hno b hb) hq)
      refine Nat.card_le_card_of_injective (fun q => ⟨Quotient.mk _ q.1,
        ⟨⟨q.1, rfl, (hfixed q.1 q.2.2.1).1, (hfixed q.1 q.2.2.1).2.1⟩,
          (key q).elim fun y hy => ⟨y, Quotient.sound (Setoid.symm' _ hy.1), hy.2⟩⟩,
        q.1, q.2.1, rfl⟩) fun q q' e => Subtype.ext ?_
      by_contra hne
      obtain ⟨y, hy, hy0⟩ := key q
      obtain ⟨z, -, huniq⟩ := existsUnique_other_fixed P.flipPoint_flipPoint P.flipPoint_ne hr
        (hfixed q.1 q.2.2.1).2.2
      have h₁ := huniq q'.1 ⟨fun e => hne e.symm, (hfixed q'.1 q'.2.2.1).2.2,
        Quotient.exact (congrArg Subtype.val e)⟩
      have h₂ := huniq y ⟨fun e => hy0 (e ▸ (hfixed q.1 q.2.2.1).2.1),
        by rw [h.labelCut_apply hA hs, if_neg hy0], hy⟩
      exact hy0 (h₂.trans h₁.symm ▸ (hfixed q'.1 q'.2.2.1).2.1)
    have hmarks : P.innerMarks A ≤ 1 := by
      let V := {v : Quotient (circleSetoid P.flipPoint (P.labelCut s ℓ)) //
        IsLakeMark P.flipPoint P.gluePoint _ (P.labelFlow s ℓ) (fun p => C.mark p.1 = true) v ∧
          ∃ x, A x ∧ Quotient.mk _ x = v}
      let T := {q // A q ∧ C.kind q.1 = .lake ∧ C.mark q.1 = true ∧ P.IsInner A q}
      have hcl : ∀ q : T, IsLakeMark P.flipPoint P.gluePoint _ (P.labelFlow s ℓ)
          (fun p => C.mark p.1 = true)
          (Quotient.mk (circleSetoid P.flipPoint (P.labelCut s ℓ)) q.1) :=
        fun ⟨q, hq, hl, hm, hi⟩ => ⟨⟨q, rfl, (hfixed q hl).1, (hfixed q hl).2.1, hm⟩, fun y hy => by
          have hy' : circleSetoid P.flipPoint (P.labelCut s ℓ) q y :=
            Setoid.symm' _ (Quotient.exact hy)
          have hle : circleSetoid P.flipPoint (P.labelCut s ℓ) ≤
              circleSetoid P.flipPoint P.gluePoint := circleSetoid_le
            (circleSetoid_left _ _) fun x => by
              rw [h.labelCut_apply hA hs]
              split
              · exact circleSetoid_right _ _ x
              · exact Setoid.refl' _ x
          exact (hglue y (hinA q y hy' hq)).1
            (hi _ (Setoid.trans' _ (hle hy') (circleSetoid_right _ _ y)))⟩
      let F : T → V := fun q => ⟨Quotient.mk _ q.1, hcl q, q.1, q.2.1, rfl⟩
      have hF : Nat.card T ≤ 2 * Nat.card V := by
        have : Fintype T := Fintype.ofFinite T
        have : Fintype V := Fintype.ofFinite V
        simp only [Nat.card_eq_fintype_card, ← Finset.card_univ]
        refine Finset.card_le_mul_card_image_of_maps_to (f := F) (fun _ _ => Finset.mem_univ _) 2
          fun v _ => ?_
        by_contra hlt
        obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := Finset.two_lt_card_iff.1 (not_le.1 hlt)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hd
        obtain ⟨z, -, huniq⟩ := existsUnique_other_fixed P.flipPoint_flipPoint P.flipPoint_ne hr
          (hfixed a.1 a.2.2.1).2.2
        have h₁ := huniq b.1 ⟨fun e => hab (Subtype.ext e.symm), (hfixed b.1 b.2.2.1).2.2,
          Quotient.exact (congrArg Subtype.val (ha.trans hb.symm))⟩
        have h₂ := huniq d.1 ⟨fun e => had (Subtype.ext e.symm), (hfixed d.1 d.2.2.1).2.2,
          Quotient.exact (congrArg Subtype.val (ha.trans hd.symm))⟩
        exact hbd (Subtype.ext (h₁.trans h₂.symm))
      have hV : Nat.card V ≤ 1 := hf.marks
      show Nat.card T / 2 ≤ 1
      omega
    omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
