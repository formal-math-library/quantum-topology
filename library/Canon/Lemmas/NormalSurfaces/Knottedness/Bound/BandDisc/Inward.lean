/-
Exchanging the layers at a band disc whose frontier gaps are inward.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Height
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Marks
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Inward
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Exchange

/-!
# A band disc under a facing sheet

When the sheets beyond all frontier sides of a band disc turn their upper sides to it, the heights
take two values: the sheet that faces the disc all along its rim is one higher, and it spreads as
far as the surface goes without passing a fold. Doubling that sheet and leaving out the disc, or
the other way round, is an exchange with folds of opposite signs at the frontier.

## Main definitions

* `PatternedComplex.Pattern.IsFrontierEnd`, `IsFolded`, `IsPaired`: points at the frontier.
* `PatternedComplex.Pattern.IsFacingSheet`: the sheet that faces the disc, and its extent.
* `PatternedComplex.Pattern.layerWeight`, `foldMate`: the exchange.

## Main results

* `PatternedComplex.Pattern.IsHeight.isFacingSheet`: the heights give the facing sheet.
* `PatternedComplex.Pattern.IsFacingSheet.isExchange`: the exchange.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)
  (A I u : Point P.count → Prop)

/-- A frontier side ends at the point, seen from one of its two regions. -/
def IsFrontierEnd (f : Point P.count) : Prop :=
  (A f ∧ ¬ I f) ∨ (A (P.gluePoint f) ∧ ¬ I (P.gluePoint f))

/-- The upper gap of the point is that of an end of a frontier side. -/
def IsFolded (p : Point P.count) : Prop :=
  ∃ f, P.upperGap s f = P.upperGap s p ∧ P.IsFrontierEnd A I f

/-- The upper gap of the point is that of a point of the rim. -/
def IsPaired (p : Point P.count) : Prop :=
  ∃ f, P.upperGap s f = P.upperGap s p ∧ P.IsCutRim A I f

/-- The sheet facing a band disc with inward frontier, followed as far as no fold is passed. -/
structure IsFacingSheet : Prop where
  /-- There is a band disc. -/
  disc : P.IsCutBandDisc s A I
  /-- The surface is two-sided. -/
  coorientation : P.IsCoorientation s
  /-- The gaps at the frontier are inward. -/
  inward : ∀ p, A p → ¬ I p → P.IsInwardGap s (P.upperGap s p)
  /-- The sheet consists of whole curves. -/
  arc : ∀ p, u (P.arc p) ↔ u p
  /-- It is seen alike from both sides of the edges. -/
  flip : ∀ p, u (P.flipPoint p) ↔ u p
  /-- It is not the disc. -/
  disjoint : ∀ p, A p → ¬ u p
  /-- It goes on across the sides, except where it faces frontier sides. -/
  glue : ∀ p, ¬ P.IsBesideFrontier s A I p (P.upperGap s p) → (u (P.gluePoint p) ↔ u p)
  /-- Of the two sheets at a pair it is the one that faces the disc, and only it is. -/
  facing : ∀ p q, P.IsPaired s A I p → q ≠ p → P.upperGap s q = P.upperGap s p → (u q ↔ A p)

open Classical in
/-- Two copies of the facing sheet, none of the disc, one of the rest. -/
noncomputable def layerWeight (p : Point P.count) : ℕ :=
  if u p then 2 else if A p then 0 else 1

open Classical in
/-- The sheet folded to a point at the frontier, in glued regions. -/
noncomputable def foldMate (p : Point P.count) : Point P.count :=
  if C.kind p.1 = .glued ∧ P.IsFolded s A I p then P.upperMate s p else p

variable {P s A I u}

/-- An end of a frontier side is on the rim. -/
theorem IsFrontierEnd.isCutRim {f : Point P.count} (hf : P.IsFrontierEnd A I f) :
    P.IsCutRim A I f := by
  rcases hf with h | h
  · exact ⟨f, Setoid.refl' _ f, h⟩
  · exact ⟨P.gluePoint f, circleSetoid_right _ _ f, h⟩

/-- Seen from the other region it is one too. -/
theorem isFrontierEnd_gluePoint (f : Point P.count) :
    P.IsFrontierEnd A I (P.gluePoint f) ↔ P.IsFrontierEnd A I f := by
  rw [IsFrontierEnd, P.gluePoint_gluePoint]
  exact or_comm

/-- A fold is at a pair. -/
theorem IsFolded.isPaired {p : Point P.count} (h : P.IsFolded s A I p) : P.IsPaired s A I p :=
  let ⟨f, hf, hf'⟩ := h
  ⟨f, hf, hf'.isCutRim⟩

/-- The upper gaps of glued points determine one another. -/
theorem upperGap_gluePoint_congr (hs : P.IsCoorientation s) {p q : Point P.count}
    (h : P.upperGap s p = P.upperGap s q) :
    P.upperGap s (P.gluePoint p) = P.upperGap s (P.gluePoint q) := by
  have hk : C.kind p.1 = C.kind q.1 := by
    rw [← kind_upperGap (s := s), h, kind_upperGap]
  by_cases hp : C.kind p.1 = .glued
  · rw [upperGap_gluePoint hs hp, upperGap_gluePoint hs (hk ▸ hp), h]
  · rw [P.gluePoint_eq_self hp, P.gluePoint_eq_self (hk ▸ hp), h]

namespace IsCutBandDisc

variable (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s)
include h hs

omit hs in
/-- A point of the disc facing no sheet but ends of frontier sides is not beside a side kept:
it is itself an end. -/
theorem eq_or_not_side {p f : Point P.count} (hp : A p) (hf : P.IsFrontierEnd A I f)
    (he : P.upperGap s f = P.upperGap s p) (hg : P.upperGap s (P.gluePoint f) =
      P.upperGap s (P.gluePoint p)) : f = p ∨ ¬ I p := by
  rcases hf with e | e
  · exact Or.inl (h.apart f p e.1 ⟨f, Setoid.refl' _ f, e⟩ hp he).symm
  · by_contra hn
    rw [not_or, not_not] at hn
    exact hn.1 (P.gluePoint.injective
      (h.apart (P.gluePoint f) (P.gluePoint p) e.1 ⟨_, Setoid.refl' _ _, e⟩ (h.mem p hn.2).2
        hg).symm)

/-- A point of the disc facing an end of a frontier side ends one. -/
theorem not_side_of_isFolded {p : Point P.count} (hp : A p) (hf : P.IsFolded s A I p) :
    ¬ I p := by
  obtain ⟨f, hfp, hf'⟩ := hf
  rcases h.eq_or_not_side hp hf' hfp (upperGap_gluePoint_congr hs hfp) with rfl | e
  · rcases hf' with e | e
    · exact e.2
    · exact fun hI => e.2 ((h.side_glue f).2 hI)
  · exact e

/-- A sheet of the disc that faces a point of the rim has the rim there. -/
theorem isCutRim_of_facing {x q : Point P.count} (hx : P.IsCutRim A I x) (hq : A q) (hne : q ≠ x)
    (he : P.upperGap s q = P.upperGap s x) : P.IsCutRim A I q := by
  by_contra hn
  let T : Point P.count → Prop := fun a => ∃ b, b ≠ a ∧ P.upperGap s b = P.upperGap s a ∧
    circleSetoid P.flipPoint P.gluePoint q b
  have hle : circleSetoid P.flipPoint P.gluePoint ≤ Setoid.ker T := by
    have key : ∀ (σ : Perm (Point P.count)), (∀ a, σ (σ a) = a) →
        (∀ a b, P.upperGap s a = P.upperGap s b → P.upperGap s (σ a) = P.upperGap s (σ b)) →
        (∀ a, circleSetoid P.flipPoint P.gluePoint a (σ a)) → ∀ a, T a = T (σ a) := by
      intro σ hσ hu hc a
      have one : ∀ a, T a → T (σ a) := fun a ⟨b, hb, hba, hqb⟩ =>
        ⟨σ b, fun e => hb (σ.injective e), hu _ _ hba, Setoid.trans' _ hqb (hc b)⟩
      exact propext ⟨one a, fun e => hσ a ▸ one _ e⟩
    exact circleSetoid_le
      (key P.flipPoint P.flipPoint_flipPoint
        (fun a b e => by rw [upperGap_flipPoint hs, upperGap_flipPoint hs, e])
        (circleSetoid_left _ _))
      (key P.gluePoint P.gluePoint_gluePoint (fun a b e => upperGap_gluePoint_congr hs e)
        (circleSetoid_right _ _))
  obtain ⟨a, ha, hA, hI⟩ := hx
  obtain ⟨b, hba, hbg, hqb⟩ : T a := cast (hle ha) ⟨q, hne, he, Setoid.refl' _ q⟩
  exact hba (h.apart a b hA ⟨a, Setoid.refl' _ a, hA, hI⟩
    (h.mem b (h.side_of_not_isCutRim hq hn hqb)).1 hbg.symm)

omit hs in
/-- Off the folds the disc goes on across the sides. -/
theorem mem_gluePoint_iff {p : Point P.count} (hp : ¬ P.IsFolded s A I p) :
    A (P.gluePoint p) ↔ A p := by
  constructor
  · intro e
    have hI : I (P.gluePoint p) := by_contra fun hn => hp ⟨p, rfl, Or.inr ⟨e, hn⟩⟩
    have e' := (h.mem _ hI).2
    rwa [P.gluePoint_gluePoint] at e'
  · exact fun e => (h.mem p (by_contra fun hn => hp ⟨p, rfl, Or.inl ⟨e, hn⟩⟩)).2

omit h in
/-- Folds are seen from glued regions. -/
theorem isFolded_gluePoint (p : Point P.count) :
    P.IsFolded s A I (P.gluePoint p) ↔ P.IsFolded s A I p := by
  have one : ∀ p, P.IsFolded s A I p → P.IsFolded s A I (P.gluePoint p) :=
    fun p ⟨f, hf, hf'⟩ =>
      ⟨P.gluePoint f, upperGap_gluePoint_congr hs hf, (isFrontierEnd_gluePoint f).2 hf'⟩
  exact ⟨fun e => P.gluePoint_gluePoint p ▸ one _ e, one p⟩

/-- A fold is at a strip. -/
theorem isStrip_of_isFolded {p : Point P.count} (hp : P.IsFolded s A I p) :
    P.IsStrip (P.upperGap s p) := by
  obtain ⟨f, hf, hf'⟩ := hp
  exact hf ▸ h.strip_of_frontier hs hf'

omit h in
/-- Pairs are seen from the other sides of the edges. -/
theorem isPaired_flipPoint (p : Point P.count) :
    P.IsPaired s A I (P.flipPoint p) ↔ P.IsPaired s A I p := by
  have one : ∀ p, P.IsPaired s A I p → P.IsPaired s A I (P.flipPoint p) := fun p ⟨f, hf, hf'⟩ =>
    ⟨P.flipPoint f, by rw [upperGap_flipPoint hs, upperGap_flipPoint hs, hf],
      (isCutRim_congr (circleSetoid_left _ _ f)).1 hf'⟩
  exact ⟨fun e => P.flipPoint_flipPoint p ▸ one _ e, one p⟩

omit h in
/-- Pairs are seen from glued regions. -/
theorem isPaired_gluePoint (p : Point P.count) :
    P.IsPaired s A I (P.gluePoint p) ↔ P.IsPaired s A I p := by
  have one : ∀ p, P.IsPaired s A I p → P.IsPaired s A I (P.gluePoint p) := fun p ⟨f, hf, hf'⟩ =>
    ⟨P.gluePoint f, upperGap_gluePoint_congr hs hf,
      (isCutRim_congr (circleSetoid_right _ _ f)).1 hf'⟩
  exact ⟨fun e => P.gluePoint_gluePoint p ▸ one _ e, one p⟩

variable (hin : ∀ p, A p → ¬ I p → P.IsInwardGap s (P.upperGap s p))
include hin

omit h in
/-- The gaps along the rim are inward. -/
theorem isInwardGap_of_isPaired {p : Point P.count} (hp : P.IsPaired s A I p) :
    P.IsInwardGap s (P.upperGap s p) := by
  obtain ⟨f, hf, a, ha, hA, hI⟩ := hp
  rw [← hf]
  have hle : circleSetoid P.flipPoint P.gluePoint ≤
      Setoid.ker fun q => P.IsInwardGap s (P.upperGap s q) := by
    refine circleSetoid_le (fun q => propext ?_) fun q => propext ?_
    · simp only [upperGap_flipPoint hs]
      exact ⟨IsInwardGap.flipGap hs, fun e => by simpa [flipGap_flipGap] using e.flipGap hs⟩
    · by_cases hk : C.kind q.1 = .glued
      · simp only [upperGap_gluePoint hs hk]
        refine ⟨fun e => e.glueGap hs (by rw [kind_upperGap, hk]), fun e => ?_⟩
        simpa [glueGap_glueGap] using
          e.glueGap hs (by rw [fst_glueGap, C.kind_glue, kind_upperGap, hk])
      · simp only [P.gluePoint_eq_self hk]
  exact cast (hle ha).symm (hin a hA hI)

end IsCutBandDisc

open Classical in
/-- The height of a point facing a point of the rim. -/
private theorem IsHeight.up_eq_of_facing {up low : Point P.count → ℤ}
    (hu : P.IsHeight s A I up low) (h : P.IsCutBandDisc s A I) (x y : Point P.count)
    (hx : P.IsCutRim A I x) (hne : y ≠ x) (he : P.upperGap s y = P.upperGap s x)
    (hxy : A x ∨ ¬ A y) : up y = up x + if A x then 1 else 0 := by
  have := hu.up_above x y hx hne he
  rwa [if_neg fun hy => hne (h.apart x y (hxy.resolve_right (not_not.2 hy)) hx hy he.symm),
    add_zero] at this

/-- A pair has two points. -/
private theorem IsCutBandDisc.eq_of_isPaired (hs : P.IsCoorientation s)
    (hin : ∀ p, A p → ¬ I p → P.IsInwardGap s (P.upperGap s p)) (p : Point P.count)
    (hp : P.IsPaired s A I p) (q r : Point P.count) (hq : q ≠ p) (hr : r ≠ p)
    (eq : P.upperGap s q = P.upperGap s p) (er : P.upperGap s r = P.upperGap s p) : q = r := by
    obtain ⟨-, -, -, -, -, h6⟩ :=
      upperMate_spec (IsCutBandDisc.isInwardGap_of_isPaired hs hin hp)
    rw [h6 q eq hq, h6 r er hr]

/-- The disc has one height. -/
private theorem IsHeight.up_eq_up {up low : Point P.count → ℤ} (hu : P.IsHeight s A I up low)
    (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s) {a₀ : Point P.count} (ha₀ : A a₀)
    {p : Point P.count} (hp : A p) : up p = up a₀ := by
  classical
  have hA : ∀ p, A p → up (P.pieceGlue I p) = up p := fun p hp => by
    by_cases hI : I p
    · rw [pieceGlue, if_pos hI]
      refine hu.up_glue p fun ⟨f, hne, hf, hf'⟩ => ?_
      exact (h.eq_or_not_side hp hf' hf (upperGap_gluePoint_congr hs hf)).elim hne fun e => e hI
    · rw [pieceGlue, if_neg hI]
  suffices ∀ a b, Relation.EqvGen (fun a b => A a ∧
      (b = P.arc a ∨ b = P.flipPoint a ∨ b = P.pieceGlue I a)) a b → up a = up b from
    (this _ _ (h.connected a₀ p ha₀ hp)).symm
  intro a b hab
  induction hab with
  | rel a b e =>
    obtain ⟨ha, rfl | rfl | rfl⟩ := e
    exacts [(hu.up_arc a).symm, (hu.up_flip a).symm, (hA a ha).symm]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

open Classical in
/-- Along the rim the height is that of the disc, or one more where the disc is faced. -/
private theorem IsHeight.up_eq_of_isCutRim {up low : Point P.count → ℤ}
    (hu : P.IsHeight s A I up low) (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s)
    (hin : ∀ p, A p → ¬ I p → P.IsInwardGap s (P.upperGap s p)) {a₀ : Point P.count}
    (ha₀ : A a₀) {x : Point P.count} (hx : P.IsCutRim A I x) :
    up x = up a₀ + if (¬ A x ∧ ∃ q, A q ∧ P.upperGap s q = P.upperGap s x) then 1 else 0 := by
  have habove := hu.up_eq_of_facing h
  have huniq := IsCutBandDisc.eq_of_isPaired (I := I) hs hin
  have hAr : ∀ p, A p → up p = up a₀ := fun _ hp => hu.up_eq_up h hs ha₀ hp
  let F : Point P.count → Prop := fun x =>
    ¬ A x ∧ ∃ q, A q ∧ P.upperGap s q = P.upperGap s x
  have hF : ∀ x, P.IsCutRim A I x → F x → up x = up a₀ + 1 := fun x hx ⟨hAx, q, hq, he⟩ => by
    have hne : q ≠ x := fun e => hAx (e ▸ hq)
    rw [habove q x (h.isCutRim_of_facing hs hx hq hne he) hne.symm he.symm (Or.inl hq),
      if_pos hq, hAr q hq]
  -- an end outside the disc that faces no point of it
  have hend : ∀ r, P.IsFrontierEnd A I r → ¬ A r → ¬ F r → up r = up a₀ := fun r hr hAr' hF' => by
    have e := hr.resolve_left fun e => hAr' e.1
    rw [← hu.up_glue r ?_, hAr _ e.1]
    rintro ⟨f, hne, hf, hf'⟩
    rcases hf' with e' | e'
    · exact hF' ⟨hAr', f, e'.1, hf⟩
    · exact hne (P.gluePoint.injective (h.apart _ _ e.1 ⟨_, Setoid.refl' _ _, e⟩ e'.1
        (upperGap_gluePoint_congr hs hf).symm))
  let R : Point P.count → Prop := fun x => P.IsCutRim A I x ∧ up x = up a₀ + if F x then 1 else 0
  have hflip : ∀ x, R x → R (P.flipPoint x) := fun x ⟨hx, e⟩ => by
    have key : ∀ x, F x → F (P.flipPoint x) := fun x ⟨hAx, q, hq, he⟩ =>
      ⟨fun e => hAx ((h.flip x).1 e), P.flipPoint q, (h.flip q).2 hq,
        by rw [upperGap_flipPoint hs, upperGap_flipPoint hs, he]⟩
    refine ⟨(isCutRim_congr (circleSetoid_left _ _ x)).1 hx, ?_⟩
    rw [hu.up_flip, e]
    exact congrArg (up a₀ + ·)
      (if_congr ⟨key x, fun e' => P.flipPoint_flipPoint x ▸ key _ e'⟩ rfl rfl)
  have hglue : ∀ x, R x → R (P.gluePoint x) := fun x ⟨hx, ex⟩ => by
    have hy := (isCutRim_congr (circleSetoid_right P.flipPoint P.gluePoint x)).1 hx
    refine ⟨hy, ?_⟩
    by_cases hFy : F (P.gluePoint x)
    · rw [if_pos hFy, hF _ hy hFy]
    rw [if_neg hFy, add_zero]
    by_cases hAy : A (P.gluePoint x)
    · exact hAr _ hAy
    by_cases hb : P.IsBesideFrontier s A I x (P.upperGap s x)
    · obtain ⟨f, hne, hf, hf'⟩ := hb
      have hgf := upperGap_gluePoint_congr hs hf
      have hAgf : ¬ A (P.gluePoint f) := fun e => hFy ⟨hAy, _, e, hgf⟩
      have hr : P.IsFrontierEnd A I (P.gluePoint f) := (isFrontierEnd_gluePoint f).2 hf'
      rw [habove (P.gluePoint f) (P.gluePoint x) hr.isCutRim
        (fun e => hne (P.gluePoint.injective e).symm) hgf.symm (Or.inr hAy), if_neg hAgf, add_zero]
      refine hend _ hr hAgf fun ⟨_, q, hq, hq'⟩ => hAy ?_
      rwa [← huniq (P.gluePoint f) ⟨_, rfl, hr.isCutRim⟩ q (P.gluePoint x)
        (fun e => hAgf (e ▸ hq)) (fun e => hne (P.gluePoint.injective e).symm) hq' hgf.symm]
    · rw [hu.up_glue x hb, ex]
      refine add_eq_left.2 (if_neg fun ⟨hAx, q, hq, he⟩ => hFy ⟨hAy, P.gluePoint q, ?_,
        upperGap_gluePoint_congr hs he⟩)
      refine (h.mem q (by_contra fun hI => hb ⟨q, fun e => hAx (e ▸ hq), he, ?_⟩)).2
      exact Or.inl ⟨hq, hI⟩
  have hrim : ∀ x, P.IsCutRim A I x → up x = up a₀ + if F x then 1 else 0 :=
    fun x ⟨a, ha, hA', hI⟩ => by
    have hle : circleSetoid P.flipPoint P.gluePoint ≤ Setoid.ker R := circleSetoid_le
      (fun q => propext ⟨hflip q, fun e => P.flipPoint_flipPoint q ▸ hflip _ e⟩)
      (fun q => propext ⟨hglue q, fun e => P.gluePoint_gluePoint q ▸ hglue _ e⟩)
    refine (cast (hle ha).symm (⟨⟨a, Setoid.refl' _ a, hA', hI⟩, ?_⟩ : R a)).2
    rw [if_neg fun e => e.1 hA', add_zero, hAr a hA']
  exact hrim x hx

/-- **The heights beside a band disc with inward frontier give the facing sheet**: one higher
than the disc. -/
theorem IsHeight.isFacingSheet {up low : Point P.count → ℤ} (hu : P.IsHeight s A I up low)
    (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s) (hconn : P.IsConnected)
    (hin : ∀ p, A p → ¬ I p → P.IsInwardGap s (P.upperGap s p)) :
    ∃ u, P.IsFacingSheet s A I u := by
  classical
  obtain ⟨a₀, ha₀, hI₀⟩ := h.exists_frontier
  have habove := hu.up_eq_of_facing h
  have huniq := IsCutBandDisc.eq_of_isPaired (I := I) hs hin
  have hAr : ∀ p, A p → up p = up a₀ := fun _ hp => hu.up_eq_up h hs ha₀ hp
  let F : Point P.count → Prop := fun x =>
    ¬ A x ∧ ∃ q, A q ∧ P.upperGap s q = P.upperGap s x
  have hrim : ∀ x, P.IsCutRim A I x → up x = up a₀ + if F x then 1 else 0 :=
    fun _ hx => hu.up_eq_of_isCutRim h hs hin ha₀ hx
  have hF : ∀ x, P.IsCutRim A I x → F x → up x = up a₀ + 1 := fun x hx hFx =>
    (hrim x hx).trans (by rw [if_pos hFx])
  let T : Point P.count → Prop := fun p => up p = up a₀ ∨ up p = up a₀ + 1
  have hfold : ∀ p, P.IsFolded s A I p → T p := fun p ⟨f, hf, hf'⟩ => by
    have hfr := hrim f hf'.isCutRim
    by_cases hpf : p = f
    · rw [hpf]
      by_cases hFf : F f
      · exact Or.inr (by rw [hfr, if_pos hFf])
      · exact Or.inl (by rw [hfr, if_neg hFf, add_zero])
    by_cases hAp : A p
    · exact Or.inl (hAr p hAp)
    have e := habove f p hf'.isCutRim hpf hf.symm (Or.inr hAp)
    by_cases hAf : A f
    · exact Or.inr (by rw [e, if_pos hAf, hAr f hAf])
    · refine Or.inl ?_
      rw [e, if_neg hAf, add_zero, hfr, add_eq_left]
      refine if_neg fun ⟨_, q, hq, hq'⟩ => hAp ?_
      rwa [← huniq f ⟨f, rfl, hf'.isCutRim⟩ q p (fun e => hAf (e ▸ hq)) hpf hq' hf.symm]
  have hall : ∀ p, T p := fun p => by
    suffices ∀ a b, Relation.EqvGen
        (fun a b => b = P.arc a ∨ b = P.flipPoint a ∨ b = P.gluePoint a) a b → (T a ↔ T b) from
      (this _ _ (hconn a₀ p)).1 (Or.inl rfl)
    intro a b hab
    induction hab with
    | rel a b e =>
      rcases e with rfl | rfl | rfl
      · simp only [T, hu.up_arc]
      · simp only [T, hu.up_flip]
      · by_cases ha : P.IsFolded s A I a
        · exact iff_of_true (hfold a ha) (hfold _ ((IsCutBandDisc.isFolded_gluePoint hs a).2 ha))
        · simp only [T, hu.up_glue a fun ⟨f, _, hf, hf'⟩ => ha ⟨f, hf, hf'⟩]
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  refine ⟨fun p => up p = up a₀ + 1, h, hs, hin, fun p => by rw [hu.up_arc], fun p => by
    rw [hu.up_flip], fun p hp e => ?_, fun p hp => ?_, fun p q hp hne he => ?_⟩
  · have := hAr p hp; omega
  · rw [hu.up_glue p hp]
  · obtain ⟨f, hf, hfr⟩ := id hp
    by_cases hAp : A p
    · by_cases hpr : p = f
      · subst hpr
        simp [habove p q hfr hne he (Or.inl hAp), hAp, hAr p hAp]
      obtain rfl : q = f := huniq p hp q f hne (Ne.symm hpr) he hf
      have hFq : F q := ⟨fun e => hne (h.apart p q hAp
        (h.isCutRim_of_facing hs hfr hAp hne.symm he.symm) e he.symm), p, hAp, he.symm⟩
      exact iff_of_true (hF q hfr hFq) hAp
    refine iff_of_false ?_ hAp
    by_cases hAq : A q
    · rw [hAr q hAq]; omega
    have hFn : ∀ a b, b ≠ a → P.IsCutRim A I a → ¬ A b → P.upperGap s b = P.upperGap s a →
        ¬ F a := fun a b hba ha hb e ⟨hAa, r, hr, hr'⟩ =>
      hb (huniq a ⟨a, rfl, ha⟩ r b (fun e' => hAa (e' ▸ hr)) hba hr' e ▸ hr)
    by_cases hpr : p = f
    · subst hpr
      rw [habove p q hfr hne he (Or.inr hAq), if_neg hAp, hrim p hfr,
        if_neg (hFn p q hne hfr hAq he)]
      omega
    obtain rfl : q = f := huniq p hp q f hne (Ne.symm hpr) he hf
    rw [hrim q hfr, if_neg (hFn q p hne.symm hfr hAp he.symm)]
    omega

namespace IsFacingSheet

variable (h : P.IsFacingSheet s A I u)
include h

/-- The layers. -/
theorem layerWeight_cases (p : Point P.count) :
    (u p ∧ ¬ A p ∧ P.layerWeight A u p = 2) ∨ (A p ∧ ¬ u p ∧ P.layerWeight A u p = 0) ∨
      (¬ A p ∧ ¬ u p ∧ P.layerWeight A u p = 1) := by
  by_cases hu : u p
  · exact Or.inl ⟨hu, fun hA => h.disjoint p hA hu, by rw [layerWeight, if_pos hu]⟩
  · by_cases hA : A p
    · exact Or.inr (Or.inl ⟨hA, hu, by rw [layerWeight, if_neg hu, if_pos hA]⟩)
    · exact Or.inr (Or.inr ⟨hA, hu, by rw [layerWeight, if_neg hu, if_neg hA]⟩)

/-- The mate at a pair is the other sheet at its gap. -/
theorem upperMate_paired {p : Point P.count} (hp : P.IsPaired s A I p) :
    P.upperGap s (P.upperMate s p) = P.upperGap s p ∧ P.upperMate s p ≠ p ∧
      s (P.upperMate s p) = !s p ∧ (P.upperMate s p).1 = p.1 ∧
      ∀ q, P.upperGap s q = P.upperGap s p → q ≠ p → q = P.upperMate s p := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ :=
    upperMate_spec (IsCutBandDisc.isInwardGap_of_isPaired h.coorientation h.inward hp)
  exact ⟨h1, h3, h2, h4, h6⟩

/-- Outside the folds the fold mate is the point. -/
theorem foldMate_eq_self_iff (p : Point P.count) :
    P.foldMate s A I p = p ↔ ¬ (C.kind p.1 = .glued ∧ P.IsFolded s A I p) := by
  refine ⟨fun e hp => ?_, fun hp => if_neg hp⟩
  rw [foldMate, if_pos hp] at e
  exact (h.upperMate_paired hp.2.isPaired).2.1 e

/-- Only folded points in glued regions have mates. -/
theorem isFolded_of_foldMate_ne {p : Point P.count} (hp : P.foldMate s A I p ≠ p) :
    C.kind p.1 = .glued ∧ P.IsFolded s A I p :=
  not_not.1 fun e => hp ((h.foldMate_eq_self_iff p).2 e)

/-- A fold mate at a fold. -/
theorem foldMate_spec {p : Point P.count} (hk : C.kind p.1 = .glued) (hp : P.IsFolded s A I p) :
    P.foldMate s A I p = P.upperMate s p ∧ P.IsFolded s A I (P.upperMate s p) ∧
      C.kind (P.upperMate s p).1 = .glued := by
  obtain ⟨f, hf, hf'⟩ := id hp
  obtain ⟨h1, -, -, h4, -⟩ := h.upperMate_paired hp.isPaired
  exact ⟨if_pos ⟨hk, hp⟩, ⟨f, hf.trans h1.symm, hf'⟩, h4.symm ▸ hk⟩

/-- At a fold the layers have two copies between them. -/
theorem layerWeight_add {p : Point P.count} (hp : P.IsFolded s A I p) :
    P.layerWeight A u p + P.layerWeight A u (P.upperMate s p) = 2 := by
  obtain ⟨f, hf, hf'⟩ := id hp
  suffices ∀ q, q ≠ f → P.upperGap s q = P.upperGap s f →
      P.layerWeight A u f + P.layerWeight A u q = 2 by
    obtain ⟨h1, h2, -, -, h5⟩ := h.upperMate_paired hp.isPaired
    by_cases hpf : p = f
    · subst hpf
      exact this _ h2 h1
    · rw [← h5 f hf (Ne.symm hpf), add_comm]
      exact this p hpf hf.symm
  intro q hne he
  have hr := hf'.isCutRim
  have hfac := h.facing f q ⟨f, rfl, hr⟩ hne he
  have hg := upperGap_gluePoint_congr h.coorientation he
  by_cases hAf : A f
  · have hAq : ¬ A q := fun e => hne (h.disc.apart f q hAf hr e he.symm)
    rw [layerWeight, layerWeight, if_neg (h.disjoint f hAf), if_pos hAf, if_pos (hfac.2 hAf)]
  have e := hf'.resolve_left fun e => hAf e.1
  have hgr : P.IsCutRim A I (P.gluePoint f) := ⟨_, Setoid.refl' _ _, e⟩
  have hAgq : ¬ A (P.gluePoint q) := fun e' =>
    hne (P.gluePoint.injective (h.disc.apart _ _ e.1 hgr e' hg.symm))
  have huq : ¬ u q := fun e' => hAf (hfac.1 e')
  by_cases hAq : A q
  · have hIq : ¬ I q := fun e' => hAgq (h.disc.mem q e').2
    have hqr : P.IsCutRim A I q := ⟨q, Setoid.refl' _ q, hAq, hIq⟩
    rw [layerWeight, layerWeight, if_pos ((h.facing q f ⟨q, rfl, hqr⟩ hne.symm he.symm).2 hAq),
      if_neg huq, if_pos hAq]
  · have huf : ¬ u f := fun hu => h.disjoint _ e.1 ((h.glue f fun ⟨g, hgne, hg', hg''⟩ => by
      obtain rfl : g = q := by
        obtain ⟨-, -, -, -, h5⟩ := h.upperMate_paired ⟨f, rfl, hr⟩
        rw [h5 g hg' hgne, h5 q he hne]
      exact hg''.elim (fun e' => hAq e'.1) fun e' => hAgq e'.1).2 hu)
    rw [layerWeight, layerWeight, if_neg huf, if_neg hAf, if_neg huq, if_neg hAq]

/-- Off the folds the numbers of copies are kept. -/
theorem layerWeight_gluePoint {p : Point P.count} (hp : ¬ P.IsFolded s A I p) :
    P.layerWeight A u (P.gluePoint p) = P.layerWeight A u p := by
  unfold layerWeight
  rw [propext (h.glue p fun ⟨f, _, hf, hf'⟩ => hp ⟨f, hf, hf'⟩),
    propext (h.disc.mem_gluePoint_iff hp)]

/-- Mates at glued pairs correspond. -/
theorem upperMate_gluePoint {p : Point P.count} (hp : P.IsPaired s A I p) :
    P.upperMate s (P.gluePoint p) = P.gluePoint (P.upperMate s p) := by
  obtain ⟨h1, h2, -, -, -⟩ := h.upperMate_paired hp
  obtain ⟨-, -, -, -, h5⟩ :=
    h.upperMate_paired ((IsCutBandDisc.isPaired_gluePoint h.coorientation p).2 hp)
  exact (h5 _ (upperGap_gluePoint_congr h.coorientation h1)
    fun e => h2 (P.gluePoint.injective e)).symm

/-- **The exchange at the frontier.** -/
theorem isExchange :
    P.IsExchange s (P.layerWeight A u) (P.foldMate s A I) (some true) where
  le_two p := by rcases h.layerWeight_cases p with e | e | e <;> omega
  arc p := by rw [layerWeight, layerWeight, propext (h.arc p), propext (h.disc.arc p)]
  flip p := by rw [layerWeight, layerWeight, propext (h.flip p), propext (h.disc.flip p)]
  mate_mate p hk := by
    by_cases hp : P.IsFolded s A I p
    · obtain ⟨e, hp', hk'⟩ := h.foldMate_spec hk hp
      rw [e, (h.foldMate_spec hk' hp').1, upperMate_upperMate
        (IsCutBandDisc.isInwardGap_of_isPaired h.coorientation h.inward hp.isPaired)]
    · have e := (h.foldMate_eq_self_iff p).2 fun e => hp e.2
      rw [e, e]
  fst_mate p hk := by
    by_cases hp : P.IsFolded s A I p
    · rw [(h.foldMate_spec hk hp).1, (h.upperMate_paired hp.isPaired).2.2.2.1]
    · rw [(h.foldMate_eq_self_iff p).2 fun e => hp e.2]
  adjacent p hk hne := by
    have hp : P.IsFolded s A I p := (h.isFolded_of_foldMate_ne hne).2
    rw [(h.foldMate_spec hk hp).1]
    exact (upperMate_spec
      (IsCutBandDisc.isInwardGap_of_isPaired h.coorientation h.inward hp.isPaired)).2.2.2.2.1
  sign_lower p hk hlow := by
    have hp : P.IsFolded s A I p := not_not.1 fun e => by
      rw [(h.foldMate_eq_self_iff p).2 fun e' => e e'.2] at hlow; omega
    rw [(h.foldMate_spec hk hp).1] at hlow ⊢
    have hsp : s p = true := by
      by_contra hf
      by_cases h0 : 0 < p.2.1
      · have e : P.upperMate s p = ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩ := by
          rw [upperMate, if_neg hf, dif_pos h0]
        rw [e] at hlow
        simp only at hlow
        omega
      · rw [upperMate, if_neg hf, dif_neg h0] at hlow
        omega
    refine ⟨hsp, ?_⟩
    rw [(h.upperMate_paired hp.isPaired).2.2.1, hsp]
  arc_mate p hk := by
    by_cases hp : P.IsFolded s A I p
    · have hst := h.disc.isStrip_of_isFolded h.coorientation hp
      have h1 := (h.upperMate_paired hp.isPaired).1
      have e1 := upperGap_arc h.coorientation hst
      have e2 := upperGap_arc h.coorientation (p := P.upperMate s p) (h1.symm ▸ hst)
      rw [h1, ← e1] at e2
      rw [(h.foldMate_spec hk hp).1]
      have key : ∀ r, (P.upperGap s r).1 = r.1 := fun r => by
        cases hr : s r
        · rw [upperGap_of_down hr]; rfl
        · rw [upperGap_of_up hr]; rfl
      rw [← key, e2, key]
    · rw [(h.foldMate_eq_self_iff p).2 fun e => hp e.2]
  mate_glue p hk := by
    by_cases hp : P.IsFolded s A I p
    · rw [(h.foldMate_spec hk hp).1,
        (h.foldMate_spec (by rwa [fst_gluePoint, C.kind_glue])
          ((IsCutBandDisc.isFolded_gluePoint h.coorientation p).2 hp)).1,
        h.upperMate_gluePoint hp.isPaired]
    · rw [(h.foldMate_eq_self_iff p).2 fun e => hp e.2, (h.foldMate_eq_self_iff _).2
        fun e => hp ((IsCutBandDisc.isFolded_gluePoint h.coorientation p).1 e.2)]
  apply_glue p hk hm :=
    h.layerWeight_gluePoint fun e => (h.foldMate_eq_self_iff p).1 hm ⟨hk, e⟩
  apply_add p hk hm := by
    have hp : P.IsFolded s A I p := (h.isFolded_of_foldMate_ne hm).2
    rw [(h.foldMate_spec hk hp).1]
    exact h.layerWeight_add hp

end IsFacingSheet

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
