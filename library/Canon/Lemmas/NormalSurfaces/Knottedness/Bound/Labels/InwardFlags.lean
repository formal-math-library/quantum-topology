/-
The two sheets beside a component of inward gaps as a surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Gaps.Complex
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.CutSurface
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags

/-!
# The sheets beside inward gaps as a surface

A flag is a gap of a component with the choice of the sheet below it or above it. Round an edge,
across a strip and across the gluing the sheet below becomes the one above; at a gap without strip
the end of a side is changed by changing the sheet. This is a surface with boundary in the lakes.
Twice its Euler characteristic is four times that of the component less the gaps of lakes without
strip.

## Main definitions

* `Pattern.sheetEnd`, `sheetTurn`, `sheetGlue`: the surface.
* `Pattern.markedSegmentCount`: the marked segments in lakes.

## Main results

* `Pattern.isBorderedSurface_sheets`, `Pattern.two_mul_eulerChar_sheets`.
* `Pattern.card_marked_sheets_le`: its marks.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

/-- Classes of commuting involutions, the first without fixed point, have four or two members. -/
theorem Gaps.four_mul_card_classes {X : Type*} [Finite X] {b c : Perm X} {Q : X → Prop}
    (hb : ∀ x, b (b x) = x) (hc : ∀ x, c (c x) = x) (hbc : ∀ x, b (c x) = c (b x))
    (hQb : ∀ x, Q (b x) ↔ Q x) (hQc : ∀ x, Q (c x) ↔ Q x) (hne : ∀ x, Q x → b x ≠ x)
    (hbc' : ∀ x, Q x → b x ≠ c x) :
    4 * Nat.card (Gaps.Classes b c Q) = Nat.card {x // Q x} + Nat.card {x // Q x ∧ c x = x} := by
  let K : Set X := {x | Q x}
  have hS : IsBorderedSurface (b.subtypePerm (p := fun x => x ∈ K) hQb)
      (b.subtypePerm (p := fun x => x ∈ K) hQb) (c.subtypePerm (p := fun x => x ∈ K) hQc) :=
    { invol₀ := fun x => Subtype.ext (hb x.1)
      invol₁ := fun x => Subtype.ext (hb x.1)
      invol₂ := fun x => Subtype.ext (hc x.1)
      ne₀ := fun x e => hne x.1 x.2 (congrArg Subtype.val e)
      ne₁ := fun x e => hne x.1 x.2 (congrArg Subtype.val e)
      comm := fun x => Subtype.ext (hbc x.1)
      ne₀₂ := fun x e => hbc' x.1 x.2 (congrArg Subtype.val e) }
  have h := hS.four_mul_numCircles_sides
  have e : circleSetoid (b.subtypePerm (p := fun x => x ∈ K) hQb)
      (c.subtypePerm (p := fun x => x ∈ K) hQc) = (circleSetoid b c).comap Subtype.val :=
    FlagMove.circleSetoid_subtypePerm hQb hQc
  rw [numCircles, e] at h
  refine h.trans (congrArg (Nat.card {x // Q x} + ·) (Nat.card_congr ?_))
  exact
    { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The classes of the members with a property are the classes that have such a member. -/
noncomputable def Gaps.classesEquiv {X : Type*} {p q : Perm X} {Q : X → Prop} :
    Gaps.Classes p q Q ≃ {v : Quotient (circleSetoid p q) // ∃ x, Quotient.mk _ x = v ∧ Q x} :=
  Equiv.ofBijective
    (fun u => Quotient.liftOn u (fun x => ⟨Quotient.mk _ x.1, x.1, rfl, x.2⟩)
      fun _ _ h => Subtype.ext (Quotient.sound h))
    ⟨fun u v => by
      induction u using Quotient.inductionOn with
      | _ x =>
        induction v using Quotient.inductionOn with
        | _ y => exact fun h => Quotient.sound (show circleSetoid p q x.1 y.1 from
          Quotient.exact (congrArg Subtype.val h :)),
      fun ⟨_, x, rfl, hx⟩ => ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩⟩

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {x₀ : Place P.count}
  (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀)

/-- The marked segments in lakes. -/
noncomputable def markedSegmentCount : ℕ :=
  Nat.card (Gaps.Classes (gapFlip hs hx₀) (gapGlue hs hx₀)
    fun x => ∃ y, circleSetoid (gapFlip hs hx₀) (gapGlue hs hx₀) x y ∧
      gapGlue hs hx₀ y = y ∧ C.mark y.1.1 = true)

/-- The other end of a side: across the strip, or on the other sheet without one. -/
noncomputable def sheetEnd : Perm (P.InwardGaps s x₀ × Bool) :=
  (gapMate hs hx₀).prodCongr (Bool.involutive_not.toPerm _)

/-- The other side at a point: round the edge. -/
def sheetTurn : Perm (P.InwardGaps s x₀ × Bool) :=
  (gapFlip hs hx₀).prodCongr (Bool.involutive_not.toPerm _)

open Classical in
/-- The other polygon: across the gluing, none in a lake. -/
noncomputable def sheetGlue : Perm (P.InwardGaps s x₀ × Bool) :=
  let g : P.InwardGaps s x₀ × Bool → P.InwardGaps s x₀ × Bool := fun φ =>
    if gapGlue hs hx₀ φ.1 = φ.1 then φ else (gapGlue hs hx₀ φ.1, !φ.2)
  have hg : Function.Involutive g := fun φ => by
    by_cases h : gapGlue hs hx₀ φ.1 = φ.1
    · simp only [g, if_pos h]
    · have h' : gapGlue hs hx₀ (gapGlue hs hx₀ φ.1) ≠ gapGlue hs hx₀ φ.1 := fun e =>
        h ((gapGlue hs hx₀).injective e)
      simp only [g, if_neg h, if_neg h', Bool.not_not]
      exact Prod.ext ((gapGlue hs hx₀).symm_apply_apply φ.1) rfl
  hg.toPerm g

/-- Changing the end. -/
theorem sheetEnd_apply (φ : P.InwardGaps s x₀ × Bool) :
    sheetEnd hs hx₀ φ = (gapMate hs hx₀ φ.1, !φ.2) :=
  rfl

/-- Changing the side. -/
theorem sheetTurn_apply (φ : P.InwardGaps s x₀ × Bool) :
    sheetTurn hs hx₀ φ = (gapFlip hs hx₀ φ.1, !φ.2) :=
  rfl

/-- Changing the polygon across the gluing. -/
theorem sheetGlue_of_ne {φ : P.InwardGaps s x₀ × Bool} (h : gapGlue hs hx₀ φ.1 ≠ φ.1) :
    sheetGlue hs hx₀ φ = (gapGlue hs hx₀ φ.1, !φ.2) :=
  if_neg h

/-- The boundary lies in the lakes. -/
theorem sheetGlue_eq_self_iff {φ : P.InwardGaps s x₀ × Bool} :
    sheetGlue hs hx₀ φ = φ ↔ gapGlue hs hx₀ φ.1 = φ.1 := by
  constructor
  · intro h
    by_contra hne
    rw [sheetGlue_of_ne hs hx₀ hne] at h
    exact hne (congrArg Prod.fst h)
  · exact fun h => if_pos h

/-- Across a strip and across the gluing lie different gaps. -/
theorem gapMate_ne_gapGlue (hA : IsArcSystem P.arc) {x : P.InwardGaps s x₀}
    (h : gapGlue hs hx₀ x ≠ x) : gapMate hs hx₀ x ≠ gapGlue hs hx₀ x := by
  intro e
  by_cases hst : P.IsStrip x.1
  · have hk : C.kind x.1.1 = .glued := not_not.1 fun hk => h (gapGlue_of_not hs hx₀ hk)
    have h₂ := congrArg (fun y : P.InwardGaps s x₀ => y.1.1) e
    simp only [coe_gapMate hs hx₀ hst, coe_gapGlue hs hx₀ hk, fst_glueGap] at h₂
    obtain ⟨p, q, -, hq, -, -⟩ := hst
    rw [stripMate_eq hq] at h₂
    refine C.glue_not_sameCycle x.1.1 hk ?_
    rw [← h₂, ← ((P.gapBefore_eq_iff).1 hq).1]
    exact hA.sameRegion q
  · exact h (e.symm.trans (gapMate_of_not hs hx₀ hst))

/-- **The sheets are a surface with boundary.** -/
theorem isBorderedSurface_sheets (hA : IsArcSystem P.arc) :
    IsBorderedSurface (sheetEnd hs hx₀) (sheetTurn hs hx₀) (sheetGlue hs hx₀) where
  invol₀ φ := by
    simp only [sheetEnd_apply, Bool.not_not]
    exact Prod.ext ((gapMate hs hx₀).symm_apply_apply φ.1) rfl
  invol₁ φ := by
    simp only [sheetTurn_apply, Bool.not_not]
    exact Prod.ext ((gapFlip hs hx₀).symm_apply_apply φ.1) rfl
  invol₂ φ := (sheetGlue hs hx₀).symm_apply_apply φ
  ne₀ φ e := Bool.not_ne_self φ.2 (congrArg Prod.snd e)
  ne₁ φ e := Bool.not_ne_self φ.2 (congrArg Prod.snd e)
  comm φ := by
    have hiff : gapGlue hs hx₀ (gapMate hs hx₀ φ.1) = gapMate hs hx₀ φ.1 ↔
        gapGlue hs hx₀ φ.1 = φ.1 := by
      rw [← gapMate_gapGlue]
      exact (gapMate hs hx₀).injective.eq_iff
    by_cases h : gapGlue hs hx₀ φ.1 = φ.1
    · rw [(sheetGlue_eq_self_iff hs hx₀).2 h,
        (sheetGlue_eq_self_iff hs hx₀ (φ := sheetEnd hs hx₀ φ)).2 (hiff.2 h)]
    · rw [sheetGlue_of_ne hs hx₀ h, sheetEnd_apply,
        sheetGlue_of_ne hs hx₀ (φ := sheetEnd hs hx₀ φ) (mt hiff.1 h), sheetEnd_apply,
        gapMate_gapGlue]
  ne₀₂ φ e := by
    by_cases h : gapGlue hs hx₀ φ.1 = φ.1
    · rw [(sheetGlue_eq_self_iff hs hx₀).2 h, sheetEnd_apply] at e
      exact Bool.not_ne_self φ.2 (congrArg Prod.snd e)
    · rw [sheetGlue_of_ne hs hx₀ h, sheetEnd_apply] at e
      exact gapMate_ne_gapGlue hs hx₀ hA h (congrArg Prod.fst e)

/-- Sheets named by a mark that changes along two steps are kept by them. -/
private theorem sheet_lift {p q : P.InwardGaps s x₀ → P.InwardGaps s x₀}
    {p' q' : P.InwardGaps s x₀ × Bool → P.InwardGaps s x₀ × Bool} {ε : P.InwardGaps s x₀ → Bool}
    (hp : ∀ x i, p' (x, xor i (ε x)) = (p x, xor i (ε (p x))))
    (hq : ∀ x i, q' (x, xor i (ε x)) = (q x, xor i (ε (q x))))
    {x y : P.InwardGaps s x₀} (h : circleSetoid p q x y) (i : Bool) :
    circleSetoid p' q' (x, xor i (ε x)) (y, xor i (ε y)) := by
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact hp x i ▸ circleSetoid_left p' q' _
    · exact hq x i ▸ circleSetoid_right p' q' _
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- Sheets round a segment can be named. -/
private theorem exists_segmentMark : ∃ ε : P.InwardGaps s x₀ → Bool,
    (∀ x i, sheetTurn hs hx₀ (x, xor i (ε x)) =
      (gapFlip hs hx₀ x, xor i (ε (gapFlip hs hx₀ x)))) ∧
    ∀ x i, sheetGlue hs hx₀ (x, xor i (ε x)) =
      (gapGlue hs hx₀ x, xor i (ε (gapGlue hs hx₀ x))) := by
  obtain ⟨ε, h₁, h₂⟩ := exists_alternating (a := gapFlip hs hx₀) (b := gapGlue hs hx₀)
    (fun x => (gapFlip hs hx₀).symm_apply_apply x) (gapFlip_ne hs hx₀)
    fun x => (gapGlue hs hx₀).symm_apply_apply x
  refine ⟨ε, fun x i => by simp [sheetTurn_apply, h₁], fun x i => ?_⟩
  by_cases h : gapGlue hs hx₀ x = x
  · rw [(sheetGlue_eq_self_iff hs hx₀ (φ := (x, xor i (ε x)))).2 h, h]
  · rw [sheetGlue_of_ne hs hx₀ (φ := (x, xor i (ε x))) h, h₂ x h]
    simp

/-- Two points of the sheets for each segment. -/
theorem numCircles_sheetTurn_sheetGlue :
    numCircles (sheetTurn hs hx₀) (sheetGlue hs hx₀) = 2 * segmentCount hs hx₀ := by
  classical
  obtain ⟨ε, hp, hq⟩ := exists_segmentMark hs hx₀
  let s₁ := circleSetoid (gapFlip hs hx₀) (gapGlue hs hx₀)
  let s₂ := circleSetoid (sheetTurn hs hx₀) (sheetGlue hs hx₀)
  have hle : s₂ ≤ Setoid.ker fun φ => (Quotient.mk s₁ φ.1, xor φ.2 (ε φ.1)) := by
    refine circleSetoid_le (fun φ => ?_) fun φ => ?_
    all_goals
      obtain ⟨x, j⟩ := φ
      obtain ⟨i, rfl⟩ : ∃ i, j = xor i (ε x) := ⟨xor j (ε x), by simp⟩
    · show _ = _
      simp only [hp, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact Prod.ext (Quotient.sound (circleSetoid_left _ _ x)) rfl
    · show _ = _
      simp only [hq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact Prod.ext (Quotient.sound (circleSetoid_right _ _ x)) rfl
  have e : Quotient s₂ ≃ Quotient s₁ × Bool :=
    { toFun := Quotient.lift _ fun _ _ h => hle h
      invFun := fun u => Quotient.liftOn u.1 (fun x => Quotient.mk s₂ (x, xor u.2 (ε x)))
        fun x y h => Quotient.sound (sheet_lift hp hq h u.2)
      left_inv := fun u => by
        induction u using Quotient.inductionOn with
        | _ φ => simp
      right_inv := fun ⟨u, i⟩ => by
        induction u using Quotient.inductionOn with
        | _ x => simp }
  unfold numCircles segmentCount
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    mul_comm]
  refine congrArg (2 * ·) (Nat.card_congr (Quotient.congr ?_ ?_))
  · exact (Equiv.subtypeUnivEquiv fun _ => trivial).symm
  · exact fun _ _ => Iff.rfl

/-- The marked points on the boundary: two for each marked segment. -/
theorem card_marked_sheets_le :
    Nat.card {v : Quotient (circleSetoid (sheetTurn hs hx₀) (sheetGlue hs hx₀)) //
      ∃ φ, Quotient.mk _ φ = v ∧ sheetGlue hs hx₀ φ = φ ∧ C.mark φ.1.1.1 = true} ≤
      2 * markedSegmentCount hs hx₀ := by
  classical
  obtain ⟨ε, hp, hq⟩ := exists_segmentMark hs hx₀
  unfold markedSegmentCount
  rw [mul_comm, ← show Nat.card Bool = 2 by simp, ← Nat.card_prod]
  refine Nat.card_le_card_of_surjective
    (fun u => Quotient.liftOn u.1 (fun x => ⟨Quotient.mk _ (x.1, xor u.2 (ε x.1)), ?_⟩)
      fun x y h => Subtype.ext (Quotient.sound (sheet_lift hp hq h u.2))) ?_
  · obtain ⟨y, hy, hc, hm⟩ := x.2
    exact ⟨(y, xor u.2 (ε y)), Quotient.sound (Setoid.symm' _ (sheet_lift hp hq hy u.2)),
      (sheetGlue_eq_self_iff hs hx₀).2 hc, hm⟩
  · rintro ⟨_, ⟨x, j⟩, rfl, hc, hm⟩
    refine ⟨(Quotient.mk _ ⟨x, x, Setoid.refl' _ _, (sheetGlue_eq_self_iff hs hx₀).1 hc, hm⟩,
      xor j (ε x)), Subtype.ext ?_⟩
    simp

/-- **Twice the Euler characteristic of the sheets** is four times that of the component less the
gaps of lakes without strip, of which there are twice as many as lake segments less lake strips. -/
theorem two_mul_eulerChar_sheets (hA : IsArcSystem P.arc) :
    2 * FlagSurface.eulerChar (sheetEnd hs hx₀) (sheetTurn hs hx₀) (sheetGlue hs hx₀) =
      4 * gapEuler hs hx₀ -
        2 * ((lakeSegmentCount hs hx₀ : ℤ) - lakeStripCount hs hx₀) := by
  classical
  set a := gapFlip hs hx₀ with ha
  set b := gapMate hs hx₀ with hb
  set c := gapGlue hs hx₀ with hc
  have ha' : ∀ x, a (a x) = x := fun x => a.symm_apply_apply x
  have hb' : ∀ x, b (b x) = x := fun x => b.symm_apply_apply x
  have hc' : ∀ x, c (c x) = x := fun x => c.symm_apply_apply x
  have hbc := gapMate_gapGlue hs hx₀
  have hcb : ∀ x, c (b x) = b x ↔ c x = x := fun x => by
    rw [← hbc]
    exact b.injective.eq_iff
  have hbb : ∀ x, b (c x) = c x ↔ b x = x := fun x => by
    rw [hbc]
    exact c.injective.eq_iff
  have hne : ∀ x, b x ≠ x → b x ≠ c x := fun x hx e => by
    by_cases h : c x = x
    · exact hx (e.trans h)
    · exact gapMate_ne_gapGlue hs hx₀ hA h e
  -- the sides
  have hE := (isBorderedSurface_sheets hs hx₀ hA).four_mul_numCircles_sides
  have hfix : Nat.card {φ // sheetGlue hs hx₀ φ = φ} = 2 * Nat.card {x // c x = x} := by
    rw [Nat.card_congr ((Equiv.subtypeEquivRight fun φ => sheetGlue_eq_self_iff hs hx₀).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x => c x = x))), Nat.card_prod,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, hfix] at hE
  -- the polygons
  obtain ⟨ε, hεa, hεb⟩ := exists_alternating (a := a) (b := b) ha' (gapFlip_ne hs hx₀) hb'
  let T : P.InwardGaps s x₀ × Bool ≃ P.InwardGaps s x₀ × Bool :=
    Function.Involutive.toPerm (fun φ => (φ.1, xor φ.2 (ε φ.1))) fun φ => by simp
  have hF := numCircles_double_add (b := b) (hb := hb') ha' (gapFlip_ne hs hx₀)
  have hT : numCircles (sheetTurn hs hx₀) (sheetEnd hs hx₀) =
      numCircles (doublePerm a) (doubleSwap b hb') := by
    refine numCircles_congr T (fun φ => ?_) fun φ => ?_
    · obtain ⟨x, i⟩ := φ
      show (a x, xor (!i) (ε (a x))) = (a x, xor i (ε x))
      simp [hεa]
    · obtain ⟨x, i⟩ := φ
      refine Eq.trans ?_ (doubleSwap_apply b hb' _).symm
      show (b x, xor (!i) (ε (b x))) =
        if b x = x then (x, !(xor i (ε x))) else (b x, xor i (ε x))
      by_cases h : b x = x
      · simp [h]
      · simp [h, hεb x h]
  -- the classes below
  have hseg2 := two_mul_card_fixed_classes ha' (gapFlip_ne hs hx₀) hc'
  have hcell2 := two_mul_card_fixed_classes ha' (gapFlip_ne hs hx₀) hb'
  have hlakeSeg : lakeSegmentCount hs hx₀ =
      Nat.card {q : Quotient (circleSetoid a c) // ∃ x, c x = x ∧ Quotient.mk _ x = q} := by
    refine Nat.card_congr (Gaps.classesEquiv.trans (Equiv.subtypeEquivRight fun q => ?_))
    induction q using Quotient.inductionOn with
    | _ x =>
      exact ⟨fun ⟨y, hy, z, hz, e⟩ => ⟨z, e, hy ▸ Quotient.sound (Setoid.symm' _ hz)⟩,
        fun ⟨z, e, hz⟩ => ⟨x, rfl, z, Setoid.symm' _ (Quotient.exact hz), e⟩⟩
  have hcells : numCircles a b =
      Nat.card {q : Quotient (circleSetoid a b) // ∃ x, b x = x ∧ Quotient.mk _ x = q} +
        productCount hs hx₀ := by
    have hp : productCount hs hx₀ =
        Nat.card {q : Quotient (circleSetoid a b) // ¬ ∃ x, b x = x ∧ Quotient.mk _ x = q} := by
      refine Nat.card_congr (Gaps.classesEquiv.trans (Equiv.subtypeEquivRight fun q => ?_))
      induction q using Quotient.inductionOn with
      | _ x =>
        refine ⟨?_, fun h => ⟨x, rfl, fun y hy e => h ⟨y, e, Quotient.sound
          (Setoid.symm' _ hy)⟩⟩⟩
        rintro ⟨y, hy, hall⟩ ⟨z, e, hz⟩
        exact hall z (Setoid.trans' _ (Quotient.exact hy)
          (Setoid.symm' _ (Quotient.exact hz))) e
    rw [hp, ← Nat.card_sum, numCircles]
    exact Nat.card_congr (Equiv.sumCompl _).symm
  have hstrip := Gaps.four_mul_card_classes (Q := fun x => b x ≠ x) hb' hc' hbc
    (fun x => not_congr b.injective.eq_iff)
    (fun x => not_congr (hbb x)) (fun x h => h) hne
  have hlakeStrip := Gaps.four_mul_card_classes (Q := fun x => b x ≠ x ∧ c x = x) hb' hc' hbc
    (fun x => and_congr (not_congr b.injective.eq_iff) (hcb x))
    (fun x => and_congr (not_congr (hbb x)) c.injective.eq_iff)
    (fun x h => h.1) (fun x h => hne x h.1)
  have hlk : Nat.card {x // (b x ≠ x ∧ c x = x) ∧ c x = x} = Nat.card {x // b x ≠ x ∧ c x = x} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => and_iff_left_of_imp And.right)
  have hX : Nat.card (P.InwardGaps s x₀) = Nat.card {x // b x = x} + Nat.card {x // b x ≠ x} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _).symm
  have hV := numCircles_sheetTurn_sheetGlue hs hx₀
  rw [hlk] at hlakeStrip
  rw [Contraction.numCircles_comm (sheetTurn hs hx₀)] at hT
  simp only [FlagSurface.eulerChar, gapEuler, stripCount, lakeStripCount] at hV ⊢
  rw [← ha, ← hb, ← hc] at *
  omega

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
