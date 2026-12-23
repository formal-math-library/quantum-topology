/-
Components of inward gaps at which every surgery costs more.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.FaceBand
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.InwardFace
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Classes

/-!
# Components of inward gaps at which every surgery costs more

A component of inward gaps with strips only has the whole of a connected surface at its two sheets,
which then has class zero. Where the surgery costs more, the two sheets are a disc as soon as they
reach a lake; the boundary circle of the disc runs over the lake gaps of the component, turning
back at those without strip, so there are at most two of them.

## Main results

* `PatternedComplex.Pattern.exists_not_isStrip_of_not_isNull`: a gap without strip.
* `PatternedComplex.Pattern.two_mul_lakeSegmentCount_eq`: the lake gaps without strip.
* `PatternedComplex.Pattern.lakeSegmentCount_le_of_lt`: one arc in the lakes at most.
* `PatternedComplex.Pattern.hasGapDiscs_of_lt`: both, and positive Euler characteristic.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {x₀ : Place P.count}
  (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀)

include hs hx₀ in
/-- **A component of inward gaps has a gap without strip**, the surface being connected and of
class not zero: otherwise its sheets are all of the surface, in pairs of opposite signs. -/
theorem exists_not_isStrip_of_not_isNull (hA : IsArcSystem P.arc) (hconn : P.IsConnected)
    (hn : ¬ C.IsNull (P.signedCount s)) : ∃ x : P.InwardGaps s x₀, ¬ P.IsStrip x.1 := by
  by_contra! hall
  have h := isSurgeryGaps_inwardSetoid hs hx₀
    ⟨x₀, Setoid.refl' _ _, hall ⟨x₀, Setoid.refl' _ _⟩⟩
  obtain ⟨p₀, -, -, -, -, -, hp₀, -, -⟩ := hx₀.eq_or_eq
  let R : Point P.count → Prop := fun p => P.inwardSetoid s x₀ (P.upperGap s p)
  have harc : ∀ p, R p → R (P.arc p) := fun p hp =>
    (h.fold_arc hs hp (hall ⟨_, hp⟩)).1
  have key : ∀ p q, Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q → (R p ↔ R q) := by
    intro p q hpq
    induction hpq with
    | rel p q e =>
      rcases e with rfl | rfl | rfl
      · exact ⟨harc p, fun e => P.arc_arc p ▸ harc _ e⟩
      · exact (h.mem_flipPoint_iff hs p).symm
      · exact (h.mem_gluePoint_iff hs p).symm
    | refl p => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine hn ?_
  rw [← h.signedCount_surgery hs hA,
    show (h.isPairRemoval hs hA).pattern.signedCount _ = 0 from funext fun d =>
      Finset.sum_eq_zero fun i _ => absurd ((key p₀ _ (hconn _ _)).1
        (show R p₀ by show P.inwardSetoid s x₀ _; rw [hp₀]))
        ((surgeryPair_eq_self_iff h _).1
          (keep_oldPoint (fun z => surgeryPair h z = z) ⟨d, i⟩))]
  exact isNull_zero

/-- **The lake gaps without strip** are twice the lake segments less lake strips. -/
theorem two_mul_lakeSegmentCount_eq : 2 * lakeSegmentCount hs hx₀ =
    2 * lakeStripCount hs hx₀ +
      Nat.card {x // gapGlue hs hx₀ x = x ∧ gapMate hs hx₀ x = x} := by
  classical
  unfold lakeSegmentCount lakeStripCount
  set a := gapFlip hs hx₀
  set b := gapMate hs hx₀
  set c := gapGlue hs hx₀
  have haa : ∀ x, a (a x) = x := fun x => a.symm_apply_apply x
  have hbb : ∀ x, b (b x) = x := fun x => b.symm_apply_apply x
  have hcc : ∀ x, c (c x) = x := fun x => c.symm_apply_apply x
  have hbc : ∀ x, b (c x) = c (b x) := gapMate_gapGlue hs hx₀
  have hcb : ∀ x, c (b x) = b x ↔ c x = x := fun x => by
    rw [← hbc]
    exact b.injective.eq_iff
  have hbn : ∀ x, b (c x) ≠ c x ↔ b x ≠ x := fun x => by
    rw [hbc]
    exact not_congr c.injective.eq_iff
  have hlake : 2 * Nat.card (Gaps.Classes a c fun x => ∃ y, circleSetoid a c x y ∧ c y = y) =
      Nat.card {x // c x = x} := by
    rw [← two_mul_card_fixed_classes haa (gapFlip_ne hs hx₀) hcc]
    refine congrArg (2 * ·) (Nat.card_congr (Gaps.classesEquiv.trans
      (Equiv.subtypeEquivRight fun v => ⟨?_, ?_⟩)))
    · rintro ⟨x, rfl, y, hy, hcy⟩
      exact ⟨y, hcy, Quotient.sound (Setoid.symm' _ hy)⟩
    · rintro ⟨y, hcy, rfl⟩
      exact ⟨y, rfl, y, Setoid.refl' _ _, hcy⟩
  have hstrips := Gaps.four_mul_card_classes (Q := fun x => b x ≠ x ∧ c x = x) hbb hcc hbc
    (fun x => and_congr (not_congr b.injective.eq_iff) (hcb x))
    (fun x => and_congr (hbn x) c.injective.eq_iff) (fun _ h => h.1)
    fun x h => h.2.symm ▸ h.1
  rw [Nat.card_congr (Equiv.subtypeEquivRight (p := fun x => (b x ≠ x ∧ c x = x) ∧ c x = x)
    fun x => and_iff_left_of_imp And.right)] at hstrips
  have hsplit : Nat.card {x // c x = x} =
      Nat.card {x // c x = x ∧ b x = x} + Nat.card {x // b x ≠ x ∧ c x = x} := by
    rw [← Nat.card_congr (Equiv.sumCompl fun x : {x // c x = x} => b x.1 = x.1), Nat.card_sum]
    exact congrArg₂ (· + ·)
      (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => c x = x) fun x => b x = x))
      (Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun x => c x = x)
        fun x => ¬ b x = x).trans (Equiv.subtypeEquivRight fun _ => and_comm)))
  omega

include hs hx₀ in
/-- **One arc in the lakes at most**: where the surgery at a component costs more, its lake
segments exceed its lake strips by one at most. -/
theorem lakeSegmentCount_le_of_lt (hA : IsArcSystem P.arc) (hconn : P.IsConnected)
    (hK : 2 * ((lakeSegmentCount hs hx₀ : ℤ) - lakeStripCount hs hx₀) +
      markedSegmentCount hs hx₀ < 4 * gapEuler hs hx₀) :
    lakeSegmentCount hs hx₀ ≤ lakeStripCount hs hx₀ + 1 := by
  classical
  set a := gapFlip hs hx₀ with ha
  set b := gapMate hs hx₀ with hb
  set c := gapGlue hs hx₀ with hc
  have haa : ∀ x, a (a x) = x := fun x => a.symm_apply_apply x
  have hbb : ∀ x, b (b x) = x := fun x => b.symm_apply_apply x
  have hcc : ∀ x, c (c x) = x := fun x => c.symm_apply_apply x
  have hbc := gapMate_gapGlue hs hx₀
  have hcb : ∀ x, c (b x) = b x ↔ c x = x := fun x => by
    rw [← hbc]
    exact b.injective.eq_iff
  -- the lake gaps without strip are two at most
  let B := {x : P.InwardGaps s x₀ // c x = x}
  let bB : Perm B := b.subtypePerm hcb
  have hends : Nat.card {x : B // bB x = x} ≤ 2 := by
    rcases isEmpty_or_nonempty B with hB | ⟨⟨x₁⟩⟩
    · simp
    have hS := isBorderedSurface_sheets hs hx₀ hA
    have hcS := isConnected_sheets hs hx₀ hconn
    have hfix : ∀ φ : P.InwardGaps s x₀ × Bool, sheetGlue hs hx₀ φ = φ ↔ c φ.1 = φ.1 :=
      fun φ => sheetGlue_eq_self_iff hs hx₀
    have hχ := two_mul_eulerChar_sheets hs hx₀ hA
    have hle := hS.eulerChar_le_one hcS ((hfix (x₁.1, true)).2 x₁.2)
    have hone : FlagSurface.eulerChar (sheetEnd hs hx₀) (sheetTurn hs hx₀)
        (sheetGlue hs hx₀) = 1 := by omega
    have hother : ∀ x : B, ∃ y : B, (y ≠ x ∧ circleSetoid a c x.1 y.1) ∧
        ∀ z : B, z ≠ x → circleSetoid a c x.1 z.1 → z = y := fun x => by
      obtain ⟨y, ⟨hne, hy, hxy⟩, hu⟩ :=
        existsUnique_other_fixed haa (gapFlip_ne hs hx₀) hcc x.2
      exact ⟨⟨y, hy⟩, ⟨fun e => hne (congrArg Subtype.val e), hxy⟩, fun z hz hxz =>
        Subtype.ext (hu z.1 ⟨fun e => hz (Subtype.ext e), z.2, hxz⟩)⟩
    choose T hT hTu using hother
    have hTT : ∀ x, T (T x) = x := fun x =>
      (hTu (T x) x (hT x).1.symm (Setoid.symm' _ (hT x).2)).symm
    let τ : Perm B := Function.Involutive.toPerm T hTT
    let R : P.InwardGaps s x₀ × Bool → Prop := fun φ =>
      ∃ hu : c φ.1 = φ.1, circleSetoid τ bB x₁ ⟨φ.1, hu⟩
    have hproj : circleSetoid (sheetTurn hs hx₀) (sheetGlue hs hx₀) ≤
        (circleSetoid a c).comap Prod.fst := circleSetoid_le (fun φ => circleSetoid_left a c φ.1)
      fun φ => by
        show circleSetoid a c φ.1 (sheetGlue hs hx₀ φ).1
        by_cases h : c φ.1 = φ.1
        · rw [(hfix φ).2 h]
        · rw [sheetGlue_of_ne hs hx₀ h]
          exact circleSetoid_right a c φ.1
    have key : ∀ φ ψ,
        Knottedness.boundarySetoid (sheetEnd hs hx₀) (sheetTurn hs hx₀) (sheetGlue hs hx₀) φ ψ →
          (R φ ↔ R ψ) := by
      intro φ ψ h
      induction h with
      | rel φ ψ h =>
        obtain ⟨hφ, hψ, e⟩ := h
        have hu := (hfix φ).1 hφ
        have hv := (hfix ψ).1 hψ
        have hlink : circleSetoid τ bB (⟨φ.1, hu⟩ : B) ⟨ψ.1, hv⟩ := by
          rcases e with rfl | e
          · rw [show (⟨(sheetEnd hs hx₀ φ).1, hv⟩ : B) = bB ⟨φ.1, hu⟩ from Subtype.ext rfl]
            exact circleSetoid_right τ bB _
          · by_cases he : (⟨ψ.1, hv⟩ : B) = ⟨φ.1, hu⟩
            · rw [he]
            · rw [hTu ⟨φ.1, hu⟩ ⟨ψ.1, hv⟩ he (hproj e)]
              exact circleSetoid_left τ bB _
        exact ⟨fun ⟨_, h⟩ => ⟨hv, Setoid.trans' _ h hlink⟩,
          fun ⟨_, h⟩ => ⟨hu, Setoid.trans' _ h (Setoid.symm' _ hlink)⟩⟩
      | refl φ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have hall : ∀ y : B, circleSetoid τ bB x₁ y := fun y => by
      obtain ⟨_, h⟩ := (key _ _ (hS.boundarySetoid_of_eulerChar_eq_one hcS hone
        ((hfix (x₁.1, true)).2 x₁.2) ((hfix (y.1, true)).2 y.2))).1 ⟨x₁.2, Setoid.refl' _ _⟩
      exact h
    rw [← two_mul_card_fixed_classes (a := τ) (b := bB) hTT (fun x => (hT x).1)
      fun x => Subtype.ext (hbb x.1)]
    have : Nat.card {q : Quotient (circleSetoid τ bB) //
        ∃ x, bB x = x ∧ Quotient.mk _ x = q} ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.2 ⟨fun u v => Subtype.ext (by
        obtain ⟨x, -, hx⟩ := u.2
        obtain ⟨y, -, hy⟩ := v.2
        rw [← hx, ← hy]
        exact Quotient.sound (Setoid.trans' _ (Setoid.symm' _ (hall x)) (hall y)))⟩
    omega
  have := two_mul_lakeSegmentCount_eq hs hx₀
  rw [← hb, ← hc] at this
  have e : Nat.card {x : B // bB x = x} = Nat.card {x // c x = x ∧ b x = x} := Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  omega

/-- **Where every surgery at inward gaps costs more, the components of inward gaps are discs.** -/
theorem hasGapDiscs_of_lt (hA : IsArcSystem P.arc) (hconn : P.IsConnected)
    (hn : ¬ C.IsNull (P.signedCount s))
    (hK : ∀ x₀ (hs : P.IsCoorientation s) (hx₀ : P.IsInwardGap s x₀),
      2 * ((lakeSegmentCount hs hx₀ : ℤ) - lakeStripCount hs hx₀) + markedSegmentCount hs hx₀ <
        4 * gapEuler hs hx₀) : P.HasGapDiscs s := by
  intro x₀ hs hx₀
  refine ⟨?_, lakeSegmentCount_le_of_lt hs hx₀ hA hconn (hK x₀ hs hx₀),
    exists_not_isStrip_of_not_isNull hs hx₀ hA hconn hn⟩
  have := two_mul_lakeSegmentCount_eq hs hx₀
  have := hK x₀ hs hx₀
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
