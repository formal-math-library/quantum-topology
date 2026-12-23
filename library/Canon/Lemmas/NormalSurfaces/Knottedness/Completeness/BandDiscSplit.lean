/-
A band disc split in two connected parts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Piece
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Plain
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.FrontierRims
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SurfaceSplit
import Canon.Lemmas.NormalSurfaces.Knottedness.Relabel

/-!
# A band disc split in two

The piece of a band disc is a disc. So when a set of its curves and the other curves of the band
disc are connected pieces, and the others reach the boundary, the set is an open disc, and at most
two of its sides to the others end at points on the boundary.

## Main results

* `Pattern.IsBandDisc.openEuler_split`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- Joins by steps within a set are joins of the elements of the set. -/
private theorem rel_of_eqvGen {α : Type*} {T : α → Prop} {R : α → α → Prop}
    (r : Setoid {x // T x}) (hR : ∀ a b, R a b → ∃ ha hb, r ⟨a, ha⟩ ⟨b, hb⟩) {a b : α}
    (hab : Relation.EqvGen R a b) {u v : {x // T x}} (hu : u.1 = a) (hv : v.1 = b) : r u v := by
  suffices (T a ↔ T b) ∧ ∀ ha hb, r ⟨a, ha⟩ ⟨b, hb⟩ by
    subst hu hv
    exact this.2 u.2 v.2
  clear hu hv
  induction hab with
  | rel a b h =>
    obtain ⟨ha, hb, h⟩ := hR a b h
    exact ⟨iff_of_true ha hb, fun _ _ => h⟩
  | refl a => exact ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun ha hb => Setoid.symm' _ (ih.2 hb ha)⟩
  | trans a b c _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun ha hc =>
      Setoid.trans' _ (ih.2 ha (ih.1.1 ha)) (ih'.2 _ hc)⟩

/-- **A part of a band disc with connected rest is an open disc**, and at most two of its flags
at the sides to the rest are at points on the boundary of the band disc. -/
theorem IsBandDisc.openEuler_split (h : P.IsBandDisc s A) {S : Point P.count → Prop}
    (hSA : ∀ p, S p → A p) (harc : ∀ p, S (P.arc p) ↔ S p) (hflip : ∀ p, S (P.flipPoint p) ↔ S p)
    {x₀ y₀ : Point P.count} (hx₀ : S x₀) (hy₀ : A y₀ ∧ ¬ S y₀)
    (hconn : ∀ p q, S p → S q → Relation.EqvGen (P.IsPieceStep S) p q)
    (hrest : ∀ p q, A p ∧ ¬ S p → A q ∧ ¬ S q →
      Relation.EqvGen (P.IsPieceStep fun x => A x ∧ ¬ S x) p q)
    (hz : ∃ z, A z ∧ ¬ S z ∧ (¬ A (P.gluePoint z) ∨ P.gluePoint z = z)) :
    P.openEuler S = 1 ∧
      ∀ y : Fin 3 → Point P.count, Function.Injective y → ¬ ∀ i,
        S (y i) ∧ A (P.gluePoint (y i)) ∧ ¬ S (P.gluePoint (y i)) ∧
          ∃ z, A z ∧ (¬ A (P.gluePoint z) ∨ P.gluePoint z = z) ∧
            Relation.EqvGen (fun a b => A a ∧ A b ∧ (b = P.flipPoint a ∨ b = P.gluePoint a))
              (y i) z := by
  classical
  have hD := h.isCutBandDisc
  have hB := hD.isBorderedSurface_piece
  have hcross : ∀ x : {p // A p}, (hD.pieceCross x).1 =
      if A (P.gluePoint x.1) then P.gluePoint x.1 else x.1 := fun x => by
    rw [hD.coe_pieceCross]
    by_cases hA : A (P.gluePoint x.1) <;> simp [pieceGlue, x.2, hA]
  -- the gluing within the part and within the rest
  let σ : {p // A p} → {p // A p} := fun x =>
    if hσ : A (P.gluePoint x.1) ∧ (S (P.gluePoint x.1) ↔ S x.1) then ⟨P.gluePoint x.1, hσ.1⟩ else x
  have hσσ : Function.Involutive σ := fun x => by
    by_cases hσ : A (P.gluePoint x.1) ∧ (S (P.gluePoint x.1) ↔ S x.1)
    · have : A (P.gluePoint (P.gluePoint x.1)) ∧
          (S (P.gluePoint (P.gluePoint x.1)) ↔ S (P.gluePoint x.1)) := by
        rw [P.gluePoint_gluePoint]
        exact ⟨x.2, hσ.2.symm⟩
      simp only [σ, dif_pos hσ, dif_pos this, P.gluePoint_gluePoint]
    · simp only [σ, dif_neg hσ]
  let H : Set {p // A p} := {x | S x.1}
  have hH₀ : ∀ x, hD.pieceArc x ∈ H ↔ x ∈ H := fun x => harc x.1
  have hH₁ : ∀ x, hD.pieceFlip x ∈ H ↔ x ∈ H := fun x => hflip x.1
  have hH₂ : ∀ x, hσσ.toPerm σ x ∈ H ↔ x ∈ H := fun x => by
    change S (σ x).1 ↔ S x.1
    by_cases hσ : A (P.gluePoint x.1) ∧ (S (P.gluePoint x.1) ↔ S x.1)
    · simp only [σ, dif_pos hσ, hσ.2]
    · simp only [σ, dif_neg hσ]
  have hin : ∀ x, (hD.pieceCross x ∈ H ↔ x ∈ H) → hσσ.toPerm σ x = hD.pieceCross x := fun x e => by
    change S (hD.pieceCross x).1 ↔ S x.1 at e
    refine Subtype.ext ?_
    change (σ x).1 = _
    rw [hcross] at e ⊢
    by_cases hA : A (P.gluePoint x.1)
    · rw [if_pos hA] at e ⊢
      simp [σ, hA, e]
    · simp [σ, hA]
  have hout : ∀ x, ¬ (hD.pieceCross x ∈ H ↔ x ∈ H) → hσσ.toPerm σ x = x := fun x e => by
    change ¬ (S (hD.pieceCross x).1 ↔ S x.1) at e
    rw [hcross] at e
    refine dif_neg fun hσ => e ?_
    rw [if_pos hσ.1]
    exact hσ.2
  -- each of the two is connected
  have hflag : ∀ (T : Point P.count → Prop), (∀ a, T a → A a) →
      (∀ a b, T a → T b → (S a ↔ S b)) → ∀ a b, Relation.EqvGen (P.IsPieceStep T) a b →
      ∀ u v : {p // A p}, u.1 = a → v.1 = b →
        flagSetoid hD.pieceArc hD.pieceFlip (hσσ.toPerm σ) u v := by
    intro T hTA hT a b hab u v hu hv
    refine rel_of_eqvGen (flagSetoid hD.pieceArc hD.pieceFlip (hσσ.toPerm σ)) ?_ hab hu hv
    rintro a b ⟨ha, hb, rfl | rfl | rfl⟩
    · exact ⟨hTA _ ha, hTA _ hb, flagSetoid_apply₀ _ _ _ (⟨a, hTA _ ha⟩ : {p // A p})⟩
    · exact ⟨hTA _ ha, hTA _ hb, flagSetoid_apply₁ _ _ _ (⟨a, hTA _ ha⟩ : {p // A p})⟩
    · refine ⟨hTA _ ha, hTA _ hb, ?_⟩
      rw [show (⟨P.gluePoint a, hTA _ hb⟩ : {p // A p}) = hσσ.toPerm σ ⟨a, hTA _ ha⟩ from
        Subtype.ext (show P.gluePoint a = (σ ⟨a, hTA _ ha⟩).1 by simp [σ, hTA _ hb, hT _ _ hb ha])]
      exact flagSetoid_apply₂ _ _ _ _
  have hjoin : ∀ x y, (x ∈ H ↔ y ∈ H) →
      flagSetoid hD.pieceArc hD.pieceFlip (hσσ.toPerm σ) x y := fun x y e => by
    change S x.1 ↔ S y.1 at e
    by_cases hx : S x.1
    · exact hflag S hSA (fun a b ha hb => iff_of_true ha hb) _ _ (hconn _ _ hx (e.1 hx)) x y rfl rfl
    · exact hflag _ (fun a ha => ha.1) (fun a b ha hb => iff_of_false ha.2 hb.2) _ _
        (hrest _ _ ⟨x.2, hx⟩ ⟨y.2, fun hy => hx (e.2 hy)⟩) x y rfl rfl
  obtain ⟨z, hzA, hzS, hzb⟩ := hz
  obtain ⟨hχ, hT⟩ := hB.eulerChar_split hD.isConnected_piece hH₀ hH₁ hH₂ hin hout
    (x₀ := ⟨x₀, hSA x₀ hx₀⟩) (y₀ := ⟨y₀, hy₀.1⟩) hx₀ hy₀.2 hjoin
    (Or.inr ⟨hD.eulerChar_piece.ge, ⟨z, hzA⟩, Subtype.ext (by
      rw [hcross]
      split_ifs with hA
      · exact hzb.resolve_left fun e => e hA
      · rfl), hzS⟩)
  constructor
  · let e : (H : Set _) ≃ {p // S p} :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun p => ⟨⟨p.1, hSA p.1 p.2⟩, p.2⟩
        left_inv := fun x => rfl
        right_inv := fun p => rfl }
    rw [← hχ, openEuler_eq_eulerChar harc hflip
      (e.permCongr (hD.pieceArc.subtypePerm hH₀)) (e.permCongr (hD.pieceFlip.subtypePerm hH₁))
      (e.permCongr ((hσσ.toPerm σ).subtypePerm hH₂)) (fun p => rfl) (fun p => rfl) fun p => ?_]
    · have hn : ∀ f g : Perm (H : Set _),
          numCircles (e.permCongr f) (e.permCongr g) = numCircles f g := fun f g =>
        (numCircles_congr e (fun x => by simp) fun x => by simp).symm
      simp only [FlagSurface.eulerChar, hn]
    · change (σ ⟨p.1, hSA p.1 p.2⟩).1 = _
      by_cases hp : S (P.gluePoint p.1)
      · simp [σ, hSA _ hp, hp, p.2]
      · simp [σ, hp, p.2]
  · intro y hy hall
    refine absurd hT (not_le.2 (lt_of_lt_of_le (show 2 < Nat.card (Fin 3) by simp)
      (Nat.card_le_card_of_injective
        (fun i => ⟨⟨y i, hSA _ (hall i).1⟩, (hall i).1, ?_, ?_⟩) fun i j e =>
          hy (congrArg (fun x => x.1.1) e))))
    · change ¬ S (hD.pieceCross ⟨y i, hSA _ (hall i).1⟩).1
      rw [hcross, if_pos (hall i).2.1]
      exact (hall i).2.2.1
    · obtain ⟨-, -, -, w, hw, hwb, hyw⟩ := hall i
      refine ⟨⟨w, hw⟩, Subtype.ext (by
        rw [hcross]
        split_ifs with hA
        · exact hwb.resolve_left fun e => e hA
        · rfl), ?_⟩
      refine rel_of_eqvGen (circleSetoid hD.pieceFlip hD.pieceCross) ?_ hyw rfl rfl
      rintro a b ⟨ha, hb, rfl | rfl⟩
      · exact ⟨ha, hb, circleSetoid_left _ _ (⟨a, ha⟩ : {p // A p})⟩
      · refine ⟨ha, hb, ?_⟩
        rw [show (⟨P.gluePoint a, hb⟩ : {p // A p}) = hD.pieceCross ⟨a, ha⟩ from
          Subtype.ext ((hcross ⟨a, ha⟩).trans (if_pos hb)).symm]
        exact circleSetoid_right _ _ _

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
