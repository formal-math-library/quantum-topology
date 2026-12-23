/-
The falls of a sheet against values of the corners.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.SheetLakes

/-!
# The falls of a sheet

Let weights on the points of a stack of sheets, equal at both ends of each arc, vanish against
all values given at the vertices.  Against values of the corners the falls to a level then add up
to zero, at the tails of bridges and beside the edges that come into the boundary.

## Main definitions

* `PatternedComplex.Pattern.glueSum`: a weight of points summed over the glued regions.

## Main results

* `PatternedComplex.Pattern.IsSheetHeight.sum_mul_fallValue_eq_zero`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable {Q : C.Pattern}

/-- The weight of a point with that of the same point seen from the glued region. -/
def glueSum (w : Point Q.count → ZMod 2) (p : Point Q.count) : ZMod 2 :=
  if C.kind p.1 = .glued then w p + w (Q.gluePoint p) else w p

/-- Both glued regions see one total weight. -/
theorem glueSum_gluePoint (w : Point Q.count → ZMod 2) (p : Point Q.count) :
    glueSum w (Q.gluePoint p) = glueSum w p := by
  rw [glueSum, glueSum, fst_gluePoint, C.kind_glue]
  by_cases hp : C.kind p.1 = .glued
  · rw [if_pos hp, if_pos hp, gluePoint_gluePoint, add_comm]
  · rw [if_neg hp, if_neg hp, gluePoint_eq_self _ hp]

/-- Weights equal at the ends of arcs have totals equal there. -/
theorem glueSum_arc {w : Point Q.count → ZMod 2} (hw : ∀ p, w (Q.arc p) = w p)
    (p : Point Q.count) : glueSum w (Q.arc p) = glueSum w p := by
  rw [glueSum, glueSum, C.kind_eq_of_sameRegion (Q.sameRegion_arc p), ← arc_gluePoint, hw, hw]

/-- A falling step of a valley with the given lower value is at that distance before the bottom. -/
private theorem falling_valley {a i j : ℤ} :
    (min |a - i| |a + 1 - i| = j ∧ |a + 1 - i| < |a - i|) ↔ (0 ≤ j ∧ a + 1 + j = i) := by
  rcases abs_cases (a - i) with h₁ | h₁ <;> rcases abs_cases (a + 1 - i) with h₂ | h₂ <;>
    simp only [h₁.1, h₂.1] <;> omega

namespace IsSheetHeight

variable {g : Place Q.count → ℤ} (h : Q.IsSheetHeight g) {j : ℤ} {w : Point Q.count → ZMod 2}
  (harc : ∀ p, w (Q.arc p) = w p)
  (hw : ∀ G : Point Q.count → ZMod 2, (∀ p, G (Q.flipPoint p) = G p) →
    (∀ p, G (Q.gluePoint p) = G p) → ∑ p, w p * G p = 0)
include h harc hw

omit h harc hw in
/-- On a valley the falling point of the level is at that distance before the bottom. -/
private theorem level_falling_iff (hj : 0 ≤ j) {p : Point Q.count} {i : ℕ}
    (hv : ∀ t : Fin (Q.count p.1 + 1), g ⟨p.1, t⟩ = |(t : ℤ) - i|) :
    sheetLevel g p = j ∧ g p.place < g p.before ↔ (p.2.1 : ℤ) + 1 + j = i := by
  have e₁ : g p.place = |((p.2.1 : ℤ) + 1) - i| := by
    rw [show g p.place = _ from hv p.2.succ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have e₂ : g p.before = |(p.2.1 : ℤ) - i| := hv p.2.castSucc
  rw [sheetLevel, e₁, e₂, falling_valley]
  exact and_iff_right hj

omit h harc hw in
open scoped Classical in
/-- The fall at the tail of a bridge is that at the falling point of the level on it. -/
private theorem fallValue_corner_eq {d : Fin C.size} {a : Fin (Q.count d)} {i : ℕ}
    (hv : ∀ t : Fin (Q.count d + 1), g ⟨d, t⟩ = |(t : ℤ) - i|)
    (hlev : (a.1 : ℤ) + 1 + j = i) (hlv : sheetLevel g (⟨d, a⟩ : Point Q.count) = j)
    (hfall : g (Point.place (⟨d, a⟩ : Point Q.count)) < g (Point.before ⟨d, a⟩)) :
    fallValue g j (glueSum w) ⟨d, 0⟩ = glueSum w (⟨d, a⟩ : Point Q.count) := by
  have hit : ∀ t : ℕ, ∀ ht : t ≤ a.1,
      (succPlace Q.count)^[t] ⟨d, 0⟩ = ⟨d, ⟨t, by omega⟩⟩ := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro ht
      rw [iterate_succ_apply', ih (by omega), succPlace, dif_pos (by simp only; omega)]
  refine fallValue_eq ⟨a.1, hit a.1 le_rfl, fun t ht => ?_, ?_⟩
  · rw [hit t ht, hv, abs_sub_comm]
    exact lt_of_lt_of_le (by simp only; omega) (le_abs_self _)
  · have hl := hlv
    simp only [sheetLevel] at hl
    omega

omit harc in
open scoped Classical in
/-- Against values of the corners the falls at the tails of bridges add up to zero: each is at a
falling point of the level on its bridge. -/
theorem sum_bridge_mul_fallValue_eq_zero (hj : 0 ≤ j) {A : Fin C.size → ZMod 2}
    (hrot : ∀ d, A (C.rot d) = A d)
    (hglue : ∀ d, C.kind d = .glued → A (C.next (C.glue d)) = A d) :
    ∑ d with ∀ e, circleSetoid C.flip C.glue d e → C.kind e = .glued,
      A d * fallValue g j (glueSum w) ⟨d, 0⟩ = 0 := by
  set Γ := glueSum w
  let B : Fin C.size → Prop := fun d => ∀ e, circleSetoid C.flip C.glue d e → C.kind e = .glued
  have hBk : ∀ {d}, B d → C.kind d = .glued := fun hd => hd _ (Setoid.refl' _ _)
  have hBflip : ∀ {d}, B (C.flip d) ↔ B d := fun {d} => forall_congr' fun e =>
    imp_congr_left ⟨Setoid.trans' _ (circleSetoid_left _ _ d),
      Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left _ _ d))⟩
  have hBglue : ∀ {d}, B (C.glue d) ↔ B d := fun {d} => forall_congr' fun e =>
    imp_congr_left ⟨Setoid.trans' _ (circleSetoid_right _ _ d),
      Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right _ _ d))⟩
  show ∑ d with B d, A d * fallValue g j Γ ⟨d, 0⟩ = 0
  let G : Point Q.count → ZMod 2 := fun p => if B p.1 ∧ sheetLevel g p = j then
    (if g p.before < g p.place then A (C.next p.1) else A p.1) else 0
  have hGf : ∀ p, G (Q.flipPoint p) = G p := fun p => by
    obtain ⟨f₁, f₂⟩ := h.apply_flipPoint p
    have := h.height.step p
    simp only [G, fst_flipPoint, hBflip, (h.sheetLevel_eq p).2.1, f₁, f₂]
    rw [next_flip, hrot, next_apply, hrot]
    split_ifs <;> first | rfl | omega
  have hGg : ∀ p, G (Q.gluePoint p) = G p := fun p => by
    by_cases hk : C.kind p.1 = .glued
    · obtain ⟨g₁, g₂⟩ := h.apply_gluePoint hk
      have := h.height.step p
      have hk' : C.kind (C.next p.1) = .glued := (C.kind_next _).trans hk
      have e : A (C.glue p.1) = A (C.next p.1) := by
        rw [← hglue _ hk']
        exact congrArg A (C.next_glue_next _ hk).symm
      simp only [G, fst_gluePoint, hBglue, (h.sheetLevel_eq p).2.2, g₁, g₂, hglue _ hk, e]
      split_ifs <;> first | rfl | omega
    · rw [Q.gluePoint_eq_self hk]
  let S := (Finset.univ : Finset (Point Q.count)).filter fun p =>
    (B p.1 ∧ sheetLevel g p = j) ∧ g p.place < g p.before
  have hsum : ∑ p ∈ S, A p.1 * Γ p = 0 := by
    refine Eq.trans ?_ (hw G hGf hGg)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Point Q.count => (B p.1 ∧ sheetLevel g p = j) ∧ g p.place < g p.before)]
    let T := (Finset.univ : Finset (Point Q.count)).filter fun p =>
      (B p.1 ∧ sheetLevel g p = j) ∧ g p.before < g p.place
    rw [show (∑ p ∈ Finset.univ.filter fun p : Point Q.count =>
        ¬ ((B p.1 ∧ sheetLevel g p = j) ∧ g p.place < g p.before), w p * G p) =
        ∑ p ∈ T, w p * G p by
      refine (Finset.sum_subset (fun p hp => ?_) fun p hp hne => ?_).symm
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact fun e => by omega
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp hne
        have := h.height.step p
        rw [show G p = 0 from if_neg fun e => this.elim (fun _ => hne ⟨e, by omega⟩)
          fun _ => hp ⟨e, by omega⟩, mul_zero],
      show ∑ p ∈ T, w p * G p = ∑ p ∈ S, w (Q.gluePoint p) * G (Q.gluePoint p) by
        refine Finset.sum_equiv Q.gluePoint (fun p => ?_) fun p _ => by
          rw [Q.gluePoint_gluePoint]
        simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, fst_gluePoint, hBglue,
          (h.sheetLevel_eq p).2.2]
        refine and_congr_right fun hp => ?_
        rw [(h.apply_gluePoint (hBk hp.1)).1, (h.apply_gluePoint (hBk hp.1)).2],
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hG : G p = A p.1 := by simp [G, hp.1, show ¬ g p.before < g p.place by omega]
    rw [hGg, hG, show Γ p = w p + w (Q.gluePoint p) from if_pos (hBk hp.1.1)]
    ring
  refine Eq.trans (Eq.trans (Finset.sum_subset (Finset.filter_subset (fun d => j < g ⟨d, 0⟩) _)
    fun d hd hne => ?_).symm ?_) hsum
  · rw [fallValue_of_le (not_lt.1 fun hlt => hne (Finset.mem_filter.2 ⟨hd, hlt⟩)), mul_zero]
  symm
  refine Finset.sum_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp q hq e => ?_)
    (fun d hd => ?_) fun p hp => ?_
  all_goals simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at *
  · obtain ⟨i, hi, hv⟩ := h.bridge p.1 hp.1.1
    refine ⟨hp.1.1, ?_⟩
    have := (level_falling_iff hj hv).1 ⟨hp.1.2, hp.2⟩
    rw [hv, Fin.val_zero, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]
    omega
  · obtain ⟨d, a⟩ := p
    obtain ⟨d', b⟩ := q
    subst e
    obtain ⟨i, hi, hv⟩ := h.bridge d hp.1.1
    have h₁ := (level_falling_iff hj hv).1 ⟨hp.1.2, hp.2⟩
    have h₂ := (level_falling_iff hj hv).1 ⟨hq.1.2, hq.2⟩
    exact Point.ext_val rfl (by simp only at h₁ h₂ ⊢; omega)
  · obtain ⟨i, hi, hv⟩ := h.bridge d hd.1
    have h₀ := hd.2
    rw [hv, Fin.val_zero, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast] at h₀
    have h' := (level_falling_iff hj (p := ⟨d, ⟨i - j.toNat - 1, by omega⟩⟩) hv).2
      (by simp only; omega)
    exact ⟨_, ⟨⟨hd.1, h'.1⟩, h'.2⟩, rfl⟩
  · obtain ⟨i, hi, hv⟩ := h.bridge p.1 hp.1.1
    obtain ⟨d, a⟩ := p
    simp only at *
    congr 1
    symm
    have hlev := (level_falling_iff hj (p := ⟨d, a⟩) hv).1 ⟨hp.1.2, hp.2⟩
    simp only at hlev
    exact fallValue_corner_eq hv hlev hp.1.2 hp.2

open scoped Classical in
/-- Against values of the corners the falls beside edges that come into the boundary add up to
zero. -/
theorem sum_mul_fallValue_eq_zero (hj : 0 ≤ j) {A : Fin C.size → ZMod 2}
    (hrot : ∀ d, A (C.rot d) = A d)
    (hglue : ∀ d, C.kind d = .glued → A (C.next (C.glue d)) = A d) :
    ∑ d with C.kind d = .glued,
      A d * (if ∀ e, circleSetoid C.flip C.glue d e → C.kind e = .glued then 0
        else fallValue g j (glueSum w) ⟨d, 0⟩) = 0 := by
  set Γ := glueSum w
  have hΓ : ∀ p, Γ (Q.arc p) = Γ p := glueSum_arc harc
  have hΓg : ∀ p, Γ (Q.gluePoint p) = Γ p := glueSum_gluePoint w
  let B : Fin C.size → Prop := fun d => ∀ e, circleSetoid C.flip C.glue d e → C.kind e = .glued
  have hBk : ∀ {d}, B d → C.kind d = .glued := fun hd => hd _ (Setoid.refl' _ _)
  have hlast : ∀ d, fallValue g j Γ ⟨C.glue d, Fin.last _⟩ =
      fallValue g j Γ (Q.glueGap ⟨d, 0⟩) := fun d =>
    congrArg (fallValue g j Γ) (Place.ext_val rfl (by simp [glueGap, reverseGap, Q.count_glue]))
  -- every corner of a glued region counts twice
  have hall : ∑ d with C.kind d = .glued, A d * fallValue g j Γ ⟨d, 0⟩ = 0 := by
    refine Finset.sum_involution (fun d _ => C.next (C.glue d)) (fun d hd => ?_)
      (fun d hd _ e => ?_)
      (fun d hd => ?_) (fun d hd => ?_)
    · have hk : C.kind d = .glued := (Finset.mem_filter.1 hd).2
      rw [hglue d hk, h.fallValue_corner, hlast, h.fallValue_glueGap hΓ hΓg (x := ⟨d, 0⟩) hk,
        CharTwo.add_self_eq_zero]
    · have hk : C.kind d = .glued := (Finset.mem_filter.1 hd).2
      exact C.glue_not_sameCycle d hk (Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact e⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [next_apply, C.kind_next, C.kind_glue, hd]
    · have hk : C.kind d = .glued := (Finset.mem_filter.1 hd).2
      have hk' : C.kind (C.glue d) = .glued := (C.kind_glue d).trans hk
      have := C.next_glue_next (C.glue d) hk'
      rwa [C.glue_glue] at this
  have hbridge : ∑ d with B d, A d * fallValue g j Γ ⟨d, 0⟩ = 0 :=
    h.sum_bridge_mul_fallValue_eq_zero hw hj hrot hglue
  have hsplit : ∀ d, A d * (if B d then 0 else fallValue g j Γ ⟨d, 0⟩) =
      A d * fallValue g j Γ ⟨d, 0⟩ + if B d then A d * fallValue g j Γ ⟨d, 0⟩ else 0 := fun d => by
    split_ifs <;> simp [CharTwo.add_self_eq_zero]
  rw [Finset.sum_congr rfl fun d _ => hsplit d, Finset.sum_add_distrib, hall, zero_add,
    ← Finset.sum_filter, Finset.filter_filter]
  refine Eq.trans (Finset.sum_congr (Finset.filter_congr fun d _ => ?_) fun _ _ => rfl) hbridge
  exact and_iff_right_of_imp hBk

end IsSheetHeight

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
