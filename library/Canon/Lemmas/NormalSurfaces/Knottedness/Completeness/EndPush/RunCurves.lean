/-
The marks of one old curve are on one curve of the pushed surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.Runs

/-!
# One curve round each old curve

Round each old curve that is not beside the lakes the runs of a surface pushed off end lakes make
exactly one curve, as the marks of two following points are joined straight or through the squares
between them.

## Main results

* `PatternedComplex.Pattern.IsEndLakes.sameCurve_of_markOwner_eq`: one curve for an old one.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndLakes

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {K : Finset (Fin C.size)}
  {s : Point P.count → Bool} {b : Bool} (hK : P.IsEndLakes s b K) (hS : C.HasSteadyBridges)
  (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s)

include hK hS hcap hs

/-- A mark whose run follows the rims of squares is on the curve of the mark that follows it. -/
private theorem sameCurve_of_rims {k : ℕ} {t' : Fin (C.cut P).size}
    (ht' : bandEndTail (P.endBand s b K) t')
    (IH : ∀ j < k, ∀ {q : Point P.count} {t : Fin (C.cut P).size}
      (ht : bandEndTail (P.endBand s b K) t), s q = b → P.IsMarkAt s b K q t →
      P.IsMarkAt s b K ((fun x => P.flipPoint (P.arc x))^[j] q) t' →
      circleSetoid (hK.endRun hS hcap hs).arc (hK.endRun hS hcap hs).flipPoint
        (tailPoint ht) (tailPoint ht')) :
    ∀ j, ∀ (x : Point P.count), j ≤ k → 0 < j → s x = b → x.2.1 = 0 →
      IsEndVertical K x.1 → IsEndRim K (C.rot (C.rot x.1)) →
      P.IsMarkAt s b K ((fun x => P.flipPoint (P.arc x))^[j] x) t' →
      ∀ {u} (hu : bandEndTail (P.endBand s b K) u) {n : ℕ},
        (C.cut P).next^[n] ((C.cut P).flip u) = cutEquiv P (.seg ⟨C.rot (C.rot x.1), 0⟩) →
        (∀ i, 0 < i → i ≤ n → P.endBand s b K ((C.cut P).next^[i] ((C.cut P).flip u))) →
        circleSetoid (hK.endRun hS hcap hs).arc (hK.endRun hS hcap hs).flipPoint
          (tailPoint hu) (tailPoint ht') := by
  set h := (hK.isEdgeBand hS hcap hs).isRunMarking
  set σ := fun x => P.flipPoint (P.arc x) with hσ
  have hsσ : ∀ x, s x = b → s (σ x) = b := fun x hx => by
    simp only [hσ, hs.flip, hs.arc, hx, Bool.not_not]
  intro j
  induction j with
  | zero => omega
  | succ j ihj =>
    intro x hjk _ hx h0 hv hr hmx u hu n hn hb
    obtain ⟨hw, -, harc⟩ := hK.of_isEndRim_rot_rot hS hcap hs hv hr
    set w := C.rot (C.rot (C.flip (C.rot (C.rot x.1)))) with hw₀
    obtain ⟨-, -, aw, -⟩ := hK.of_isEndVertical hS hcap hs hw
    have hσx : σ x = ⟨w, ⟨0, aw⟩⟩ := by
      have a : 0 < P.count x.1 := h0 ▸ x.2.2
      show P.flipPoint (P.arc x) = _
      rw [show x = ⟨x.1, ⟨0, a⟩⟩ from Point.ext_val rfl h0, harc a aw, P.flipPoint_flipPoint]
    have hzero : P.count (C.rot (C.rot x.1)) = 0 := hK.count_eq_zero hr
    have hn₁ : (C.cut P).next^[n + 1] ((C.cut P).flip u) =
        cutEquiv P (.seg ⟨C.rot (C.rot w), 0⟩) := by
      rw [Function.iterate_succ_apply', hn, next_apply, cut_flip, show P.cutFlip
        (.seg ⟨C.rot (C.rot x.1), 0⟩) = .seg ⟨C.flip (C.rot (C.rot x.1)), 0⟩ from
          congrArg CutDart.seg (Place.ext_val rfl (by simp [hzero])), rot_seg_zero, hw₀,
        C.rot_rot_rot]
    have hrw : IsEndRim K (C.rot w) := by
      rw [hw₀, C.rot_rot_rot, isEndRim_flip]
      exact hr
    rw [Function.iterate_succ_apply] at hmx
    by_cases hr' : IsEndRim K (C.rot (C.rot w))
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [Function.iterate_zero_apply, hσx] at hmx
        rcases hmx.2 with ⟨hnv, -⟩ | ⟨-, -, d, hd, rfl⟩
        · exact absurd ⟨rfl, hw⟩ hnv
        · rcases hd with rfl | rfl
          exacts [absurd hrw ((hK.bandEndTail_rot_iff hS hcap hs hw).1.1 ht'),
            absurd hr' ((hK.bandEndTail_rot_iff hS hcap hs hw).2.1 ht')]
      · refine ihj (σ x) (by omega) hj (hsσ x hx) (by rw [hσx]) (by rw [hσx]; exact hw)
          (by rw [hσx]; exact hr') hmx hu (n := n + 1) (by rw [hσx]; exact hn₁) fun i hi hi' => ?_
        rcases Nat.le_or_eq_of_le_succ hi' with hi' | rfl
        · exact hb i hi hi'
        · rw [hn₁, hK.endBand_seg_zero_iff hS hcap hs]
          exact Or.inl hr'
    · have h₂ := (hK.bandEndTail_rot_iff hS hcap hs hw).2.2 hr'
      refine Setoid.trans' _ (h.sameCurve_of_iterate_next hu h₂ hn₁ hb)
        (IH j (by omega) h₂ (hsσ x hx)
          ⟨h₂, Or.inr ⟨by rw [hσx], by rw [hσx]; exact hw, _, Or.inr rfl, by rw [hσx]⟩⟩ hmx)

/-- **Marks of one old curve are on one curve of the pushed surface.** -/
theorem sameCurve_of_isMarkAt (k : ℕ) : ∀ {q : Point P.count} {t t' : Fin (C.cut P).size}
    (ht : bandEndTail (P.endBand s b K) t) (ht' : bandEndTail (P.endBand s b K) t'), s q = b →
    P.IsMarkAt s b K q t → P.IsMarkAt s b K ((fun x => P.flipPoint (P.arc x))^[k] q) t' →
    circleSetoid (hK.endRun hS hcap hs).arc (hK.endRun hS hcap hs).flipPoint
      (tailPoint ht) (tailPoint ht') := by
  set h := (hK.isEdgeBand hS hcap hs).isRunMarking
  set σ := fun x => P.flipPoint (P.arc x) with hσ
  set R := circleSetoid (hK.endRun hS hcap hs).arc (hK.endRun hS hcap hs).flipPoint
  have hsσ : ∀ x, s x = b → s (σ x) = b := fun x hx => by
    simp only [hσ, hs.flip, hs.arc, hx, Bool.not_not]
  have corner : ∀ v, IsEndVertical K v →
      ∀ (h₁ : bandEndTail (P.endBand s b K) (cutEquiv P (.seg ⟨C.rot v, 0⟩)))
        (h₂ : bandEndTail (P.endBand s b K) (cutEquiv P (.seg ⟨C.rot (C.rot v), 0⟩))),
        R (tailPoint h₁) (tailPoint h₂) := fun v _ h₁ h₂ =>
    h.sameCurve_of_iterate_next h₁ h₂ (n := 0) (by
      rw [Function.iterate_one, next_apply, (C.cut P).flip_flip, rot_seg_zero]) fun j hj hj' => by
        omega
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro q t t' ht ht' hq hm hm'
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases hm.2 with ⟨hv, rfl⟩ | ⟨h0, hv, d, hd, rfl⟩ <;>
      rcases hm'.2 with ⟨hv', rfl⟩ | ⟨h0', hv', d', hd', rfl⟩
    · exact Setoid.refl' _ _
    · exact absurd ⟨h0', hv'⟩ hv
    · exact absurd ⟨h0, hv⟩ hv'
    · rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl
      exacts [Setoid.refl' _ _, corner _ hv ht ht', Setoid.symm' _ (corner _ hv ht' ht),
        Setoid.refl' _ _]
  have chain := hK.sameCurve_of_rims hS hcap hs (k := k) ht'
    fun j hj {_ _} h₁ hq h₂ h₃ => IH j hj h₁ ht' hq h₂ h₃
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  -- a mark whose run goes round the arc
  have round : ∀ {u} (hu : bandEndTail (P.endBand s b K) u) {n : ℕ},
      (C.cut P).next^[n] ((C.cut P).flip u) = cutEquiv P (.along q) →
      (∀ j, 0 < j → j ≤ n → P.endBand s b K ((C.cut P).next^[j] ((C.cut P).flip u))) →
      ¬ (q.2.1 = 0 ∧ IsEndVertical K q.1 ∧ IsEndRim K (C.rot (C.rot q.1))) →
      R (tailPoint hu) (tailPoint ht') := fun {u} hu {n} hn hb hsq => by
    obtain ⟨t₁, ht₁, hm₁, hR⟩ := hK.exists_isMarkAt_of_run hS hcap hs hu hq hn hb hsq
    rw [Function.iterate_succ_apply] at hm'
    exact Setoid.trans' _ hR (IH k' (by omega) ht₁ ht' (hsσ q hq) hm₁ hm')
  have halong : P.endBand s b K (cutEquiv P (.along q)) := (endBand_cutEquiv _).2 hq
  rcases hm.2 with ⟨hv, rfl⟩ | ⟨h0, hv, d, hd, rfl⟩
  · refine round ht (n := 1) ?_ (fun j hj hj' => ?_) fun e => hv ⟨e.1, e.2.1⟩
    · rw [Function.iterate_one, next_apply, (C.cut P).flip_flip, cut_rot_seg_place,
        P.flipPoint_flipPoint]
    · obtain rfl : j = 1 := by omega
      rw [Function.iterate_one, next_apply, (C.cut P).flip_flip, cut_rot_seg_place,
        P.flipPoint_flipPoint]
      exact halong
  obtain ⟨h₁iff, h₂iff⟩ := hK.bandEndTail_rot_iff hS hcap hs hv
  have second : ∀ h₂ : bandEndTail (P.endBand s b K) (cutEquiv P (.seg ⟨C.rot (C.rot q.1), 0⟩)),
      R (tailPoint h₂) (tailPoint ht') := fun h₂ => by
    have a : 0 < P.count q.1 := h0 ▸ q.2.2
    have e₁ : (C.cut P).next^[1] ((C.cut P).flip (cutEquiv P (.seg ⟨C.rot (C.rot q.1), 0⟩))) =
        cutEquiv P (.seg ⟨q.1, 0⟩) := by
      rw [Function.iterate_one, next_apply, (C.cut P).flip_flip, rot_seg_zero, C.rot_rot_rot]
    have e₂ : (C.cut P).next^[2] ((C.cut P).flip (cutEquiv P (.seg ⟨C.rot (C.rot q.1), 0⟩))) =
        cutEquiv P (.along q) := by
      rw [Function.iterate_succ_apply', e₁, next_apply, cut_flip, show P.cutFlip
        (.seg ⟨q.1, 0⟩) = .seg (P.flipPoint q).place from congrArg CutDart.seg (Place.ext_val
          (by simp [Point.place]) ?_), cut_rot_seg_place, P.flipPoint_flipPoint]
      simp [Point.place, val_flipPoint, h0]
      omega
    refine round h₂ e₂ (fun j hj hj' => ?_) fun e => (h₂iff.1 h₂) e.2.2
    rcases Nat.le_or_eq_of_le_succ hj' with hj' | rfl
    · obtain rfl : j = 1 := by omega
      rw [e₁, hK.endBand_seg_zero_iff hS hcap hs]
      exact Or.inr hv
    · rw [e₂]
      exact halong
  rcases hd with rfl | rfl
  · by_cases hr : IsEndRim K (C.rot (C.rot q.1))
    · refine chain (k' + 1) q le_rfl (Nat.succ_pos _) hq h0 hv hr hm' ht (n := 1) ?_
        fun j hj hj' => ?_
      · rw [Function.iterate_one, next_apply, (C.cut P).flip_flip, rot_seg_zero]
      · obtain rfl : j = 1 := by omega
        rw [Function.iterate_one, next_apply, (C.cut P).flip_flip, rot_seg_zero,
          hK.endBand_seg_zero_iff hS hcap hs]
        exact Or.inl hr
    · exact Setoid.trans' _ (corner _ hv ht (h₂iff.2 hr)) (second _)
  · exact second ht

/-- **Points of one old curve are on one curve of the pushed surface.** -/
theorem sameCurve_of_markOwner_eq {p q : Point (hK.endRun hS hcap hs).count}
    (h : P.markOwner K p = P.markOwner K q) :
    circleSetoid (hK.endRun hS hcap hs).arc (hK.endRun hS hcap hs).flipPoint p q := by
  set hr := (hK.isEdgeBand hS hcap hs).isRunMarking
  obtain ⟨x, hx, hmx, hox⟩ := hK.exists_isMarkAt hS hcap hs (hr.tail_markEnd p)
  obtain ⟨y, hy, hmy, hoy⟩ := hK.exists_isMarkAt hS hcap hs (hr.tail_markEnd q)
  have hxy : circleSetoid P.arc P.flipPoint x y :=
    Quotient.exact (Option.some_injective _ (hox.symm.trans (h.trans hoy)))
  obtain ⟨k, rfl⟩ := exists_iterate_flipPoint_arc hs hx hy hxy
  exact Setoid.trans' _ (hr.sameCurve_tailPoint p) (Setoid.trans' _
    (hK.sameCurve_of_isMarkAt hS hcap hs k (hr.tail_markEnd p) (hr.tail_markEnd q) hx hmx hmy)
    (Setoid.symm' _ (hr.sameCurve_tailPoint q)))

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndLakes
