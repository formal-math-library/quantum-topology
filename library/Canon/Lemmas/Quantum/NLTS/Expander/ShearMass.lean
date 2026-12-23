import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod

/-!
# Weights on the finite plane that are almost invariant under shears

If a non-negative weight on `(ZMod p)²` changes little under the four elementary shears and puts
little mass outside the centred box of half-width `p / 4`, then it puts little mass outside the
origin. This is the finite form of the ping-pong argument behind the relative property (T) of the
pair `(SL₂(ℤ) ⋉ ℤ², ℤ²)`.
-/

namespace NLTS.Expander

open Finset

variable {p : ℕ} [NeZero p]

/-- The centred representatives of a point of the finite plane lie in the box of half-width
`p / 4`. -/
def InBox (c : ZMod p × ZMod p) : Prop :=
  4 * |c.1.valMinAbs| < p ∧ 4 * |c.2.valMinAbs| < p

lemma valMinAbs_add_of_small {x y : ZMod p} (hx : 4 * |x.valMinAbs| < p)
    (hy : 4 * |y.valMinAbs| < p) : (x + y).valMinAbs = x.valMinAbs + y.valMinAbs := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨by simp, ?_⟩
  have h₁ := abs_add_le x.valMinAbs y.valMinAbs
  have h₂ := le_abs_self (x.valMinAbs + y.valMinAbs)
  have h₃ := neg_abs_le (x.valMinAbs + y.valMinAbs)
  exact ⟨by linarith, by linarith⟩

lemma valMinAbs_neg_of_small {x : ZMod p} (hx : 4 * |x.valMinAbs| < p) :
    (-x).valMinAbs = -x.valMinAbs := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨by simp, ?_⟩
  have h₂ := le_abs_self x.valMinAbs
  have h₃ := neg_abs_le x.valMinAbs
  exact ⟨by linarith, by linarith⟩

open Classical in
/-- Two opposite shears leave little mass on the open first and third quadrants of the box and on
its second axis. -/
theorem mass_quadrant_le (w : ZMod p × ZMod p → ℝ) (hw : ∀ c, 0 ≤ w c) {δ out : ℝ}
    (h₁ : ∀ S : Finset (ZMod p × ZMod p),
      ∑ c ∈ S, w c ≤ (∑ c ∈ S, w (c.1 + c.2, c.2)) + δ)
    (h₂ : ∀ S : Finset (ZMod p × ZMod p),
      ∑ c ∈ S, w c ≤ (∑ c ∈ S, w (c.1, c.2 + c.1)) + δ)
    (hout : ∑ c with ¬ InBox c, w c ≤ out) :
    ∑ c with InBox c ∧ (0 < c.1.valMinAbs * c.2.valMinAbs ∨
      (c.1.valMinAbs = 0 ∧ c.2.valMinAbs ≠ 0)), w c ≤ 2 * δ + out := by
  set X : ZMod p × ZMod p → ℤ := fun c ↦ c.1.valMinAbs with hX
  set Y : ZMod p × ZMod p → ℤ := fun c ↦ c.2.valMinAbs with hY
  set A := univ.filter fun c ↦ InBox c ∧ 0 ≤ X c * Y c ∧ Y c ≠ 0 with hA
  set B := univ.filter fun c ↦ InBox c ∧ 0 < X c * Y c with hB
  set R := univ.filter fun c ↦ 0 < X c * Y c with hR
  set T₁ : ZMod p × ZMod p → ZMod p × ZMod p := fun c ↦ (c.1 + c.2, c.2) with hT₁
  set T₂ : ZMod p × ZMod p → ZMod p × ZMod p := fun c ↦ (c.1, c.2 + c.1) with hT₂
  have hT₁inj : Set.InjOn T₁ A := by
    intro a _ b _ h
    simp only [hT₁, Prod.mk.injEq] at h
    exact Prod.ext (by simpa [h.2] using h.1) h.2
  have hT₂inj : Set.InjOn T₂ B := by
    intro a _ b _ h
    simp only [hT₂, Prod.mk.injEq] at h
    exact Prod.ext h.1 (by simpa [h.1] using h.2)
  have hA' : ∀ c ∈ A.image T₁, 0 < X c * Y c ∧ |Y c| ≤ |X c| := by
    simp only [mem_image, hA, mem_filter, mem_univ, true_and]
    rintro _ ⟨c, ⟨⟨hx, hy⟩, hxy, hy0⟩, rfl⟩
    have hsum : X (T₁ c) = X c + Y c := valMinAbs_add_of_small hx hy
    have hsame : Y (T₁ c) = Y c := rfl
    rw [hsum, hsame]
    rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · have : X c ≤ 0 := by
        by_contra hc
        exact absurd hxy (not_le.2 (mul_neg_of_pos_of_neg (not_le.1 hc) hneg))
      refine ⟨mul_pos_of_neg_of_neg (by omega) hneg, ?_⟩
      rw [abs_of_neg hneg, abs_of_neg (by omega)]; omega
    · have : 0 ≤ X c := by
        by_contra hc
        exact absurd hxy (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hc) hpos))
      refine ⟨mul_pos (by omega) hpos, ?_⟩
      rw [abs_of_pos hpos, abs_of_pos (by omega)]; omega
  have hB' : ∀ c ∈ B.image T₂, 0 < X c * Y c ∧ |X c| < |Y c| := by
    simp only [mem_image, hB, mem_filter, mem_univ, true_and]
    rintro _ ⟨c, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
    have hsum : Y (T₂ c) = Y c + X c := valMinAbs_add_of_small hy hx
    have hsame : X (T₂ c) = X c := rfl
    rw [hsum, hsame]
    rcases mul_pos_iff.1 hxy with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine ⟨mul_pos h (by omega), ?_⟩
      rw [abs_of_pos h, abs_of_pos (by omega)]; omega
    · refine ⟨mul_pos_of_neg_of_neg h (by omega), ?_⟩
      rw [abs_of_neg h, abs_of_neg (by omega)]; omega
  have hdisj : Disjoint (A.image T₁) (B.image T₂) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    exact absurd (hA' c hc).2 (not_le.2 (hB' c hc').2)
  have hsub : A.image T₁ ∪ B.image T₂ ⊆ R := by
    intro c hc
    simp only [hR, mem_filter, mem_univ, true_and]
    rcases mem_union.1 hc with h | h
    · exact (hA' c h).1
    · exact (hB' c h).1
  have hAB : (∑ c ∈ A, w c) + ∑ c ∈ B, w c ≤ (∑ c ∈ R, w c) + 2 * δ := by
    have e₁ := h₁ A
    have e₂ := h₂ B
    have e₃ : ∑ c ∈ A, w (T₁ c) = ∑ c ∈ A.image T₁, w c := (sum_image hT₁inj).symm
    have e₄ : ∑ c ∈ B, w (T₂ c) = ∑ c ∈ B.image T₂, w c := (sum_image hT₂inj).symm
    have e₅ : ∑ c ∈ A.image T₁ ∪ B.image T₂, w c ≤ ∑ c ∈ R, w c :=
      sum_le_sum_of_subset_of_nonneg hsub fun c _ _ ↦ hw c
    rw [sum_union hdisj, ← e₃, ← e₄] at e₅
    simp only [hT₁, hT₂] at e₅
    linarith
  have hRB : ∑ c ∈ R, w c ≤ (∑ c ∈ B, w c) + out := by
    rw [← sum_filter_add_sum_filter_not R InBox]
    refine add_le_add (le_of_eq (sum_congr ?_ fun c _ ↦ rfl))
      (le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ ↦ hw c) hout)
    · ext c; simp [hR, hB, and_comm]
    · intro c; simp +contextual
  have hgoal : ∑ c with InBox c ∧ (0 < c.1.valMinAbs * c.2.valMinAbs ∨
      (c.1.valMinAbs = 0 ∧ c.2.valMinAbs ≠ 0)), w c ≤ ∑ c ∈ A, w c := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ ↦ hw c
    intro c
    simp only [hA, mem_filter, mem_univ, true_and, hX, hY]
    rintro ⟨hb, h | ⟨h, h'⟩⟩
    · exact ⟨hb, h.le, fun e ↦ by simp [e] at h⟩
    · exact ⟨hb, by simp [h], h'⟩
  linarith

open Classical in
/-- A weight on the finite plane that is almost invariant under the four elementary shears and
small outside the box is small outside the origin. -/
theorem mass_nonzero_le (w : ZMod p × ZMod p → ℝ) (hw : ∀ c, 0 ≤ w c) {δ out : ℝ}
    (h₁ : ∀ S : Finset (ZMod p × ZMod p),
      ∑ c ∈ S, w c ≤ (∑ c ∈ S, w (c.1 + c.2, c.2)) + δ)
    (h₁' : ∀ S : Finset (ZMod p × ZMod p),
      ∑ c ∈ S, w c ≤ (∑ c ∈ S, w (c.1 - c.2, c.2)) + δ)
    (h₂ : ∀ S : Finset (ZMod p × ZMod p),
      ∑ c ∈ S, w c ≤ (∑ c ∈ S, w (c.1, c.2 + c.1)) + δ)
    (h₂' : ∀ S : Finset (ZMod p × ZMod p),
      ∑ c ∈ S, w c ≤ (∑ c ∈ S, w (c.1, c.2 - c.1)) + δ)
    (hout : ∑ c with ¬ InBox c, w c ≤ out) :
    ∑ c with c ≠ 0, w c ≤ 6 * δ + 4 * out := by
  -- The exchange of the two coordinates, and the reflection in the first axis.
  let sw : ZMod p × ZMod p ≃ ZMod p × ZMod p := Equiv.prodComm _ _
  let re : ZMod p × ZMod p ≃ ZMod p × ZMod p := Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)
  have pull (e : ZMod p × ZMod p ≃ ZMod p × ZMod p) (T T' : ZMod p × ZMod p → ZMod p × ZMod p)
      (hT : ∀ S : Finset (ZMod p × ZMod p), ∑ c ∈ S, w c ≤ (∑ c ∈ S, w (T' c)) + δ)
      (hc : ∀ c, e (T c) = T' (e c)) (S : Finset (ZMod p × ZMod p)) :
      ∑ c ∈ S, w (e c) ≤ (∑ c ∈ S, w (e (T c))) + δ := by
    simp_rw [hc]
    simpa [sum_map] using hT (S.map e.toEmbedding)
  have box_sw : ∀ c, InBox (sw c) ↔ InBox c := fun c ↦ by simp [sw, InBox, and_comm]
  have small_neg : ∀ x : ZMod p,
      4 * |(-x).valMinAbs| < p ↔ 4 * |x.valMinAbs| < p := by
    intro x
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := valMinAbs_neg_of_small h
      rw [neg_neg] at this
      rwa [this, abs_neg]
    · rwa [valMinAbs_neg_of_small h, abs_neg]
  have box_re : ∀ c, InBox (re c) ↔ InBox c := fun c ↦ by simp [re, InBox, small_neg]
  have out_e (e : ZMod p × ZMod p ≃ ZMod p × ZMod p) (he : ∀ c, InBox (e c) ↔ InBox c) :
      ∑ c with ¬ InBox c, w (e c) ≤ out := by
    refine le_trans (le_of_eq ?_) hout
    exact sum_equiv e (by simp [he]) (by simp)
  have q₁ := mass_quadrant_le w hw h₁ h₂ hout
  have q₂ := mass_quadrant_le (fun c ↦ w (sw c)) (fun c ↦ hw _)
    (pull sw (fun c ↦ (c.1 + c.2, c.2)) (fun c ↦ (c.1, c.2 + c.1)) h₂ fun c ↦ by simp [sw])
    (pull sw (fun c ↦ (c.1, c.2 + c.1)) (fun c ↦ (c.1 + c.2, c.2)) h₁ fun c ↦ by simp [sw])
    (out_e sw box_sw)
  have q₃ := mass_quadrant_le (fun c ↦ w (re c)) (fun c ↦ hw _)
    (pull re (fun c ↦ (c.1 + c.2, c.2)) (fun c ↦ (c.1 - c.2, c.2)) h₁' fun c ↦ by simp [re])
    (pull re (fun c ↦ (c.1, c.2 + c.1)) (fun c ↦ (c.1, c.2 - c.1)) h₂'
      fun c ↦ by simp [re, sub_eq_add_neg, add_comm])
    (out_e re box_re)
  set P : ZMod p × ZMod p → Prop := fun c ↦ InBox c ∧ (0 < c.1.valMinAbs * c.2.valMinAbs ∨
      (c.1.valMinAbs = 0 ∧ c.2.valMinAbs ≠ 0)) with hP
  change ∑ c with P c, w c ≤ _ at q₁
  change ∑ c with P c, w (sw c) ≤ _ at q₂
  change ∑ c with P c, w (re c) ≤ _ at q₃
  have e₂ : ∑ c with P (sw c), w c = ∑ c with P c, w (sw c) :=
    sum_equiv sw (fun c ↦ by simp) (fun c _ ↦ by simp [sw])
  have e₃ : ∑ c with P (re c), w c = ∑ c with P c, w (re c) :=
    sum_equiv re (fun c ↦ by simp) (fun c _ ↦ by simp [re, Prod.map])
  have cover : ∀ c : ZMod p × ZMod p, c ≠ 0 →
      ¬ InBox c ∨ P c ∨ P (sw c) ∨ P (re c) := by
    intro c hc
    by_cases hb : InBox c
    swap
    · exact Or.inl hb
    refine Or.inr ?_
    rcases lt_trichotomy (c.1.valMinAbs * c.2.valMinAbs) 0 with h | h | h
    · refine Or.inr (Or.inr ⟨(box_re c).2 hb, Or.inl ?_⟩)
      simp only [re, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
        Equiv.neg_apply, valMinAbs_neg_of_small hb.2]
      linarith
    · rcases mul_eq_zero.1 h with h' | h'
      · refine Or.inl ⟨hb, Or.inr ⟨h', fun h'' ↦ hc ?_⟩⟩
        exact Prod.ext ((ZMod.valMinAbs_eq_zero _).1 h') ((ZMod.valMinAbs_eq_zero _).1 h'')
      · refine Or.inr (Or.inl ⟨(box_sw c).2 hb, Or.inr ⟨h', fun h'' ↦ hc ?_⟩⟩)
        exact Prod.ext ((ZMod.valMinAbs_eq_zero _).1 h'') ((ZMod.valMinAbs_eq_zero _).1 h')
    · exact Or.inl ⟨hb, Or.inl h⟩
  have hsub : (univ.filter fun c : ZMod p × ZMod p ↦ c ≠ 0) ⊆
      (univ.filter fun c ↦ ¬ InBox c) ∪ univ.filter P ∪ (univ.filter fun c ↦ P (sw c)) ∪
        univ.filter fun c ↦ P (re c) := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases cover c hc with h | h | h | h <;> simp [h]
  have le_union (s t : Finset (ZMod p × ZMod p)) :
      ∑ c ∈ s ∪ t, w c ≤ (∑ c ∈ s, w c) + ∑ c ∈ t, w c := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun c _ ↦ hw c)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun c _ _ ↦ hw c).trans ?_
  refine (le_union _ _).trans ((add_le_add (le_union _ _) le_rfl).trans
    ((add_le_add (add_le_add (le_union _ _) le_rfl) le_rfl).trans ?_))
  linarith

end NLTS.Expander
