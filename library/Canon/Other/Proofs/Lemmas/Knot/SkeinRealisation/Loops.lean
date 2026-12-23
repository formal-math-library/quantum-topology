import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.Ring.Star

/-!
# Closed curves from smooth pieces

Smooth pieces, each of which continues into the next one for an involution of the pieces, close
up to smooth curves of period one, each made of one piece or of two.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two smooth functions that agree near `m` make up one smooth function. -/
lemma contDiff_ite_lt {f g : ℝ → E} {m η : ℝ} (hη : 0 < η) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h : ∀ x, |x - m| < η → f x = g x) :
    ContDiff ℝ ∞ fun x => if x < m then f x else g x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_trichotomy x m with hx | rfl | hx
  · refine hf.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hx] with y hy using if_pos hy
  · refine hf.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x hη] with y hy
    split_ifs
    · rfl
    · exact (h y hy).symm
  · refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hx] with y hy using if_neg hy.not_gt

section Fract

variable {H : ℝ → E} {l η : ℝ} (hl : 0 < l) (hper : ∀ x, |x| < η → H (x + l) = H x)

include hper in
/-- A smooth function that repeats itself near the ends of `[0, l]` closes up. -/
lemma contDiff_mul_fract (hη : 0 < η) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ fun y => H (l * Int.fract y) := by
  refine contDiff_iff_contDiffAt.2 fun y₀ => ?_
  refine (hH.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)) :
    ContDiff ℝ ∞ fun y => H (l * (y - ⌊y₀⌋))).contDiffAt.congr_of_eventuallyEq ?_
  have h₁ : ∀ᶠ y : ℝ in 𝓝 y₀, y < (⌊y₀⌋ : ℝ) + 1 :=
    eventually_lt_nhds (Int.lt_floor_add_one y₀)
  have h₂ : ∀ᶠ y in 𝓝 y₀, (⌊y₀⌋ : ℝ) ≤ y ∨ |l * (y - ⌊y₀⌋)| < η ∧ (⌊y₀⌋ : ℝ) - 1 < y := by
    rcases (Int.floor_le y₀).eq_or_lt with h | h
    · refine Eventually.mono ?_ fun _ hy => Or.inr hy
      refine (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_).and
        (eventually_gt_nhds (by linarith))
      simpa [h] using hη
    · filter_upwards [eventually_gt_nhds h] with y hy using Or.inl hy.le
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  simp only [Function.comp_apply]
  rcases le_or_gt (⌊y₀⌋ : ℝ) y with h | h
  · rw [Int.fract, (Int.floor_eq_iff (z := ⌊y₀⌋)).2 ⟨h, hy₁⟩]
  · obtain ⟨hy, hlo⟩ := hy₂.resolve_left h.not_ge
    rw [Int.fract, (Int.floor_eq_iff (z := ⌊y₀⌋ - 1)).2 ⟨by push_cast; linarith,
      by push_cast; linarith⟩, ← hper _ hy]
    congr 1
    push_cast; ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hl hper in
/-- Reducing the parameter modulo the length does not change the values near one period. -/
lemma mul_fract_div_eq (hηl : η ≤ l) {x : ℝ} (hx : x ∈ Ioo (-η) l) :
    H (l * Int.fract (x / l)) = H x := by
  rcases le_or_gt 0 x with h | h
  · rw [Int.fract_eq_self.2 ⟨div_nonneg h hl.le, (div_lt_one hl).2 hx.2⟩]
    field_simp
  · have hfr : Int.fract (x / l) = x / l + 1 := by
      refine Int.fract_eq_iff.2 ⟨?_, ?_, -1, by push_cast; ring⟩
      · linarith [(le_div_iff₀ hl).2 (show -1 * l ≤ x by linarith [hx.1])]
      · linarith [div_neg_of_neg_of_pos h hl]
    rw [hfr, ← hper x (abs_lt.2 ⟨hx.1, by linarith [hx.1]⟩)]
    congr 1
    field_simp

end Fract

/-- Pieces that continue into one another along an involution close up to periodic curves: the
piece `β` runs on the curve `k β` from `o β` with speed `μ β`, and every parameter lies on
exactly one piece. -/
theorem exists_loops {σ : Type*} [Finite σ] {π : σ → σ} (hπ : Involutive π) {l : σ → ℝ} {η : ℝ}
    (hη : 0 < η) (hηl : ∀ β, η ≤ l β) {S : σ → ℝ → E} (hS : ∀ β, ContDiff ℝ ∞ (S β))
    (hjoin : ∀ β x, |x| < η → S β (x + l β) = S (π β) x) :
    ∃ (m : ℕ) (f : Fin m → ℝ → E) (k : σ → Fin m) (o μ : σ → ℝ),
      (∀ i, ContDiff ℝ ∞ (f i) ∧ Periodic (f i) 1) ∧
      (∀ β, 0 < μ β ∧ k (π β) = k β ∧ ∃ n : ℤ, o β + μ β * l β = o (π β) + n) ∧
      (∀ β, ∀ x ∈ Ioo (-η) (l β), f (k β) (o β + μ β * x) = S β x) ∧
      (∀ i y, ∃ β, ∃ a ∈ Ico 0 (l β), k β = i ∧ ∃ n : ℤ, y = o β + μ β * a + n) ∧
      ∀ β β' a a', a ∈ Ico 0 (l β) → a' ∈ Ico 0 (l β') → k β = k β' →
        (∃ n : ℤ, o β + μ β * a = o β' + μ β' * a' + n) → β = β' ∧ a = a' := by
  classical
  have hl : ∀ β, 0 < l β := fun β => hη.trans_le (hηl β)
  obtain ⟨N, ⟨key⟩⟩ := Finite.exists_equiv_fin σ
  let R := {β : σ // key β ≤ key (π β)}
  have : Fintype R := Fintype.ofFinite R
  have hrep : ∀ β, ¬ key β ≤ key (π β) → key (π β) ≤ key (π (π β)) := fun β h => by
    rw [hπ β]; exact (not_le.1 h).le
  have hfix : ∀ r : R, π r ≠ r → ¬ key (π r) ≤ key (π (π r)) := fun r h hle => by
    rw [hπ] at hle
    exact h (key.injective (le_antisymm hle r.2))
  let q : σ → R := fun β => if h : key β ≤ key (π β) then ⟨β, h⟩ else ⟨π β, hrep β h⟩
  let T : R → ℝ := fun r => if π r = r then l r else l r + l (π r)
  have hT : ∀ r : R, 0 < T r := fun r => by
    have := hl r; have := hl (π r)
    simp only [T]; split_ifs <;> linarith
  have hTl : ∀ r : R, l r ≤ T r := fun r => by
    have := hl (π r)
    simp only [T]; split_ifs <;> linarith
  let start : σ → ℝ := fun β => if key β ≤ key (π β) then 0 else l (π β)
  let H : R → ℝ → E := fun r x => if x < l r then S r x else S (π r) (x - l r)
  have hjoin' : ∀ β x, |x - l β| < η → S β x = S (π β) (x - l β) := fun β x hx => by
    simpa using hjoin β _ hx
  have hH : ∀ r : R, ContDiff ℝ ∞ (H r) := fun r =>
    contDiff_ite_lt hη (hS _) ((hS _).comp (contDiff_id.sub contDiff_const)) (hjoin' r)
  have hper : ∀ (r : R) x, |x| < η → H r (x + T r) = H r x := by
    intro r x hx
    obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
    have h₀ : x < l r := by linarith [hηl r]
    simp only [H, if_pos h₀, T]
    by_cases hfx : π r = r
    · simp only [if_pos hfx]
      split_ifs with h
      · rw [hjoin r x hx, hfx]
      · rw [add_sub_cancel_right, hfx]
    · simp only [if_neg hfx]
      rw [if_neg (by linarith [hηl (π r)]),
        show x + (l r + l (π r)) - l r = x + l (π r) by ring, hjoin _ _ hx, hπ]
  -- the place of a point of a piece on its curve
  have hplace : ∀ β, ∀ x ∈ Ioo (-η) (l β), start β + x ∈ Ioo (-η) (T (q β)) ∧
      H (q β) (start β + x) = S β x := by
    intro β x hx
    by_cases h : key β ≤ key (π β)
    · simp only [q, start, if_pos h, dif_pos h, zero_add, H, if_pos hx.2, and_true]
      exact ⟨hx.1, hx.2.trans_le (hTl ⟨β, h⟩)⟩
    · have hne : β ≠ π β := fun e => h (by rw [← e])
      simp only [q, start, if_neg h, dif_neg h, T, H, hπ β, if_neg hne, mem_Ioo]
      refine ⟨⟨by linarith [hx.1, hl (π β)], by linarith [hx.2]⟩, ?_⟩
      split_ifs with hlt
      · rw [add_comm, hjoin _ _ (abs_lt.2 ⟨hx.1, by linarith⟩), hπ]
      · rw [add_sub_cancel_left]
  let e := Fintype.equivFin R
  refine ⟨_, fun i y => H (e.symm i) (T (e.symm i) * Int.fract y), fun β => e (q β),
    fun β => start β / T (q β), fun β => (T (q β))⁻¹, fun i => ⟨contDiff_mul_fract
      (hper _) hη (hH _), fun y => by simp⟩, fun β => ?_, fun β x hx => ?_, fun i y => ?_,
      fun β β' a a' ha ha' hk => ?_⟩
  · have hq : q (π β) = q β := by
      by_cases h : key β ≤ key (π β)
      · by_cases hfx : π β = β
        · rw [hfx]
        · exact Subtype.ext (by simp only [q, dif_pos h, dif_neg (hfix ⟨β, h⟩ hfx), hπ β])
      · exact Subtype.ext (by simp only [q, dif_neg h, dif_pos (hrep β h)])
    refine ⟨inv_pos.2 (hT _), congrArg e hq, ?_⟩
    by_cases hfx : π β = β
    · have h : key β ≤ key (π β) := by rw [hfx]
      exact ⟨1, by simp [q, start, T, hfx, (hl β).ne']⟩
    · by_cases h : key β ≤ key (π β)
      · refine ⟨0, ?_⟩
        simp [hq, start, if_pos h, if_neg (hfix ⟨β, h⟩ hfx), hπ β, div_eq_inv_mul]
      · refine ⟨1, ?_⟩
        simp only [hq, start, if_neg h, if_pos (hrep β h)]
        have hne : β ≠ π β := fun e => hfx e.symm
        have := hl β; have := hl (π β)
        simp only [q, dif_neg h, T, hπ β, if_neg hne]
        field_simp
        push_cast; ring
  · obtain ⟨hmem, hval⟩ := hplace β x hx
    simp only [Equiv.symm_apply_apply]
    rw [show start β / T (q β) + (T (q β))⁻¹ * x = (start β + x) / T (q β) by ring,
      mul_fract_div_eq (hT _) (hper _) ((hηl _).trans (hTl _)) hmem, hval]
  · set r := e.symm i
    set u := T r * Int.fract y with hu
    have hu₀ : 0 ≤ u := mul_nonneg (hT r).le (Int.fract_nonneg y)
    have hu₁ : u < T r := mul_lt_of_lt_one_right (hT r) (Int.fract_lt_one y)
    have hy : ∀ β, q β = r → ∀ a, start β + a = u →
        ∃ n : ℤ, y = start β / T (q β) + (T (q β))⁻¹ * a + n := fun β hβ a ha => by
      refine ⟨⌊y⌋, ?_⟩
      have := (hT r).ne'
      have hy := Int.fract_add_floor y
      rw [hβ, show start β / T r + (T r)⁻¹ * a = (start β + a) / T r by ring, ha, hu]
      field_simp
      linarith
    rcases lt_or_ge u (l r) with h | h
    · have hq : q r = r := Subtype.ext (by simp only [q, dif_pos r.2])
      exact ⟨r, u, ⟨hu₀, h⟩, by simp [hq, r], hy r hq u (by simp [start, r.2])⟩
    · have hne : π r ≠ r := fun e => by simp [T, e] at hu₁; linarith
      have hq : q (π r) = r := Subtype.ext (by simp only [q, dif_neg (hfix r hne), hπ r.1])
      refine ⟨π r, u - l r, ⟨by linarith, ?_⟩, by simp [hq, r], hy _ hq _ ?_⟩
      · simp only [T, if_neg hne] at hu₁; linarith
      · simp [start, if_neg (hfix r hne), hπ r.1]
  · intro hn
    obtain ⟨n, hn⟩ := hn
    have hq : q β = q β' := e.injective hk
    have hsum : ∀ β, ∀ a ∈ Ico 0 (l β),
        Int.fract (start β / T (q β) + (T (q β))⁻¹ * a) = (start β + a) / T (q β) := by
      intro β a ha
      obtain ⟨⟨-, h₁⟩, -⟩ := hplace β a ⟨by linarith [ha.1], ha.2⟩
      have h₀ : 0 ≤ start β + a := add_nonneg
        (by simp only [start]; split_ifs <;> linarith [hl (π β)]) ha.1
      rw [show start β / T (q β) + (T (q β))⁻¹ * a = (start β + a) / T (q β) by ring]
      exact Int.fract_eq_self.2 ⟨div_nonneg h₀ (hT _).le, (div_lt_one (hT _)).2 h₁⟩
    have heq : start β + a = start β' + a' := by
      have := congrArg Int.fract hn
      rw [Int.fract_add_intCast, hsum β a ha, hsum β' a' ha', hq] at this
      exact (div_left_inj' (hT _).ne').1 this
    simp only [mem_Ico] at ha ha'
    replace hq := congrArg Subtype.val hq
    simp only [q] at hq
    simp only [start] at heq
    by_cases h : key β ≤ key (π β) <;> by_cases h' : key β' ≤ key (π β') <;>
      simp only [h, h', dite_true, dite_false, if_true, if_false] at hq heq
    · exact ⟨hq, by linarith⟩
    · subst hq; linarith
    · subst hq; linarith
    · obtain rfl := hπ.injective hq
      exact ⟨rfl, by linarith⟩

end Canon
