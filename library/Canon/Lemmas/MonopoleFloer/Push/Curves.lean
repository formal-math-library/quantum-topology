/-
Sizes of curves in normed spaces, and functions of curves.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Scales
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Functions of curves

The size of order `k` of a curve in a normed space adds up the squares of its derivatives up to the
order `k` over the unit interval.  A smooth function with bounded derivatives is bounded on curves
in these sizes, and so are its derivatives, as multilinear functions of curves.

## Main definition

* `MonopoleFloer.curveSize k c`: the size.

## Main result

* `MonopoleFloer.exists_curveSize_iteratedFDeriv_le`: the derivatives of a function.
-/

open scoped ContDiff ENNReal NNReal
open MeasureTheory Set Function FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {j k : ℕ}

/-- The squares of the derivatives of a curve up to the order `k`, integrated over the unit
interval. -/
def curveSize : ℕ → (ℝ → V) → ℝ≥0∞
  | 0, c => ∫⁻ t in Icc (0 : ℝ) 1, ‖c t‖ₑ ^ 2
  | k + 1, c => (∫⁻ t in Icc (0 : ℝ) 1, ‖c t‖ₑ ^ 2) + curveSize k (deriv c)

/-- The size increases with the order. -/
theorem curveSize_mono (h : j ≤ k) (c : ℝ → V) : curveSize j c ≤ curveSize k c := by
  induction j generalizing k c with
  | zero => cases k with
    | zero => exact le_rfl
    | succ k => exact le_self_add
  | succ j ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (j.succ_pos.trans_le h)
    exact add_le_add le_rfl (ih (Nat.succ_le_succ_iff.1 h) _)

/-- A derivative costs one order. -/
theorem curveSize_deriv_le (k : ℕ) (c : ℝ → V) : curveSize k (deriv c) ≤ curveSize (k + 1) c :=
  le_add_self

/-- The values of a curve are bounded by the size of order one. -/
theorem enorm_sq_le_curveSize {c : ℝ → V} (hc : ContDiff ℝ ∞ c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖c t‖ₑ ^ 2 ≤ 2 * curveSize 1 c := by
  obtain ⟨l, hl, hlt⟩ := exists_dual_vector'' ℝ (c t)
  have hle (v : V) : ‖l v‖ₑ ≤ ‖v‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((l.le_of_opNorm_le hl v).trans_eq (one_mul _))
  have hd (s : ℝ) : deriv (fun s => l (c s)) s = l (deriv c s) :=
    (l.hasFDerivAt.comp_hasDerivAt s (hc.differentiable (by simp) s).hasDerivAt).deriv
  have h := enorm_sq_le_lintegral (l.contDiff.comp hc) ht
  simp only [comp_apply] at h
  rw [hlt] at h
  simp only [comp_def, hd] at h
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · simp
  · rw [curveSize, curveSize]
    gcongr <;> exact hle _

/-- The size of a sum. -/
theorem curveSize_add_le {c d : ℝ → V} (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (k : ℕ) :
    curveSize k (fun t => c t + d t) ≤ 2 * (curveSize k c + curveSize k d) := by
  have h0 {c d : ℝ → V} (hc : ContDiff ℝ ∞ c) : ∫⁻ t in Icc (0 : ℝ) 1, ‖c t + d t‖ₑ ^ 2 ≤
      2 * ((∫⁻ t in Icc (0 : ℝ) 1, ‖c t‖ₑ ^ 2) + ∫⁻ t in Icc (0 : ℝ) 1, ‖d t‖ₑ ^ 2) := by
    rw [← lintegral_add_left (hc.continuous.enorm.measurable.pow_const 2),
      ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun t => le_trans ?_ (add_sq_le _ _)
    gcongr
    exact enorm_add_le _ _
  induction k generalizing c d with
  | zero => exact h0 hc
  | succ k ih =>
    have h1 : deriv (fun t => c t + d t) = fun t => deriv c t + deriv d t := funext fun t =>
      deriv_fun_add (hc.differentiable (by simp) t) (hd.differentiable (by simp) t)
    have hs {c : ℝ → V} (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (deriv c) :=
      (contDiff_infty_iff_deriv.1 hc).2
    simp only [curveSize]
    rw [h1]
    refine (add_le_add (h0 hc) (ih (hs hc) (hs hd))).trans_eq ?_
    ring

/-- The size of a finite sum. -/
theorem curveSize_sum_le {ι : Type*} (s : Finset ι) (k : ℕ) {c : ι → ℝ → V}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) :
    curveSize k (fun t => ∑ i ∈ s, c i t) ≤ 2 ^ s.card * ∑ i ∈ s, curveSize k (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : curveSize k (fun _ : ℝ => (0 : V)) = 0 := by
      induction k with
      | zero => simp [curveSize]
      | succ k ih => simpa [curveSize] using ih
    simp [h]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine (curveSize_add_le (hc i) (ContDiff.sum fun i _ => hc i) k).trans ?_
    rw [pow_succ', mul_assoc]
    gcongr
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))) ih

variable {f : V → W}

/-- The derivative of a derivative of a function along curves. -/
theorem hasDerivAt_iteratedFDeriv_curve (hf : ContDiff ℝ ∞ f) {m : ℕ} {c : ℝ → V}
    {h : Fin m → ℝ → V} (hc : ContDiff ℝ ∞ c) (hh : ∀ i, ContDiff ℝ ∞ (h i)) (t : ℝ) :
    HasDerivAt (fun t => iteratedFDeriv ℝ m f (c t) fun i => h i t)
      (iteratedFDeriv ℝ (m + 1) f (c t)
          (fun i => (Fin.cons (deriv c) h : Fin (m + 1) → ℝ → V) i t) +
        ∑ i, iteratedFDeriv ℝ m f (c t) fun l => update h i (deriv (h i)) l t) t := by
  have h1 := ((hf.differentiable_iteratedFDeriv (m := m) (by exact_mod_cast WithTop.coe_lt_top _)
    (c t)).hasFDerivAt.comp t ((hc.differentiable (by simp) t).hasFDerivAt))
  refine (h1.continuousMultilinearMap_apply (g := fun i t => h i t) fun i =>
    ((hh i).differentiable (by simp) t).hasFDerivAt).hasDerivAt.congr_deriv ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply, fderiv_eq_smul_deriv, one_smul,
    iteratedFDeriv_succ_apply_left]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ =>
    congrArg (iteratedFDeriv ℝ m f (c t)) (funext fun l => ?_))
  exact (apply_update (fun _ (d : ℝ → V) => d t) h i (deriv (h i)) l).symm

/-- Derivatives of a function along smooth curves are smooth. -/
theorem contDiff_iteratedFDeriv_curve (hf : ContDiff ℝ ∞ f) {m : ℕ} {c : ℝ → V}
    {h : Fin m → ℝ → V} (hc : ContDiff ℝ ∞ c) (hh : ∀ i, ContDiff ℝ ∞ (h i)) :
    ContDiff ℝ ∞ fun t => iteratedFDeriv ℝ m f (c t) fun i => h i t := by
  have hd {c : ℝ → V} (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (deriv c) :=
    (contDiff_infty_iff_deriv.1 hc).2
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing m h with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_iteratedFDeriv_curve hf hc hh t).continuousAt)
  | succ n ih =>
    have h1 := hasDerivAt_iteratedFDeriv_curve hf hc hh
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, funext fun t => (h1 t).deriv]
    refine ⟨fun t => (h1 t).differentiableAt, by simp, ?_⟩
    refine (ih (Fin.cases (hd hc) hh)).add (ContDiff.sum fun i _ => ih fun l => ?_)
    rcases eq_or_ne l i with rfl | hl
    · simpa using hd (hh l)
    · simpa [hl] using hh l

/-- Derivatives of a function with bounded derivatives are bounded in square mean, where one of the
directions may be measured in square mean only. -/
theorem exists_curveSize_zero_iteratedFDeriv_le {m : ℕ}
    (hb : ∃ C, ∀ v, ‖iteratedFDeriv ℝ m f v‖₊ ≤ C) (p : Fin m → ℕ)
    (hp : ∀ i l, p i = 0 → p l = 0 → i = l) :
    ∃ C : ℝ≥0, ∀ (c : ℝ → V) (h : Fin m → ℝ → V), (∀ i, ContDiff ℝ ∞ (h i)) →
      curveSize 0 (fun t => iteratedFDeriv ℝ m f (c t) fun i => h i t) ≤
        C * ∏ i, curveSize (p i) (h i) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C ^ 2 * 2 ^ m, fun c h hh => ?_⟩
  have h1 (t : ℝ) : ‖iteratedFDeriv ℝ m f (c t) fun i => h i t‖ₑ ^ 2 ≤
      C ^ 2 * ∏ i, ‖h i t‖ₑ ^ 2 := by
    rw [Finset.prod_pow, ← mul_pow]
    gcongr
    simp only [enorm_eq_nnnorm]
    exact_mod_cast (iteratedFDeriv ℝ m f (c t)).le_of_opNNNorm_le (hC _) _
  have h2 {i : Fin m} (hi : p i ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖h i t‖ₑ ^ 2 ≤ 2 * curveSize (p i) (h i) :=
    (enorm_sq_le_curveSize (hh i) ht).trans
      (by gcongr; exact curveSize_mono (Nat.one_le_iff_ne_zero.2 hi) _)
  have h3 : ∫⁻ t in Icc (0 : ℝ) 1, ∏ i, ‖h i t‖ₑ ^ 2 ≤ ∏ i, 2 * curveSize (p i) (h i) := by
    by_cases h0 : ∃ i, p i = 0
    · obtain ⟨i, hi⟩ := h0
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine (setLIntegral_mono' measurableSet_Icc fun t ht => ?_).trans
        ((lintegral_mul_const (∏ l ∈ Finset.univ.erase i, 2 * curveSize (p l) (h l))
          ((hh i).continuous.enorm.measurable.pow_const 2)).trans_le ?_)
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        gcongr with l hl
        exact h2 (fun h0 => (Finset.ne_of_mem_erase hl) (hp l i h0 hi)) ht
      · gcongr
        rw [hi]
        exact le_mul_of_one_le_left' (by norm_num)
    · refine (setLIntegral_mono' measurableSet_Icc fun t ht => Finset.prod_le_prod' fun i _ =>
        h2 (fun h => h0 ⟨i, h⟩) ht).trans_eq ?_
      simp
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ (by simp)]
  push_cast
  rw [mul_assoc]
  gcongr
  refine h3.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Derivatives of a function with bounded derivatives are bounded on curves**, where one of the
directions may be measured in square mean only. -/
theorem exists_curveSize_iteratedFDeriv_le (hf : ContDiff ℝ ∞ f)
    (hb : ∀ m, ∃ C, ∀ v, ‖iteratedFDeriv ℝ m f v‖₊ ≤ C) (hjk : j ≤ k) (R : ℝ≥0) {m : ℕ}
    (p : Fin m → ℕ) (hj : ∀ i, j ≤ p i) (hp : ∀ i l, p i = 0 → p l = 0 → i = l) :
    ∃ C : ℝ≥0, ∀ (c : ℝ → V) (h : Fin m → ℝ → V), ContDiff ℝ ∞ c → (∀ i, ContDiff ℝ ∞ (h i)) →
      curveSize k c ≤ R → curveSize j (fun t => iteratedFDeriv ℝ m f (c t) fun i => h i t) ≤
        C * ∏ i, curveSize (p i) (h i) := by
  induction j generalizing m p with
  | zero =>
    obtain ⟨C, hC⟩ := exists_curveSize_zero_iteratedFDeriv_le (hb m) p hp
    exact ⟨C, fun c h _ hh _ => hC c h hh⟩
  | succ j ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (j.succ_pos.trans_le hjk)
    obtain ⟨C₀, h₀⟩ := exists_curveSize_zero_iteratedFDeriv_le (hb m) p hp
    have hp0 (i : Fin m) : p i ≠ 0 := (j.succ_pos.trans_le (hj i)).ne'
    obtain ⟨C₁, h₁⟩ := ih (by lia) (Fin.cons k p : Fin (m + 1) → ℕ)
      (Fin.cases (by simp only [Fin.cons_zero]; lia)
        fun i => by simp only [Fin.cons_succ]; exact (Nat.le_succ j).trans (hj i))
      fun i l hi hl => by
        cases i using Fin.cases with
        | zero => cases l using Fin.cases with
          | zero => rfl
          | succ l => exact absurd hl (hp0 l)
        | succ i => exact absurd hi (hp0 i)
    choose C₂ h₂ using fun i => ih (by lia) (update p i (p i - 1))
      (fun l => by
        have := hj l
        rcases eq_or_ne l i with rfl | hl
        · simp only [update_self]; lia
        · simp only [update_of_ne hl]; lia)
      fun l l' hl hl' => by
        have h (l) (hl : update p i (p i - 1) l = 0) : l = i := by
          by_contra h
          exact hp0 l (by simpa only [update_of_ne h] using hl)
        rw [h l hl, h l' hl']
    refine ⟨C₀ + 2 * (C₁ * R + 2 ^ m * ∑ i, C₂ i), fun c h hc hh hR => ?_⟩
    have hd {c : ℝ → V} (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (deriv c) :=
      (contDiff_infty_iff_deriv.1 hc).2
    have hcons (i) : ContDiff ℝ ∞ ((Fin.cons (deriv c) h : Fin (m + 1) → ℝ → V) i) :=
      Fin.cases (hd hc) hh i
    have hupd (i l : Fin m) : ContDiff ℝ ∞ (update h i (deriv (h i)) l) := by
      rcases eq_or_ne l i with rfl | hl
      · simpa using hd (hh l)
      · simpa [hl] using hh l
    set T := ∏ i, curveSize (p i) (h i)
    have h3 := h₁ c _ hc hcons hR
    have h4 := fun i => h₂ i c _ hc (hupd i) hR
    rw [curveSize, funext fun t => (hasDerivAt_iteratedFDeriv_curve hf hc hh t).deriv]
    push_cast
    rw [add_mul, mul_assoc, add_mul]
    refine add_le_add (h₀ c h hh) ((curveSize_add_le (contDiff_iteratedFDeriv_curve hf hc hcons)
      (ContDiff.sum fun i _ => contDiff_iteratedFDeriv_curve hf hc (hupd i)) j).trans ?_)
    gcongr
    · refine h3.trans ?_
      rw [Fin.prod_univ_succ, mul_assoc]
      gcongr
      · exact (curveSize_deriv_le k c).trans hR
      · exact le_rfl
    · refine (curveSize_sum_le _ _ fun i => contDiff_iteratedFDeriv_curve hf hc (hupd i)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, mul_assoc, Finset.sum_mul]
      gcongr with i
      refine (h4 i).trans (mul_le_mul' le_rfl (Finset.prod_le_prod' fun l _ => ?_))
      rcases eq_or_ne l i with rfl | hl
      · simp only [update_self]
        refine (curveSize_deriv_le _ _).trans_eq ?_
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (hp0 l))]
      · simp only [update_of_ne hl, le_refl]

end MonopoleFloer
