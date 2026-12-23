import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.RegularZeros
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StandardGrid

/-!
# Patterns of functions cut by levels

A function on the line, regular at the centres of the standard intervals, is cut by increasing
ends `e` when between the ends of each pair it is on one side of all the centres. Its knots are
these ends and the crossings of the centres between the first and the last end; its pattern says
which knots are ends and, between consecutive knots, on which side of each centre it is. Two
functions with one pattern are on the same sides at corresponding points and cross in the same
directions.

## Main definitions

* `Canon.Bordism.IsCutSlice`: a function cut by increasing ends.
* `Canon.Bordism.cutPattern`: its pattern.

## Main results

* `Canon.Bordism.IsCutSlice.comp`: an increasing change of the time keeps the cutting.
* `Canon.Bordism.IsCutSlice.sameSide`: functions with one pattern are on the same sides.
-/

open Set Filter Topology
open scoped ContDiff

namespace Canon.Bordism

variable {a b : ℕ} {e e' : Fin (2 * a + 2) → ℝ} {q q' : ℝ → ℝ}

/-- The centre of the `p`-th standard interval. -/
noncomputable def cutLevel (b : ℕ) (p : Fin (b + 1)) : ℝ :=
  (4 * (p : ℕ) + 1) / (2 * ((2 * b : ℕ) + 1))

/-- Half the length of a standard interval. -/
noncomputable def cutHalf (b : ℕ) : ℝ := 1 / (2 * ((2 * b : ℕ) + 1))

theorem cutHalf_pos (b : ℕ) : 0 < cutHalf b := by unfold cutHalf; positivity

theorem standard_eq_cutLevel (b l : ℕ) (p : Fin (b + 1)) (s : TopologicalSimplex l) :
    (IntervalFamily.standard b l).lo p s = cutLevel b p - cutHalf b ∧
      (IntervalFamily.standard b l).hi p s = cutLevel b p + cutHalf b := by
  have : (0 : ℝ) < (2 * b : ℕ) + 1 := by positivity
  constructor <;> · simp only [IntervalFamily.standard, cutLevel, cutHalf]; push_cast; field_simp; ring

theorem monotone_cutLevel (b : ℕ) : Monotone (cutLevel b) := fun p p' h ↦
  div_le_div_of_nonneg_right (by simpa using Fin.le_def.1 h) (by positivity)

theorem strictMono_cutLevel (b : ℕ) : StrictMono (cutLevel b) := fun p p' h ↦
  div_lt_div_of_pos_right (by simpa using Fin.lt_def.1 h) (by positivity)

/-- The function `q` is cut by the ends `e`: it is regular at each centre between the first and
the last end, and over each interval between the ends of a pair it is above all centres or below
all of them. -/
structure IsCutSlice (b : ℕ) (e : Fin (2 * a + 2) → ℝ) (q : ℝ → ℝ) : Prop where
  strictMono : StrictMono e
  smooth : ContDiff ℝ ∞ q
  regular : ∀ t ∈ Icc (e 0) (e (Fin.last _)), ∀ p, q t = cutLevel b p → deriv q t ≠ 0
  side : ∀ i, (∀ t ∈ Icc (e (IntervalFamily.leftNode i)) (e (IntervalFamily.rightNode i)),
      ∀ p, cutLevel b p < q t) ∨
    ∀ t ∈ Icc (e (IntervalFamily.leftNode i)) (e (IntervalFamily.rightNode i)),
      ∀ p, q t < cutLevel b p

/-- An increasing change of the time keeps the cutting. -/
theorem IsCutSlice.comp (h : IsCutSlice b e q) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ t, 0 < deriv ψ t) (he : ∀ i, ψ (e' i) = e i) : IsCutSlice b e' (q ∘ ψ) := by
  have hm := strictMono_of_deriv_pos hψ'
  have hmem : ∀ {t i i'}, t ∈ Icc (e' i) (e' i') → ψ t ∈ Icc (e i) (e i') := fun ht ↦
    ⟨(he _).symm.trans_le (hm.monotone ht.1), (hm.monotone ht.2).trans_eq (he _)⟩
  refine ⟨fun i i' hi ↦ hm.lt_iff_lt.1 ((he i).trans_lt ((h.strictMono hi).trans_eq (he i').symm)),
    h.smooth.comp hψ, fun t ht p hp ↦ ?_, fun i ↦ ?_⟩
  · rw [deriv_comp t (h.smooth.differentiable (by simp) _) (hψ.differentiable (by simp) t)]
    exact mul_ne_zero (h.regular _ (hmem ht) p hp) (hψ' t).ne'
  · exact (h.side i).imp (fun H t ht ↦ H _ (hmem ht)) fun H t ht ↦ H _ (hmem ht)

/-- The interior ends of the pairs. -/
def innerEnd (e : Fin (2 * a + 2) → ℝ) (i : Fin (2 * a)) : ℝ := e i.succ.castSucc

/-- The factors whose zeros are the inner ends and the crossings of the centres. -/
noncomputable def knotFactor (b : ℕ) (e : Fin (2 * a + 2) → ℝ) (q : ℝ → ℝ) :
    Fin (b + 1) ⊕ Fin (2 * a) → ℝ → ℝ
  | .inl p => fun t ↦ q t - cutLevel b p
  | .inr i => fun t ↦ t - innerEnd e i

/-- The function whose zeros are the knots other than the outer ends. -/
noncomputable def knotFunction (b : ℕ) (e : Fin (2 * a + 2) → ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∏ x, knotFactor b e q x t

/-- The knots of `q` cut by `e`. -/
noncomputable def cutKnots (b : ℕ) (e : Fin (2 * a + 2) → ℝ) (q : ℝ → ℝ) : Set ℝ :=
  knotSet (knotFunction b e q) (e 0) (e (Fin.last _))

/-- The knots in increasing order, when there are `N + 2` of them. -/
noncomputable def cutKnot (b : ℕ) (e : Fin (2 * a + 2) → ℝ) (q : ℝ → ℝ) (N : ℕ) :
    Fin (N + 2) → ℝ :=
  knot (knotFunction b e q) (e 0) (e (Fin.last _)) N

/-- The pattern of a function cut by ends: the knots which are ends and the sides of the centres
between consecutive knots. -/
structure CutPattern (a b : ℕ) where
  /-- The number of knots less two. -/
  num : ℕ
  /-- The knot at each end. -/
  node : Fin (2 * a + 2) → Fin (num + 2)
  /-- Whether the function is above a centre between two consecutive knots. -/
  above : Fin (b + 1) → Fin (num + 1) → Prop

/-- The pattern of `q` cut by `e`, read on `N + 2` knots. -/
noncomputable def cutPatternAt (b : ℕ) (e : Fin (2 * a + 2) → ℝ) (q : ℝ → ℝ) (N : ℕ) :
    CutPattern a b where
  num := N
  node i := Function.invFun (cutKnot b e q N) (e i)
  above p k := cutLevel b p <
    q ((cutKnot b e q N k.castSucc + cutKnot b e q N k.succ) / 2)

/-- The pattern of `q` cut by `e`. -/
noncomputable def cutPattern (b : ℕ) (e : Fin (2 * a + 2) → ℝ) (q : ℝ → ℝ) : CutPattern a b :=
  cutPatternAt b e q ((cutKnots b e q).ncard - 2)

namespace IsCutSlice

variable (h : IsCutSlice b e q)

include h in
theorem level_ne {t : ℝ} {i : Fin (a + 1)}
    (ht : t ∈ Icc (e (IntervalFamily.leftNode i)) (e (IntervalFamily.rightNode i))) (p : Fin (b + 1)) :
    q t ≠ cutLevel b p :=
  (h.side i).elim (fun H ↦ (H t ht p).ne') fun H ↦ (H t ht p).ne

include h in
theorem end_level_ne (i : Fin (2 * a + 2)) (p : Fin (b + 1)) : q (e i) ≠ cutLevel b p :=
  h.level_ne (i := IntervalFamily.nodeIndex i)
    ⟨h.strictMono.monotone (Fin.le_def.2 (by
        simp [IntervalFamily.leftNode, IntervalFamily.nodeIndex]; omega)),
      h.strictMono.monotone (Fin.le_def.2 (by
        simp [IntervalFamily.rightNode, IntervalFamily.nodeIndex]; omega))⟩ p

include h in
theorem hasDerivAt_knotFunction (t : ℝ) :
    HasDerivAt (knotFunction b e q)
      (∑ x, (∏ y ∈ Finset.univ.erase x, knotFactor b e q y t) *
        Sum.elim (fun _ ↦ deriv q t) (fun _ ↦ 1) x) t := by
  have hx : ∀ x : Fin (b + 1) ⊕ Fin (2 * a), HasDerivAt (knotFactor b e q x)
      (Sum.elim (fun _ ↦ deriv q t) (fun _ ↦ 1) x) t := by
    rintro (p | i)
    · exact (h.smooth.differentiable (by simp) t).hasDerivAt.sub_const _
    · exact (hasDerivAt_id t).sub_const _
  exact (HasDerivAt.fun_finset_prod (u := Finset.univ) fun x _ ↦ hx x).congr_deriv
    (Finset.sum_congr rfl fun x _ ↦ smul_eq_mul _ _)

include h in
/-- The function of the knots has only simple zeros, none at the outer ends. -/
theorem knotFunction_simple :
    knotFunction b e q (e 0) ≠ 0 ∧ knotFunction b e q (e (Fin.last _)) ≠ 0 ∧
      ∀ t ∈ Icc (e 0) (e (Fin.last _)), knotFunction b e q t = 0 →
        deriv (knotFunction b e q) t ≠ 0 := by
  have hend : ∀ i, (i = 0 ∨ i = Fin.last _) → knotFunction b e q (e i) ≠ 0 := fun i hi ↦
    Finset.prod_ne_zero_iff.2 fun x _ ↦ by
      rcases x with p | j
      · exact sub_ne_zero.2 (h.end_level_ne i p)
      · refine sub_ne_zero.2 (h.strictMono.injective.ne ?_)
        rcases hi with rfl | rfl <;> intro hj <;> simp [Fin.ext_iff] at hj <;> omega
  refine ⟨hend 0 (.inl rfl), hend _ (.inr rfl), fun t ht h0 ↦ ?_⟩
  obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0
  have huniq : ∀ y, knotFactor b e q y t = 0 → y = x := by
    intro y hy
    rcases x with p | i <;> rcases y with p' | i' <;>
      simp only [knotFactor, sub_eq_zero] at hx hy
    · exact congrArg _ ((strictMono_cutLevel b).injective (hy.symm.trans hx))
    · exact absurd (hy ▸ hx) (h.end_level_ne _ p)
    · exact absurd (hx ▸ hy) (h.end_level_ne _ p')
    · exact congrArg _ (Fin.succ_injective _ (Fin.castSucc_injective _
        (h.strictMono.injective (hy.symm.trans hx))))
  rw [(h.hasDerivAt_knotFunction t).deriv, Finset.sum_eq_single x (fun y _ hy ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hy.symm, Finset.mem_univ x⟩) hx, zero_mul])
      (fun hn ↦ absurd (Finset.mem_univ x) hn)]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun y hy ↦
    fun h ↦ (Finset.mem_erase.1 hy).1 (huniq y h)) ?_
  rcases x with p | i
  · exact h.regular t ht p (sub_eq_zero.1 hx)
  · simp

include h in
theorem mem_cutKnots_of_eq {t : ℝ} (ht : t ∈ Icc (e 0) (e (Fin.last _))) {p : Fin (b + 1)}
    (hp : q t = cutLevel b p) : t ∈ cutKnots b e q :=
  Or.inr (Or.inr ⟨ht, Finset.prod_eq_zero (Finset.mem_univ (Sum.inl p)) (sub_eq_zero.2 hp)⟩)

include h in
theorem end_mem_cutKnots (i : Fin (2 * a + 2)) : e i ∈ cutKnots b e q := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · exact Or.inl (congrArg e (Fin.ext hi))
  rcases eq_or_ne i (Fin.last _) with rfl | hl
  · exact Or.inr (Or.inl rfl)
  have hi' : (i : ℕ) ≤ 2 * a := by
    have := i.isLt; have : (i : ℕ) ≠ 2 * a + 1 := fun e ↦ hl (Fin.ext e); omega
  refine Or.inr (Or.inr ⟨⟨h.strictMono.monotone (Fin.zero_le _),
    h.strictMono.monotone (Fin.le_last _)⟩, Finset.prod_eq_zero
    (Finset.mem_univ (Sum.inr ⟨i - 1, by omega⟩)) (sub_eq_zero.2 (congrArg e (Fin.ext ?_)))⟩)
  simp; omega


include h in
/-- The knots are finitely many, listed from the first end to the last. -/
theorem cutKnot_spec :
    (cutKnots b e q).ncard = (cutPattern b e q).num + 2 ∧
      StrictMono (cutKnot b e q (cutPattern b e q).num) ∧
      range (cutKnot b e q (cutPattern b e q).num) = cutKnots b e q ∧
      cutKnot b e q (cutPattern b e q).num 0 = e 0 ∧
      cutKnot b e q (cutPattern b e q).num (Fin.last _) = e (Fin.last _) := by
  have hlt : e 0 < e (Fin.last _) := h.strictMono (Fin.lt_def.2 (by simp))
  have hr : IsRegularOn (P := Unit) (fun x ↦ knotFunction b e q x.1) (fun _ ↦ e 0)
      fun _ ↦ e (Fin.last _) := by
    obtain ⟨h₀, h₁, h₂⟩ := h.knotFunction_simple
    have hd : Differentiable ℝ (knotFunction b e q) := fun t ↦
      (h.hasDerivAt_knotFunction t).differentiableAt
    have hq := h.smooth.continuous
    have hq' : Continuous (deriv q) := h.smooth.continuous_deriv (by simp)
    have hf : ∀ x, Continuous (knotFactor b e q x) := by
      rintro (p | i) <;> simp only [knotFactor] <;> fun_prop
    refine ⟨continuous_const, continuous_const, fun _ ↦ hlt, hd.continuous.comp continuous_fst,
      fun _ ↦ hd, ?_, fun _ ↦ h₀, fun _ ↦ h₁, fun _ ↦ h₂⟩
    have : Continuous fun t ↦ ∑ x, (∏ y ∈ Finset.univ.erase x, knotFactor b e q y t) *
        Sum.elim (fun _ ↦ deriv q t) (fun _ ↦ 1) x :=
      continuous_finsetSum _ fun x _ ↦ (continuous_finsetProd _ fun y _ ↦ hf y).mul
        (by rcases x with p | i; exacts [hq', continuous_const])
    refine (this.comp continuous_fst).congr fun x ↦ ?_
    exact (h.hasDerivAt_knotFunction x.1).deriv.symm
  have hf : (cutKnots b e q).Finite := hr.finite_knotSet ()
  have h2 : 2 ≤ (cutKnots b e q).ncard := by
    rw [← ncard_pair hlt.ne]
    exact ncard_le_ncard (insert_subset_insert (singleton_subset_iff.2 (mem_insert _ _))) hf
  have hc : (cutKnots b e q).ncard = (cutPattern b e q).num + 2 := by
    simp only [cutPattern, cutPatternAt]; omega
  exact ⟨hc, strictMono_knot _ _ _ _, range_knot hf hc, knot_zero hf hc hlt.le,
    knot_last hf hc hlt.le⟩

/-- A continuous function without a value `c` between two points is on one side of `c` at both. -/
theorem lt_iff_of_ne {f : ℝ → ℝ} (hf : Continuous f) {c x y : ℝ}
    (hne : ∀ t ∈ uIcc x y, f t ≠ c) : c < f x ↔ c < f y := by
  by_contra hxy
  have hm : c ∈ uIcc (f x) (f y) := by
    rcases lt_or_ge c (f x) with h | h
    · exact mem_uIcc.2 (.inr ⟨not_lt.1 fun h' ↦ hxy (iff_of_true h h'), h.le⟩)
    · exact mem_uIcc.2 (.inl ⟨h, not_lt.1 fun h' ↦ hxy (iff_of_false (not_lt.2 h) (not_lt.2 h'.le))⟩)
  obtain ⟨t, ht, htc⟩ := intermediate_value_uIcc hf.continuousOn hm
  exact hne t ht htc

section Segments

variable {N : ℕ} {z : Fin (N + 2) → ℝ} (hz : StrictMono z) (hr : range z = cutKnots b e q)

include h hz hr in
/-- The hull is the span of the knots. -/
theorem mem_Icc_knots (i : Fin (N + 2)) : z i ∈ Icc (e 0) (e (Fin.last _)) := by
  rcases (hr.subset (mem_range_self i) : z i ∈ knotSet _ _ _) with hi | hi | hi
  · rw [hi]; exact left_mem_Icc.2 (h.strictMono.monotone (Fin.zero_le _))
  · rw [hi]; exact right_mem_Icc.2 (h.strictMono.monotone (Fin.zero_le _))
  · exact hi.1

include h hz hr in
/-- Between consecutive knots no centre is crossed. -/
theorem level_ne_of_mem_Ioo {k : Fin (N + 1)} {t : ℝ}
    (ht : t ∈ Ioo (z k.castSucc) (z k.succ)) (p : Fin (b + 1)) : q t ≠ cutLevel b p := by
  intro hp
  obtain ⟨i, rfl⟩ := hr.symm.subset (h.mem_cutKnots_of_eq
    ⟨(h.mem_Icc_knots hz hr _).1.trans ht.1.le, ht.2.le.trans (h.mem_Icc_knots hz hr _).2⟩ hp)
  have h₁ : k.castSucc < i := hz.lt_iff_lt.1 ht.1
  have h₂ : i < k.succ := hz.lt_iff_lt.1 ht.2
  simp [Fin.lt_def] at h₁ h₂
  omega

include h hz hr in
/-- The side of a centre between consecutive knots, and up to an end of the segment where the
centre is not met, is the one at the middle. -/
theorem lt_iff_middle {k : Fin (N + 1)} {t : ℝ} (ht : t ∈ Icc (z k.castSucc) (z k.succ))
    {p : Fin (b + 1)} (hne : q t ≠ cutLevel b p) :
    cutLevel b p < q t ↔ cutLevel b p < q ((z k.castSucc + z k.succ) / 2) := by
  have hk := hz (show k.castSucc < k.succ from Fin.castSucc_lt_succ)
  refine lt_iff_of_ne h.smooth.continuous fun x hx ↦ ?_
  rcases eq_or_ne x t with rfl | hxt
  · exact hne
  refine h.level_ne_of_mem_Ioo hz hr (k := k) ?_ p
  rcases mem_uIcc.1 hx with hx | hx
  · exact ⟨ht.1.trans_lt (hx.1.lt_of_ne' hxt), hx.2.trans_lt (by linarith)⟩
  · exact ⟨lt_of_lt_of_le (by linarith) hx.1, (hx.2.lt_of_ne hxt).trans_le ht.2⟩

include h hz hr in
/-- At a crossing of a centre the function is above it after the crossing exactly when it
increases, and before it exactly when it decreases. -/
theorem above_crossing {i : Fin N} {p : Fin (b + 1)} (hp : q (z i.succ.castSucc) = cutLevel b p) :
    ((cutLevel b p < q ((z i.succ.castSucc + z i.succ.succ) / 2)) ↔
        0 < deriv q (z i.succ.castSucc)) ∧
      ((cutLevel b p < q ((z i.castSucc.castSucc + z i.castSucc.succ) / 2)) ↔
        deriv q (z i.succ.castSucc) < 0) := by
  set τ := z i.succ.castSucc
  have e₁ : z i.castSucc.succ = τ := congrArg z (Fin.succ_castSucc i).symm
  have hd := hasDerivAt_iff_tendsto_slope.1 (h.smooth.differentiable (by simp) τ).hasDerivAt
  have hne : deriv q τ ≠ 0 := h.regular τ (h.mem_Icc_knots hz hr _) p hp
  have hk₁ : τ < z i.succ.succ := hz Fin.castSucc_lt_succ
  have hk₂ : z i.castSucc.castSucc < τ := e₁ ▸ hz Fin.castSucc_lt_succ
  have hev : ∀ᶠ t in 𝓝[≠] τ, 0 < (q t - cutLevel b p) / (t - τ) * deriv q τ := by
    filter_upwards [(hd.mul_const (deriv q τ)).eventually_const_lt (mul_self_pos.2 hne)] with t ht
    rwa [slope_def_field, hp] at ht
  have key : ∀ {k : Fin (N + 1)} {t : ℝ}, t ∈ Ioo (z k.castSucc) (z k.succ) →
      0 < (q t - cutLevel b p) / (t - τ) * deriv q τ →
      (cutLevel b p < q ((z k.castSucc + z k.succ) / 2) ↔ 0 < deriv q τ * (t - τ)) := by
    intro k t ht hpos
    rw [← h.lt_iff_middle hz hr (Ioo_subset_Icc_self ht) (h.level_ne_of_mem_Ioo hz hr ht p)]
    have h0 : t - τ ≠ 0 := fun e ↦ by simp [e] at hpos
    have : 0 < (q t - cutLevel b p) * (deriv q τ * (t - τ)) := by
      have := mul_pos hpos (mul_self_pos.2 h0)
      rwa [show (q t - cutLevel b p) / (t - τ) * deriv q τ * ((t - τ) * (t - τ)) =
        (q t - cutLevel b p) * (deriv q τ * (t - τ)) by field_simp] at this
    rcases mul_pos_iff.1 this with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact iff_of_true (sub_pos.1 h₁) h₂
    · exact iff_of_false (by linarith) (by linarith)
  constructor
  · obtain ⟨t, hts, ht⟩ := ((hev.filter_mono (nhdsWithin_mono τ (s := Ioi τ) fun _ ht ↦ ne_of_gt ht)).and
      (Ioo_mem_nhdsGT hk₁)).exists
    rw [key ht hts]
    exact mul_pos_iff_of_pos_right (sub_pos.2 ht.1)
  · obtain ⟨t, hts, ht⟩ := ((hev.filter_mono (nhdsWithin_mono τ (s := Iio τ) fun _ ht ↦ ne_of_lt ht)).and
      (Ioo_mem_nhdsLT hk₂)).exists
    rw [key (e₁.symm ▸ ht) hts]
    exact ⟨fun h ↦ neg_of_mul_pos_left h (sub_neg.2 ht.2).le,
      fun h ↦ mul_pos_of_neg_of_neg h (sub_neg.2 ht.2)⟩

include h hz hr in
/-- A centre is met at a knot exactly at a crossing: an inner knot with different sides. -/
theorem level_eq_iff (hz₀ : z 0 = e 0) (hz₁ : z (Fin.last _) = e (Fin.last _))
    (i : Fin (N + 2)) (p : Fin (b + 1)) :
    q (z i) = cutLevel b p ↔ ∃ j : Fin N, i = j.succ.castSucc ∧
      ¬((cutLevel b p < q ((z j.castSucc.castSucc + z j.castSucc.succ) / 2)) ↔
        cutLevel b p < q ((z j.succ.castSucc + z j.succ.succ) / 2)) := by
  constructor
  · intro hp
    induction i using Fin.cases with
    | zero => exact absurd (hz₀ ▸ hp) (h.end_level_ne 0 p)
    | succ k =>
      induction k using Fin.lastCases with
      | last => exact absurd (hz₁ ▸ hp) (h.end_level_ne _ p)
      | cast j =>
        refine ⟨j, Fin.succ_castSucc j, ?_⟩
        rw [Fin.succ_castSucc] at hp
        rw [(h.above_crossing hz hr hp).1, (h.above_crossing hz hr hp).2]
        have hne := h.regular _ (h.mem_Icc_knots hz hr _) p hp
        rcases hne.lt_or_gt with hlt | hgt
        · exact fun e ↦ hlt.not_gt (e.1 hlt)
        · exact fun e ↦ hgt.not_gt (e.2 hgt)
  · rintro ⟨j, rfl, hj⟩
    by_contra hne
    exact hj ((h.lt_iff_middle hz hr (Fin.succ_castSucc j ▸
      right_mem_Icc.2 (hz Fin.castSucc_lt_succ).le) hne).symm.trans
      (h.lt_iff_middle hz hr (left_mem_Icc.2 (hz Fin.castSucc_lt_succ).le) hne))

end Segments

/-- Functions with the same sides between their knots are on the same sides of the centres at
points which correspond under an increasing map of the knots, and cross them in the same
direction. -/
theorem sameSide (h : IsCutSlice b e q) (h' : IsCutSlice b e' q') {N : ℕ}
    {z z' : Fin (N + 2) → ℝ} (hz : StrictMono z) (hr : range z = cutKnots b e q)
    (hz₀ : z 0 = e 0) (hz₁ : z (Fin.last _) = e (Fin.last _))
    (hz' : StrictMono z') (hr' : range z' = cutKnots b e' q')
    (hz₀' : z' 0 = e' 0) (hz₁' : z' (Fin.last _) = e' (Fin.last _))
    (habove : ∀ p (k : Fin (N + 1)), cutLevel b p < q ((z k.castSucc + z k.succ) / 2) ↔
      cutLevel b p < q' ((z' k.castSucc + z' k.succ) / 2))
    {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (hψz : ∀ i, ψ (z i) = z' i)
    {t : ℝ} (ht : t ∈ Icc (e 0) (e (Fin.last _))) (p : Fin (b + 1)) :
    (cutLevel b p < q t ↔ cutLevel b p < q' (ψ t)) ∧
      (q t = cutLevel b p → q' (ψ t) = cutLevel b p ∧ 0 < deriv q t * deriv q' (ψ t)) ∧
      (q' (ψ t) = cutLevel b p → q t = cutLevel b p) := by
  by_cases hzt : t ∈ range z
  · obtain ⟨i, rfl⟩ := hzt
    rw [hψz]
    have hiff : q (z i) = cutLevel b p ↔ q' (z' i) = cutLevel b p := by
      rw [h.level_eq_iff hz hr hz₀ hz₁, h'.level_eq_iff hz' hr' hz₀' hz₁']
      simp only [habove]
    refine ⟨?_, fun hp ↦ ⟨hiff.1 hp, ?_⟩, hiff.2⟩
    · by_cases hp : q (z i) = cutLevel b p
      · simp [hp, hiff.1 hp]
      have side : ∀ k : Fin (N + 1), i = k.castSucc ∨ i = k.succ →
          (cutLevel b p < q (z i) ↔ cutLevel b p < q' (z' i)) := fun k hk ↦ by
        have hle := (hz (show k.castSucc < k.succ from Fin.castSucc_lt_succ)).le
        have hle' := (hz' (show k.castSucc < k.succ from Fin.castSucc_lt_succ)).le
        rw [h.lt_iff_middle hz hr (k := k) (by rcases hk with rfl | rfl <;> simp [hle]) hp,
          h'.lt_iff_middle hz' hr' (k := k) (by rcases hk with rfl | rfl <;> simp [hle'])
            (fun e ↦ hp (hiff.2 e))]
        exact habove p k
      induction i using Fin.lastCases with
      | last => exact side (Fin.last N) (.inr (Fin.succ_last N).symm)
      | cast k => exact side k (.inl rfl)
    · obtain ⟨j, rfl, -⟩ := (h.level_eq_iff hz hr hz₀ hz₁ i p).1 hp
      have h₁ := (h.above_crossing hz hr hp).1
      have h₂ := (h'.above_crossing hz' hr' (hiff.1 hp)).1
      have hne := h.regular _ (h.mem_Icc_knots hz hr _) p hp
      have hne' := h'.regular _ (h'.mem_Icc_knots hz' hr' _) p (hiff.1 hp)
      have hd := (h₁.symm.trans (habove p j.succ)).trans h₂
      rcases hne.lt_or_gt with hlt | hgt
      · exact mul_pos_of_neg_of_neg hlt
          ((hne'.lt_or_gt.resolve_right fun h ↦ hlt.not_gt (hd.2 h)))
      · exact mul_pos hgt (hd.1 hgt)
  · obtain ⟨k, hk⟩ : ∃ k : Fin (N + 1), t ∈ Ioo (z k.castSucc) (z k.succ) := by
      obtain ⟨i, hi⟩ := Finset.exists_max_image (Finset.univ.filter fun i ↦ z i < t) id
        ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hz₀.trans_le ht.1).lt_of_ne fun e ↦ hzt ⟨0, e⟩⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hi
      induction i using Fin.lastCases with
      | last => exact absurd (ht.2.trans_eq hz₁.symm) (not_le.2 hi.1)
      | cast k =>
        refine ⟨k, hi.1, lt_of_not_ge fun hle ↦ ?_⟩
        exact (hi.2 k.succ (hle.lt_of_ne fun e ↦ hzt ⟨_, e⟩)).not_gt Fin.castSucc_lt_succ
    have hk' : ψ t ∈ Ioo (z' k.castSucc) (z' k.succ) :=
      ⟨(hψz _).symm.trans_lt (hψ hk.1), (hψ hk.2).trans_eq (hψz _)⟩
    have hne := h.level_ne_of_mem_Ioo hz hr hk p
    have hne' := h'.level_ne_of_mem_Ioo hz' hr' hk' p
    refine ⟨?_, fun h ↦ absurd h hne, fun h ↦ absurd h hne'⟩
    rw [h.lt_iff_middle hz hr (Ioo_subset_Icc_self hk) hne,
      h'.lt_iff_middle hz' hr' (Ioo_subset_Icc_self hk') hne']
    exact habove p k

end IsCutSlice

end Canon.Bordism
