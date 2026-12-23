/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.BaryGerm
import Canon.Lemmas.Skein.Wall.ThinArc

/-!
# Germs of arcs in barycentric coordinates: the ends are made transverse

The first step of the collar normal form of the germs of the arcs of a tangle over an ideal
triangle (`Skein.IsBaryGerm`): a germ is joined by a smooth family of germs to one whose cores
leave the sides of the triangle transversally (`Skein.IsTransverseEnds`).

The family pushes the germ towards the barycentre of the triangle: the point of the arc `j`
with the parameters `(t, s)` is replaced by the convex combination of its barycentric
coordinates with the barycentre in which the barycentre has the weight `r * (t * (1 - t))`;
the heights do not change.  The weight vanishes at the two ends of the arcs, so that the ends
stay where they are, and its derivative in `t` there is `r` in the direction of the arc, which
makes the vanishing barycentric coordinate increase at a positive rate.  For small `r` the
pushed maps are still germs: the conditions on the cores are open conditions on the compact
interval of parameters, and the convex combination preserves the ideal triangle and its open
part.

## Main definitions

* `Skein.baryPush β r`: the push of size `r` of the germs `β j` towards the barycentre.

## Main results

* `Skein.IsBaryGerm.exists_pos_forall_isBaryGerm_baryPush`: the pushes of small sizes of a germ
  are germs.
* `Skein.IsBaryGerm.isTransverseEnds_baryPush`: the cores of a push of positive size of a germ
  leave the sides transversally.
* `Skein.IsBaryGerm.exists_family_isTransverseEnds`: a germ is joined by a family of germs to
  one with transverse ends.
-/

open scoped ContDiff Manifold
open Set Filter Topology

noncomputable section

namespace Skein

variable {m : ℕ} {Z : Set ((Fin 3 → ℝ) × ℝ)} {β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ}

/-- The *push of size `r` towards the barycentre* of the maps `β j` of the plane into the
product of the plane of barycentric coordinates with the line of heights: the barycentric
coordinates of the image of `(t, s)` are replaced by their convex combination with the
barycentre `(1/3, 1/3, 1/3)` in which the barycentre has the weight `r * (t * (1 - t))`, and
the height is kept. -/
def baryPush (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (r : ℝ) (j : Fin m) (q : ℝ × ℝ) :
    (Fin 3 → ℝ) × ℝ :=
  ((1 - r * (q.1 * (1 - q.1))) • (β j q).1 + (r * (q.1 * (1 - q.1))) • fun _ => (1 / 3 : ℝ),
    (β j q).2)

/-- The barycentric coordinates of a point of a push. -/
theorem baryPush_fst_apply (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (r : ℝ) (j : Fin m)
    (q : ℝ × ℝ) (i : Fin 3) :
    (baryPush β r j q).1 i =
      (1 - r * (q.1 * (1 - q.1))) * (β j q).1 i + r * (q.1 * (1 - q.1)) / 3 := by
  simp [baryPush, div_eq_mul_inv]

/-- A push does not change the heights. -/
theorem baryPush_snd (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (r : ℝ) (j : Fin m) (q : ℝ × ℝ) :
    (baryPush β r j q).2 = (β j q).2 :=
  rfl

/-- The push of size zero does nothing. -/
theorem baryPush_zero (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) : baryPush β 0 = β := by
  funext j q
  simp [baryPush]

/-- A push does not move the two end transversals. -/
theorem baryPush_endParam (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (r : ℝ) (j : Fin m) (b : Bool)
    (s : ℝ) : baryPush β r j (endParam b, s) = β j (endParam b, s) := by
  cases b <;> simp [baryPush, endParam]

/-- The pushes of smooth maps are jointly smooth in the size of the push and the point of the
plane. -/
theorem contDiff_baryPush (hβ : ∀ j, ContDiff ℝ ∞ (β j)) (j : Fin m) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => baryPush β x.1 j x.2 := by
  have h := hβ j
  unfold baryPush
  fun_prop

/-- The weight of the barycentre in a push of size `r ∈ [0, 1]` at a parameter `t ∈ [0, 1]`
is nonnegative and less than `1`. -/
theorem baryPush_weight_mem_Ico {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    r * (t * (1 - t)) ∈ Ico (0 : ℝ) 1 := by
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have h2 : t * (1 - t) < 1 := by nlinarith [ht.1, ht.2]
  exact ⟨mul_nonneg hr.1 h1, by nlinarith [hr.1, hr.2]⟩

/-- A push of size `r ∈ [0, 1]` keeps the points over the ideal triangle over the ideal
triangle. -/
theorem baryPush_fst_mem_idealTriangle {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) (h : (β j (t, s)).1 ∈ Surface.idealTriangle) :
    (baryPush β r j (t, s)).1 ∈ Surface.idealTriangle := by
  rw [Surface.mem_idealTriangle_iff] at h ⊢
  obtain ⟨h0, h1, hne⟩ := h
  obtain ⟨hρ0, hρ1⟩ := baryPush_weight_mem_Ico hr ht
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · rw [baryPush_fst_apply]
    exact add_nonneg (mul_nonneg (by linarith) (h0 i)) (by linarith)
  · simp only [baryPush_fst_apply]
    linear_combination (1 - r * (t * (1 - t))) * h1
  · rw [baryPush_fst_apply] at hi
    have hle : (β j (t, s)).1 i ≤ 1 := by
      have h00 := h0 0
      have h01 := h0 1
      have h02 := h0 2
      fin_cases i <;> simp <;> linarith
    have hlt : (β j (t, s)).1 i < 1 := lt_of_le_of_ne hle (hne i)
    nlinarith

/-- A push of size `r ∈ [0, 1]` of a transversal lies over the open triangle exactly when the
transversal is not one of the two ends, if this holds before the push. -/
theorem baryPush_pos_iff {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) (h : (∀ i, 0 < (β j (t, s)).1 i) ↔ t ≠ 0 ∧ t ≠ 1) :
    (∀ i, 0 < (baryPush β r j (t, s)).1 i) ↔ t ≠ 0 ∧ t ≠ 1 := by
  obtain ⟨hρ0, hρ1⟩ := baryPush_weight_mem_Ico hr ht
  refine ⟨fun hpos => h.1 fun i => ?_, fun hne i => ?_⟩
  · by_contra hcon
    have hcon' : ¬ (t ≠ 0 ∧ t ≠ 1) := fun hne => hcon (h.2 hne i)
    have ht01 : t = 0 ∨ t = 1 := by
      by_contra hn
      exact hcon' ⟨fun h0 => hn (Or.inl h0), fun h1 => hn (Or.inr h1)⟩
    have hi := hpos i
    rw [baryPush_fst_apply] at hi
    rcases ht01 with rfl | rfl <;> simp at hi <;> exact hcon hi
  · rw [baryPush_fst_apply]
    have hi := h.2 hne i
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hi) (by linarith)

/-- The differential of a push at a point of a core depends continuously on the size of the
push and the parameter of the core. -/
theorem continuous_fderiv_baryPush (hβ : ∀ j, ContDiff ℝ ∞ (β j)) (j : Fin m) :
    Continuous fun x : ℝ × ℝ => fderiv ℝ (baryPush β x.1 j) (x.2, 0) := by
  have h : ContDiff ℝ ∞ (Function.uncurry fun (x : ℝ × ℝ) (q : ℝ × ℝ) => baryPush β x.1 j q) :=
    (contDiff_baryPush hβ j).comp (by fun_prop : ContDiff ℝ ∞
      fun p : (ℝ × ℝ) × ℝ × ℝ => (p.1.1, p.2))
  exact Continuous.fderiv (f := fun (x : ℝ × ℝ) (q : ℝ × ℝ) => baryPush β x.1 j q)
    (g := fun x : ℝ × ℝ => (x.2, (0 : ℝ))) h (by fun_prop) (by simp)

/-- The pushes of small sizes of a germ of arcs have injective differentials along the cores,
and their cores do not meet the closed set `Z`. -/
theorem IsBaryGerm.exists_pos_forall_baryPush_injective_fderiv_notMem (hZ : IsClosed Z)
    (hβ : IsBaryGerm Z β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r| < ε → ∀ t ∈ Icc (0 : ℝ) 1, ∀ j,
      Function.Injective (fderiv ℝ (baryPush β r j) (t, 0)) ∧ baryPush β r j (t, 0) ∉ Z := by
  have key : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j,
      Function.Injective (fderiv ℝ (baryPush β r j) (t, 0)) ∧ baryPush β r j (t, 0) ∉ Z := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    refine eventually_all.2 fun j => ?_
    have h1 : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, t),
        Function.Injective (fderiv ℝ (baryPush β x.1 j) (x.2, 0)) := by
      refine (continuous_fderiv_baryPush hβ.contDiff j).continuousAt.eventually
        (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
      simpa [baryPush_zero] using hβ.injective_fderiv j t ht
    have hc : Continuous fun x : ℝ × ℝ => baryPush β x.1 j (x.2, 0) :=
      (contDiff_baryPush hβ.contDiff j).continuous.comp (by fun_prop : Continuous
        fun x : ℝ × ℝ => (x.1, x.2, (0 : ℝ)))
    have h2 : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, t), baryPush β x.1 j (x.2, 0) ∉ Z := by
      refine hc.continuousAt.eventually (hZ.isOpen_compl.mem_nhds ?_)
      simpa [baryPush_zero] using hβ.notMem j t ht
    exact h1.and h2
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 key
  exact ⟨ε, hε, fun r hr => h (by rwa [Real.dist_eq, sub_zero])⟩

/-- The cores of the pushes of small sizes of a germ of arcs are embedded and pairwise
disjoint. -/
theorem IsBaryGerm.exists_pos_forall_baryPush_injective (hβ : IsBaryGerm Z β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Icc (0 : ℝ) ε, ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      baryPush β r j (t, 0) = baryPush β r j' (t', 0) → j = j' ∧ t = t' := by
  have hΦ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) ∞
      (fun x : ℝ × ℝ => baryPush β x.1 j (x.2, 0)) (univ ×ˢ Icc (0 : ℝ) 1) := fun j =>
    ((contDiff_baryPush hβ.contDiff j).comp (by fun_prop : ContDiff ℝ ∞
      fun x : ℝ × ℝ => (x.1, x.2, (0 : ℝ)))).contMDiff.contMDiffOn
  obtain ⟨ε, hε, h⟩ := KRel.exists_pos_forall_eq_slice_prod (uniqueDiffOn_Icc zero_lt_one)
    (convex_Icc (0 : ℝ) 1) hΦ (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (fun x hx => ⟨mem_univ _, hx.2⟩) (h := fun x => x.1) continuous_fst
    (by
      rintro i j ⟨r, t⟩ ⟨hr, ht⟩ ⟨r', t'⟩ ⟨hr', ht'⟩ hr0 hr0' hrr heq
      obtain rfl : r = 0 := le_antisymm hr0 hr.1
      obtain rfl : r' = 0 := le_antisymm hr0' hr'.1
      simp only [baryPush_zero] at heq
      obtain ⟨hij, htt⟩ := hβ.injective i j t ht t' ht' heq
      exact ⟨hij, by rw [htt]⟩)
    (by
      rintro j ⟨r, t⟩ ⟨hr, ht⟩ hr0
      obtain rfl : r = 0 := le_antisymm hr0 hr.1
      have hd : HasFDerivAt (fun q : ℝ => baryPush β 0 j (q, 0))
          ((fderiv ℝ (β j) (t, 0)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) t := by
        rw [baryPush_zero]
        exact (((hβ.contDiff j).differentiable (by simp)).differentiableAt.hasFDerivAt).comp t
          (hasFDerivAt_prodMk_left t (0 : ℝ))
      have he : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)
          (fun q : ℝ => baryPush β 0 j (q, 0)) (Icc 0 1) t =
            (fderiv ℝ (β j) (t, 0)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
        rw [mfderivWithin_eq_fderivWithin]
        exact hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      change Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)
        (fun q : ℝ => baryPush β 0 j (q, 0)) (Icc 0 1) t)
      rw [he]
      intro a b hab
      have := hβ.injective_fderiv j t ht hab
      exact (Prod.mk.inj this).1)
  refine ⟨min ε 1, lt_min hε one_pos, fun r hr j j' t ht t' ht' heq => ?_⟩
  have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  have hrε : r ≤ ε := hr.2.trans (min_le_left _ _)
  obtain ⟨hjj, hxy⟩ := h j j' (r, t) ⟨hr1, ht⟩ (r, t') ⟨hr1, ht'⟩ hrε hrε rfl heq
  exact ⟨hjj, (Prod.mk.inj hxy).2⟩

/-- The pushes of small sizes of a germ of arcs are germs of arcs. -/
theorem IsBaryGerm.exists_pos_forall_isBaryGerm_baryPush (hZ : IsClosed Z)
    (hβ : IsBaryGerm Z β) : ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Icc (0 : ℝ) ε, IsBaryGerm Z (baryPush β r) := by
  obtain ⟨ε₁, hε₁, h1⟩ := hβ.exists_pos_forall_baryPush_injective_fderiv_notMem hZ
  obtain ⟨ε₂, hε₂, h2⟩ := hβ.exists_pos_forall_baryPush_injective
  refine ⟨min (min (ε₁ / 2) ε₂) 1, lt_min (lt_min (half_pos hε₁) hε₂) one_pos, fun r hr => ?_⟩
  have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  have hr2 : r ∈ Icc (0 : ℝ) ε₂ :=
    ⟨hr.1, hr.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hr3 : |r| < ε₁ := by
    rw [abs_of_nonneg hr.1]
    have := hr.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  exact
    { contDiff := fun j => (contDiff_baryPush hβ.contDiff j).comp (by fun_prop : ContDiff ℝ ∞
        fun q : ℝ × ℝ => (r, q))
      mem := fun j t ht s => baryPush_fst_mem_idealTriangle hr1 j ht s (hβ.mem j t ht s)
      pos_iff := fun j t ht s => baryPush_pos_iff hr1 j ht s (hβ.pos_iff j t ht s)
      injective_fderiv := fun j t ht => (h1 r hr3 t ht j).1
      injective := h2 r hr2
      notMem := fun j t ht => (h1 r hr3 t ht j).2
      end_vertical := fun j b s => by
        rw [baryPush_endParam, baryPush_endParam]
        exact hβ.end_vertical j b s
      end_upward := fun j b => by
        simp only [baryPush_snd]
        exact hβ.end_upward j b
      end_height := fun j b j' b' k hk hk' hh => by
        rw [baryPush_endParam] at hk hk' hh
        rw [baryPush_endParam] at hh
        exact hβ.end_height j b j' b' k hk hk' hh }

/-- The cores of a push of positive size of a germ of arcs leave the sides of the triangle
transversally. -/
theorem IsBaryGerm.isTransverseEnds_baryPush (hβ : IsBaryGerm Z β) {r : ℝ} (hr : 0 < r) :
    IsTransverseEnds (baryPush β r) := by
  intro j b k hk
  rw [baryPush_endParam] at hk
  have hTd : Differentiable ℝ fun t : ℝ => (β j (t, 0)).1 (k + 2) := by
    have h := (hβ.contDiff j).differentiable (by simp)
    fun_prop
  have hTnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (β j (t, 0)).1 (k + 2) := fun t ht =>
    (Surface.mem_idealTriangle_iff.1 (hβ.mem j t ht 0)).1 _
  -- the derivative of the vanishing coordinate of the push
  have hderiv : deriv (fun t => (baryPush β r j (t, 0)).1 (k + 2)) (endParam b) =
      deriv (fun t : ℝ => (β j (t, 0)).1 (k + 2)) (endParam b) +
        r * (1 - 2 * endParam b) / 3 := by
    have h1 : HasDerivAt (fun t : ℝ => r * (t * (1 - t))) (r * (1 - 2 * endParam b))
        (endParam b) := by
      have h : HasDerivAt (fun t : ℝ => r * (t * (1 - t)))
          (r * (1 * (1 - endParam b) + endParam b * (0 - 1))) (endParam b) :=
        ((hasDerivAt_id (endParam b)).mul
          ((hasDerivAt_const (endParam b) (1 : ℝ)).sub (hasDerivAt_id (endParam b)))).const_mul r
      convert h using 1
      ring
    have h2 : HasDerivAt
        (fun t : ℝ => (1 - r * (t * (1 - t))) * (β j (t, 0)).1 (k + 2) + r * (t * (1 - t)) / 3)
        ((0 - r * (1 - 2 * endParam b)) * (β j (endParam b, 0)).1 (k + 2) +
          (1 - r * (endParam b * (1 - endParam b))) *
            deriv (fun t : ℝ => (β j (t, 0)).1 (k + 2)) (endParam b) +
          r * (1 - 2 * endParam b) / 3) (endParam b) :=
      (((hasDerivAt_const (endParam b) (1 : ℝ)).sub h1).mul
        (hTd (endParam b)).hasDerivAt).add (h1.div_const 3)
    have h3 : (fun t => (baryPush β r j (t, 0)).1 (k + 2)) = fun t : ℝ =>
        (1 - r * (t * (1 - t))) * (β j (t, 0)).1 (k + 2) + r * (t * (1 - t)) / 3 := by
      funext t
      rw [baryPush_fst_apply]
    rw [h3, h2.deriv, hk]
    cases b <;> simp [endParam]
  -- the sign of the derivative of the vanishing coordinate of the germ
  have hsign : 0 ≤ endSign b * deriv (fun t : ℝ => (β j (t, 0)).1 (k + 2)) (endParam b) := by
    cases b
    · have h := (hTd 0).hasDerivAt.tendsto_slope_zero_right
      simp only [endSign, endParam, cond_false, one_mul]
      refine ge_of_tendsto h ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have h0 : (β j (0, 0)).1 (k + 2) = 0 := hk
      have := hTnn t ⟨ht.1.le, ht.2⟩
      simp only [zero_add, h0, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ht.1.le) this
    · have h := (hTd 1).hasDerivAt.tendsto_slope_zero_left
      simp only [endSign, endParam, cond_true, neg_mul, one_mul, Left.nonneg_neg_iff]
      refine le_of_tendsto h ?_
      filter_upwards [Ico_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
      have h0 : (β j (1, 0)).1 (k + 2) = 0 := hk
      have := hTnn (1 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [h0, sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht.2.le) this
  rw [hderiv, mul_add]
  have hpos : 0 < endSign b * (r * (1 - 2 * endParam b) / 3) := by
    cases b <;> simp [endSign, endParam] <;> linarith
  linarith

/-- **Transverse ends.**  A germ of arcs is joined by a family of germs to one whose cores leave
the sides of the triangle transversally. -/
theorem IsBaryGerm.exists_family_isTransverseEnds (hZ : IsClosed Z) (hβ : IsBaryGerm Z β) :
    ∃ B : ℝ → Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ,
      IsBaryGermFamily Z B ∧ B 0 = β ∧ IsTransverseEnds (B 1) := by
  obtain ⟨ε, hε, h⟩ := hβ.exists_pos_forall_isBaryGerm_baryPush hZ
  refine ⟨fun u => baryPush β (ε * u), ⟨fun j => ?_, fun u hu => h _ ⟨mul_nonneg hε.le hu.1, ?_⟩⟩,
    ?_, ?_⟩
  · exact (contDiff_baryPush hβ.contDiff j).comp (by fun_prop : ContDiff ℝ ∞
      fun q : ℝ × ℝ × ℝ => (ε * q.1, q.2))
  · exact mul_le_of_le_one_right hε.le hu.2
  · simp [baryPush_zero]
  · simpa using hβ.isTransverseEnds_baryPush hε

end Skein
