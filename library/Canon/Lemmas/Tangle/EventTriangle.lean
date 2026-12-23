/-
Passing a triple point event of a family of tangles: the earlier member of the family and the
hybrid that has passed the event near the triple point are related by the third Reidemeister
move.
-/
import Canon.Lemmas.Tangle.EventWindows
import Canon.Lemmas.Reidemeister.Smooth.EventTriple
import Canon.Lemmas.Analysis.NormalBand
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Passing a triple point event

At a triple point event of a smooth family of tangles three branches of the projection pass
through one point of the plane.  Near the event the three branches cross a small rectangle round
the point in three windows, every two of which cross exactly once; the two crossings on the
branch in front exchange their order when the time passes the event.  Hence the member of the
family shortly before the event and the hybrid that follows the family beyond the event near the
point, and stays at the earlier time away from it, are related by the triple point move.

## Main results

* `TangleB.isTriplePointMove_of_windows`: the triple point move from three windows of curves.
* `TangleB.isTriplePointMove_of_hybrid_windows`: the triple point move between a member of a
  family and a hybrid, from the behaviour of three branches on windows.
* `TangleB.IsTripleEvent.exists_isTriplePointMove`: passing a triple point event is a triple
  point move.
-/

open Set Filter Topology Reidemeister.Smooth
open scoped ContDiff

namespace TangleB

variable {a c : ℕ} {F : ℝ → TangleB a c} {e : ℝ} {χ : ℝ × ℝ → ℝ}

/-! ### Three branches -/

/-- The branches of a triple point event may be listed in any order. -/
theorem IsTripleEvent.comp_perm {k : Fin 3 → Fin a ⊕ Fin c} {t : Fin 3 → ℝ}
    (h : IsTripleEvent F e k t) (σ : Equiv.Perm (Fin 3)) :
    IsTripleEvent F e (k ∘ σ) (t ∘ σ) where
  mem l := h.mem (σ l)
  ne l l' hne := h.ne (σ l) (σ l') (σ.injective.ne hne)
  proj_eq l := (h.proj_eq (σ l)).trans (h.proj_eq (σ 0)).symm
  det_ne_zero l l' hne := h.det_ne_zero (σ l) (σ l') (σ.injective.ne hne)
  injective_fderiv τ := h.injective_fderiv (σ * τ)
  alone k' t' ht' hp := by
    obtain ⟨l, hl⟩ := h.alone k' t' ht' (hp.trans (h.proj_eq (σ 0)))
    exact ⟨σ.symm l, by simpa using hl⟩

/-- Three pairwise distinct real numbers can be listed in increasing order. -/
theorem exists_perm_lt_lt {y : Fin 3 → ℝ} (hy : Function.Injective y) :
    ∃ σ : Equiv.Perm (Fin 3), y (σ 0) < y (σ 1) ∧ y (σ 1) < y (σ 2) := by
  have hmono : Monotone (y ∘ Tuple.sort y) := Tuple.monotone_sort y
  have hinj : Function.Injective (y ∘ Tuple.sort y) := hy.comp (Tuple.sort y).injective
  have hs : StrictMono (y ∘ Tuple.sort y) := hmono.strictMono_of_injective hinj
  exact ⟨Tuple.sort y, hs (by decide), hs (by decide)⟩

/-- A shape of rectangles none of whose diagonals is parallel to one of finitely many nonzero
vectors of the plane. -/
theorem exists_one_le_forall_abs_ne {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ) (hv : ∀ l, v l ≠ 0) :
    ∃ lam : ℝ, 1 ≤ lam ∧ ∀ l, |(v l).2| ≠ lam * |(v l).1| := by
  refine ⟨1 + ∑ l, |(v l).2| / |(v l).1|, ?_, fun l => ?_⟩
  · have : 0 ≤ ∑ l, |(v l).2| / |(v l).1| := Finset.sum_nonneg fun l _ => by positivity
    linarith
  · by_cases h1 : (v l).1 = 0
    · have h2 : (v l).2 ≠ 0 := fun h2 => hv l (Prod.ext h1 h2)
      rw [h1, abs_zero, mul_zero]
      exact (abs_pos.2 h2).ne'
    · have hpos : 0 < |(v l).1| := abs_pos.2 h1
      have hle : |(v l).2| / |(v l).1| ≤ ∑ l, |(v l).2| / |(v l).1| :=
        Finset.single_le_sum (f := fun l => |(v l).2| / |(v l).1|)
          (fun l _ => by positivity) (Finset.mem_univ l)
      have h3 : |(v l).2| / |(v l).1| * |(v l).1| = |(v l).2| := div_mul_cancel₀ _ hpos.ne'
      have h4 : |(v l).2| ≤ (∑ l, |(v l).2| / |(v l).1|) * |(v l).1| := by
        rw [← h3]
        exact mul_le_mul_of_nonneg_right hle hpos.le
      intro heq
      nlinarith

/-- A union over three indices. -/
theorem iUnion_fin_three {α : Type*} (S : Fin 3 → Set α) : ⋃ l, S l = S 0 ∪ S 1 ∪ S 2 := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨l, hl⟩
    fin_cases l
    · exact Or.inl (Or.inl hl)
    · exact Or.inl (Or.inr hl)
    · exact Or.inr hl
  · rintro ((h | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

/-- The ordered pairs of indices among three. -/
theorem fin_three_lt_cases (l l' : Fin 3) (h : l < l') :
    (l = 0 ∧ l' = 1) ∨ (l = 0 ∧ l' = 2) ∨ (l = 1 ∧ l' = 2) := by
  revert l l'
  decide

/-! ### Rectangles and balls -/

/-- A ball of the plane lies in every open rectangle with the same centre whose half sides are at
least the radius. -/
theorem ball_subset_openRect_sub_add {x₀ : ℝ × ℝ} {r r₁ r₂ : ℝ} (h₁ : r ≤ r₁) (h₂ : r ≤ r₂) :
    Metric.ball x₀ r ⊆ openRect (x₀ - (r₁, r₂)) (x₀ + (r₁, r₂)) := by
  intro q hq
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
  exact mem_openRect_sub_add.2 ⟨lt_of_lt_of_le hq.1 h₁, lt_of_lt_of_le hq.2 h₂⟩

/-- A rectangle of the plane lies in every closed ball with the same centre whose radius is at
least the half sides. -/
theorem rect_sub_add_subset_closedBall {x₀ : ℝ × ℝ} {r r₁ r₂ : ℝ} (h₁ : r₁ ≤ r) (h₂ : r₂ ≤ r) :
    rect (x₀ - (r₁, r₂)) (x₀ + (r₁, r₂)) ⊆ Metric.closedBall x₀ r := by
  intro q hq
  obtain ⟨h3, h4⟩ := mem_rect_sub_add.1 hq
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨h3.trans h₁, h4.trans h₂⟩

/-- An open rectangle lies in the closed rectangle with the same corners. -/
theorem openRect_subset_rect (lo hi : ℝ × ℝ) : openRect lo hi ⊆ rect lo hi := fun _ hq =>
  ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩

/-- A parameter at which a curve of a member of a family lies over the open strip is interior to
the parameter set of the curve. -/
theorem exists_pos_forall_Icc_subset_familyDomain (F : ℝ → TangleB a c) (e : ℝ)
    {k : Fin a ⊕ Fin c} {τ₀ : ℝ} (hτ₀ : τ₀ ∈ familyDomain k)
    (hx : projCurve F k e τ₀ ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height) :
    ∃ w₀ > 0, ∀ w, w ≤ w₀ → Icc (τ₀ - w) (τ₀ + w) ⊆ familyDomain k := by
  cases k with
  | inl i =>
    have hends : ∀ τ, (F e).arc i τ ∈ endLines (F e).width (F e).height → τ₀ ≠ τ := by
      intro τ hτ heq
      rw [← heq] at hτ
      have h3 : (projCurve F (Sum.inl i) e τ₀).2 = ((F e).arc i τ₀).2.2 := rfl
      have h4 := (mem_prod.1 hx).2
      rw [h3] at h4
      rcases hτ.2.2.2 with h5 | h5
      · rw [h5] at h4
        exact lt_irrefl _ h4.1
      · rw [h5] at h4
        exact lt_irrefl _ h4.2
    have h0 : 0 < τ₀ := lt_of_le_of_ne hτ₀.1 (Ne.symm (hends 0 ((F e).arc_zero_mem i)))
    have h1 : τ₀ < 1 := lt_of_le_of_ne hτ₀.2 (hends 1 ((F e).arc_one_mem i))
    refine ⟨min τ₀ (1 - τ₀), lt_min h0 (by linarith), fun w hw τ hτ => ?_⟩
    exact ⟨by linarith [hτ.1, min_le_left τ₀ (1 - τ₀)],
      by linarith [hτ.2, min_le_right τ₀ (1 - τ₀)]⟩
  | inr j => exact ⟨1, one_pos, fun w _ τ _ => mem_univ τ⟩

/-- Clean crossing of small rectangles by the hybrids of a smooth family near a regular point of
the projection of the member `F e`: the version of
`TangleB.exists_forall_eventually_clean_crossing` for the projections of the hybrid curves. -/
theorem exists_forall_eventually_hybrid_clean_crossing (hF : IsSmoothFamily F) (e : ℝ)
    (k : Fin a ⊕ Fin c) {τ₀ lam : ℝ} (hlam : 0 < lam)
    (hv : |(deriv (projCurve F k e) τ₀).2| ≠ lam * |(deriv (projCurve F k e) τ₀).1|) :
    ∃ w₀ > 0, ∀ w, 0 < w → w ≤ w₀ → ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ → ∀ᶠ p in 𝓝 ((e, e) : ℝ × ℝ),
        InjOn (fun τ => proj (hybridCurve F e χ k p τ)) (Icc (τ₀ - w) (τ₀ + w)) ∧
        ∃ τm τp, τ₀ - w < τm ∧ τm < τp ∧ τp < τ₀ + w ∧
          (∀ τ ∈ Icc (τ₀ - w) (τ₀ + w), proj (hybridCurve F e χ k p τ) ∈
            rect (projCurve F k e τ₀ - (r, lam * r)) (projCurve F k e τ₀ + (r, lam * r)) ↔
              τ ∈ Icc τm τp) ∧
          (∀ τ ∈ Ioo τm τp, proj (hybridCurve F e χ k p τ) ∈
            openRect (projCurve F k e τ₀ - (r, lam * r)) (projCurve F k e τ₀ + (r, lam * r))) ∧
          proj (hybridCurve F e χ k p τm) ∉
            openRect (projCurve F k e τ₀ - (r, lam * r)) (projCurve F k e τ₀ + (r, lam * r)) ∧
          proj (hybridCurve F e χ k p τp) ∉
            openRect (projCurve F k e τ₀ - (r, lam * r)) (projCurve F k e τ₀ + (r, lam * r)) := by
  have hg₀ : ContDiff ℝ 1 (projCurve F k e) :=
    (contDiff_moving_right (hF.contDiff_projCurve k) e).of_le (by norm_num)
  obtain ⟨w₀, hw₀, H⟩ := exists_forall_eventually_clean_crossing (X := ℝ × ℝ) hg₀ hlam hv
  refine ⟨w₀, hw₀, fun w hw hww => ?_⟩
  obtain ⟨r₀, hr₀, H2⟩ := H w hw hww
  refine ⟨r₀, hr₀, fun r hr hrr χ hχ => ?_⟩
  have hG : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => proj (hybridCurve F e χ k z.1 z.2) :=
    projL.contDiff.comp (contDiff_hybridCurve hF e hχ k)
  exact H2 r hr hrr (fun z => proj (hybridCurve F e χ k z.1 z.2)) (e, e) hG.continuous
    (fun p => (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    (Reidemeister.continuous_deriv_curve (hG.of_le (by norm_num)))
    (fun τ => by rw [hybridCurve_diag]; rfl)

/-! ### The move from three windows -/

/-- The parameter of a point of a window after the affine change of parameter that carries the
unit interval to the window. -/
theorem exists_mem_Icc_window_eq {α : Type*} (C : ℝ → α) {τm τp A : ℝ} (h : τm < τp)
    (hA : A ∈ Icc τm τp) :
    (A - τm) / (τp - τm) ∈ Icc (0 : ℝ) 1 ∧ C (τm + (A - τm) / (τp - τm) * (τp - τm)) = C A := by
  have hpos : 0 < τp - τm := by linarith
  refine ⟨⟨div_nonneg (by linarith [hA.1]) hpos.le, ?_⟩, ?_⟩
  · rw [div_le_one hpos]
    linarith [hA.2]
  · congr 1
    field_simp
    ring

/-- The triple point move from three windows.  Two tangles that agree outside an open rectangle
are related by the triple point move when each of them lies over the rectangle along three
windows of curves with the same ends, each crossing the rectangle cleanly with injective
projection, every two windows cross exactly once, the first above the two others and the second
above the third, and the two crossings on the first window are met in opposite orders in the two
tangles. -/
theorem isTriplePointMove_of_windows {m n : ℕ} {T T' : TangleB m n} {a b : ℝ × ℝ}
    (hag : AgreeOutside a b T T') {C C' : Fin 3 → ℝ → ℝ × ℝ × ℝ} {τm τp : Fin 3 → ℝ}
    (hC : ∀ l, Continuous (C l)) (hC' : ∀ l, Continuous (C' l)) (hlt : ∀ l, τm l < τp l)
    (hinj : ∀ l, InjOn (fun τ => proj (C l τ)) (Icc (τm l) (τp l)))
    (hinj' : ∀ l, InjOn (fun τ => proj (C' l τ)) (Icc (τm l) (τp l)))
    (hint : ∀ l, ∀ τ ∈ Ioo (τm l) (τp l), proj (C l τ) ∈ openRect a b)
    (hint' : ∀ l, ∀ τ ∈ Ioo (τm l) (τp l), proj (C' l τ) ∈ openRect a b)
    (hm : ∀ l, proj (C l (τm l)) ∈ rect a b \ openRect a b)
    (hp : ∀ l, proj (C l (τp l)) ∈ rect a b \ openRect a b)
    (hem : ∀ l, C l (τm l) = C' l (τm l)) (hep : ∀ l, C l (τp l) = C' l (τp l))
    (hcar : T.carrier ∩ proj ⁻¹' rect a b =
      C 0 '' Icc (τm 0) (τp 0) ∪ C 1 '' Icc (τm 1) (τp 1) ∪ C 2 '' Icc (τm 2) (τp 2))
    (hcar' : T'.carrier ∩ proj ⁻¹' rect a b =
      C' 0 '' Icc (τm 0) (τp 0) ∪ C' 1 '' Icc (τm 1) (τp 1) ∪ C' 2 '' Icc (τm 2) (τp 2))
    {A₁ A₂ A₁' A₂' : ℝ} {q₁ q₂ q₃ r₃ q₁' q₂' q₃' r₃' : ℝ × ℝ × ℝ}
    (hA₁ : A₁ ∈ Icc (τm 0) (τp 0)) (hA₂ : A₂ ∈ Icc (τm 0) (τp 0))
    (hA₁' : A₁' ∈ Icc (τm 0) (τp 0)) (hA₂' : A₂' ∈ Icc (τm 0) (τp 0))
    (h01 : CrossOnceAt (C 0 '' Icc (τm 0) (τp 0)) (C 1 '' Icc (τm 1) (τp 1)) (C 0 A₁) q₁)
    (h02 : CrossOnceAt (C 0 '' Icc (τm 0) (τp 0)) (C 2 '' Icc (τm 2) (τp 2)) (C 0 A₂) q₂)
    (h12 : CrossOnceAt (C 1 '' Icc (τm 1) (τp 1)) (C 2 '' Icc (τm 2) (τp 2)) q₃ r₃)
    (h01' : CrossOnceAt (C' 0 '' Icc (τm 0) (τp 0)) (C' 1 '' Icc (τm 1) (τp 1)) (C' 0 A₁') q₁')
    (h02' : CrossOnceAt (C' 0 '' Icc (τm 0) (τp 0)) (C' 2 '' Icc (τm 2) (τp 2)) (C' 0 A₂') q₂')
    (h12' : CrossOnceAt (C' 1 '' Icc (τm 1) (τp 1)) (C' 2 '' Icc (τm 2) (τp 2)) q₃' r₃')
    (hflip : A₁ < A₂ ↔ A₂' < A₁') :
    T.IsTriplePointMove T' := by
  have hm' : ∀ l, proj (C' l (τm l)) ∈ rect a b \ openRect a b := fun l => by
    rw [← hem l]
    exact hm l
  have hp' : ∀ l, proj (C' l (τp l)) ∈ rect a b \ openRect a b := fun l => by
    rw [← hep l]
    exact hp l
  have hS := fun l => isStrandIn_of_injOn_proj (hC l) (hlt l) (hinj l) (hint l) (hm l) (hp l)
  have hS' := fun l =>
    isStrandIn_of_injOn_proj (hC' l) (hlt l) (hinj' l) (hint' l) (hm' l) (hp' l)
  have himg := fun l => image_window_eq (C l) (hlt l)
  have himg' := fun l => image_window_eq (C' l) (hlt l)
  have h0 : ∀ l, C l (τm l + 0 * (τp l - τm l)) = C' l (τm l + 0 * (τp l - τm l)) := fun l => by
    simpa using hem l
  have h1 : ∀ l, C l (τm l + 1 * (τp l - τm l)) = C' l (τm l + 1 * (τp l - τm l)) := fun l => by
    have h2 : τm l + 1 * (τp l - τm l) = τp l := by ring
    rw [h2]
    exact hep l
  obtain ⟨hs, hsC⟩ := exists_mem_Icc_window_eq (C 0) (hlt 0) hA₁
  obtain ⟨hu, huC⟩ := exists_mem_Icc_window_eq (C 0) (hlt 0) hA₂
  obtain ⟨hs', hsC'⟩ := exists_mem_Icc_window_eq (C' 0) (hlt 0) hA₁'
  obtain ⟨hu', huC'⟩ := exists_mem_Icc_window_eq (C' 0) (hlt 0) hA₂'
  have hpos : 0 < τp 0 - τm 0 := by linarith [hlt 0]
  refine ⟨a, b, hag, fun u => C 0 (τm 0 + u * (τp 0 - τm 0)),
    fun u => C 1 (τm 1 + u * (τp 1 - τm 1)), fun u => C 2 (τm 2 + u * (τp 2 - τm 2)),
    fun u => C' 0 (τm 0 + u * (τp 0 - τm 0)), fun u => C' 1 (τm 1 + u * (τp 1 - τm 1)),
    fun u => C' 2 (τm 2 + u * (τp 2 - τm 2)), (hS 0).1, (hS 1).1, (hS 2).1, (hS' 0).1,
    (hS' 1).1, (hS' 2).1, h0 0, h1 0, h0 1, h1 1, h0 2, h1 2, ?_, ?_, (hS 0).2, (hS 1).2,
    (hS 2).2, (hS' 0).2, (hS' 1).2, (hS' 2).2, (A₁ - τm 0) / (τp 0 - τm 0), hs,
    (A₂ - τm 0) / (τp 0 - τm 0), hu, (A₁' - τm 0) / (τp 0 - τm 0), hs',
    (A₂' - τm 0) / (τp 0 - τm 0), hu', q₁, q₂, q₃, r₃, q₁', q₂', q₃', r₃', ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [himg 0, himg 1, himg 2]
    exact hcar
  · rw [himg' 0, himg' 1, himg' 2]
    exact hcar'
  · rw [himg 0, himg 1]
    simp only [hsC]
    exact h01
  · rw [himg 0, himg 2]
    simp only [huC]
    exact h02
  · rw [himg 1, himg 2]
    exact h12
  · rw [himg' 0, himg' 1]
    simp only [hsC']
    exact h01'
  · rw [himg' 0, himg' 2]
    simp only [huC']
    exact h02'
  · rw [himg' 1, himg' 2]
    exact h12'
  · rw [div_lt_div_iff_of_pos_right hpos, div_lt_div_iff_of_pos_right hpos, sub_lt_sub_iff_right,
      sub_lt_sub_iff_right]
    exact hflip

/-! ### Hybrids over a rectangle -/

/-- The part of a hybrid over a rectangle is the union of the windows of its hybrid curves that
account for all parameters over the rectangle. -/
theorem IsHybrid.carrier_inter_preimage_rect {p : ℝ × ℝ} {H : TangleB a c}
    (hH : IsHybrid F e χ p H) {ι : Type*} (k : ι → Fin a ⊕ Fin c) (t τm τp : ι → ℝ) {w : ℝ}
    {lo hi : ℝ × ℝ} (hdom : ∀ l, Icc (t l - w) (t l + w) ⊆ familyDomain (k l))
    (hsub : ∀ l, Icc (τm l) (τp l) ⊆ Icc (t l - w) (t l + w))
    (hiff : ∀ l, ∀ τ ∈ Icc (t l - w) (t l + w),
      proj (hybridCurve F e χ (k l) p τ) ∈ rect lo hi ↔ τ ∈ Icc (τm l) (τp l))
    (hloc : ∀ k' τ', τ' ∈ familyDomain k' → proj (hybridCurve F e χ k' p τ') ∈ rect lo hi →
      ∃ l, k' = k l ∧ ∃ m : ℤ, (k'.isLeft → m = 0) ∧ |τ' - m - t l| < w) :
    H.carrier ∩ proj ⁻¹' rect lo hi = ⋃ l, hybridCurve F e χ (k l) p '' Icc (τm l) (τp l) := by
  ext q
  constructor
  · rintro ⟨hq, hproj⟩
    obtain ⟨k', τ', hτ', rfl⟩ := hH.mem_carrier_iff.1 hq
    obtain ⟨l, hl, m, hm, hlt⟩ := hloc k' τ' hτ' hproj
    have key : hybridCurve F e χ k' p τ' = hybridCurve F e χ k' p (τ' - m) := by
      cases k' with
      | inl i =>
        have hm0 : m = 0 := hm rfl
        simp [hm0]
      | inr j =>
        have := hybridCurve_inr_add_int F e χ j p (τ' - m) m
        rw [sub_add_cancel] at this
        exact this
    have hW : τ' - m ∈ Icc (t l - w) (t l + w) := by
      rw [abs_lt] at hlt
      exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
    rw [key, hl] at hproj ⊢
    exact mem_iUnion.2 ⟨l, τ' - m, (hiff l _ hW).1 hproj, rfl⟩
  · intro hq
    obtain ⟨l, τ, hτ, rfl⟩ := mem_iUnion.1 hq
    exact ⟨hH.mem_carrier_iff.2 ⟨k l, τ, hdom l (hsub l hτ), rfl⟩,
      (hiff l τ (hsub l hτ)).2 hτ⟩

/-- A member of a family and a hybrid with the same first time agree outside an open rectangle
when the cut-off function vanishes at the projections of all points of `F e` whose parameters
give points of either tangle outside the rectangle. -/
theorem agreeOutside_of_isHybrid {s u : ℝ} {T T' : TangleB a c} (hT : IsHybrid F e χ (s, s) T)
    (hT' : IsHybrid F e χ (s, u) T') (hg : T.HasGenericProjection)
    (hg' : T'.HasGenericProjection) {lo hi : ℝ × ℝ}
    (hstrip : rect lo hi ⊆ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height)
    (hne : (openRect lo hi).Nonempty)
    (hout : ∀ k' τ', τ' ∈ familyDomain k' →
      (proj (hybridCurve F e χ k' (s, s) τ') ∉ openRect lo hi ∨
        proj (hybridCurve F e χ k' (s, u) τ') ∉ openRect lo hi) →
      χ (projCurve F k' e τ') = 0) :
    AgreeOutside lo hi T T' := by
  refine ⟨hT.1.trans hT'.1.symm, hT.2.1.trans hT'.2.1.symm, hg, hg', ?_, hne, ?_⟩
  · rw [hT.1, hT.2.1]
    exact hstrip
  · ext q
    simp only [Set.mem_sdiff, mem_preimage]
    constructor
    · rintro ⟨hq, hnot⟩
      obtain ⟨k', τ', hτ', rfl⟩ := hT.mem_carrier_iff.1 hq
      have h0 := hout k' τ' hτ' (Or.inl hnot)
      have heq : hybridCurve F e χ k' (s, s) τ' = hybridCurve F e χ k' (s, u) τ' := by
        rw [hybridCurve_of_eq_zero h0, hybridCurve_of_eq_zero h0]
      exact ⟨hT'.mem_carrier_iff.2 ⟨k', τ', hτ', heq.symm⟩, hnot⟩
    · rintro ⟨hq, hnot⟩
      obtain ⟨k', τ', hτ', rfl⟩ := hT'.mem_carrier_iff.1 hq
      have h0 := hout k' τ' hτ' (Or.inr hnot)
      have heq : hybridCurve F e χ k' (s, s) τ' = hybridCurve F e χ k' (s, u) τ' := by
        rw [hybridCurve_of_eq_zero h0, hybridCurve_of_eq_zero h0]
      exact ⟨hT.mem_carrier_iff.2 ⟨k', τ', hτ', heq⟩, hnot⟩

/-- A window of a member of a family and the window of a hybrid with the same first time cross a
rectangle at the same parameters and the same points, when the cut-off function vanishes at the
projections of the points of `F e` whose parameters give points of the member outside the open
rectangle. -/
theorem window_ends_eq {k : Fin a ⊕ Fin c} {s u : ℝ} {lo hi : ℝ × ℝ} {W : Set ℝ}
    {τm τp τm' τp' : ℝ} (hlt : τm < τp) (hlt' : τm' < τp') (hmW : τm ∈ W) (hpW : τp ∈ W)
    (hm : proj (hybridCurve F e χ k (s, s) τm) ∈ rect lo hi \ openRect lo hi)
    (hp : proj (hybridCurve F e χ k (s, s) τp) ∈ rect lo hi \ openRect lo hi)
    (hiff' : ∀ τ ∈ W, proj (hybridCurve F e χ k (s, u) τ) ∈ rect lo hi ↔ τ ∈ Icc τm' τp')
    (hint' : ∀ τ ∈ Ioo τm' τp', proj (hybridCurve F e χ k (s, u) τ) ∈ openRect lo hi)
    (hout : ∀ τ ∈ W, proj (hybridCurve F e χ k (s, s) τ) ∉ openRect lo hi →
      χ (projCurve F k e τ) = 0) :
    τm' = τm ∧ τp' = τp ∧
      hybridCurve F e χ k (s, s) τm = hybridCurve F e χ k (s, u) τm ∧
      hybridCurve F e χ k (s, s) τp = hybridCurve F e χ k (s, u) τp := by
  have key : ∀ τ ∈ W, proj (hybridCurve F e χ k (s, s) τ) ∈ rect lo hi \ openRect lo hi →
      hybridCurve F e χ k (s, s) τ = hybridCurve F e χ k (s, u) τ ∧ (τ = τm' ∨ τ = τp') := by
    rintro τ hτ ⟨h1, h2⟩
    have h0 := hout τ hτ h2
    have heq : hybridCurve F e χ k (s, s) τ = hybridCurve F e χ k (s, u) τ := by
      rw [hybridCurve_of_eq_zero h0, hybridCurve_of_eq_zero h0]
    rw [heq] at h1 h2
    have h3 : τ ∈ Icc τm' τp' := (hiff' τ hτ).1 h1
    refine ⟨heq, ?_⟩
    by_contra hcon
    push Not at hcon
    exact h2 (hint' τ ⟨lt_of_le_of_ne h3.1 (Ne.symm hcon.1), lt_of_le_of_ne h3.2 hcon.2⟩)
  obtain ⟨e1, c1⟩ := key τm hmW hm
  obtain ⟨e2, c2⟩ := key τp hpW hp
  have h1 : τm' = τm := by
    rcases c1 with c1 | c1
    · exact c1.symm
    · rcases c2 with c2 | c2 <;> linarith
  have h2 : τp' = τp := by
    rcases c2 with c2 | c2
    · rcases c1 with c1 | c1 <;> linarith
    · exact c2.symm
  exact ⟨h1, h2, e1, e2⟩

/-- The crossing of two windows of a member of a family and of a hybrid with the same first
time.  Let the projections of two branches of the family meet exactly once over the windows at
the two times, at points in the rectangle, and for the second time at parameters where the
cut-off function is `1`; let the first branch be in front of the second; and let the hybrid have
no double point with a parameter whose point of `F e` lies outside the zone of the cut-off
function.  Then the two windows cross exactly once, the first above the second, in the member
and in the hybrid. -/
theorem crossOnceAt_hybrid_pair {k₁ k₂ : Fin a ⊕ Fin c} {s u : ℝ} {x₀ : ℝ × ℝ} {ρ : ℝ}
    {lo hi : ℝ × ℝ} {W₁ W₂ : Set ℝ} {τm₁ τp₁ τm₂ τp₂ A B A' B' : ℝ}
    (hχ1 : ∀ x ∈ Metric.closedBall x₀ ρ, χ x = 1)
    (hI₁ : Icc τm₁ τp₁ ⊆ W₁) (hI₂ : Icc τm₂ τp₂ ⊆ W₂)
    (hin₁ : ∀ τ ∈ W₁, proj (hybridCurve F e χ k₁ (s, s) τ) ∈ rect lo hi → τ ∈ Icc τm₁ τp₁)
    (hin₁' : ∀ τ ∈ W₁, proj (hybridCurve F e χ k₁ (s, u) τ) ∈ rect lo hi → τ ∈ Icc τm₁ τp₁)
    (hin₂ : ∀ τ ∈ W₂, proj (hybridCurve F e χ k₂ (s, s) τ) ∈ rect lo hi → τ ∈ Icc τm₂ τp₂)
    (hin₂' : ∀ τ ∈ W₂, proj (hybridCurve F e χ k₂ (s, u) τ) ∈ rect lo hi → τ ∈ Icc τm₂ τp₂)
    (hd : ∀ τ ∈ W₁, ∀ τ' ∈ W₂,
      (hybridCurve F e χ k₁ (s, s) τ).2.1 < (hybridCurve F e χ k₂ (s, s) τ').2.1)
    (hd' : ∀ τ ∈ W₁, ∀ τ' ∈ W₂,
      (hybridCurve F e χ k₁ (s, u) τ).2.1 < (hybridCurve F e χ k₂ (s, u) τ').2.1)
    (hA : A ∈ W₁) (hB : B ∈ W₂) (hAB : projCurve F k₁ s A = projCurve F k₂ s B)
    (hArect : proj (hybridCurve F e χ k₁ (s, s) A) ∈ rect lo hi)
    (huniq : ∀ τ ∈ W₁, ∀ τ' ∈ W₂, projCurve F k₁ s τ = projCurve F k₂ s τ' → τ = A ∧ τ' = B)
    (hA' : A' ∈ W₁) (hB' : B' ∈ W₂) (hAB' : projCurve F k₁ u A' = projCurve F k₂ u B')
    (hA'ball : projCurve F k₁ e A' ∈ Metric.closedBall x₀ ρ)
    (hB'ball : projCurve F k₂ e B' ∈ Metric.closedBall x₀ ρ)
    (hA'rect : proj (hybridCurve F e χ k₁ (s, u) A') ∈ rect lo hi)
    (huniq' : ∀ τ ∈ W₁, ∀ τ' ∈ W₂, projCurve F k₁ u τ = projCurve F k₂ u τ' →
      τ = A' ∧ τ' = B')
    (hexcl : ∀ τ ∈ W₁, ∀ τ' ∈ W₂,
      (projCurve F k₁ e τ ∉ Metric.ball x₀ ρ ∨ projCurve F k₂ e τ' ∉ Metric.ball x₀ ρ) →
      proj (hybridCurve F e χ k₁ (s, u) τ) ≠ proj (hybridCurve F e χ k₂ (s, u) τ')) :
    A ∈ Icc τm₁ τp₁ ∧ A' ∈ Icc τm₁ τp₁ ∧
      CrossOnceAt (hybridCurve F e χ k₁ (s, s) '' Icc τm₁ τp₁)
        (hybridCurve F e χ k₂ (s, s) '' Icc τm₂ τp₂)
        (hybridCurve F e χ k₁ (s, s) A) (hybridCurve F e χ k₂ (s, s) B) ∧
      CrossOnceAt (hybridCurve F e χ k₁ (s, u) '' Icc τm₁ τp₁)
        (hybridCurve F e χ k₂ (s, u) '' Icc τm₂ τp₂)
        (hybridCurve F e χ k₁ (s, u) A') (hybridCurve F e χ k₂ (s, u) B') := by
  have hdiag : ∀ (k : Fin a ⊕ Fin c) (τ : ℝ),
      proj (hybridCurve F e χ k (s, s) τ) = projCurve F k s τ := fun k τ => by
    rw [hybridCurve_diag]
    rfl
  have hone : ∀ (k : Fin a ⊕ Fin c) (τ : ℝ), projCurve F k e τ ∈ Metric.closedBall x₀ ρ →
      proj (hybridCurve F e χ k (s, u) τ) = projCurve F k u τ := fun k τ hτ => by
    rw [hybridCurve_of_eq_one (hχ1 _ hτ)]
    rfl
  have hAI : A ∈ Icc τm₁ τp₁ := hin₁ A hA hArect
  have hBI : B ∈ Icc τm₂ τp₂ := hin₂ B hB (by rw [hdiag, ← hAB, ← hdiag]; exact hArect)
  have hAI' : A' ∈ Icc τm₁ τp₁ := hin₁' A' hA' hA'rect
  have hBI' : B' ∈ Icc τm₂ τp₂ :=
    hin₂' B' hB' (by rw [hone k₂ B' hB'ball, ← hAB', ← hone k₁ A' hA'ball]; exact hA'rect)
  refine ⟨hAI, hAI', ⟨⟨A, hAI, rfl⟩, ⟨B, hBI, rfl⟩, ⟨?_, hd A hA B hB⟩, ?_⟩,
    ⟨⟨A', hAI', rfl⟩, ⟨B', hBI', rfl⟩, ⟨?_, hd' A' hA' B' hB'⟩, ?_⟩⟩
  · rw [hdiag, hdiag, hAB]
  · rintro p' ⟨τ, hτ, rfl⟩ q' ⟨τ', hτ', rfl⟩ hpq
    rw [hdiag, hdiag] at hpq
    obtain ⟨h1, h2⟩ := huniq τ (hI₁ hτ) τ' (hI₂ hτ') hpq
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · rw [hone k₁ A' hA'ball, hone k₂ B' hB'ball, hAB']
  · rintro p' ⟨τ, hτ, rfl⟩ q' ⟨τ', hτ', rfl⟩ hpq
    by_cases hK : projCurve F k₁ e τ ∉ Metric.ball x₀ ρ ∨ projCurve F k₂ e τ' ∉ Metric.ball x₀ ρ
    · exact absurd hpq (hexcl τ (hI₁ hτ) τ' (hI₂ hτ') hK)
    · push Not at hK
      rw [hone k₁ τ (Metric.ball_subset_closedBall hK.1),
        hone k₂ τ' (Metric.ball_subset_closedBall hK.2)] at hpq
      obtain ⟨h1, h2⟩ := huniq' τ (hI₁ hτ) τ' (hI₂ hτ') hpq
      rw [h1, h2]
      exact ⟨rfl, rfl⟩

/-! ### The move between a member and a hybrid -/

/-- The triple point move between a member of a family and a hybrid with the same first time,
from the behaviour of three branches on windows.  For both pairs of times, `(s, s)` of the member
and `(s, u)` of the hybrid, let each branch cross the rectangle cleanly on its window, let the
cut-off function vanish at the projections of the points of `F e` whose parameters give points
outside the open rectangle, let all parameters over the rectangle lie in the windows, let the
branches be ordered by depth on the windows, and let the parameters of the windows at which `F e`
is near the centre give points over the rectangle.  Let the hybrid have no double point on the
windows at a parameter whose point of `F e` is not near the centre, let every two branches of the
family meet exactly once over the windows at the times `s` and `u`, at parameters `A`, `B` at
which `F e` is near the centre, and let the two meeting points on the first branch exchange
their order between the two times.  Then the member and the hybrid are related by the triple
point move. -/
theorem isTriplePointMove_of_hybrid_windows (hF : IsSmoothFamily F) (hχ : ContDiff ℝ ∞ χ)
    {k : Fin 3 → Fin a ⊕ Fin c} {t : Fin 3 → ℝ} {w ρ s u : ℝ} {x₀ lo hi : ℝ × ℝ}
    {H : TangleB a c} (hH : IsHybrid F e χ (s, u) H) (hg : (F s).HasGenericProjection)
    (hg' : H.HasGenericProjection)
    (hstrip : rect lo hi ⊆ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height)
    (hne : (openRect lo hi).Nonempty) (hχ1 : ∀ x ∈ Metric.closedBall x₀ ρ, χ x = 1)
    (hdom : ∀ l, Icc (t l - w) (t l + w) ⊆ familyDomain (k l))
    (hclean : ∀ p : ℝ × ℝ, p = (s, s) ∨ p = (s, u) → ∀ l,
      InjOn (fun τ => proj (hybridCurve F e χ (k l) p τ)) (Icc (t l - w) (t l + w)) ∧
      ∃ τm τp, t l - w < τm ∧ τm < τp ∧ τp < t l + w ∧
        (∀ τ ∈ Icc (t l - w) (t l + w),
          proj (hybridCurve F e χ (k l) p τ) ∈ rect lo hi ↔ τ ∈ Icc τm τp) ∧
        (∀ τ ∈ Ioo τm τp, proj (hybridCurve F e χ (k l) p τ) ∈ openRect lo hi) ∧
        proj (hybridCurve F e χ (k l) p τm) ∉ openRect lo hi ∧
        proj (hybridCurve F e χ (k l) p τp) ∉ openRect lo hi)
    (hout : ∀ p : ℝ × ℝ, p = (s, s) ∨ p = (s, u) → ∀ k' τ', τ' ∈ familyDomain k' →
      proj (hybridCurve F e χ k' p τ') ∉ openRect lo hi → χ (projCurve F k' e τ') = 0)
    (hloc : ∀ p : ℝ × ℝ, p = (s, s) ∨ p = (s, u) → ∀ k' τ', τ' ∈ familyDomain k' →
      proj (hybridCurve F e χ k' p τ') ∈ rect lo hi →
      ∃ l, k' = k l ∧ ∃ m : ℤ, (k'.isLeft → m = 0) ∧ |τ' - m - t l| < w)
    (hdepth : ∀ p : ℝ × ℝ, p = (s, s) ∨ p = (s, u) → ∀ l l', l < l' →
      ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
        (hybridCurve F e χ (k l) p τ).2.1 < (hybridCurve F e χ (k l') p τ').2.1)
    (hnear : ∀ p : ℝ × ℝ, p = (s, s) ∨ p = (s, u) → ∀ l, ∀ τ ∈ Icc (t l - w) (t l + w),
      projCurve F (k l) e τ ∈ Metric.ball x₀ ρ →
      proj (hybridCurve F e χ (k l) p τ) ∈ rect lo hi)
    (hexcl : ∀ l l', l < l' → ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
      (projCurve F (k l) e τ ∉ Metric.ball x₀ ρ ∨ projCurve F (k l') e τ' ∉ Metric.ball x₀ ρ) →
      proj (hybridCurve F e χ (k l) (s, u) τ) ≠ proj (hybridCurve F e χ (k l') (s, u) τ'))
    {A B : Fin 3 → Fin 3 → ℝ → ℝ}
    (hcross : ∀ v, v = s ∨ v = u → ∀ l l', l < l' →
      A l l' v ∈ Icc (t l - w) (t l + w) ∧ B l l' v ∈ Icc (t l' - w) (t l' + w) ∧
      projCurve F (k l) e (A l l' v) ∈ Metric.ball x₀ ρ ∧
      projCurve F (k l') e (B l l' v) ∈ Metric.ball x₀ ρ ∧
      projCurve F (k l) v (A l l' v) = projCurve F (k l') v (B l l' v) ∧
      ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
        projCurve F (k l) v τ = projCurve F (k l') v τ' → τ = A l l' v ∧ τ' = B l l' v)
    (hflip : A 0 1 s < A 0 2 s ↔ A 0 2 u < A 0 1 u) :
    (F s).IsTriplePointMove H := by
  have hp₁ : ((s, s) : ℝ × ℝ) = (s, s) ∨ ((s, s) : ℝ × ℝ) = (s, u) := Or.inl rfl
  have hp₂ : ((s, u) : ℝ × ℝ) = (s, s) ∨ ((s, u) : ℝ × ℝ) = (s, u) := Or.inr rfl
  choose hinj τm τp hm1 hlt hp1 hiff hint hmo hpo using hclean (s, s) hp₁
  choose hinj' τm' τp' hm1' hlt' hp1' hiff' hint' hmo' hpo' using hclean (s, u) hp₂
  have hsubW : ∀ l, Icc (τm l) (τp l) ⊆ Icc (t l - w) (t l + w) := fun l τ hτ =>
    ⟨by linarith [hτ.1, hm1 l], by linarith [hτ.2, hp1 l]⟩
  have hmW : ∀ l, τm l ∈ Icc (t l - w) (t l + w) := fun l =>
    ⟨(hm1 l).le, by linarith [hlt l, hp1 l]⟩
  have hpW : ∀ l, τp l ∈ Icc (t l - w) (t l + w) := fun l =>
    ⟨by linarith [hlt l, hm1 l], (hp1 l).le⟩
  have hm : ∀ l, proj (hybridCurve F e χ (k l) (s, s) (τm l)) ∈ rect lo hi \ openRect lo hi :=
    fun l => ⟨(hiff l _ (hmW l)).2 (left_mem_Icc.2 (hlt l).le), hmo l⟩
  have hp : ∀ l, proj (hybridCurve F e χ (k l) (s, s) (τp l)) ∈ rect lo hi \ openRect lo hi :=
    fun l => ⟨(hiff l _ (hpW l)).2 (right_mem_Icc.2 (hlt l).le), hpo l⟩
  have hends := fun l => window_ends_eq (hlt l) (hlt' l) (hmW l) (hpW l) (hm l) (hp l) (hiff' l)
    (hint' l) (fun τ hτ hnot => hout (s, s) hp₁ (k l) τ (hdom l hτ) hnot)
  have hτm : τm = τm' := funext fun l => (hends l).1.symm
  have hτp : τp = τp' := funext fun l => (hends l).2.1.symm
  subst hτm hτp
  have hag : AgreeOutside lo hi (F s) H :=
    agreeOutside_of_isHybrid (isHybrid_diag hF e χ s) hH hg hg' hstrip hne
      (fun k' τ' hτ' hor => hor.elim (hout (s, s) hp₁ k' τ' hτ') (hout (s, u) hp₂ k' τ' hτ'))
  have hcar := (isHybrid_diag hF e χ s).carrier_inter_preimage_rect k t τm τp hdom hsubW hiff
    (hloc (s, s) hp₁)
  have hcar' := hH.carrier_inter_preimage_rect k t τm τp hdom hsubW hiff' (hloc (s, u) hp₂)
  rw [iUnion_fin_three] at hcar hcar'
  have pairKey : ∀ l l', l < l' →
      A l l' s ∈ Icc (τm l) (τp l) ∧ A l l' u ∈ Icc (τm l) (τp l) ∧
      CrossOnceAt (hybridCurve F e χ (k l) (s, s) '' Icc (τm l) (τp l))
        (hybridCurve F e χ (k l') (s, s) '' Icc (τm l') (τp l'))
        (hybridCurve F e χ (k l) (s, s) (A l l' s))
        (hybridCurve F e χ (k l') (s, s) (B l l' s)) ∧
      CrossOnceAt (hybridCurve F e χ (k l) (s, u) '' Icc (τm l) (τp l))
        (hybridCurve F e χ (k l') (s, u) '' Icc (τm l') (τp l'))
        (hybridCurve F e χ (k l) (s, u) (A l l' u))
        (hybridCurve F e χ (k l') (s, u) (B l l' u)) := by
    intro l l' hll
    obtain ⟨hA, hB, hAb, -, hAB, huniq⟩ := hcross s (Or.inl rfl) l l' hll
    obtain ⟨hA', hB', hAb', hBb', hAB', huniq'⟩ := hcross u (Or.inr rfl) l l' hll
    exact crossOnceAt_hybrid_pair hχ1 (hsubW l) (hsubW l')
      (fun τ hτ h => (hiff l τ hτ).1 h) (fun τ hτ h => (hiff' l τ hτ).1 h)
      (fun τ hτ h => (hiff l' τ hτ).1 h) (fun τ hτ h => (hiff' l' τ hτ).1 h)
      (hdepth (s, s) hp₁ l l' hll) (hdepth (s, u) hp₂ l l' hll)
      hA hB hAB (hnear (s, s) hp₁ l _ hA hAb) huniq
      hA' hB' hAB' (Metric.ball_subset_closedBall hAb') (Metric.ball_subset_closedBall hBb')
      (hnear (s, u) hp₂ l _ hA' hAb') huniq' (hexcl l l' hll)
  obtain ⟨hA₁, hA₁', h01, h01'⟩ := pairKey 0 1 (by decide)
  obtain ⟨hA₂, hA₂', h02, h02'⟩ := pairKey 0 2 (by decide)
  obtain ⟨-, -, h12, h12'⟩ := pairKey 1 2 (by decide)
  have hcont : ∀ (p : ℝ × ℝ) (l : Fin 3), Continuous (hybridCurve F e χ (k l) p) := fun p l =>
    (contDiff_hybridCurve hF e hχ (k l)).continuous.comp (continuous_const.prodMk continuous_id)
  exact isTriplePointMove_of_windows hag (C := fun l => hybridCurve F e χ (k l) (s, s))
    (C' := fun l => hybridCurve F e χ (k l) (s, u)) (hcont _) (hcont _) hlt
    (fun l => (hinj l).mono (hsubW l)) (fun l => (hinj' l).mono (hsubW l)) hint hint' hm hp
    (fun l => (hends l).2.2.1) (fun l => (hends l).2.2.2) hcar hcar' hA₁ hA₂ hA₁' hA₂'
    h01 h02 h12 h01' h02' h12' hflip

/-! ### Passing the event -/

/-- Passing a triple point event whose branches are listed from front to back: the earlier member
of the family and the hybrid that has passed the event near the triple point are related by the
triple point move. -/
theorem IsTripleEvent.exists_isTriplePointMove_of_lt {k : Fin 3 → Fin a ⊕ Fin c}
    {t : Fin 3 → ℝ} (h : IsTripleEvent F e k t) (hF : IsSmoothFamily F)
    (hx : projCurve F (k 0) e (t 0) ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height)
    (h01 : (familyCurve F (k 0) e (t 0)).2.1 < (familyCurve F (k 1) e (t 1)).2.1)
    (h12 : (familyCurve F (k 1) e (t 1)).2.1 < (familyCurve F (k 2) e (t 2)).2.1) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x ∈ Metric.closedBall (projCurve F (k 0) e (t 0)) ρ, χ x = 1) →
      (∀ x, x ∉ Metric.ball (projCurve F (k 0) e (t 0)) (2 * ρ) → χ x = 0) →
      ∃ δ > 0, ∀ s u, e - δ < s → s < e → e < u → u < e + δ →
        (F s).HasGenericProjection → ∀ H : TangleB a c, IsHybrid F e χ (s, u) H →
          H.HasGenericProjection → (F s).IsTriplePointMove H := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = projCurve F (k 0) e (t 0) := ⟨_, rfl⟩
  rw [← hx₀] at hx ⊢
  have hpe : ∀ l, projCurve F (k l) e (t l) = x₀ := fun l => (h.proj_eq l).trans hx₀.symm
  obtain ⟨y, hy⟩ : ∃ y : Fin 3 → ℝ, ∀ l, y l = (familyCurve F (k l) e (t l)).2.1 :=
    ⟨_, fun _ => rfl⟩
  rw [← hy 0, ← hy 1] at h01
  rw [← hy 1, ← hy 2] at h12
  obtain ⟨gap, hgap, hgap1, hgap2⟩ : ∃ gap > 0, y 0 + gap ≤ y 1 ∧ y 1 + gap ≤ y 2 :=
    ⟨min (y 1 - y 0) (y 2 - y 1), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (y 1 - y 0) (y 2 - y 1)],
      by linarith [min_le_right (y 1 - y 0) (y 2 - y 1)]⟩
  have hygap : ∀ l l', l < l' → y l + gap ≤ y l' := by
    intro l l' hll
    rcases fin_three_lt_cases l l' hll with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hgap1
    · linarith
    · exact hgap2
  -- the velocities and the shape of the rectangles
  have hsucc : ∀ l : Fin 3, l ≠ l + 1 := by decide
  have hv : ∀ l, deriv (projCurve F (k l) e) (t l) ≠ 0 := fun l hl => by
    have h1 := h.det_ne_zero l (l + 1) (hsucc l)
    rw [hl] at h1
    exact h1 (by simp [det2])
  obtain ⟨lam, hlam1, hlam⟩ :=
    exists_one_le_forall_abs_ne (fun l => deriv (projCurve F (k l) e) (t l)) hv
  have hlam0 : 0 < lam := by linarith
  -- the three crossings near the event
  have hsm : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => projCurve F (k l) p.1 p.2 := fun l =>
    hF.contDiff_projCurve (k l)
  have hcl : ∀ l, Continuous (projCurve F (k l) e) := fun l =>
    (hsm l).continuous.comp (continuous_const.prodMk continuous_id)
  have hdet : ∀ l l', l ≠ l' → det2L (deriv (projCurve F (k l) e) (t l))
      (deriv (projCurve F (k l') e) (t l')) ≠ 0 := fun l l' hll => by
    rw [det2L_apply]
    exact h.det_ne_zero l l' hll
  have hnd : Function.Injective (fderiv ℝ (tripleMap (projCurve F (k 0)) (projCurve F (k 1))
      (projCurve F (k 2))) (e, t 0, t 1, t 2)) := by
    simpa using h.injective_fderiv 1
  obtain ⟨a₂, b₂, a₃, b₃, κ, hκ, Hflip⟩ := exists_triple_flip isAreaForm_det2L
    (γ₁ := projCurve F (k 0)) (γ₂ := projCurve F (k 1)) (γ₃ := projCurve F (k 2)) (hsm 0)
    (hsm 1) (hsm 2) ((hpe 0).trans (hpe 1).symm) ((hpe 0).trans (hpe 2).symm)
    (hdet 0 1 (by decide)) (hdet 0 2 (by decide)) hnd
  obtain ⟨a₁, b₁, -, -, -, Hcross⟩ := exists_crossing isAreaForm_det2L
    (γ₁ := projCurve F (k 1)) (γ₂ := projCurve F (k 2)) (hsm 1) (hsm 2)
    ((hpe 1).trans (hpe 2).symm) (hdet 1 2 (by decide))
  obtain ⟨A, hA01, hA02, hA12⟩ : ∃ A : Fin 3 → Fin 3 → ℝ → ℝ,
      A 0 1 = a₂ ∧ A 0 2 = a₃ ∧ A 1 2 = a₁ :=
    ⟨fun l l' => if l = 0 then (if l' = 1 then a₂ else a₃) else a₁, by simp, by simp, by simp⟩
  obtain ⟨B, hB01, hB02, hB12⟩ : ∃ B : Fin 3 → Fin 3 → ℝ → ℝ,
      B 0 1 = b₂ ∧ B 0 2 = b₃ ∧ B 1 2 = b₁ :=
    ⟨fun l l' => if l = 0 then (if l' = 1 then b₂ else b₃) else b₁, by simp, by simp, by simp⟩
  -- the windows
  have hW1 : ∀ l, ∃ w₀ > 0, ∀ w, 0 < w → w ≤ w₀ → ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ → ∀ᶠ p in 𝓝 ((e, e) : ℝ × ℝ),
        InjOn (fun τ => proj (hybridCurve F e χ (k l) p τ)) (Icc (t l - w) (t l + w)) ∧
        ∃ τm τp, t l - w < τm ∧ τm < τp ∧ τp < t l + w ∧
          (∀ τ ∈ Icc (t l - w) (t l + w), proj (hybridCurve F e χ (k l) p τ) ∈
            rect (x₀ - (r, lam * r)) (x₀ + (r, lam * r)) ↔ τ ∈ Icc τm τp) ∧
          (∀ τ ∈ Ioo τm τp, proj (hybridCurve F e χ (k l) p τ) ∈
            openRect (x₀ - (r, lam * r)) (x₀ + (r, lam * r))) ∧
          proj (hybridCurve F e χ (k l) p τm) ∉
            openRect (x₀ - (r, lam * r)) (x₀ + (r, lam * r)) ∧
          proj (hybridCurve F e χ (k l) p τp) ∉
            openRect (x₀ - (r, lam * r)) (x₀ + (r, lam * r)) := by
    intro l
    have h1 := exists_forall_eventually_hybrid_clean_crossing hF e (k l) hlam0 (hlam l)
    rw [hpe l] at h1
    exact h1
  choose wcc hwcc Hcc using hW1
  have hW2 : ∀ l, ∃ wd > 0, ∀ τ, |τ - t l| < wd →
      |(familyCurve F (k l) e τ).2.1 - y l| < gap / 5 := by
    intro l
    have hc : Continuous fun τ => (familyCurve F (k l) e τ).2.1 :=
      (continuous_fst.comp continuous_snd).comp
        ((hF.contDiff_familyCurve (k l)).continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨wd, hwd, H⟩ := Metric.continuous_iff.1 hc (t l) (gap / 5) (by positivity)
    refine ⟨wd, hwd, fun τ hτ => ?_⟩
    have h1 : dist (familyCurve F (k l) e τ).2.1 (familyCurve F (k l) e (t l)).2.1 < gap / 5 :=
      H τ (by rwa [Real.dist_eq])
    rwa [Real.dist_eq, ← hy l] at h1
  choose wd hwd Hwd using hW2
  have hW3 : ∀ l, ∃ w₀ > 0, ∀ w, w ≤ w₀ → Icc (t l - w) (t l + w) ⊆ familyDomain (k l) :=
    fun l => exists_pos_forall_Icc_subset_familyDomain F e (h.mem l) (by rw [hpe l]; exact hx)
  choose wdom hwdom Hwdom using hW3
  obtain ⟨w₀, hw₀, hw₀le⟩ := NormalBand.exists_pos_forall_le
    (fun l => min (wcc l) (min (wd l) (wdom l)))
    (fun l => lt_min (hwcc l) (lt_min (hwd l) (hwdom l)))
  have hw₀cc : ∀ l, w₀ ≤ wcc l := fun l => (hw₀le l).trans (min_le_left _ _)
  have hw₀d : ∀ l, w₀ ≤ wd l := fun l =>
    (hw₀le l).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw₀dom : ∀ l, w₀ ≤ wdom l := fun l =>
    (hw₀le l).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δf, hδf, hδfle, εf, hεf, Hf⟩ := Hflip w₀ hw₀
  obtain ⟨δc, hδc, hδcle, εc, hεc, Hc⟩ := Hcross δf hδf
  obtain ⟨w, hw, hwδc⟩ : ∃ w > 0, w < δc := ⟨δc / 2, by positivity, by linarith⟩
  have hwδf : w < δf := lt_of_lt_of_le hwδc hδcle
  have hww₀ : w < w₀ := lt_of_lt_of_le hwδf hδfle
  have habsW : ∀ l τ, τ ∈ Icc (t l - w) (t l + w) → |τ - t l| ≤ w := fun l τ hτ =>
    abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hdomW : ∀ l, Icc (t l - w) (t l + w) ⊆ familyDomain (k l) := fun l =>
    Hwdom l w (hww₀.le.trans (hw₀dom l))
  -- at the time of the event the branches meet on the windows at the triple point only
  have hstat_aux : ∀ (l l' : Fin 3) (a b : ℝ → ℝ) (δ : ℝ), w < δ →
      (∀ τ τ', |τ - t l| < δ → |τ' - t l'| < δ →
        projCurve F (k l) e τ = projCurve F (k l') e τ' → τ = a e ∧ τ' = b e) →
      ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
        projCurve F (k l) e τ = projCurve F (k l') e τ' → τ = t l ∧ τ' = t l' := by
    intro l l' a b δ hδ hu τ hτ τ' hτ' heq
    have h1 := hu τ τ' (lt_of_le_of_lt (habsW l τ hτ) hδ)
      (lt_of_le_of_lt (habsW l' τ' hτ') hδ) heq
    have h2 := hu (t l) (t l') (by simpa using hw.trans hδ) (by simpa using hw.trans hδ)
      ((hpe l).trans (hpe l').symm)
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  have hstat : ∀ l l', l < l' → ∀ τ ∈ Icc (t l - w) (t l + w),
      ∀ τ' ∈ Icc (t l' - w) (t l' + w),
      projCurve F (k l) e τ = projCurve F (k l') e τ' → τ = t l ∧ τ' = t l' := by
    intro l l' hll
    rcases fin_three_lt_cases l l' hll with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hstat_aux 0 1 a₂ b₂ δf hwδf (Hf e (by simpa using hεf)).1.2.2.2
    · exact hstat_aux 0 2 a₃ b₃ δf hwδf (Hf e (by simpa using hεf)).2.1.2.2.2
    · exact hstat_aux 1 2 a₁ b₁ δc hwδc (Hc e (by simpa using hεc)).2.2.2
  -- the radii
  choose rcc hrcc Hrcc using fun l => Hcc l w hw (hww₀.le.trans (hw₀cc l))
  obtain ⟨rmin, hrmin, hrminle⟩ := NormalBand.exists_pos_forall_le rcc hrcc
  have halone : ∀ k' τ', τ' ∈ familyDomain k' → projCurve F k' e τ' = x₀ →
      ∃ l, k' = k l ∧ ∃ m : ℤ, (k'.isLeft → m = 0) ∧ τ' = t l + m := by
    intro k' τ' hτ' hp
    obtain ⟨l, hl⟩ := h.alone k' τ' hτ' (hp.trans hx₀)
    exact ⟨l, familyCurve_eq_imp F e hτ' (h.mem l) hl⟩
  obtain ⟨rloc, hrloc, Hloc⟩ := exists_pos_forall_mem_closedBall_imp hF e k t halone hw
  obtain ⟨rs, hrs, Hrs⟩ : ∃ rs > 0,
      Metric.closedBall x₀ rs ⊆ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height :=
    Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hx)
  refine ⟨min (rmin / 3) (min (rloc / (4 * lam)) (rs / (3 * lam))), by positivity, ?_⟩
  intro ρ hρ hρle χ hχ hχ1 hχ0
  have hρ1 : 3 * ρ ≤ rmin := by
    have h1 := hρle.trans (min_le_left _ _)
    linarith
  have hρ2 : 4 * lam * ρ ≤ rloc := by
    have h1 := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hρ3 : 3 * lam * ρ ≤ rs := by
    have h1 := hρle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hlamρ : ρ ≤ lam * ρ := by nlinarith
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = x₀ - (3 * ρ, lam * (3 * ρ)) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = x₀ + (3 * ρ, lam * (3 * ρ)) := ⟨_, rfl⟩
  have hG1 : Metric.ball x₀ (3 * ρ) ⊆ openRect lo hi := by
    rw [hlo, hhi]
    exact ball_subset_openRect_sub_add le_rfl (by linarith)
  have hG2 : rect lo hi ⊆ Metric.closedBall x₀ (3 * lam * ρ) := by
    rw [hlo, hhi]
    exact rect_sub_add_subset_closedBall (by linarith) (by linarith)
  have hstrip : rect lo hi ⊆ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height :=
    hG2.trans ((Metric.closedBall_subset_closedBall hρ3).trans Hrs)
  have hne : (openRect lo hi).Nonempty := ⟨x₀, hG1 (Metric.mem_ball_self (by positivity))⟩
  -- the crossings stay near the triple point
  have hnearw : ∀ l, ∃ wn > 0, ∀ τ, |τ - t l| < wn →
      projCurve F (k l) e τ ∈ Metric.ball x₀ ρ := by
    intro l
    obtain ⟨wn, hwn, H⟩ := Metric.continuous_iff.1 (hcl l) (t l) ρ hρ
    refine ⟨wn, hwn, fun τ hτ => ?_⟩
    have h1 : dist (projCurve F (k l) e τ) (projCurve F (k l) e (t l)) < ρ :=
      H τ (by rwa [Real.dist_eq])
    rw [hpe l] at h1
    exact Metric.mem_ball.2 h1
  choose wn hwn Hwn using hnearw
  obtain ⟨wn₀, hwn₀, hwn₀le⟩ := NormalBand.exists_pos_forall_le wn hwn
  obtain ⟨δf', hδf', hδf'le, εf', hεf', Hf'⟩ := Hflip (min w wn₀) (lt_min hw hwn₀)
  obtain ⟨δc', hδc', hδc'le, εc', hεc', Hc'⟩ := Hcross (min w wn₀) (lt_min hw hwn₀)
  have hpair : ∀ (l l' : Fin 3) (a b : ℝ → ℝ) (δ δ' v : ℝ), w < δ → δ' ≤ min w wn₀ →
      |a v - t l| < δ' → |b v - t l'| < δ' →
      projCurve F (k l) v (a v) = projCurve F (k l') v (b v) →
      (∀ τ τ', |τ - t l| < δ → |τ' - t l'| < δ →
        projCurve F (k l) v τ = projCurve F (k l') v τ' → τ = a v ∧ τ' = b v) →
      a v ∈ Icc (t l - w) (t l + w) ∧ b v ∈ Icc (t l' - w) (t l' + w) ∧
      projCurve F (k l) e (a v) ∈ Metric.ball x₀ ρ ∧
      projCurve F (k l') e (b v) ∈ Metric.ball x₀ ρ ∧
      projCurve F (k l) v (a v) = projCurve F (k l') v (b v) ∧
      ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
        projCurve F (k l) v τ = projCurve F (k l') v τ' → τ = a v ∧ τ' = b v := by
    intro l l' a b δ δ' v hδ hδ' ha hb hab hu
    have hδ'w : δ' ≤ w := hδ'.trans (min_le_left _ _)
    have hδ'n : δ' ≤ wn₀ := hδ'.trans (min_le_right _ _)
    refine ⟨?_, ?_, Hwn l _ (lt_of_lt_of_le ha (hδ'n.trans (hwn₀le l))),
      Hwn l' _ (lt_of_lt_of_le hb (hδ'n.trans (hwn₀le l'))), hab, fun τ hτ τ' hτ' heq =>
      hu τ τ' (lt_of_le_of_lt (habsW l τ hτ) hδ) (lt_of_le_of_lt (habsW l' τ' hτ') hδ) heq⟩
    · rw [abs_lt] at ha
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    · rw [abs_lt] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  -- the hybrids for pairs of times near the event
  have hε₁ : 0 < min ρ (gap / 5) := lt_min hρ (by positivity)
  have E1 := eventually_forall_dist_hybridCurve_lt hF hχ e hε₁
  have E2 : ∀ᶠ p in 𝓝 ((e, e) : ℝ × ℝ), ∀ l,
      InjOn (fun τ => proj (hybridCurve F e χ (k l) p τ)) (Icc (t l - w) (t l + w)) ∧
      ∃ τm τp, t l - w < τm ∧ τm < τp ∧ τp < t l + w ∧
        (∀ τ ∈ Icc (t l - w) (t l + w),
          proj (hybridCurve F e χ (k l) p τ) ∈ rect lo hi ↔ τ ∈ Icc τm τp) ∧
        (∀ τ ∈ Ioo τm τp, proj (hybridCurve F e χ (k l) p τ) ∈ openRect lo hi) ∧
        proj (hybridCurve F e χ (k l) p τm) ∉ openRect lo hi ∧
        proj (hybridCurve F e χ (k l) p τp) ∉ openRect lo hi := by
    rw [hlo, hhi]
    exact eventually_all.2 fun l =>
      Hrcc l (3 * ρ) (by positivity) (hρ1.trans (hrminle l)) χ hχ
  have E3 : ∀ᶠ p in 𝓝 ((e, e) : ℝ × ℝ), ∀ l l', l < l' →
      ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
      (projCurve F (k l) e τ ∉ Metric.ball x₀ ρ ∨ projCurve F (k l') e τ' ∉ Metric.ball x₀ ρ) →
      proj (hybridCurve F e χ (k l) p τ) ≠ proj (hybridCurve F e χ (k l') p τ') := by
    refine eventually_all.2 fun l => eventually_all.2 fun l' =>
      eventually_imp_distrib_left.2 fun hll => ?_
    have hK : IsCompact ((Icc (t l - w) (t l + w) ×ˢ Icc (t l' - w) (t l' + w)) ∩
        ({z : ℝ × ℝ | projCurve F (k l) e z.1 ∉ Metric.ball x₀ ρ} ∪
          {z : ℝ × ℝ | projCurve F (k l') e z.2 ∉ Metric.ball x₀ ρ})) :=
      (isCompact_Icc.prod isCompact_Icc).inter_right
        (((Metric.isOpen_ball.isClosed_compl).preimage ((hcl l).comp continuous_fst)).union
          ((Metric.isOpen_ball.isClosed_compl).preimage ((hcl l').comp continuous_snd)))
    have hh : ∀ l, Continuous fun q : (ℝ × ℝ) × ℝ => proj (hybridCurve F e χ (k l) q.1 q.2) :=
      fun l => projL.continuous.comp (contDiff_hybridCurve hF e hχ (k l)).continuous
    have hG : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        (proj (hybridCurve F e χ (k l) q.1 q.2.1), proj (hybridCurve F e χ (k l') q.1 q.2.2)) :=
      ((hh l).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((hh l').comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    have hU : IsOpen {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1 ≠ q.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    have hst : ∀ z ∈ (Icc (t l - w) (t l + w) ×ˢ Icc (t l' - w) (t l' + w)) ∩
        ({z : ℝ × ℝ | projCurve F (k l) e z.1 ∉ Metric.ball x₀ ρ} ∪
          {z : ℝ × ℝ | projCurve F (k l') e z.2 ∉ Metric.ball x₀ ρ}),
        (proj (hybridCurve F e χ (k l) (e, e) z.1),
          proj (hybridCurve F e χ (k l') (e, e) z.2)) ∈
            {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1 ≠ q.2} := by
      rintro z ⟨⟨hz1, hz2⟩, hz3⟩
      show proj (hybridCurve F e χ (k l) (e, e) z.1) ≠
        proj (hybridCurve F e χ (k l') (e, e) z.2)
      rw [hybridCurve_diag, hybridCurve_diag]
      intro heq
      obtain ⟨h1, h2⟩ := hstat l l' hll z.1 hz1 z.2 hz2 heq
      rcases hz3 with h3 | h3
      · have h4 : projCurve F (k l) e z.1 ∉ Metric.ball x₀ ρ := h3
        rw [h1, hpe l] at h4
        exact h4 (Metric.mem_ball_self hρ)
      · have h4 : projCurve F (k l') e z.2 ∉ Metric.ball x₀ ρ := h3
        rw [h2, hpe l'] at h4
        exact h4 (Metric.mem_ball_self hρ)
    have key := eventually_forall_mem_of_isOpen hG hU hK (p₀ := ((e, e) : ℝ × ℝ)) hst
    filter_upwards [key] with p hp τ hτ τ' hτ' hor
    exact hp (τ, τ') ⟨⟨hτ, hτ'⟩, hor⟩
  obtain ⟨δp, hδp, Hδp⟩ := Metric.eventually_nhds_iff.1 (E1.and (E2.and E3))
  have hfacts : ∀ p : ℝ × ℝ, dist p ((e, e) : ℝ × ℝ) < δp →
      (∀ k' τ', τ' ∈ familyDomain k' → proj (hybridCurve F e χ k' p τ') ∉ openRect lo hi →
        χ (projCurve F k' e τ') = 0) ∧
      (∀ k' τ', τ' ∈ familyDomain k' → proj (hybridCurve F e χ k' p τ') ∈ rect lo hi →
        ∃ l, k' = k l ∧ ∃ m : ℤ, (k'.isLeft → m = 0) ∧ |τ' - m - t l| < w) ∧
      (∀ l l', l < l' → ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
        (hybridCurve F e χ (k l) p τ).2.1 < (hybridCurve F e χ (k l') p τ').2.1) ∧
      ∀ l, ∀ τ ∈ Icc (t l - w) (t l + w), projCurve F (k l) e τ ∈ Metric.ball x₀ ρ →
        proj (hybridCurve F e χ (k l) p τ) ∈ rect lo hi := by
    intro p hp
    obtain ⟨hE1, -, -⟩ := Hδp hp
    have hpd : ∀ k' τ', τ' ∈ familyDomain k' →
        dist (proj (hybridCurve F e χ k' p τ')) (projCurve F k' e τ') < ρ := fun k' τ' hτ' =>
      lt_of_le_of_lt (dist_proj_le _ _) (lt_of_lt_of_le (hE1 k' τ' hτ').1 (min_le_left _ _))
    have hdep : ∀ l, ∀ τ ∈ Icc (t l - w) (t l + w),
        |(hybridCurve F e χ (k l) p τ).2.1 - y l| < 2 * gap / 5 := by
      intro l τ hτ
      have h1 : |(hybridCurve F e χ (k l) p τ).2.1 - (familyCurve F (k l) e τ).2.1| < gap / 5 :=
        lt_of_le_of_lt (abs_depth_sub_le _ _)
          (lt_of_lt_of_le (hE1 (k l) τ (hdomW l hτ)).1 (min_le_right _ _))
      have h2 := Hwd l τ (lt_of_le_of_lt (habsW l τ hτ) (hww₀.trans_le (hw₀d l)))
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith
    refine ⟨fun k' τ' hτ' hnot => ?_, fun k' τ' hτ' hmem => ?_,
      fun l l' hll τ hτ τ' hτ' => ?_, fun l τ hτ hball => ?_⟩
    · refine hχ0 _ fun hball => hnot (hG1 ?_)
      rw [Metric.mem_ball] at hball ⊢
      calc dist (proj (hybridCurve F e χ k' p τ')) x₀
          ≤ dist (proj (hybridCurve F e χ k' p τ')) (projCurve F k' e τ') +
            dist (projCurve F k' e τ') x₀ := dist_triangle _ _ _
        _ < ρ + 2 * ρ := add_lt_add (hpd k' τ' hτ') hball
        _ = 3 * ρ := by ring
    · refine Hloc k' τ' hτ' (Metric.closedBall_subset_closedBall hρ2 ?_)
      have h1 := Metric.mem_closedBall.1 (hG2 hmem)
      have h2 := hpd k' τ' hτ'
      rw [dist_comm] at h2
      rw [Metric.mem_closedBall]
      calc dist (projCurve F k' e τ') x₀
          ≤ dist (projCurve F k' e τ') (proj (hybridCurve F e χ k' p τ')) +
            dist (proj (hybridCurve F e χ k' p τ')) x₀ := dist_triangle _ _ _
        _ ≤ lam * ρ + 3 * lam * ρ := add_le_add (by linarith) h1
        _ = 4 * lam * ρ := by ring
    · have h1 := abs_lt.1 (hdep l τ hτ)
      have h2 := abs_lt.1 (hdep l' τ' hτ')
      have h3 := hygap l l' hll
      linarith
    · refine openRect_subset_rect _ _ (hG1 ?_)
      rw [Metric.mem_ball] at hball ⊢
      calc dist (proj (hybridCurve F e χ (k l) p τ)) x₀
          ≤ dist (proj (hybridCurve F e χ (k l) p τ)) (projCurve F (k l) e τ) +
            dist (projCurve F (k l) e τ) x₀ := dist_triangle _ _ _
        _ < ρ + ρ := add_lt_add (hpd (k l) τ (hdomW l hτ)) hball
        _ ≤ 3 * ρ := by linarith
  -- the times
  refine ⟨min δp (min (min εf εc) (min εf' εc')),
    lt_min hδp (lt_min (lt_min hεf hεc) (lt_min hεf' hεc')), ?_⟩
  intro s u hs1 hs2 hu1 hu2 hgs H hH hgH
  have hsδ : |s - e| < min δp (min (min εf εc) (min εf' εc')) := by
    rw [abs_lt]
    constructor <;> linarith
  have huδ : |u - e| < min δp (min (min εf εc) (min εf' εc')) := by
    rw [abs_lt]
    constructor <;> linarith
  have hgood : ∀ p : ℝ × ℝ, p = (s, s) ∨ p = (s, u) → dist p ((e, e) : ℝ × ℝ) < δp := by
    have h1 : |s - e| < δp := lt_of_lt_of_le hsδ (min_le_left _ _)
    have h2 : |u - e| < δp := lt_of_lt_of_le huδ (min_le_left _ _)
    rintro p (rfl | rfl)
    · simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨h1, h1⟩
    · simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨h1, h2⟩
  have hεs : ∀ v, |v - e| < min δp (min (min εf εc) (min εf' εc')) →
      |v - e| < εf ∧ |v - e| < εc ∧ |v - e| < εf' ∧ |v - e| < εc' := fun v hv => by
    have h1 := lt_of_lt_of_le hv (min_le_right _ _)
    exact ⟨lt_of_lt_of_le h1 ((min_le_left _ _).trans (min_le_left _ _)),
      lt_of_lt_of_le h1 ((min_le_left _ _).trans (min_le_right _ _)),
      lt_of_lt_of_le h1 ((min_le_right _ _).trans (min_le_left _ _)),
      lt_of_lt_of_le h1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hcross : ∀ v, v = s ∨ v = u → ∀ l l', l < l' →
      A l l' v ∈ Icc (t l - w) (t l + w) ∧ B l l' v ∈ Icc (t l' - w) (t l' + w) ∧
      projCurve F (k l) e (A l l' v) ∈ Metric.ball x₀ ρ ∧
      projCurve F (k l') e (B l l' v) ∈ Metric.ball x₀ ρ ∧
      projCurve F (k l) v (A l l' v) = projCurve F (k l') v (B l l' v) ∧
      ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
        projCurve F (k l) v τ = projCurve F (k l') v τ' → τ = A l l' v ∧ τ' = B l l' v := by
    intro v hv l l' hll
    obtain ⟨hv1, hv2, hv3, hv4⟩ :
        |v - e| < εf ∧ |v - e| < εc ∧ |v - e| < εf' ∧ |v - e| < εc' := by
      rcases hv with rfl | rfl
      · exact hεs _ hsδ
      · exact hεs _ huδ
    rcases fin_three_lt_cases l l' hll with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hA01, hB01]
      exact hpair 0 1 a₂ b₂ δf δf' v hwδf hδf'le (Hf' v hv3).1.1 (Hf' v hv3).1.2.1
        (Hf v hv1).1.2.2.1 (Hf v hv1).1.2.2.2
    · rw [hA02, hB02]
      exact hpair 0 2 a₃ b₃ δf δf' v hwδf hδf'le (Hf' v hv3).2.1.1 (Hf' v hv3).2.1.2.1
        (Hf v hv1).2.1.2.2.1 (Hf v hv1).2.1.2.2.2
    · rw [hA12, hB12]
      exact hpair 1 2 a₁ b₁ δc δc' v hwδc hδc'le (Hc' v hv4).1 (Hc' v hv4).2.1
        (Hc v hv2).2.2.1 (Hc v hv2).2.2.2
  have hflip : A 0 1 s < A 0 2 s ↔ A 0 2 u < A 0 1 u := by
    rw [hA01, hA02]
    have h1 := (Hf s (hεs s hsδ).1).2.2 hs2.ne
    have h2 := (Hf u (hεs u huδ).1).2.2 hu1.ne'
    have hse : s - e < 0 := by linarith
    have hue : 0 < u - e := by linarith
    rcases lt_or_gt_of_ne hκ with hκn | hκp
    · have h3 : 0 < κ * (s - e) := mul_pos_of_neg_of_neg hκn hse
      have h4 : κ * (u - e) < 0 := mul_neg_of_neg_of_pos hκn hue
      have h5 : 0 < a₂ s - a₃ s := (pos_iff_pos_of_mul_pos h1).2 h3
      have h6 : a₂ u - a₃ u < 0 := (neg_iff_neg_of_mul_pos h2).2 h4
      constructor <;> intro h7 <;> linarith
    · have h3 : κ * (s - e) < 0 := mul_neg_of_pos_of_neg hκp hse
      have h4 : 0 < κ * (u - e) := mul_pos hκp hue
      have h5 : a₂ s - a₃ s < 0 := (neg_iff_neg_of_mul_pos h1).2 h3
      have h6 : 0 < a₂ u - a₃ u := (pos_iff_pos_of_mul_pos h2).2 h4
      constructor <;> intro h7 <;> linarith
  exact isTriplePointMove_of_hybrid_windows hF hχ hH hgs hgH hstrip hne hχ1 hdomW
    (fun p hp => (Hδp (hgood p hp)).2.1) (fun p hp => (hfacts p (hgood p hp)).1)
    (fun p hp => (hfacts p (hgood p hp)).2.1) (fun p hp => (hfacts p (hgood p hp)).2.2.1)
    (fun p hp => (hfacts p (hgood p hp)).2.2.2) (Hδp (hgood (s, u) (Or.inr rfl))).2.2
    hcross hflip

/-- Passing a triple point event is a triple point move.  At a triple point event of a smooth
family of tangles over a point of the open strip, for every small radius `ρ` and every cut-off
function that is `1` on the closed ball of radius `ρ` round the triple point and vanishes outside
the ball of radius `2 * ρ`, the members of the family shortly before the event are related by the
triple point move to the hybrids that follow the family to a time shortly after the event near
the triple point, whenever both are in generic position. -/
theorem IsTripleEvent.exists_isTriplePointMove {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (_hE : HasFixedEnds F) {e : ℝ} {k : Fin 3 → Fin a ⊕ Fin c} {t : Fin 3 → ℝ}
    (h : IsTripleEvent F e k t)
    (_hgen : (F e).GenericOff (projCurve F (k 0) e (t 0)))
    (hx : projCurve F (k 0) e (t 0) ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x ∈ Metric.closedBall (projCurve F (k 0) e (t 0)) ρ, χ x = 1) →
      (∀ x, x ∉ Metric.ball (projCurve F (k 0) e (t 0)) (2 * ρ) → χ x = 0) →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∃ δ > 0, ∀ s u, e - δ < s → s < e → e < u → u < e + δ →
        (F s).HasGenericProjection → ∀ H : TangleB a c, IsHybrid F e χ (s, u) H →
          H.HasGenericProjection → (F s).IsTriplePointMove H := by
  have hinj : Function.Injective fun l => (familyCurve F (k l) e (t l)).2.1 := by
    intro l l' hll
    by_contra hne
    have h1 : proj (familyCurve F (k l) e (t l)) = proj (familyCurve F (k l') e (t l')) :=
      (h.proj_eq l).trans (h.proj_eq l').symm
    have h2 : (proj (familyCurve F (k l) e (t l))).1 =
        (proj (familyCurve F (k l') e (t l'))).1 := by
      rw [h1]
    have h3 : (proj (familyCurve F (k l) e (t l))).2 =
        (proj (familyCurve F (k l') e (t l'))).2 := by
      rw [h1]
    exact h.ne l l' hne (Prod.ext h2 (Prod.ext hll h3))
  obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_lt_lt hinj
  have hx₀ : projCurve F ((k ∘ σ) 0) e ((t ∘ σ) 0) = projCurve F (k 0) e (t 0) :=
    h.proj_eq (σ 0)
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := (h.comp_perm σ).exists_isTriplePointMove_of_lt hF
    (by rw [hx₀]; exact hx) hσ1 hσ2
  rw [hx₀] at Hρ
  exact ⟨ρ₀, hρ₀, fun ρ hρ hρle χ hχ hχ1 hχ0 _ => Hρ ρ hρ hρle χ hχ hχ1 hχ0⟩

end TangleB
