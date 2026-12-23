import Canon.Other.Proofs.Lemmas.Braid.Braiding.Family
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The margins of a cutting

Compactness turns the strict conditions of a cutting into uniform margins: a lower bound `c` for
all of them, an upper bound `R` for everything that moves, and a distance `ρ` below which two
parameters count as neighbours.
-/

noncomputable section

open scoped Topology
open Set Function Filter

namespace Canon.Braiding

open Link (planeCross)

/-- The parameters are not within `ρ` of each other on one component. -/
def Far {n : ℕ} (ρ : ℝ) (p q : Fin n × ℝ) : Prop := p.1 = q.1 → ∀ m : ℤ, ρ ≤ |p.2 - q.2 - m|

theorem Far.symm {n : ℕ} {ρ : ℝ} {p q : Fin n × ℝ} (h : Far ρ p q) : Far ρ q p := fun e m => by
  convert h e.symm (-m) using 1
  rw [← abs_neg]
  congr 1
  push_cast
  ring

theorem Far.add_int {n : ℕ} {ρ : ℝ} {p q : Fin n × ℝ} (h : Far ρ p q) (k l : ℤ) :
    Far ρ (p.1, p.2 + k) (q.1, q.2 + l) := fun e m => by
  convert h e (m - k + l) using 2
  push_cast
  ring

theorem Far.not_sameParam {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {p q : Fin n × ℝ} (h : Far ρ p q) :
    ¬ SameParam p q := fun ⟨e, k, hk⟩ => by
  have := h e (-k)
  rw [hk] at this
  simp at this
  linarith

theorem isClosed_setOf_far {n : ℕ} (ρ : ℝ) (i j : Fin n) :
    IsClosed {x : ℝ × ℝ | Far ρ (i, x.1) (j, x.2)} := by
  simp only [Far, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun m => isClosed_le continuous_const (by fun_prop)

theorem eventually_le_of_pos {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hpos : ∀ x ∈ S, 0 < f x) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x ∈ S, c ≤ f x := by
  obtain ⟨m, hm, hle⟩ := hS.exists_forall_le' hf hpos
  filter_upwards [Ioc_mem_nhdsGT hm] with c hc x hx
  exact hc.2.trans (hle x hx)

namespace Cutting

variable {L : Link} {ι : Type}

/-- Uniform margins of a cutting. -/
structure Margins (C : Cutting L ι) (ρ c R : ℝ) : Prop where
  c_pos : 0 < c
  one_le : 1 ≤ R
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ C.w / 32
  norm_shadow_le : ∀ i t, ‖L.shadow i t‖ ≤ R
  abs_curve_le : ∀ i t, |L.curve i t 2| ≤ R
  norm_dir_le : ∀ k, ‖C.dir k‖ ≤ R
  norm_dslope_le : ∀ i a b, ‖dslope (L.shadow i) a b‖ ≤ R
  abs_dslope_le : ∀ i a b, |dslope (fun t => L.curve i t 2) a b| ≤ R
  le_norm_dslope : ∀ i a b, |a - b| ≤ ρ → c ≤ ‖dslope (L.shadow i) a b‖
  le_planeDot : ∀ k, ∀ t ∈ Icc (C.lo k - C.w) (C.hi k + C.w),
    c ≤ planeDot (L.shadow (C.comp k) t) (C.dir k)
  le_ahead_lo : ∀ k, ∀ t ∈ Icc (C.lo k - C.w) (C.lo k + C.w / 2),
    c ≤ planeCross (C.dir k) (L.shadow (C.comp k) t)
  le_ahead_hi : ∀ k, ∀ t ∈ Icc (C.hi k - C.w / 2) (C.hi k + C.w),
    c ≤ planeCross (L.shadow (C.comp k) t) (C.dir k)
  le_join_lo : ∀ k, L.turn (C.comp k) (C.lo k) < 0 →
    ∀ a ∈ Icc (C.lo k - C.w) (C.lo k + C.w), ∀ b ∈ Icc (C.lo k - C.w) (C.lo k + C.w),
      c ≤ |planeCross (C.dir k) (dslope (L.shadow (C.comp k)) a b)|
  le_join_hi : ∀ k, L.turn (C.comp k) (C.hi k) < 0 →
    ∀ a ∈ Icc (C.hi k - C.w) (C.hi k + C.w), ∀ b ∈ Icc (C.hi k - C.w) (C.hi k + C.w),
      c ≤ |planeCross (C.dir k) (dslope (L.shadow (C.comp k)) a b)|
  le_far : ∀ p q, Far ρ p q →
    c ≤ ‖L.shadow p.1 p.2 - L.shadow q.1 q.2‖ ∨ c ≤ |L.curve p.1 p.2 2 - L.curve q.1 q.2 2|
  le_free : ∀ k, ∀ t ∈ Icc (C.lo k - C.w) (C.hi k + C.w), ∀ p, Far ρ (C.comp k, t) p →
    ‖L.shadow (C.comp k) t - L.shadow p.1 p.2‖ < c →
      c ≤ C.side k * (L.curve (C.comp k) t 2 - L.curve p.1 p.2 2)
  le_order : ∀ j k, C.over j = C.over k → C.rank j < C.rank k →
    ∀ t ∈ Icc (C.lo j - C.w) (C.hi j + C.w), ∀ s ∈ Icc (C.lo k - C.w) (C.hi k + C.w),
    (C.comp j = C.comp k → ∀ m : ℤ, C.w / 4 ≤ |t - s - m|) → ∀ τ ∈ Icc (0 : ℝ) 1,
      c ≤ ‖L.shadow (C.comp k) s -
        (L.shadow (C.comp j) t + τ • push (C.dir j) (L.shadow (C.comp j) t))‖

theorem abs_side (C : Cutting L ι) (k : ι) : |C.side k| = 1 := by
  unfold side
  split <;> simp

theorem eventually_le_join (C : Cutting L ι) (k : ι) (x : ℝ)
    (hne : ∀ t ∈ Icc (x - C.w) (x + C.w),
      planeCross (C.dir k) (deriv (L.shadow (C.comp k)) t) ≠ 0) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ a ∈ Icc (x - C.w) (x + C.w), ∀ b ∈ Icc (x - C.w) (x + C.w),
      c ≤ |planeCross (C.dir k) (dslope (L.shadow (C.comp k)) a b)| := by
  have hc : Continuous fun t => |planeCross (C.dir k) (deriv (L.shadow (C.comp k)) t)| := by
    have := (L.contDiff_shadow_infty (C.comp k)).continuous_deriv (by simp)
    unfold Link.planeCross
    fun_prop
  filter_upwards [eventually_le_of_pos isCompact_Icc hc.continuousOn
    fun t ht => abs_pos.2 (hne t ht)] with c hc a ha b hb
  obtain ⟨y, hy, e⟩ := exists_planeCross_dslope (differentiable_shadow L (C.comp k)) (C.dir k) a b
  rw [e]
  exact hc y (uIcc_subset_Icc ha hb hy)

theorem exists_bound (C : Cutting L ι) [Fintype ι] :
    ∃ R, 1 ≤ R ∧ (∀ i t, ‖L.shadow i t‖ ≤ R ∧ |L.curve i t 2| ≤ R ∧
      ‖deriv (L.shadow i) t‖ ≤ R ∧ ‖deriv (fun x => L.curve i x 2) t‖ ≤ R) ∧
      ∀ k, ‖C.dir k‖ ≤ R := by
  have hb : ∀ i, ∃ R, ∀ t, ‖L.shadow i t‖ ≤ R ∧ |L.curve i t 2| ≤ R ∧
      ‖deriv (L.shadow i) t‖ ≤ R ∧ ‖deriv (fun x => L.curve i x 2) t‖ ≤ R := by
    intro i
    let F : ℝ → ℝ := fun t => max (max ‖L.shadow i t‖ |L.curve i t 2|)
      (max ‖deriv (L.shadow i) t‖ ‖deriv (fun x => L.curve i x 2) t‖)
    have h1 := (L.contDiff_shadow_infty i)
    have h2 := (contDiff_curve_two L i)
    have hc : Continuous F := (h1.continuous.norm.max h2.continuous.abs).max
      ((h1.continuous_deriv (by simp)).norm.max (h2.continuous_deriv (by simp)).norm)
    have hp : Periodic F 1 := fun t => by
      have e1 : deriv (L.shadow i) (t + 1) = deriv (L.shadow i) t := by
        rw [← deriv_comp_add_const (L.shadow i) 1 t,
          (funext (L.shadow_periodic i) : (fun x => L.shadow i (x + 1)) = L.shadow i)]
      have e2 : deriv (fun x => L.curve i x 2) (t + 1) = deriv (fun x => L.curve i x 2) t := by
        rw [← deriv_comp_add_const (fun x => L.curve i x 2) 1 t]
        simp only [L.periodic i _]
      simp [F, L.shadow_periodic i t, L.periodic i t, e1, e2]
    obtain ⟨R, hR⟩ := (hp.isBounded_of_continuous one_ne_zero hc).bddAbove
    refine ⟨R, fun t => ?_⟩
    have := hR (mem_range_self t)
    simp only [F, max_le_iff] at this
    tauto
  choose R hR using hb
  obtain ⟨R₁, hR₁⟩ := Finite.exists_le R
  obtain ⟨R₂, hR₂⟩ := Finite.exists_le fun k => ‖C.dir k‖
  refine ⟨max 1 (max R₁ R₂), le_max_left _ _, fun i t => ?_, fun k => ?_⟩
  · have := hR₁ i
    have h' : R i ≤ max 1 (max R₁ R₂) := by simp [this]
    exact ⟨(hR i t).1.trans h', (hR i t).2.1.trans h', (hR i t).2.2.1.trans h',
      (hR i t).2.2.2.trans h'⟩
  · exact (hR₂ k).trans (by simp)

theorem eventually_le_norm_dslope (L : Link) (hL : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (i : Fin L.numComponents) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ a b, |a - b| ≤ ρ → c ≤ ‖dslope (L.shadow i) a b‖ := by
  have hd : Continuous (deriv (L.shadow i)) :=
    (L.contDiff_shadow_infty i).continuous_deriv (by simp)
  obtain ⟨m, hm, hle⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_forall_le'
    hd.norm.continuousOn fun x _ => norm_pos_iff.2 (hL i x)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-1 : ℝ) 2) hd.continuousOn)
    (m / 2) (half_pos hm)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with ρ hρ
  filter_upwards [Ioc_mem_nhdsGT (half_pos hm)] with c hc a b hab
  set a' := a + ((-⌊a⌋ : ℤ) : ℝ) with ha'
  set b' := b + ((-⌊a⌋ : ℤ) : ℝ) with hb'
  rw [← dslope_shadow_add_int L i a b (-⌊a⌋), ← ha', ← hb']
  have hρ1 : ρ < δ ∧ ρ < 1 := ⟨hρ.2.trans_le (min_le_left _ _), hρ.2.trans_le (min_le_right _ _)⟩
  have ha0 : a' ∈ Ico (0 : ℝ) 1 := by
    rw [ha']; push_cast
    exact ⟨by linarith [Int.floor_le a], by linarith [Int.lt_floor_add_one a]⟩
  have hab' : |a' - b'| ≤ ρ := by simpa [ha', hb'] using hab
  have hsub : uIcc a' b' ⊆ Icc (-1) 2 := by
    have := abs_le.1 hab'
    refine uIcc_subset_Icc ⟨by linarith [ha0.1], by linarith [ha0.2]⟩ ⟨?_, ?_⟩ <;>
      linarith [ha0.1, ha0.2]
  have hnear : ∀ x ∈ uIcc a' b', ‖deriv (L.shadow i) x - deriv (L.shadow i) a'‖ ≤ m / 2 := by
    intro x hx
    rw [← dist_eq_norm]
    refine (hu x (hsub hx) a' (hsub left_mem_uIcc) ?_).le
    rw [Real.dist_eq]
    exact (abs_sub_left_of_mem_uIcc hx).trans_lt ((abs_sub_comm _ _).trans_le hab' |>.trans_lt
      hρ1.1)
  have key : ‖dslope (L.shadow i) a' b' - deriv (L.shadow i) a'‖ ≤ m / 2 := by
    rcases eq_or_ne b' a' with he | hne
    · rw [he, dslope_same, sub_self, norm_zero]; linarith
    have := (convex_uIcc a' b').norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => L.shadow i x - x • deriv (L.shadow i) a')
      (fun x _ => ((differentiable_shadow L i x).hasDerivAt.sub
        ((hasDerivAt_id x).smul_const (deriv (L.shadow i) a'))).hasDerivWithinAt)
      (fun x hx => by simpa using hnear x hx) left_mem_uIcc right_mem_uIcc
    rw [dslope_of_ne _ hne, slope_def_module]
    have hp : 0 < ‖b' - a'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [← mul_le_mul_iff_of_pos_left hp]
    calc ‖b' - a'‖ * ‖(b' - a')⁻¹ • (L.shadow i b' - L.shadow i a') - deriv (L.shadow i) a'‖
        = ‖(b' - a') • ((b' - a')⁻¹ • (L.shadow i b' - L.shadow i a') -
            deriv (L.shadow i) a')‖ := (norm_smul _ _).symm
      _ = ‖(L.shadow i b' - b' • deriv (L.shadow i) a') -
            (L.shadow i a' - a' • deriv (L.shadow i) a')‖ := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 hne), one_smul]
          congr 1
          module
      _ ≤ m / 2 * ‖b' - a'‖ := this
      _ = _ := mul_comm _ _
  have h1 := norm_sub_norm_le (deriv (L.shadow i) a') (dslope (L.shadow i) a' b')
  rw [norm_sub_rev] at h1
  have := hle a' (hsub left_mem_uIcc)
  linarith [hc.2]

theorem eventually_le_far (L : Link) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ p q : Fin L.numComponents × ℝ, Far ρ p q →
      c ≤ ‖L.shadow p.1 p.2 - L.shadow q.1 q.2‖ ∨
        c ≤ |L.curve p.1 p.2 2 - L.curve q.1 q.2 2| := by
  have hev : ∀ i j, ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ x ∈ Icc ((0 : ℝ), (0 : ℝ)) (1, 1) ∩ {x : ℝ × ℝ | Far ρ (i, x.1) (j, x.2)},
        c ≤ max ‖L.shadow i x.1 - L.shadow j x.2‖ |L.curve i x.1 2 - L.curve j x.2 2| := by
    intro i j
    refine eventually_le_of_pos (isCompact_Icc.inter_right (isClosed_setOf_far ρ i j)) ?_ ?_
    · have h1 := (L.contDiff_shadow_infty i).continuous
      have h2 := (L.contDiff_shadow_infty j).continuous
      have h3 := (contDiff_curve_two L i).continuous
      have h4 := (contDiff_curve_two L j).continuous
      exact (((h1.comp continuous_fst).sub (h2.comp continuous_snd)).norm.max
        ((h3.comp continuous_fst).sub (h4.comp continuous_snd)).abs).continuousOn
    · rintro ⟨a, b⟩ ⟨-, hf⟩
      by_contra hle
      simp only [not_lt, max_le_iff, norm_le_zero_iff, sub_eq_zero, abs_nonpos_iff,
        Link.shadow, Prod.mk.injEq] at hle
      have he : L.curve i a = L.curve j b := by
        ext m
        fin_cases m
        exacts [hle.1.1, hle.1.2, hle.2]
      exact hf.not_sameParam hρ (L.eq_imp i j a b he)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (hev i)] with c hc ⟨i, a⟩ ⟨j, b⟩ hf
  have := hc i j (a + (-⌊a⌋ : ℤ), b + (-⌊b⌋ : ℤ))
    ⟨⟨⟨by push_cast; linarith [Int.floor_le a], by push_cast; linarith [Int.floor_le b]⟩,
      ⟨by push_cast; linarith [Int.lt_floor_add_one a],
        by push_cast; linarith [Int.lt_floor_add_one b]⟩⟩, hf.add_int _ _⟩
  simp only [L.shadow_add_int, L.curve_add_int] at this
  exact le_max_iff.1 this

theorem eventually_le_free (C : Cutting L ι) (k : ι) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (C.lo k - C.w) (C.hi k + C.w),
      ∀ p, Far ρ (C.comp k, t) p → ‖L.shadow (C.comp k) t - L.shadow p.1 p.2‖ < c →
        c ≤ C.side k * (L.curve (C.comp k) t 2 - L.curve p.1 p.2 2) := by
  have hev : ∀ j, ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ x ∈ Icc (C.lo k - C.w, (0 : ℝ)) (C.hi k + C.w, 1) ∩
          {x : ℝ × ℝ | Far ρ (C.comp k, x.1) (j, x.2)},
        c ≤ max ‖L.shadow (C.comp k) x.1 - L.shadow j x.2‖
          (C.side k * (L.curve (C.comp k) x.1 2 - L.curve j x.2 2)) := by
    intro j
    refine eventually_le_of_pos (isCompact_Icc.inter_right (isClosed_setOf_far ρ _ j)) ?_ ?_
    · have h1 := (L.contDiff_shadow_infty (C.comp k)).continuous
      have h2 := (L.contDiff_shadow_infty j).continuous
      have h3 := (contDiff_curve_two L (C.comp k)).continuous
      have h4 := (contDiff_curve_two L j).continuous
      exact (((h1.comp continuous_fst).sub (h2.comp continuous_snd)).norm.max
        (continuous_const.mul ((h3.comp continuous_fst).sub (h4.comp continuous_snd)))).continuousOn
    · rintro ⟨a, b⟩ ⟨hx, hf⟩
      rcases (norm_nonneg (L.shadow (C.comp k) a - L.shadow j b)).lt_or_eq with hlt | heq
      · exact lt_max_of_lt_left hlt
      refine lt_max_of_lt_right ?_
      have := C.free k a ⟨hx.1.1, hx.2.1⟩ (j, b) (sub_eq_zero.1 (norm_eq_zero.1 heq.symm)).symm
        fun hs => hf.not_sameParam hρ hs.symm
      unfold side
      cases hv : C.over k <;> simp only [hv, Bool.false_eq_true, if_true, if_false] at this ⊢ <;>
        linarith
  filter_upwards [eventually_all.2 hev] with c hc t ht ⟨j, b⟩ hf hlt
  have := hc j (t, b + (-⌊b⌋ : ℤ))
    ⟨⟨⟨ht.1, by push_cast; linarith [Int.floor_le b]⟩,
      ⟨ht.2, by push_cast; linarith [Int.lt_floor_add_one b]⟩⟩,
      by simpa using hf.add_int 0 (-⌊b⌋)⟩
  rw [le_max_iff] at this
  simp only [L.shadow_add_int, L.curve_add_int] at this
  rcases this with h1 | h1
  · linarith
  · exact h1

theorem eventually_le_order (C : Cutting L ι) (j k : ι) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), C.over j = C.over k → C.rank j < C.rank k →
    ∀ t ∈ Icc (C.lo j - C.w) (C.hi j + C.w), ∀ s ∈ Icc (C.lo k - C.w) (C.hi k + C.w),
    (C.comp j = C.comp k → ∀ m : ℤ, C.w / 4 ≤ |t - s - m|) → ∀ τ ∈ Icc (0 : ℝ) 1,
      c ≤ ‖L.shadow (C.comp k) s -
        (L.shadow (C.comp j) t + τ • push (C.dir j) (L.shadow (C.comp j) t))‖ := by
  rcases em (C.over j = C.over k ∧ C.rank j < C.rank k) with ⟨ho, hr⟩ | hno
  swap
  · exact Eventually.of_forall fun c ho hr => absurd ⟨ho, hr⟩ hno
  let S : Set (ℝ × ℝ × ℝ) := (Icc (C.lo j - C.w) (C.hi j + C.w) ×ˢ
    Icc (C.lo k - C.w) (C.hi k + C.w) ×ˢ Icc (0 : ℝ) 1) ∩
      {x | Far (C.w / 4) (C.comp j, x.1) (C.comp k, x.2.1)}
  have hS : IsCompact S := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
    simp only [Far, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun m =>
      isClosed_le continuous_const (by fun_prop)
  have h1 := (L.contDiff_shadow_infty (C.comp j)).continuous
  have h2 := (L.contDiff_shadow_infty (C.comp k)).continuous
  have hc : ContinuousOn (fun x : ℝ × ℝ × ℝ => ‖L.shadow (C.comp k) x.2.1 -
      (L.shadow (C.comp j) x.1 + x.2.2 • push (C.dir j) (L.shadow (C.comp j) x.1))‖) S :=
    (((h2.comp (continuous_fst.comp continuous_snd)).sub ((h1.comp continuous_fst).add
      ((continuous_snd.comp continuous_snd).smul
          (((contDiff_push (n := 0) (C.dir j)).continuous.comp
        h1).comp continuous_fst)))).norm).continuousOn
  filter_upwards [eventually_le_of_pos hS hc fun x hx =>
    norm_pos_iff.2 (sub_ne_zero.2 (C.order j k ho hr x.1 hx.1.1 x.2.1 hx.1.2.1 hx.2 x.2.2
      hx.1.2.2))] with c hc _ _ t ht s hs hfar τ hτ
  exact hc (t, s, τ) ⟨⟨ht, hs, hτ⟩, hfar⟩

/-- Every cutting of a link with immersed shadow has margins. -/
theorem exists_margins (C : Cutting L ι) [Fintype ι] (hL : ∀ i t, deriv (L.shadow i) t ≠ 0) :
    ∃ ρ c R, C.Margins ρ c R := by
  obtain ⟨R, hR1, hR, hRd⟩ := C.exists_bound
  obtain ⟨ρ, hρs, hρ⟩ := ((eventually_all.2 (eventually_le_norm_dslope L hL)).and
    (Ioc_mem_nhdsGT (show (0 : ℝ) < C.w / 32 by linarith [C.w_pos]))).exists
  have w := C.w_pos
  have hdot : ∀ k, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (C.lo k - C.w) (C.hi k + C.w),
      c ≤ planeDot (L.shadow (C.comp k) t) (C.dir k) := fun k => by
    have h := (L.contDiff_shadow_infty (C.comp k)).continuous
    exact eventually_le_of_pos (f := fun t => planeDot (L.shadow (C.comp k) t) (C.dir k))
      isCompact_Icc ((h.fst.mul continuous_const).add (h.snd.mul continuous_const)).continuousOn
      (C.dot_pos k)
  have hcont : ∀ k, Continuous fun t => planeCross (C.dir k) (L.shadow (C.comp k) t) := fun k => by
    have h := (L.contDiff_shadow_infty (C.comp k)).continuous
    exact (continuous_const.mul h.snd).sub (continuous_const.mul h.fst)
  have hlo : ∀ k, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (C.lo k - C.w) (C.lo k + C.w / 2),
      c ≤ planeCross (C.dir k) (L.shadow (C.comp k) t) := fun k =>
    eventually_le_of_pos isCompact_Icc (hcont k).continuousOn (C.ahead_lo k)
  have hhi : ∀ k, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (C.hi k - C.w / 2) (C.hi k + C.w),
      c ≤ planeCross (L.shadow (C.comp k) t) (C.dir k) := fun k => by
    filter_upwards [eventually_le_of_pos isCompact_Icc (hcont k).neg.continuousOn
      fun t ht => neg_pos.2 (C.ahead_hi k t ht)] with c hc t ht
    simpa [← planeCross_comm] using hc t ht
  have hjlo : ∀ k, ∀ᶠ c in 𝓝[>] (0 : ℝ), L.turn (C.comp k) (C.lo k) < 0 →
      ∀ a ∈ Icc (C.lo k - C.w) (C.lo k + C.w), ∀ b ∈ Icc (C.lo k - C.w) (C.lo k + C.w),
        c ≤ |planeCross (C.dir k) (dslope (L.shadow (C.comp k)) a b)| := fun k => by
    by_cases hk : L.turn (C.comp k) (C.lo k) < 0
    · filter_upwards [C.eventually_le_join k (C.lo k) fun t ht => C.cross_ne k t
        ⟨ht.1, by linarith [ht.2, C.long k]⟩ (fun h => absurd h hk.ne)
        fun _ => le_abs.2 (Or.inr (by linarith [ht.2, C.long k]))] with c hc _ using hc
    · exact Eventually.of_forall fun c h => absurd h hk
  have hjhi : ∀ k, ∀ᶠ c in 𝓝[>] (0 : ℝ), L.turn (C.comp k) (C.hi k) < 0 →
      ∀ a ∈ Icc (C.hi k - C.w) (C.hi k + C.w), ∀ b ∈ Icc (C.hi k - C.w) (C.hi k + C.w),
        c ≤ |planeCross (C.dir k) (dslope (L.shadow (C.comp k)) a b)| := fun k => by
    by_cases hk : L.turn (C.comp k) (C.hi k) < 0
    · filter_upwards [C.eventually_le_join k (C.hi k) fun t ht => C.cross_ne k t
        ⟨by linarith [ht.1, C.long k], ht.2⟩ (fun _ => le_abs.2 (Or.inl (by
          linarith [ht.1, C.long k]))) fun h => absurd h hk.ne] with c hc _ using hc
    · exact Eventually.of_forall fun c h => absurd h hk
  obtain ⟨c, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Ioi (0 : ℝ)).and
        ((eventually_all.2 hρs).and ((eventually_all.2 hdot).and
    ((eventually_all.2 hlo).and ((eventually_all.2 hhi).and ((eventually_all.2 hjlo).and
    ((eventually_all.2 hjhi).and ((eventually_le_far L hρ.1).and
    ((eventually_all.2 fun k => C.eventually_le_free k hρ.1).and
      (eventually_all.2 fun j => eventually_all.2 (C.eventually_le_order j))))))))))).exists
  exact ⟨ρ, c, R, hc, hR1, hρ.1, hρ.2, fun i t => (hR i t).1, fun i t => (hR i t).2.1, hRd,
    fun i => norm_dslope_le (differentiable_shadow L i) fun x => (hR i x).2.2.1,
    fun i => norm_dslope_le ((contDiff_curve_two L i).differentiable (by simp))
      fun x => (hR i x).2.2.2, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Margins stay margins when their lower bound shrinks and their upper bound grows. -/
theorem Margins.mono {C : Cutting L ι} {ρ c c' R R' : ℝ} (h : C.Margins ρ c R) (h₀ : 0 < c')
    (hle : c' ≤ c) (hR : R ≤ R') : C.Margins ρ c' R' :=
  ⟨h₀, h.one_le.trans hR, h.ρ_pos, h.ρ_le, fun i t => (h.norm_shadow_le i t).trans hR,
    fun i t => (h.abs_curve_le i t).trans hR, fun k => (h.norm_dir_le k).trans hR,
    fun i a b => (h.norm_dslope_le i a b).trans hR, fun i a b => (h.abs_dslope_le i a b).trans hR,
    fun i a b e => hle.trans (h.le_norm_dslope i a b e),
    fun k t ht => hle.trans (h.le_planeDot k t ht), fun k t ht => hle.trans (h.le_ahead_lo k t ht),
    fun k t ht => hle.trans (h.le_ahead_hi k t ht),
    fun k e a ha b hb => hle.trans (h.le_join_lo k e a ha b hb),
    fun k e a ha b hb => hle.trans (h.le_join_hi k e a ha b hb),
    fun p q e => (h.le_far p q e).imp hle.trans hle.trans,
    fun k t ht p e hlt => hle.trans (h.le_free k t ht p e (hlt.trans_le hle)),
    fun j k ho hr t ht s hs hfar τ hτ => hle.trans (h.le_order j k ho hr t ht s hs hfar τ hτ)⟩

end Cutting

end Canon.Braiding
