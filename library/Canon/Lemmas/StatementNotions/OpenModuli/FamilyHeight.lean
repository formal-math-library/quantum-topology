/-
Extension of families of heights on a collar.
-/
import Canon.Lemmas.Manifold.CollarGermRel

/-!
# Families of heights on a collar

A family of increasing heights on a short collar, over a vector space of parameters, which is the
identity for large parameters, agrees near the end with a family of increasing heights on the whole
collar which is the identity far out. This is `Manifold.exists_height_interpolation_rel` with
parameters.

## Main results

* `StatementNotions.OpenModuli.exists_family_height`.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [CompactSpace N]

/-- **Extension of a family of heights.** -/
theorem exists_family_height {h : P × (EuclideanHalfSpace 1 × N) → ℝ} {δ R : ℝ} (hδ : 0 < δ)
    (hsm : ∀ w : P × (EuclideanHalfSpace 1 × N), halfLineCoord w.2.1 < δ →
      ContMDiffAt (𝓘(ℝ, P).prod ((𝓡∂ 1).prod J)) 𝓘(ℝ) ∞ h w)
    (h0 : ∀ p y, h (p, (halfLineMk 0, y)) = 0)
    (hd : ∀ p y, ∀ s ∈ Ioo 0 δ, 0 < deriv (fun s' => h (p, (halfLineMk s', y))) s)
    (hR : ∀ p (z : EuclideanHalfSpace 1 × N), R ≤ ‖p‖ → halfLineCoord z.1 < δ →
      h (p, z) = halfLineCoord z.1) :
    ∃ (A : P × (EuclideanHalfSpace 1 × N) → ℝ) (ε R' : ℝ), 0 < ε ∧
      ContMDiff (𝓘(ℝ, P).prod ((𝓡∂ 1).prod J)) 𝓘(ℝ) ∞ A ∧ (∀ w, 0 ≤ A w) ∧
      (∀ w : P × (EuclideanHalfSpace 1 × N), halfLineCoord w.2.1 < ε → A w = h w) ∧
      (∀ w : P × (EuclideanHalfSpace 1 × N), R' ≤ halfLineCoord w.2.1 →
        A w = halfLineCoord w.2.1) ∧
      (∀ p y s, 0 < s → 0 < deriv (fun s' => A (p, (halfLineMk s', y))) s) ∧
      ∀ p t y, (∀ t', halfLineCoord t' ≤ halfLineCoord t → halfLineCoord t' < δ →
        h (p, (t', y)) = halfLineCoord t') → A (p, (t, y)) = halfLineCoord t := by
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  set c : ℝ := δ / 4 with hcdef
  have hc : 0 < c := by positivity
  have hcδ : 2 * c < δ := by linarith
  obtain ⟨τ, hτsm, hτid, hτ01, hτfar, hτfar', hτnn, hτle⟩ := exists_plateau hc
  -- the height at the level `τ s`
  set κ : P × (EuclideanHalfSpace 1 × N) → P × (EuclideanHalfSpace 1 × N) :=
    fun w => (w.1, (halfLineMk (τ (halfLineCoord w.2.1)), w.2.2)) with hκ
  have hκδ : ∀ w, halfLineCoord (κ w).2.1 < δ := fun w => by
    simp only [hκ]
    rw [halfLineCoord_mk_of_nonneg (hτnn _ (halfLineCoord_nonneg _))]
    exact lt_of_le_of_lt (hτle _) hcδ
  have hcoord : ContMDiff (𝓘(ℝ, P).prod ((𝓡∂ 1).prod J)) 𝓘(ℝ) ∞
      (fun w : P × (EuclideanHalfSpace 1 × N) => halfLineCoord w.2.1) :=
    contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd)
  have hκsm : ContMDiff (𝓘(ℝ, P).prod ((𝓡∂ 1).prod J)) (𝓘(ℝ, P).prod ((𝓡∂ 1).prod J)) ∞ κ :=
    contMDiff_fst.prodMk ((contMDiff_halfLineMk_comp (hτsm.contMDiff.comp hcoord)
      fun w => hτnn _ (halfLineCoord_nonneg _)).prodMk (contMDiff_snd.comp contMDiff_snd))
  set a : P × (EuclideanHalfSpace 1 × N) → ℝ := fun w => h (κ w) with ha
  have hasm : ContMDiff (𝓘(ℝ, P).prod ((𝓡∂ 1).prod J)) 𝓘(ℝ) ∞ a := fun w =>
    ContMDiffAt.comp (g := h) w (hsm _ (hκδ w)) (hκsm w)
  set D : P × (EuclideanHalfSpace 1 × N) → ℝ := fun w => a w - τ (halfLineCoord w.2.1) with hD
  have hDsm : ContMDiff (𝓘(ℝ, P).prod ((𝓡∂ 1).prod J)) 𝓘(ℝ) ∞ D :=
    hasm.sub (hτsm.contMDiff.comp hcoord)
  -- bounds, and a slowly varying step
  obtain ⟨K₀, hK₀⟩ := ((isCompact_closedBall (0 : P) R).prod
    (isCompact_univ (X := N))).bddAbove_image
    (f := fun x : P × N => |D (x.1, (halfLineMk (2 * c), x.2))|) (hDsm.continuous.comp (by fun_prop)).abs.continuousOn
  set K : ℝ := max K₀ 0 with hKdef
  have hK : ∀ p y, |D (p, (halfLineMk (2 * c), y))| ≤ K := fun p y => by
    by_cases hp : ‖p‖ ≤ R
    · exact (hK₀ ⟨(p, y), ⟨by simpa using hp, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
    · have h1 := hR p (κ (p, (halfLineMk (2 * c), y))).2 (not_le.1 hp).le (hκδ _)
      have h2 : D (p, (halfLineMk (2 * c), y)) = 0 := by
        simp only [hD, ha]
        rw [show κ (p, (halfLineMk (2 * c), y)) = (p, (κ (p, (halfLineMk (2 * c), y))).2) from rfl,
          h1]
        simp only [hκ]
        rw [halfLineCoord_mk_of_nonneg (hτnn _ (halfLineCoord_nonneg _)), sub_self]
      rw [h2, abs_zero]
      exact le_max_right _ _
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (((SmoothReparam.contDiff_step 0 1).continuous_deriv (by simp)).abs.continuousOn)
  set B : ℝ := max B₀ 0 with hBdef
  have hB : ∀ t, |deriv (SmoothReparam.step 0 1) t| ≤ B := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hB₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    · rcases not_and_or.1 ht with h | h
      · rw [SmoothReparam.deriv_step_of_le zero_lt_one (not_le.1 h).le, abs_zero]
        exact le_max_right _ _
      · rw [SmoothReparam.deriv_step_of_ge zero_lt_one (not_le.1 h).le, abs_zero]
        exact le_max_right _ _
  set L : ℝ := B * K + 1 with hLdef
  have hL : 0 < L := by
    have : 0 ≤ B * K := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    linarith
  set χ : ℝ → ℝ := fun s => SmoothReparam.step 0 1 ((s - 2 * c) / L) with hχ
  have hχsm : ContDiff ℝ ∞ χ :=
    (SmoothReparam.contDiff_step 0 1).comp ((contDiff_id.sub contDiff_const).div_const L)
  have hχ0 : ∀ s, s ≤ 2 * c → χ s = 0 := fun s hs =>
    SmoothReparam.step_of_le zero_lt_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
  have hχ1 : ∀ s, 2 * c + L ≤ s → χ s = 1 := fun s hs =>
    SmoothReparam.step_of_ge zero_lt_one (by rw [le_div_iff₀ hL]; linarith)
  have hχd : ∀ s, HasDerivAt χ (deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) / L) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (s - 2 * c) / L) (1 / L) s :=
      ((hasDerivAt_id s).sub_const (2 * c)).div_const L
    have h2 := (SmoothReparam.hasDerivAt_step 0 1 ((s - 2 * c) / L)).comp s h1
    rw [mul_one_div] at h2
    exact h2
  set A : P × (EuclideanHalfSpace 1 × N) → ℝ :=
    fun w => halfLineCoord w.2.1 + (1 - χ (halfLineCoord w.2.1)) * D w with hA
  have hAsm : ContMDiff (𝓘(ℝ, P).prod ((𝓡∂ 1).prod J)) 𝓘(ℝ) ∞ A :=
    hcoord.add ((contMDiff_const.sub (hχsm.contMDiff.comp hcoord)).mul hDsm)
  have ha0 : ∀ p y, a (p, (halfLineMk 0, y)) = 0 := fun p y => by
    simp only [ha, hκ]
    rw [halfLineCoord_mk_of_nonneg le_rfl, hτid 0 hc.le, h0]
  have hA0 : ∀ p y, A (p, (halfLineMk 0, y)) = 0 := fun p y => by
    simp only [hA, hD]
    rw [ha0 p y, halfLineCoord_mk_of_nonneg le_rfl, hτid 0 hc.le]
    ring
  have hnear : ∀ w : P × (EuclideanHalfSpace 1 × N), halfLineCoord w.2.1 < c → A w = h w := by
    intro w hw
    simp only [hA, hD, ha, hκ]
    rw [hτid _ hw.le, halfLineMk_coord, hχ0 _ (by linarith)]
    ring
  have hdpos : ∀ p y s, 0 < s → 0 < deriv (fun s' => A (p, (halfLineMk s', y))) s := by
    intro p y s hs
    set α : ℝ → ℝ := fun u => h (p, (halfLineMk u, y)) with hα
    have hev : (fun s' => A (p, (halfLineMk s', y))) =ᶠ[𝓝 s]
        fun s' => s' + (1 - χ s') * (α (τ s') - τ s') := by
      filter_upwards [lt_mem_nhds hs] with s' hs'
      simp only [hA, hD, ha, hκ, hα]
      rw [halfLineCoord_mk_of_nonneg hs'.le]
    rw [hev.deriv_eq]
    have hτs : τ s ∈ Ioo 0 δ := by
      refine ⟨?_, lt_of_le_of_lt (hτle s) hcδ⟩
      rcases le_or_gt s c with hsc | hsc
      · rwa [hτid s hsc]
      · have hmono : Monotone τ :=
          monotone_of_deriv_nonneg (hτsm.differentiable (by simp)) fun u => (hτ01 u).1
        have := hmono hsc.le
        rw [hτid c le_rfl] at this
        linarith
    have hαpos : 0 < deriv α (τ s) := hd p y _ hτs
    have hαd : HasDerivAt α (deriv α (τ s)) (τ s) :=
      (differentiableAt_of_deriv_ne_zero hαpos.ne').hasDerivAt
    have hτd : HasDerivAt τ (deriv τ s) s :=
      ((hτsm.differentiable (by simp)) s).hasDerivAt
    have hsum : HasDerivAt (fun s' => s' + (1 - χ s') * (α (τ s') - τ s'))
        (1 + (-(deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) / L) * (α (τ s) - τ s) +
          (1 - χ s) * (deriv α (τ s) * deriv τ s - deriv τ s))) s :=
      (hasDerivAt_id s).add (((hχd s).const_sub 1).mul ((hαd.comp s hτd).sub hτd))
    rw [hsum.deriv]
    rcases le_or_gt s (2 * c) with hsc | hsc
    · rw [hχ0 s hsc, SmoothReparam.deriv_step_of_le zero_lt_one
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)]
      obtain ⟨h1, h2⟩ := hτ01 s
      simp only [zero_div, neg_zero, zero_mul, zero_add, sub_zero, one_mul]
      rcases eq_or_lt_of_le h1 with h3 | h3
      · rw [← h3]; simp
      · nlinarith [mul_pos hαpos h3]
    · rw [hτfar' s hsc.le, mul_zero, sub_zero, mul_zero, add_zero]
      have hDK : |α (τ s) - τ s| ≤ K := by
        have := hK p y
        simp only [hD, ha, hκ] at this
        rw [halfLineCoord_mk_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * c)] at this
        rw [hτfar s hsc.le]
        exact this
      have h4 : |deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s)| ≤ B * K := by
        rw [abs_mul]
        exact mul_le_mul (hB _) hDK (abs_nonneg _) (le_max_right _ _)
      have h5 : deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s) < L := by
        have := le_abs_self (deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s))
        linarith
      have h6 : deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s) / L < 1 :=
        (div_lt_one hL).2 h5
      have h7 : -(deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) / L) * (α (τ s) - τ s) =
          -(deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s) / L) := by ring
      rw [h7]
      linarith
  refine ⟨A, c, 2 * c + L, hc, hAsm, fun w => ?_, hnear, fun w hw => ?_, hdpos, ?_⟩
  · have hmono : StrictMonoOn (fun s : ℝ => A (w.1, (halfLineMk s, w.2.2))) (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (hAsm.continuous.comp (continuous_const.prodMk
          (continuous_halfLineMk.prodMk continuous_const))).continuousOn (by
          rw [interior_Ici]
          exact fun s hs => hdpos w.1 w.2.2 s hs)
    have h1 := hmono.monotoneOn self_mem_Ici (halfLineCoord_nonneg w.2.1)
      (halfLineCoord_nonneg w.2.1)
    simp only [hA0, halfLineMk_coord] at h1
    exact h1
  · simp only [hA]
    rw [hχ1 _ hw]
    ring
  · intro p t y hy
    have hτs : τ (halfLineCoord t) ≤ halfLineCoord t := by
      have := image_sub_le_mul_sub_of_deriv_le (hτsm.differentiable (by simp))
        (fun s => (hτ01 s).2) (halfLineCoord_nonneg t)
      rw [hτid 0 hc.le] at this
      linarith
    have hκt : halfLineCoord (κ (p, (t, y))).2.1 = τ (halfLineCoord t) :=
      halfLineCoord_mk_of_nonneg (hτnn _ (halfLineCoord_nonneg _))
    have h1 : a (p, (t, y)) = τ (halfLineCoord t) :=
      (hy (κ (p, (t, y))).2.1 (hκt.trans_le hτs) (hκδ _)).trans hκt
    simp only [hA, hD]
    rw [h1]
    ring

end StatementNotions.OpenModuli
