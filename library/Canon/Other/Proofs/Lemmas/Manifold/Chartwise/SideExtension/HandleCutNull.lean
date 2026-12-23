import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCut
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscFilling

/-!
# Discs in a side after the cut along a meridian disc

A disc in the side whose rim lies on the edge, off the slab of the cut, gives a disc in the cut
side with the same rim. Extended to the plane, the map is filled into the middle plane where that
cuts it off from infinity, and all of the slab is pushed to its two ends. The end for a filled
piece is read from a logarithm of the height through the slab, as the plane is simply connected.

## Main results

* `Canon.Chartwise.IsHandleCut.exists_disc`
-/

noncomputable section

open Set Metric Filter Function Topology Complex
open scoped Manifold ContDiff Real

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- In a meridian chart the side is the closed solid cylinder. -/
theorem IsMeridianChart.nonneg_iff (he : IsMeridianChart h e) {p : ℂ × ℝ} (hp : p ∈ e.source) :
    0 ≤ h (e p) ↔ ‖p.1‖ ≤ 1 := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, he.pos_iff p hp, eq_comm, he.eq_zero_iff p hp]

/-- Within the side the slab ends only at its two ends. -/
theorem IsMeridianChart.abs_snd_eq_of_mem_frontier_slab [T2Space N] (he : IsMeridianChart h e)
    (hτ : 0 < τ) (hsub : slab τ ⊆ e.source) {x : N} (hx : 0 ≤ h x)
    (hxE : x ∈ frontier (e '' slab τ)) : |(e.symm x).2| = τ := by
  obtain ⟨p, hp, rfl⟩ :=
    ((isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hsub)).isClosed.frontier_subset
      hxE
  rw [e.left_inv (hsub hp)]
  by_contra hne
  refine hxE.2 (mem_interior.2 ⟨e '' (ball 0 (1 + τ) ×ˢ Ioo (-τ) τ),
    image_mono (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self),
    e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo)
      ((Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self).trans hsub),
    p, ⟨?_, ?_⟩, rfl⟩)
  · exact mem_ball_zero_iff.2 (((he.nonneg_iff (hsub hp)).1 hx).trans_lt (by linarith))
  · exact abs_lt.1 ((abs_le.2 hp.2).lt_of_ne hne)

/-- The two end discs of the slab lie in the cut side. -/
theorem IsHandleCut.nonneg_of_abs_eq (hc : IsHandleCut h e τ h₁) {w : ℂ} {t : ℝ} (hw : ‖w‖ ≤ 1)
    (ht : |t| = τ) : 0 ≤ h₁ (e (w, t)) := by
  have hp : (w, t) ∈ e.source := hc.slab_subset
    ⟨mem_closedBall_zero_iff.2 (hw.trans (by linarith [hc.pos])), abs_le.1 ht.le⟩
  rw [le_iff_lt_or_eq, hc.pos_iff_chart _ hp, eq_comm, hc.eq_zero_iff_chart _ hp,
    handleModel_of_le hc.pos ht.ge]
  rcases hw.lt_or_eq with h' | h'
  · exact .inl (by nlinarith [norm_nonneg w])
  · exact .inr (by simp [h'])

/-- The end of the slab on the side of a height. -/
def slabEnd (τ t : ℝ) : ℝ := if 0 < t then τ else -τ

/-- The end is constant on either side of the middle. -/
theorem continuousOn_slabEnd (τ : ℝ) : ContinuousOn (slabEnd τ) {0}ᶜ := fun t ht => by
  rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h | h
  · exact ((continuousAt_const (y := -τ)).congr (eventually_of_mem (Iio_mem_nhds h)
      fun s (hs : s < 0) => (if_neg hs.not_gt).symm)).continuousWithinAt
  · exact ((continuousAt_const (y := τ)).congr (eventually_of_mem (Ioi_mem_nhds h)
      fun s (hs : 0 < s) => (if_pos hs).symm)).continuousWithinAt

/-- The end of the slab has the absolute height of the slab. -/
theorem abs_slabEnd (hτ : 0 < τ) (t : ℝ) : |slabEnd τ t| = τ := by
  unfold slabEnd
  split_ifs <;> simp [abs_of_pos hτ]

/-- A disc in the side with rim on the edge, off the slab, gives one in the cut side with the same
rim. -/
theorem IsHandleCut.exists_disc [T2Space N] (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hF0 : ∀ z ∈ closedBall 0 1, 0 ≤ h (F z))
    (hF1 : ∀ z, ‖z‖ = 1 → h (F z) = 0 ∧ F z ∉ e '' slab τ) :
    ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, 0 ≤ h₁ (F' z)) ∧
      ∀ z, ‖z‖ = 1 → F' z = F z := by
  classical
  have hτ := hc.pos
  have hsub := hc.slab_subset
  set E := e '' slab τ
  set K := {x | 0 ≤ h x}
  have hEc : IsClosed E :=
    ((isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hsub)).isClosed
  have hsymm : ContinuousOn e.symm E := e.continuousOn_symm.mono fun _ ⟨p, hp, hpx⟩ =>
    hpx ▸ e.map_source (hsub hp)
  have hinv : ∀ x ∈ E, e.symm x ∈ slab τ ∧ e (e.symm x) = x := by
    rintro _ ⟨p, hp, rfl⟩
    simp [e.left_inv (hsub hp), hp]
  have hin : ∀ x ∈ K, x ∈ E → ‖(e.symm x).1‖ ≤ 1 := fun x hxK hxE =>
    (he.nonneg_iff (hsub (hinv x hxE).1)).1 (by rw [(hinv x hxE).2]; exact hxK)
  have hmem : ∀ {w : ℂ} {t : ℝ}, ‖w‖ ≤ 1 → |t| ≤ τ → (w, t) ∈ slab τ := fun hw ht =>
    ⟨mem_closedBall_zero_iff.2 (hw.trans (by linarith)), abs_le.1 ht⟩
  -- the disc on the whole plane, filled into the middle plane
  let r : ℂ → ℂ := fun z => (max 1 ‖z‖)⁻¹ • z
  have hrc : Continuous r :=
    ((continuous_const.max continuous_norm).inv₀ fun z => by positivity).smul continuous_id
  have hr : ∀ z, r z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      ← div_eq_inv_mul]
    exact (div_le_one (by positivity)).2 (le_max_right _ _)
  have hr1 : ∀ z, 1 ≤ ‖z‖ → ‖r z‖ = 1 := fun z hz => by
    simp only [r, max_eq_right hz]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (zero_lt_one.trans_le hz).ne']
  let φ : C(closedBall (0 : ℂ) 1, N) := ⟨fun w => e (w, 0),
    e.continuousOn.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun w => hsub (hmem (mem_closedBall_zero_iff.1 w.2) (by simp [hτ.le]))⟩
  have hφE : range φ ⊆ E := range_subset_iff.2 fun w =>
    mem_image_of_mem _ (hmem (mem_closedBall_zero_iff.1 w.2) (by simp [hτ.le]))
  have hφ : IsClosedEmbedding φ := φ.continuous.isClosedEmbedding fun v w hvw =>
    Subtype.ext (congrArg Prod.fst (e.injOn
      (hsub (hmem (mem_closedBall_zero_iff.1 v.2) (by simp [hτ.le])))
      (hsub (hmem (mem_closedBall_zero_iff.1 w.2) (by simp [hτ.le]))) hvw))
  obtain ⟨F₁, hF₁, hC, hval, heq⟩ := exists_filling_of_closedDisc
    (hF.comp_continuous hrc hr) hφ fun z hz => fun hzD => (hF1 _ (hr1 z hz)).2 (hφE hzD)
  have hF₁K : ∀ z, F₁ z ∈ K := fun z => by
    rcases hval z with ⟨y, hy⟩ | ⟨w, hw⟩
    · rw [← hy]
      exact hF0 _ (hr y)
    · rw [← hw]
      exact (he.nonneg_iff (hsub (hmem (mem_closedBall_zero_iff.1 w.2) (by simp [hτ.le])))).2
        (mem_closedBall_zero_iff.1 w.2)
  have hrim : ∀ z, 1 ≤ ‖z‖ → F₁ z ∉ E := fun z hz => by
    rw [heq z hz]
    exact (hF1 _ (hr1 z hz)).2
  have hD : ∀ x ∈ K, x ∈ E → (x ∈ range φ ↔ (e.symm x).2 = 0) := fun x hxK hxE => by
    constructor
    · rintro ⟨w, rfl⟩
      exact congrArg Prod.snd
        (e.left_inv (hsub (hmem (mem_closedBall_zero_iff.1 w.2) (by simp [hτ.le]))))
    · intro h0
      refine ⟨⟨_, mem_closedBall_zero_iff.2 (hin x hxK hxE)⟩, ?_⟩
      change e ((e.symm x).1, 0) = x
      rw [← h0]
      exact (hinv x hxE).2
  set C := (F₁ ⁻¹' range φ)ᶜ
  -- the height through the slab and its logarithm
  let c : N → ℂ := fun x => if x ∈ E then exp (((e.symm x).2 / τ * π : ℝ) * I) else -1
  have hcc : ContinuousOn c K := by
    refine ContinuousOn.if (fun x hx => ?_) ?_ continuousOn_const
    · rcases eq_or_eq_neg_of_abs_eq (he.abs_snd_eq_of_mem_frontier_slab hτ hsub hx.1 hx.2)
        with h' | h' <;> simp [h', hτ.ne', Complex.exp_neg]
    · exact Complex.continuous_exp.comp_continuousOn ((continuous_ofReal.comp_continuousOn
        (((continuous_snd.comp_continuousOn
          (hsymm.mono fun x hx => hEc.closure_eq ▸ hx.2)).div_const τ).mul_const π)).mul
            continuousOn_const)
  obtain ⟨θ, hθc, hθe, hθ1⟩ := (hasLogOn_of_convex convex_univ
    (hcc.comp_continuous hF₁ hF₁K).continuousOn fun z _ => by
      simp only [c, comp_apply]
      split_ifs <;> simp).exists_apply_eq (mem_univ (1 : ℂ)) (c := π * I)
        (by simp [c, hrim 1 (by simp)])
  let L : ℂ → ℝ := fun z => (θ z).im / π
  have hLc : Continuous L :=
    (Complex.continuous_im.comp (continuousOn_univ.1 hθc)).div_const π
  have hLE : ∀ z, F₁ z ∈ E → ∃ k : ℤ, L z = (e.symm (F₁ z)).2 / τ + 2 * k := fun z hz => by
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1
      ((hθe z (mem_univ z)).trans (if_pos hz : c (F₁ z) = _))
    refine ⟨k, ?_⟩
    simp only [L, hk]
    simp
    field_simp
  have hLout : ∀ z, F₁ z ∉ E → ∃ k : ℤ, L z = 1 + 2 * k := fun z hz => by
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1
      ((hθe z (mem_univ z)).trans ((if_neg hz : c (F₁ z) = _).trans exp_pi_mul_I.symm))
    refine ⟨k, ?_⟩
    simp only [L, hk]
    simp
    field_simp
  have heven : ∀ z ∈ C, ∀ k : ℤ, L z ≠ 2 * k := fun z hz k hk => by
    by_cases hzE : F₁ z ∈ E
    · obtain ⟨j, hj⟩ := hLE z hzE
      have ht := abs_le.2 (hinv _ hzE).1.2
      have h2 : (e.symm (F₁ z)).2 / τ = 2 * (k - j) := by linarith
      have h3 : |(e.symm (F₁ z)).2 / τ| ≤ 1 := by
        rw [abs_div, abs_of_pos hτ]
        exact (div_le_one hτ).2 ht
      rw [h2, ← Int.cast_sub, abs_mul, abs_two, ← Int.cast_abs] at h3
      have h4 : k - j = 0 := Int.abs_lt_one_iff.1 <| by
        have : ((|k - j| : ℤ) : ℝ) < 1 := by linarith
        exact_mod_cast this
      rw [← Int.cast_sub, h4, Int.cast_zero, mul_zero] at h2
      exact hz ((hD _ (hF₁K z) hzE).2 (by simpa [hτ.ne'] using h2))
    · obtain ⟨j, hj⟩ := hLout z hzE
      have : (1 : ℤ) + 2 * j = 2 * k := by exact_mod_cast hj.symm.trans hk
      omega
  have hL1 : L 1 = 1 := by simp [L, hθ1, Real.pi_ne_zero]
  have hone : (1 : ℂ) ∈ C := fun h1 => hrim 1 (by simp) (hφE h1)
  have hLC : ∀ z ∈ C, 0 < L z ∧ L z < 2 := fun z hz => by
    refine ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩
    · obtain ⟨y, hy, hy0⟩ := hC.intermediate_value hz hone hLc.continuousOn
        (show (0 : ℝ) ∈ Icc (L z) (L 1) from ⟨hle, hL1.symm ▸ zero_le_one⟩)
      exact heven y hy 0 (by simpa using hy0)
    · obtain ⟨y, hy, hy0⟩ := hC.intermediate_value hone hz hLc.continuousOn
        (show (2 : ℝ) ∈ Icc (L 1) (L z) from ⟨hL1.symm ▸ one_le_two, hle⟩)
      exact heven y hy 1 (by simpa using hy0)
  have hU : ∀ z, L z ≠ 1 → F₁ z ∈ E := fun z hz => by
    by_contra hzE
    obtain ⟨k, hk⟩ := hLout z hzE
    obtain ⟨h1, h2⟩ := hLC z fun h' => hzE (hφE h')
    have h3 : -1 < 2 * k := by exact_mod_cast (by linarith : (-1 : ℝ) < 2 * k)
    have h4 : 2 * k < 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k < 1)
    exact hz (by rw [hk, show k = 0 by omega]; simp)
  have hCU : ∀ z ∈ C, L z ≠ 1 → (0 < (e.symm (F₁ z)).2 ↔ L z < 1) := fun z hz hz1 => by
    obtain ⟨k, hk⟩ := hLE z (hU z hz1)
    obtain ⟨hs, -⟩ := hinv _ (hU z hz1)
    obtain ⟨h1, h2⟩ := hLC z hz
    have h5 := div_le_one hτ |>.2 hs.2.2
    have h6 : -1 ≤ (e.symm (F₁ z)).2 / τ := (le_div_iff₀ hτ).2 (by linarith [hs.2.1])
    have h3 : -1 < 2 * k := by exact_mod_cast (by linarith : (-1 : ℝ) < 2 * k)
    have h4 : 2 * k < 3 := by exact_mod_cast (by linarith : (2 : ℝ) * k < 3)
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp only [Int.cast_zero, mul_zero, add_zero] at hk
      exact iff_of_true ((div_pos_iff_of_pos_right hτ).1 (hk ▸ h1))
        ((hk.trans_le h5).lt_of_ne hz1)
    · simp only [Int.cast_one, mul_one] at hk
      refine iff_of_false (fun h' => ?_) fun h' => by linarith
      linarith [div_pos h' hτ]
  -- push the slab to its ends
  let q : N → N := fun x => if x ∈ E then e ((e.symm x).1, slabEnd τ (e.symm x).2) else x
  have hqE : ∀ x ∈ K, x ∈ E → ∀ t, ((e.symm x).1, slabEnd τ t) ∈ slab τ := fun x hxK hxE t =>
    hmem (hin x hxK hxE) (abs_slabEnd hτ t).le
  have hq : ContinuousOn q (K \ range φ) := by
    refine ContinuousOn.if (fun x hx => ?_) ?_ continuousOn_id
    · have hxE : x ∈ E := hEc.frontier_subset hx.2
      have h1 : slabEnd τ (e.symm x).2 = (e.symm x).2 := by
        rcases eq_or_eq_neg_of_abs_eq (he.abs_snd_eq_of_mem_frontier_slab hτ hsub hx.1.1 hx.2)
          with h' | h' <;> simp [slabEnd, h', hτ, hτ.le]
      rw [h1]
      exact (hinv x hxE).2
    · have hE' : (K \ range φ) ∩ closure {x | x ∈ E} ⊆ E := fun x hx => hEc.closure_eq ▸ hx.2
      exact e.continuousOn.comp ((continuous_fst.comp_continuousOn (hsymm.mono hE')).prodMk
        ((continuousOn_slabEnd τ).comp (continuous_snd.comp_continuousOn (hsymm.mono hE'))
          fun x hx h0 => hx.1.2 ((hD x hx.1.1 (hE' hx)).2 h0)))
        fun x hx => hsub (hqE x hx.1.1 (hE' hx) _)
  let G : ℂ → N := fun z =>
    if F₁ z ∈ range φ then e ((e.symm (F₁ z)).1, slabEnd τ (1 - L z)) else q (F₁ z)
  have hGU : ∀ z, L z ≠ 1 → G z = e ((e.symm (F₁ z)).1, slabEnd τ (1 - L z)) := fun z hz1 => by
    simp only [G]
    split_ifs with hz
    · rfl
    · simp only [q, if_pos (hU z hz1), slabEnd, sub_pos, hCU z hz hz1]
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : F₁ z ∈ range φ
    · have hz1 : L z ≠ 1 := fun h1 => by
        obtain ⟨k, hk⟩ := hLE z (hφE hz)
        rw [(hD _ (hF₁K z) (hφE hz)).1 hz, zero_div, zero_add, h1] at hk
        have : (1 : ℤ) = 2 * k := by exact_mod_cast hk
        omega
      have hUo : IsOpen {y | L y ≠ 1} := isOpen_ne_fun hLc continuous_const
      exact ((e.continuousOn.comp ((continuous_fst.comp_continuousOn
        (hsymm.comp hF₁.continuousOn hU)).prodMk ((continuousOn_slabEnd τ).comp
          (continuous_const.sub hLc).continuousOn fun y hy => sub_ne_zero.2 (Ne.symm hy)))
        fun y hy => hsub (hqE _ (hF₁K y) (hU y hy) _)).continuousAt
          (hUo.mem_nhds hz1)).congr
        (eventually_of_mem (hUo.mem_nhds hz1) fun y hy => (hGU y hy).symm)
    · have hCo : C ∈ 𝓝 z := (hφ.isClosed_range.preimage hF₁).isOpen_compl.mem_nhds hz
      exact ((hq.comp hF₁.continuousOn fun y hy => ⟨hF₁K y, hy⟩).continuousAt hCo).congr
        (eventually_of_mem hCo fun y hy => (if_neg hy).symm)
  refine ⟨G, hGc.continuousOn, fun z _ => ?_, fun z hz => ?_⟩
  · simp only [G]
    split_ifs with hzD
    · exact hc.nonneg_of_abs_eq (hin _ (hF₁K z) (hφE hzD)) (abs_slabEnd hτ _)
    · simp only [q]
      split_ifs with hzE
      · exact hc.nonneg_of_abs_eq (hin _ (hF₁K z) hzE) (abs_slabEnd hτ _)
      · rw [le_iff_lt_or_eq, hc.pos_iff _ hzE, eq_comm, hc.eq_zero_iff _ hzE]
        exact (hF₁K z).lt_or_eq.imp_right Eq.symm
  · have hzE := hrim z hz.ge
    simp only [G, q]
    rw [if_neg fun h' => hzE (hφE h'), if_neg hzE, heq z hz.ge]
    simp [r, hz]

end Canon.Chartwise
