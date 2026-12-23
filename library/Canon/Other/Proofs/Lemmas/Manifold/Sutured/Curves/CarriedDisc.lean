import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.DiscBigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Reparam
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc

/-!
# A disc carried along a band

The plane set `X` is a surface with `E` beside it, near which the sides of `E` are read by a
function. A disc of `X` with the lower half of its rim in `E`, and a band from the upper half with
the side segments in `E`, give such a disc with the far end of the band as upper half: their union,
or a part of the disc when the far end lies in it.

## Main results

* `Canon.IsDiscMap.exists_band_disc`
-/

noncomputable section

open Set Filter Metric Function Topology

namespace Canon

/-- The point over `s` of the half circle on the side of `ε`. -/
private def rimPoint (ε s : ℝ) : ℂ := ⟨s, ε * √(1 - s ^ 2)⟩

/-- The rectangle of a band. -/
private def rect : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 1

/-- The disc as the rectangle, the upper half circle going to the bottom. -/
private def toRect (w : ℂ) : ℝ × ℝ :=
  let p : ℝ × ℝ := (w.re, (√(1 - w.re ^ 2) - w.im) / 2)
  (√(p.1 ^ 2 + p.2 ^ 2) / ‖p‖) • p

private theorem continuous_rimPoint (ε : ℝ) : Continuous (rimPoint ε) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_id.prodMk (continuous_const.mul
      (continuous_const.sub (continuous_id.pow 2)).sqrt))

private theorem norm_rimPoint {ε s : ℝ} (hε : ε ^ 2 = 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    ‖rimPoint ε s‖ = 1 := by
  have h : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
  simp only [rimPoint, mul_pow, hε, Real.sq_sqrt h]
  ring

private theorem upper_mem {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    rimPoint 1 s ∈ {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} :=
  ⟨norm_rimPoint (one_pow 2) hs, by simp [rimPoint, Real.sqrt_nonneg]⟩

private theorem lower_mem {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    rimPoint (-1) s ∈ {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} :=
  ⟨norm_rimPoint (by norm_num) hs, by simp [rimPoint, Real.sqrt_nonneg]⟩

private theorem re_mem_of_norm_le {w : ℂ} (h : ‖w‖ ≤ 1) :
    w.re ∈ Icc (-1 : ℝ) 1 ∧ w.re ^ 2 + w.im ^ 2 ≤ 1 := by
  refine ⟨abs_le.1 ((Complex.abs_re_le_norm w).trans h), ?_⟩
  have := pow_le_one₀ (n := 2) (norm_nonneg w) h
  rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this

private theorem eq_rimPoint {w : ℂ} (h1 : ‖w‖ = 1) :
    (0 ≤ w.im → w = rimPoint 1 w.re) ∧ (w.im ≤ 0 → w = rimPoint (-1) w.re) := by
  have h : w.im ^ 2 = 1 - w.re ^ 2 := by
    have := Complex.sq_norm w
    rw [h1, Complex.normSq_apply] at this
    nlinarith
  constructor <;> intro hi <;> refine Complex.ext rfl ?_ <;> simp only [rimPoint, ← h]
  · rw [Real.sqrt_sq hi, one_mul]
  · rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hi]
    ring

/-- The rectangle as a disc. -/
private theorem toRect_spec :
    ContinuousOn toRect (closedBall 0 1) ∧ InjOn toRect (closedBall 0 1) ∧
      MapsTo toRect (closedBall 0 1) rect ∧
      (∀ w : ℂ, ‖w‖ = 1 → 0 ≤ w.im → toRect w = (w.re, 0)) ∧
      (∀ w : ℂ, ‖w‖ = 1 → w.im ≤ 0 → |(toRect w).1| = 1 ∨ (toRect w).2 = 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, (|(toRect w).1| = 1 ∨ (toRect w).2 = 1) →
        ‖w‖ = 1 ∧ w.im ≤ 0) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, ∃ w : ℂ, ‖w‖ = 1 ∧ w.im ≤ 0 ∧ toRect w = (s, 1) := by
  set p : ℂ → ℝ × ℝ := fun w => (w.re, (√(1 - w.re ^ 2) - w.im) / 2) with hp
  set r : ℂ → ℝ := fun w => √((p w).1 ^ 2 + (p w).2 ^ 2) with hr
  have hTr : ∀ w, toRect w = (r w / ‖p w‖) • p w := fun w => rfl
  have hpc : Continuous p := by fun_prop
  have hrc : Continuous r := by fun_prop
  have hnorm : ∀ w, ‖toRect w‖ = r w := fun w => by
    rw [hTr, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases eq_or_ne (p w) 0 with h | h
    · simp [hr, h]
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]
  have hv : ∀ w ∈ closedBall (0 : ℂ) 1,
      0 ≤ (p w).2 ∧ (p w).2 ≤ √(1 - w.re ^ 2) ∧ r w ≤ 1 := fun w hw => by
    have hle := (re_mem_of_norm_le (mem_closedBall_zero_iff.1 hw)).2
    have hi : |w.im| ≤ √(1 - w.re ^ 2) := Real.abs_le_sqrt (by linarith)
    obtain ⟨h1, h2⟩ := abs_le.1 hi
    refine ⟨by simp only [hp]; linarith, by simp only [hp]; linarith, Real.sqrt_le_one.2 ?_⟩
    have h0 : 0 ≤ 1 - w.re ^ 2 := by nlinarith
    have : ((√(1 - w.re ^ 2) - w.im) / 2) ^ 2 ≤ √(1 - w.re ^ 2) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (1 - w.re ^ 2)]
    rw [Real.sq_sqrt h0] at this
    simp only [hp]
    linarith
  have hone : ∀ w ∈ closedBall (0 : ℂ) 1, r w = 1 → ‖w‖ = 1 ∧ w.im ≤ 0 := fun w hw h1 => by
    obtain ⟨hv0, hvs, -⟩ := hv w hw
    have h0 : 0 ≤ 1 - w.re ^ 2 := by
      nlinarith [(re_mem_of_norm_le (mem_closedBall_zero_iff.1 hw)).2]
    have h2 := Real.sqrt_eq_one.1 h1
    have he : (p w).2 = √(1 - w.re ^ 2) := by
      rw [← Real.sqrt_sq hv0]
      congr 1
      simpa [hp, eq_sub_iff_add_eq'] using h2
    simp only [hp] at he
    have him : w.im = -√(1 - w.re ^ 2) := by linarith
    refine ⟨?_, him ▸ neg_nonpos.2 (Real.sqrt_nonneg _)⟩
    rw [Complex.norm_eq_sqrt_sq_add_sq, him, neg_sq, Real.sq_sqrt h0, Real.sqrt_eq_one]
    ring
  have hmax : ∀ w ∈ closedBall (0 : ℂ) 1, 0 ≤ (toRect w).2 := fun w hw => by
    rw [hTr, Prod.smul_snd, smul_eq_mul]
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (hv w hw).1
  refine ⟨fun w hw => ?_, fun w hw u hu e => ?_, fun w hw => ?_, fun w h1 hi => ?_,
    fun w h1 hi => ?_, fun w hw h => hone w hw (le_antisymm (hv w hw).2.2 ?_), fun s hs => ?_⟩
  · rcases eq_or_ne (p w) 0 with h | h
    · refine (?_ : ContinuousAt toRect w).continuousWithinAt
      rw [ContinuousAt, show toRect w = 0 by simp [hTr, h], tendsto_zero_iff_norm_tendsto_zero]
      simp only [hnorm]
      exact hrc.tendsto' w 0 (by simp [hr, h])
    · have : ContinuousAt (fun u => (r u / ‖p u‖) • p u) w :=
        (hrc.continuousAt.div hpc.norm.continuousAt (norm_ne_zero_iff.2 h)).smul hpc.continuousAt
      exact this.continuousWithinAt
  · have hre : r w = r u := by rw [← hnorm, ← hnorm, e]
    suffices hpe : p w = p u by
      simp only [hp, Prod.mk.injEq] at hpe
      refine Complex.ext hpe.1 ?_
      have := hpe.2
      rw [hpe.1] at this
      linarith
    have hzero : ∀ v, r v = 0 → p v = 0 := fun v hv0 => by
      have := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
        ((Real.sqrt_eq_zero (by positivity)).1 hv0)
      exact Prod.ext (by simpa using this.1) (by simpa using this.2)
    rcases (Real.sqrt_nonneg _ : 0 ≤ r w).eq_or_lt with h0 | h0
    · rw [hzero w h0.symm, hzero u (hre ▸ h0.symm)]
    have hpw : p w ≠ 0 := fun h => h0.ne' (by simp [h])
    have hpu : p u ≠ 0 := fun h => (hre ▸ h0 : 0 < r u).ne' (by simp [hr, h])
    rw [hTr, hTr, hre] at e
    set a := r u / ‖p w‖
    set b := r u / ‖p u‖
    have ha : 0 < a := div_pos (hre ▸ h0) (norm_pos_iff.2 hpw)
    have hb : 0 < b := div_pos (hre ▸ h0) (norm_pos_iff.2 hpu)
    have hwu : p w = (b / a) • p u := by
      rw [div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ ha.ne']
    have hk : r w = b / a * r u := by
      have hba : 0 ≤ b / a := (div_pos hb ha).le
      simp only [hr, hwu, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add,
        Real.sqrt_mul (sq_nonneg (b / a)), Real.sqrt_sq hba]
    rw [hre] at hk
    have : b / a = 1 := by
      have := (hre ▸ h0 : 0 < r u).ne'
      field_simp at hk ⊢
      linarith
    rw [hwu, this, one_smul]
  · have hle : ‖toRect w‖ ≤ 1 := (hnorm w).trans_le (hv w hw).2.2
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hle
    exact ⟨abs_le.1 hle.1, hmax w hw, (le_abs_self _).trans hle.2⟩
  · have hi' := (eq_rimPoint h1).1 hi
    have him : w.im = √(1 - w.re ^ 2) := by
      conv_lhs => rw [hi']
      simp [rimPoint]
    have hpw : p w = (w.re, 0) := by simp [hp, him]
    rw [hTr]
    simp only [hr, hpw]
    rcases eq_or_ne w.re 0 with h | h
    · simp [h, Prod.ext_iff]
    · simp [Prod.norm_def, Real.sqrt_sq_eq_abs, div_self (abs_ne_zero.2 h)]
  · have hw : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 h1.le
    have hi' := (eq_rimPoint h1).2 hi
    have him : w.im = -√(1 - w.re ^ 2) := by
      conv_lhs => rw [hi']
      simp [rimPoint]
    have hr1 : r w = 1 := by
      have h0 : 0 ≤ 1 - w.re ^ 2 := by
        nlinarith [(re_mem_of_norm_le h1.le).1.1, (re_mem_of_norm_le h1.le).1.2]
      simp only [hr, hp, him]
      rw [Real.sqrt_eq_one, sub_neg_eq_add, add_self_div_two, Real.sq_sqrt h0]
      ring
    have := (hnorm w).trans hr1
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hmax w hw)] at this
    exact (max_choice |(toRect w).1| (toRect w).2).imp (fun e => e.symm.trans this)
      fun e => e.symm.trans this
  · rw [← hnorm w, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases h with h | h
    · exact h.ge.trans (le_max_left _ _)
    · exact (h.ge.trans (le_abs_self _)).trans (le_max_right _ _)
  · set c := √(1 + s ^ 2)
    have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
    have hc2 : c ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have hsq : √(1 - (s / c) ^ 2) = 1 / c := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      field_simp
      linarith
    refine ⟨⟨s / c, -(1 / c)⟩, ?_, neg_nonpos.2 (by positivity), ?_⟩
    · rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
      field_simp
      linarith
    have hpw : p ⟨s / c, -(1 / c)⟩ = (s / c, 1 / c) := by
      simp only [hp, hsq]
      ring_nf
    have hr1 : r ⟨s / c, -(1 / c)⟩ = 1 := by
      simp only [hr, hpw]
      rw [Real.sqrt_eq_one]
      field_simp
      linarith
    rw [hTr, hr1, hpw, Prod.norm_def]
    have hs1 : |s| ≤ 1 := abs_le.2 hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (one_div_pos.2 hc),
      abs_of_pos hc, max_eq_right (div_le_div_of_nonneg_right hs1 hc.le)]
    ext <;> simp <;> field_simp

/-- A function without zeros in a convex set near a connected part of its closure has one sign
near that part. -/
private theorem exists_sign {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {S T A : Set α}
    (hS : Convex ℝ S) (hST : S ⊆ T) (hTS : T ⊆ closure S) (hA : IsPreconnected A)
    (hAS : A ⊆ closure S) {f : α → ℝ} (hf : ContinuousOn f T)
    (hne : ∀ a ∈ A, ∀ᶠ p in 𝓝[T] a, f p ≠ 0) :
    ∃ τ : ℝ, ∀ a ∈ A, ∀ᶠ p in 𝓝[T] a, 0 < τ * f p := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact ⟨0, by simp⟩
  have hloc : ∀ a ∈ A, ∃ δ > (0 : ℝ), ∀ p ∈ ball a δ ∩ T, ∀ q ∈ ball a δ ∩ T,
      0 < f p * f q := fun a ha => by
    obtain ⟨δ, hδ, hδf⟩ := Metric.mem_nhdsWithin_iff.1 (hne a ha)
    refine ⟨δ, hδ, fun p hp q hq => ?_⟩
    have hconn : IsPreconnected (ball a δ ∩ T) :=
      ((convex_ball a δ).inter hS).isPreconnected.subset_closure (inter_subset_inter_right _ hST)
        fun x hx => isOpen_ball.inter_closure ⟨hx.1, hTS hx.2⟩
    by_contra! hle
    obtain ⟨x, hx, hx0⟩ : (0 : ℝ) ∈ f '' (ball a δ ∩ T) := by
      rcases mul_nonpos_iff.1 hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [hconn.intermediate_value hq hp (hf.mono inter_subset_right) ⟨h2, h1⟩,
        hconn.intermediate_value hp hq (hf.mono inter_subset_right) ⟨h1, h2⟩]
    exact hδf hx hx0
  have hbot : ∀ a ∈ A, (𝓝[T] a).NeBot := fun a ha =>
    mem_closure_iff_nhdsWithin_neBot.1 (closure_mono hST (hAS ha))
  have hone : ∀ a ∈ A, ∀ δ : ℝ, 0 < δ → ∀ᶠ p in 𝓝[T] a, p ∈ ball a δ ∩ T := fun a _ δ hδ =>
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hδ)) self_mem_nhdsWithin
  obtain ⟨δ₀, hδ₀, h₀⟩ := hloc a₀ ha₀
  have := hbot a₀ ha₀
  obtain ⟨p₀, hp₀⟩ := (hone a₀ ha₀ δ₀ hδ₀).exists
  refine ⟨f p₀, fun a ha => ?_⟩
  set Q : α → Prop := fun a => ∀ᶠ p in 𝓝[T] a, 0 < f p₀ * f p
  refine (hA.induction₂' (fun u v => Q u ↔ Q v) (fun u hu => ?_)
    (fun u v w _ _ _ => Iff.trans) ha₀ ha).1 ((hone a₀ ha₀ δ₀ hδ₀).mono fun p hp => h₀ p₀ hp₀ p hp)
  obtain ⟨δ, hδ, hδu⟩ := hloc u hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hδ), self_mem_nhdsWithin]
    with v hv hvA
  have hu' := hbot u hu
  have hv' := hbot v hvA
  have hvp : ∀ᶠ p in 𝓝[T] v, p ∈ ball u δ ∩ T :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hv)) self_mem_nhdsWithin
  have key : ∀ x y, x ∈ ball u δ ∩ T → y ∈ ball u δ ∩ T → 0 < f p₀ * f x → 0 < f p₀ * f y :=
    fun x y hx hy hpos => by
      have h2 := hδu x hx y hy
      by_contra! hle
      nlinarith [mul_pos hpos h2, mul_self_nonneg (f x)]
  have iff : Q u ↔ Q v := by
    constructor <;> intro h
    · obtain ⟨x, hx, hx'⟩ := ((show ∀ᶠ p in 𝓝[T] u, _ from h).and (hone u hu δ hδ)).exists
      exact hvp.mono fun y hy => key x y hx' hy hx
    · obtain ⟨x, hx, hx'⟩ := ((show ∀ᶠ p in 𝓝[T] v, _ from h).and hvp).exists
      exact (hone u hu δ hδ).mono fun y hy => key x y hx' hy hx
  exact ⟨iff, iff.symm⟩

namespace IsDiscMap

variable {N : Type*} [TopologicalSpace N] [T2Space N] {X E : Set N} {g : ℂ → N}

/-- **A disc carried along a band.** -/
theorem exists_band_disc (hg : IsDiscMap g) (hX : HasPlaneCharts X) (hXE : Disjoint X E)
    (hball : MapsTo g (ball 0 1) X) (hopen : MapsTo g {w | ‖w‖ = 1 ∧ 0 < w.im} X)
    (hlow : MapsTo g {w | ‖w‖ = 1 ∧ w.im ≤ 0} E) {σ : N → ℝ} (hσ : Continuous σ)
    (hσ0 : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → σ x ≠ 0)
    (hloc : ∀ y ∈ E, ∀ U ∈ 𝓝 y, ∀ τ : ℝ,
      ∃ W ∈ 𝓝 y, W ⊆ U ∧ IsPreconnected {x ∈ W ∩ X | 0 < τ * σ x})
    {K : N × ℝ → N} (hKc : ContinuousOn K ((g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) ×ˢ Icc 0 1))
    (hKi : InjOn K ((g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) ×ˢ Icc 0 1))
    (hK0 : ∀ z ∈ g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}, K (z, 0) = z)
    (hKX : ∀ z ∈ g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}, ∀ u ∈ Icc (0 : ℝ) 1,
      (z ∈ X → K (z, u) ∈ X) ∧ (z ∈ E → K (z, u) ∈ E)) :
    ∃ h : ℂ → N, IsDiscMap h ∧ MapsTo h (ball 0 1) X ∧
      MapsTo h {w | ‖w‖ = 1 ∧ 0 < w.im} X ∧ MapsTo h {w | ‖w‖ = 1 ∧ w.im ≤ 0} E ∧
      h '' closedBall 0 1 ⊆
        g '' closedBall 0 1 ∪ K '' ((g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) ×ˢ Icc 0 1) ∧
      h '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} =
        (fun z => K (z, 1)) '' (g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) := by
  set U := {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  set L := {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0}
  set γ := g '' U
  have hUb : U ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 hw.1.le
  have hLb : L ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 hw.1.le
  set M : ℝ × ℝ → N := fun q => K (g (rimPoint 1 q.1), q.2)
  have hMm : MapsTo (fun q : ℝ × ℝ => (g (rimPoint 1 q.1), q.2)) rect (γ ×ˢ Icc 0 1) :=
    fun q hq => ⟨mem_image_of_mem g (upper_mem hq.1), hq.2⟩
  have hMc : ContinuousOn M rect := hKc.comp ((hg.continuousOn.comp
    ((continuous_rimPoint 1).comp continuous_fst).continuousOn
    fun q hq => hUb (upper_mem hq.1)).prodMk continuous_snd.continuousOn) hMm
  have hMi : InjOn M rect := fun q hq q' hq' e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hKi (hMm hq) (hMm hq') e)
    exact Prod.ext (congrArg Complex.re
      (hg.injOn (hUb (upper_mem hq.1)) (hUb (upper_mem hq'.1)) e1)) e2
  have hM0 : ∀ s ∈ Icc (-1 : ℝ) 1, M (s, 0) = g (rimPoint 1 s) := fun s hs =>
    hK0 _ (mem_image_of_mem g (upper_mem hs))
  have hγM : ∀ x ∈ γ, ∃ s ∈ Icc (-1 : ℝ) 1, x = g (rimPoint 1 s) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.re, (re_mem_of_norm_le hw.1.le).1, congrArg g ((eq_rimPoint hw.1).1 hw.2)⟩
  have hMX : ∀ q ∈ rect, |q.1| < 1 → M q ∈ X := fun q hq h1 => by
    refine (hKX _ (mem_image_of_mem g (upper_mem hq.1)) _ hq.2).1
      (hopen ⟨(upper_mem hq.1).1, ?_⟩)
    simp only [rimPoint, one_mul]
    exact Real.sqrt_pos.2 (by nlinarith [abs_nonneg q.1, sq_abs q.1])
  have hend : ∀ ε : ℝ, |ε| = 1 → rimPoint 1 ε ∈ L := fun ε hε => by
    have : √(1 - ε ^ 2) = 0 := by simp [← sq_abs ε, hε]
    exact ⟨(upper_mem (abs_le.1 hε.le)).1, by simp [rimPoint, this]⟩
  have hME : ∀ q ∈ rect, |q.1| = 1 → M q ∈ E := fun q hq h1 =>
    (hKX _ (mem_image_of_mem g (upper_mem hq.1)) _ hq.2).2 (hlow (hend q.1 h1))
  have hMXE : ∀ q ∈ rect, M q ∈ E → |q.1| = 1 := fun q hq hE =>
    (abs_le.2 hq.1).eq_of_not_lt fun h => disjoint_left.1 hXE (hMX q hq h) hE
  have htop : (fun z => K (z, 1)) '' γ = (fun s => M (s, 1)) '' Icc (-1) 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hγM z hz
      exact ⟨s, hs, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, mem_image_of_mem g (upper_mem hs), rfl⟩
  have hsph : g '' sphere 0 1 = γ ∪ g '' L := by
    rw [← image_union]
    congr 1
    ext w
    simp only [mem_sphere_zero_iff_norm, mem_union, U, L, mem_ofPred_eq, ← and_or_left,
      le_total, and_true]
  have hgE : ∀ x ∈ g '' closedBall 0 1, x ∈ E → x ∈ g '' L := by
    rintro _ ⟨w, hw, rfl⟩ hE
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · exact absurd hE (disjoint_left.1 hXE (hball (mem_ball_zero_iff.2 h)))
    · exact mem_image_of_mem g ⟨h, not_lt.1 fun hi => disjoint_left.1 hXE (hopen ⟨h, hi⟩) hE⟩
  have hband : ∀ C ⊆ rect, (∀ q ∈ C, |q.1| < 1 ∧ 0 < q.2) →
      Disjoint (M '' C) (g '' sphere 0 1) := fun C hCr hC => disjoint_left.2 fun x hx hxs => by
    obtain ⟨q, hq, rfl⟩ := hx
    rw [hsph] at hxs
    rcases hxs with hx | hx
    · obtain ⟨s, hs, e⟩ := hγM _ hx
      exact (hC q hq).2.ne' (congrArg Prod.snd (hMi (hCr hq) ⟨hs, left_mem_Icc.2 zero_le_one⟩
        (e.trans (hM0 s hs).symm)))
    · obtain ⟨w, hw, e⟩ := hx
      exact disjoint_left.1 hXE (hMX q (hCr hq) (hC q hq).1) (e ▸ hlow hw)
  by_cases hin : ∃ s ∈ Ioo (-1 : ℝ) 1, M (s, 1) ∈ g '' closedBall 0 1
  · -- the far end lies in the disc, which it cuts
    have hC : ∀ s ∈ Ioo (-1 : ℝ) 1, ((s, (1 : ℝ)) : ℝ × ℝ) ∈ rect := fun s hs =>
      ⟨Ioo_subset_Icc_self hs, right_mem_Icc.2 zero_le_one⟩
    have htopc : ContinuousOn (fun s => M (s, 1)) (Icc (-1) 1) :=
      hMc.comp (continuousOn_id.prodMk continuousOn_const) fun s hs =>
        ⟨hs, right_mem_Icc.2 zero_le_one⟩
    have hsub : (fun s => M (s, 1)) '' Ioo (-1) 1 ⊆ g '' ball 0 1 := by
      refine hg.subset_image_ball_of_meets hX hball
        (isPreconnected_Ioo.image _ (htopc.mono Ioo_subset_Icc_self)) ?_ ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        exact hMX _ (hC s hs) (abs_lt.2 hs)
      · rw [show (fun s => M (s, 1)) '' Ioo (-1) 1 = M '' ((fun s => (s, (1 : ℝ))) '' Ioo (-1) 1)
          from (image_image _ _ _).symm]
        refine hband _ (image_subset_iff.2 hC) ?_
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨abs_lt.2 hs, one_pos⟩
      · obtain ⟨s, hs, hsg⟩ := hin
        exact ⟨_, mem_image_of_mem _ hs, hsg⟩
    have hall : MapsTo (fun s => M (s, 1)) (Icc (-1) 1) (g '' closedBall 0 1) := fun s hs => by
      refine closure_minimal (hsub.trans (image_mono ball_subset_closedBall))
        hg.isCompact_image.isClosed ((htopc.mono ?_).image_closure ⟨s, ?_, rfl⟩)
      · rw [closure_Ioo (by norm_num)]
      · rwa [closure_Ioo (by norm_num)]
    have hxe : ∀ ε : ℝ, |ε| = 1 → ∃ w ∈ L, g w = M (ε, 1) := fun ε hε =>
      hgE _ (hall (abs_le.1 hε.le)) (hME _ ⟨abs_le.1 hε.le, right_mem_Icc.2 zero_le_one⟩ hε)
    obtain ⟨w₀, hw₀, hg₀⟩ := hxe (-1) (by simp)
    obtain ⟨w₁, hw₁, hg₁⟩ := hxe 1 (by simp)
    set a : ℝ → N := fun t => M (2 * t - 1, 1)
    set b : ℝ → N := fun t => g (rimPoint (-1) ((1 - t) * w₀.re + t * w₁.re))
    have hp : ∀ t ∈ Icc (0 : ℝ) 1, 2 * t - 1 ∈ Icc (-1 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hx : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * w₀.re + t * w₁.re ∈ Icc (-1 : ℝ) 1 := fun t ht =>
      convex_Icc (-1 : ℝ) 1 (re_mem_of_norm_le hw₀.1.le).1 (re_mem_of_norm_le hw₁.1.le).1
        (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    have hb0 : b 0 = M (-1, 1) := by
      simp only [b, sub_zero, one_mul, zero_mul, add_zero, ← (eq_rimPoint hw₀.1).2 hw₀.2, hg₀]
    have hb1 : b 1 = M (1, 1) := by
      simp only [b, sub_self, zero_mul, one_mul, zero_add, ← (eq_rimPoint hw₁.1).2 hw₁.2, hg₁]
    have hre : w₀.re ≠ w₁.re := fun e => by
      have := hMi ⟨(by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1), right_mem_Icc.2 zero_le_one⟩
        ⟨(by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1), right_mem_Icc.2 zero_le_one⟩
        (hg₀.symm.trans ((congrArg g (((eq_rimPoint hw₀.1).2 hw₀.2).trans
          ((congrArg (rimPoint (-1)) e).trans ((eq_rimPoint hw₁.1).2 hw₁.2).symm))).trans hg₁))
      norm_num at this
    have hbE : b '' Icc 0 1 ⊆ E := image_subset_iff.2 fun t ht => hlow (lower_mem (hx t ht))
    obtain ⟨f, hf, hf1, hfn, hfs, hfg, hfb, -⟩ := Sutured.exists_isBigon_of_mapsTo hg
      (a := a) (b := b) (htopc.comp (by fun_prop) hp)
      (hg.continuousOn.comp ((continuous_rimPoint _).comp (by fun_prop)).continuousOn
        fun t ht => hLb (lower_mem (hx t ht)))
      (fun t ht t' ht' e => by
        have := congrArg Prod.fst (hMi ⟨hp t ht, right_mem_Icc.2 zero_le_one⟩
          ⟨hp t' ht', right_mem_Icc.2 zero_le_one⟩ e)
        linarith [show 2 * t - 1 = 2 * t' - 1 from this])
      (fun t ht t' ht' e => by
        have := congrArg Complex.re
          (hg.injOn (hLb (lower_mem (hx t ht))) (hLb (lower_mem (hx t' ht'))) e)
        simp only [rimPoint] at this
        exact mul_right_cancel₀ (sub_ne_zero.2 hre.symm) (by linarith))
      (by simp only [a]; norm_num [hb0]) (by simp only [a]; norm_num [hb1])
      (fun t ht hm => disjoint_left.1 hXE (hMX _ ⟨hp t (Ioo_subset_Icc_self ht),
        right_mem_Icc.2 zero_le_one⟩ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)) (hbE hm))
      (fun t ht => hall (hp t ht))
      fun t ht => mem_image_of_mem g (hLb (lower_mem (hx t ht)))
    have haT : a '' Icc 0 1 = (fun s => M (s, 1)) '' Icc (-1) 1 := by
      refine Subset.antisymm (image_subset_iff.2 fun t ht => ⟨_, hp t ht, rfl⟩) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        congrArg (fun x => M (x, 1)) (by ring)⟩
    have haE : ∀ x ∈ a '' Icc 0 1, x ∈ E → x = a 0 ∨ x = a 1 := by
      rintro _ ⟨t, ht, rfl⟩ hE
      rcases abs_eq (zero_le_one' ℝ) |>.1
        (hMXE _ ⟨hp t ht, right_mem_Icc.2 zero_le_one⟩ hE) with h | h
      · exact .inr (congrArg a (show t = 1 by linarith [show 2 * t - 1 = 1 from h]))
      · exact .inl (congrArg a (show t = 0 by linarith [show 2 * t - 1 = -1 from h]))
    refine ⟨f, hf.isDiscMap, fun w hw => ?_, fun w hw => ?_,
      fun w hw => hbE (hf.lower hw), hfg.trans subset_union_left, ?_⟩
    · obtain ⟨v, hv, e⟩ := hfb (mem_image_of_mem f hw)
      exact e ▸ hball hv
    · have hwa := hf.upper ⟨hw.1, hw.2.le⟩
      by_contra hwX
      obtain ⟨t, ht, htw⟩ := hwa
      have hwE : f w ∈ E := by
        rcases ht.1.eq_or_lt with rfl | h0
        · exact htw ▸ hME _ ⟨hp 0 ht, right_mem_Icc.2 zero_le_one⟩ (by norm_num)
        rcases ht.2.eq_or_lt with rfl | h1
        · exact htw ▸ hME _ ⟨hp 1 ht, right_mem_Icc.2 zero_le_one⟩ (by norm_num)
        exact absurd (htw ▸ hMX _ ⟨hp t ht, right_mem_Icc.2 zero_le_one⟩
          (abs_lt.2 ⟨by linarith, by linarith⟩)) hwX
      have hwb : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.1.le
      rcases haE _ ⟨t, ht, htw⟩ hwE with e | e
      · rw [← hf1] at e
        rw [hf.isDiscMap.injOn hwb (by simp) e] at hw
        simp at hw
      · rw [← hfn] at e
        rw [hf.isDiscMap.injOn hwb (by simp) e] at hw
        simp at hw
    · rw [htop, ← haT]
      refine Subset.antisymm (image_subset_iff.2 hf.upper) fun x hx => ?_
      obtain ⟨w, hw, rfl⟩ := hfs.ge (.inl hx)
      rw [mem_sphere_zero_iff_norm] at hw
      rcases le_or_gt 0 w.im with hi | hi
      · exact mem_image_of_mem f ⟨hw, hi⟩
      · rcases haE _ hx (hbE (hf.lower ⟨hw, hi.le⟩)) with e | e
        · exact ⟨1, ⟨norm_one, le_rfl⟩, hf1.trans e.symm⟩
        · exact ⟨-1, ⟨by simp, by simp⟩, hfn.trans e.symm⟩
  · -- otherwise the band meets the disc in its upper rim
    push Not at hin
    obtain ⟨hTc, hTi, hTm, hTu, hTl, hTb, hTt⟩ := toRect_spec
    have hout : ∀ q ∈ rect, |q.1| < 1 → 0 < q.2 → M q ∉ g '' closedBall 0 1 :=
      fun q hq h1 h2 hm => by
      have hsubr : Ioo (-1 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 ⊆ rect :=
        Set.prod_mono Ioo_subset_Icc_self Ioc_subset_Icc_self
      have h := hg.subset_image_ball_of_meets hX hball
        ((isPreconnected_Ioo.prod isPreconnected_Ioc).image M (hMc.mono hsubr))
        (image_subset_iff.2 fun p hp => hMX p (hsubr hp) (abs_lt.2 hp.1))
        (hband _ hsubr fun p hp => ⟨abs_lt.2 hp.1, hp.2.1⟩)
        ⟨M q, mem_image_of_mem M ⟨abs_lt.1 h1, h2, hq.2.2⟩, hm⟩
      exact hin 0 (by norm_num) (image_mono ball_subset_closedBall
        (h (mem_image_of_mem M ⟨by norm_num, one_pos, le_rfl⟩)))
    have hclB : closure (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = rect := by
      rw [closure_prod_eq, closure_Ioo (by norm_num), closure_Ioo (by norm_num), rect]
    -- near the lower rim the disc is on one side
    obtain ⟨τ, hτ⟩ := exists_sign (S := ball (0 : ℂ) 1)
      (T := ball 0 1 ∪ {w | ‖w‖ = 1 ∧ 0 < w.im}) (A := L) (f := σ ∘ g)
      (convex_ball _ _) subset_union_left
      (by
        rw [closure_ball _ one_ne_zero]
        exact union_subset ball_subset_closedBall fun w hw => mem_closedBall_zero_iff.2 hw.1.le)
      (by
        have : L = rimPoint (-1) '' Icc (-1) 1 := Subset.antisymm
          (fun w hw => ⟨w.re, (re_mem_of_norm_le hw.1.le).1, ((eq_rimPoint hw.1).2 hw.2).symm⟩)
          (image_subset_iff.2 fun s hs => lower_mem hs)
        exact this ▸ isPreconnected_Icc.image _ (continuous_rimPoint _).continuousOn)
      (by rwa [closure_ball _ one_ne_zero])
      (hσ.comp_continuousOn (hg.continuousOn.mono (union_subset ball_subset_closedBall
        fun w hw => mem_closedBall_zero_iff.2 hw.1.le)))
      (fun w hw => by
        have ht : Tendsto g (𝓝[closedBall 0 1] w) (𝓝 (g w)) := hg.continuousOn w (hLb hw)
        filter_upwards [(ht.mono_left (nhdsWithin_mono w (union_subset ball_subset_closedBall
          fun v hv => mem_closedBall_zero_iff.2 hv.1.le))).eventually (hσ0 _ (hlow hw)),
          self_mem_nhdsWithin] with v hv hvT
        exact hv (hvT.elim (fun h => hball h) fun h => hopen h))
    have hside : ∀ ε : ℝ, |ε| = 1 → ∀ v ∈ Ioc (0 : ℝ) 1, M (ε, v) ∉ g '' closedBall 0 1 := by
      intro ε hε v hv hm
      have hεI : ε ∈ Icc (-1 : ℝ) 1 := abs_le.1 hε.le
      have hrc : ∀ u ∈ Icc (0 : ℝ) 1, ((ε, u) : ℝ × ℝ) ∈ rect := fun u hu => ⟨hεI, hu⟩
      set T := {q ∈ rect | |q.1| < 1}
      obtain ⟨τ', hτ'⟩ := exists_sign (S := Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (T := T)
        (A := {ε} ×ˢ Icc (0 : ℝ) 1) (f := σ ∘ M) ((convex_Ioo _ _).prod (convex_Ioo _ _))
        (fun q hq => ⟨⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩, abs_lt.2 hq.1⟩)
        (fun q hq => hclB.ge hq.1) (isPreconnected_singleton.prod isPreconnected_Icc)
        (fun q hq => hclB.ge ⟨hq.1.symm ▸ hεI, hq.2⟩)
        (hσ.comp_continuousOn (hMc.mono fun q hq => hq.1))
        (fun q hq => by
          obtain ⟨q1, q2⟩ := q
          obtain ⟨rfl : q1 = ε, hq2⟩ := hq
          filter_upwards [((hMc _ (hrc q2 hq2)).mono (fun p hp => hp.1 : T ⊆ rect)).eventually
            (hσ0 _ (hME _ (hrc q2 hq2) hε)), self_mem_nhdsWithin] with p hp hpT
          exact hp (hMX p hpT.1 hpT.2))
      have h0 : ((ε, (0 : ℝ)) : ℝ × ℝ) ∈ rect := hrc 0 (left_mem_Icc.2 zero_le_one)
      -- at the corner both sides are that of the upper rim
      have hsgn : 0 < τ * τ' := by
        have hg' : Tendsto (fun s => rimPoint 1 s) (𝓝[Ioo (-1 : ℝ) 1] ε)
            (𝓝[ball 0 1 ∪ {w | ‖w‖ = 1 ∧ 0 < w.im}] rimPoint 1 ε) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuous_rimPoint 1).tendsto ε |>.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun s hs => .inr
              ⟨(upper_mem (Ioo_subset_Icc_self hs)).1, by
                simpa [rimPoint] using Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2] :
                  (0 : ℝ) < 1 - s ^ 2)⟩)
        have hM' : Tendsto (fun s => (s, (0 : ℝ))) (𝓝[Ioo (-1 : ℝ) 1] ε) (𝓝[T] (ε, 0)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_id.prodMk continuous_const).tendsto ε).mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun s hs =>
              ⟨⟨Ioo_subset_Icc_self hs, left_mem_Icc.2 zero_le_one⟩, abs_lt.2 hs⟩)
        have : (𝓝[Ioo (-1 : ℝ) 1] ε).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
          exact hεI
        obtain ⟨s, ⟨h1, h2⟩, hs⟩ := (((hg'.eventually (hτ _ (hend ε hε))).and
          (hM'.eventually (hτ' _ ⟨rfl, left_mem_Icc.2 zero_le_one⟩))).and
          self_mem_nhdsWithin).exists
        rw [comp_apply, hM0 s (Ioo_subset_Icc_self hs)] at h2
        simp only [comp_apply] at h1
        by_contra! hle
        nlinarith [mul_pos h1 h2, mul_self_nonneg (σ (g (rimPoint 1 s)))]
      have hvI : v ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hv
      set y := M (ε, v)
      have hyE : y ∈ E := hME _ (hrc v hvI) hε
      obtain ⟨w, hw, hgw⟩ := hgE y hm hyE
      have hyγ : y ∉ γ := fun h => by
        obtain ⟨s, hs, e⟩ := hγM y h
        exact hv.1.ne' (congrArg Prod.snd (hMi (hrc v hvI) ⟨hs, left_mem_Icc.2 zero_le_one⟩
          (e.trans (hM0 s hs).symm)))
      have hUc : IsCompact U := by
        rw [show U = sphere (0 : ℂ) 1 ∩ {w | 0 ≤ w.im} by ext w; simp [U]]
        exact (isCompact_sphere _ _).inter_right
          (isClosed_le continuous_const Complex.continuous_im)
      have hγc : IsClosed γ := (hUc.image_of_continuousOn (hg.continuousOn.mono hUb)).isClosed
      obtain ⟨W, hW, hWU, hWc⟩ := hloc y hyE γᶜ (hγc.isOpen_compl.mem_nhds hyγ) τ
      have : (𝓝[ball (0 : ℂ) 1] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_ball _ one_ne_zero]; exact hLb hw)
      obtain ⟨w', ⟨hw'W, hw'τ⟩, hw'b⟩ : ∃ w', (g w' ∈ W ∧ 0 < τ * σ (g w')) ∧ w' ∈ ball (0 : ℂ) 1 :=
        ((((hg.continuousOn w (hLb hw)).mono ball_subset_closedBall).eventually
          (hgw.symm ▸ hW : W ∈ 𝓝 (g w))).and
          ((hτ w hw).filter_mono (nhdsWithin_mono w subset_union_left))).and
          self_mem_nhdsWithin |>.exists
      have hsub := hg.subset_image_ball_of_meets hX hball hWc (fun x hx => hx.1.2)
        (disjoint_left.2 fun x hx hxs => by
          rw [hsph] at hxs
          rcases hxs with h | ⟨u, hu, rfl⟩
          · exact hWU hx.1.1 h
          · exact disjoint_left.1 hXE hx.1.2 (hlow hu))
        ⟨g w', ⟨⟨hw'W, hball hw'b⟩, hw'τ⟩, mem_image_of_mem g (ball_subset_closedBall hw'b)⟩
      have : (𝓝[T] ((ε, v) : ℝ × ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
        (closure_mono (fun q hq => show q ∈ T from
          ⟨⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩, abs_lt.2 hq.1⟩)
          (hclB.ge (hrc v hvI)))
      have hpos : ∀ᶠ q in 𝓝 ((ε, v) : ℝ × ℝ), 0 < q.2 :=
        continuous_snd.continuousAt.eventually (isOpen_Ioi.mem_nhds hv.1)
      obtain ⟨q, ⟨⟨hqW, hqτ⟩, hq0⟩, hqT⟩ :=
        ((((((hMc _ (hrc v hvI)).mono (fun p hp => hp.1 : T ⊆ rect)).eventually hW)).and
          (hτ' _ ⟨rfl, hvI⟩)).and (hpos.filter_mono nhdsWithin_le_nhds)).and
          self_mem_nhdsWithin |>.exists
      have hqτ' : 0 < τ * σ (M q) := by
        simp only [comp_apply] at hqτ
        by_contra! hle
        nlinarith [mul_pos hsgn hqτ, mul_self_nonneg τ']
      exact hout q hqT.1 hqT.2 hq0 (image_mono ball_subset_closedBall
        (hsub ⟨⟨hqW, hMX q hqT.1 hqT.2⟩, hqτ'⟩))
    -- the band as a disc, read from either end
    set q₀ : ℂ → N := M ∘ toRect
    set q₁ : ℂ → N := fun w => M ((toRect w).1, 1 - (toRect w).2)
    have hflip : MapsTo (fun p : ℝ × ℝ => (p.1, 1 - p.2)) rect rect := fun p hp =>
      ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩
    have hq₀ : IsDiscMap q₀ := ⟨hMc.comp hTc hTm, hMi.comp hTi hTm⟩
    have hq₁ : IsDiscMap q₁ := ⟨hMc.comp
      ((by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, 1 - p.2)).comp_continuousOn hTc)
      (hflip.comp hTm), fun w hw u hu e => hTi hw hu (by
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hMi (hflip (hTm hw)) (hflip (hTm hu)) e)
        exact Prod.ext e1 (sub_right_inj.1 e2))⟩
    have hq₀U : q₀ '' U = γ := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨w, hw, rfl⟩
        show M (toRect w) ∈ γ
        rw [hTu w hw.1 hw.2, hM0 _ (re_mem_of_norm_le hw.1.le).1]
        exact mem_image_of_mem g (upper_mem (re_mem_of_norm_le hw.1.le).1)
      · obtain ⟨s, hs, rfl⟩ := hγM x hx
        refine ⟨rimPoint 1 s, upper_mem hs, ?_⟩
        show M (toRect _) = _
        rw [hTu _ (upper_mem hs).1 (upper_mem hs).2]
        exact hM0 s hs
    have hq₁U : q₁ '' U = (fun s => M (s, 1)) '' Icc (-1) 1 := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨w.re, (re_mem_of_norm_le hw.1.le).1, by simp [q₁, hTu w hw.1 hw.2]⟩
      · rintro _ ⟨s, hs, rfl⟩
        refine ⟨rimPoint 1 s, upper_mem hs, ?_⟩
        simp only [q₁]
        rw [hTu _ (upper_mem hs).1 (upper_mem hs).2]
        simp [rimPoint]
    obtain ⟨h₁, hh₁, hcb, hs₁⟩ := hg.exists_union hq₀
      (by rw [hq₀U]; exact image_mono fun w hw => mem_sphere_zero_iff_norm.2 hw.1) (by
        rw [hq₀U]
        rintro _ ⟨hxg, w, hw, rfl⟩
        have hr := hTm hw
        rcases hr.2.1.eq_or_lt with h | h
        · show M (toRect w) ∈ γ
          rw [show toRect w = ((toRect w).1, 0) from Prod.ext rfl h.symm, hM0 _ hr.1]
          exact mem_image_of_mem g (upper_mem hr.1)
        · rcases (abs_le.2 hr.1).eq_or_lt with h1 | h1
          · exact absurd hxg (hside _ h1 _ ⟨h, hr.2.2⟩)
          · exact absurd hxg (hout _ hr h1 h))
    obtain ⟨f, hf, hfcb, hfs, hfU⟩ := hh₁.exists_reparam_upper hq₁ (by
      rw [hq₁U, hs₁]
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨w, hw1, hw0, hwt⟩ := hTt s hs
      exact .inr ⟨w, ⟨hw1, hw0⟩, congrArg M hwt⟩)
    have hfq : f '' U = q₁ '' U := hfU.image_eq
    have hEs : ∀ x ∈ f '' closedBall 0 1, x ∈ X ∨ x ∈ E ∧ x ∈ f '' sphere 0 1 := fun x hx => by
      rw [hfs, hs₁]
      rw [hfcb, hcb] at hx
      rcases hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
        · exact .inl (hball (mem_ball_zero_iff.2 h))
        rcases le_or_gt w.im 0 with hi | hi
        · refine .inr ⟨hlow ⟨h, hi⟩, ?_⟩
          by_cases hγ : g w ∈ q₀ '' U
          · rw [hq₀U] at hγ
            obtain ⟨s, hs, e⟩ := hγM _ hγ
            have hs1 : |s| = 1 := hMXE (s, 0) ⟨hs, left_mem_Icc.2 zero_le_one⟩
              (by rw [hM0 s hs, ← e]; exact hlow ⟨h, hi⟩)
            have hu := upper_mem hs
            refine .inr ⟨rimPoint 1 s, ⟨hu.1, (hend s hs1).2⟩, ?_⟩
            show M (toRect _) = _
            rw [hTu _ hu.1 hu.2, e]
            exact hM0 s hs
          · exact .inl ⟨mem_image_of_mem g (mem_sphere_zero_iff_norm.2 h), hγ⟩
        · exact .inl (hopen ⟨h, hi⟩)
      · rcases (abs_le.2 (hTm hw).1).eq_or_lt with h1 | h1
        · exact .inr ⟨hME _ (hTm hw) h1, .inr (mem_image_of_mem q₀ (hTb w hw (.inl h1)))⟩
        · exact .inl (hMX _ (hTm hw) h1)
    have hfUv : ∀ w ∈ U, f w = M (w.re, 1) := fun w hw => by
      rw [hfU hw]
      simp [q₁, hTu w hw.1 hw.2]
    refine ⟨f, hf, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, ?_, ?_⟩
    · refine (hEs _ (mem_image_of_mem f (ball_subset_closedBall hw))).resolve_right ?_
      rintro ⟨-, v, hv, e⟩
      rw [hf.injOn (sphere_subset_closedBall hv) (ball_subset_closedBall hw) e] at hv
      exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hv)
    · rw [hfUv w ⟨hw.1, hw.2.le⟩]
      refine hMX _ ⟨(re_mem_of_norm_le hw.1.le).1, right_mem_Icc.2 zero_le_one⟩ ?_
      exact (Complex.abs_re_lt_norm.2 hw.2.ne').trans_eq hw.1
    · rcases hw.2.lt_or_eq with hi | hi
      · have hws : f w ∈ h₁ '' sphere 0 1 :=
          hfs ▸ mem_image_of_mem f (mem_sphere_zero_iff_norm.2 hw.1)
        rw [hs₁] at hws
        rcases hws with ⟨hwg, hnγ⟩ | ⟨v, hv, e⟩
        · rw [hsph] at hwg
          rw [hq₀U] at hnγ
          exact (hwg.resolve_left hnγ).elim fun v hv => hv.2 ▸ hlow hv.1
        · rcases hTl v hv.1 hv.2 with h1 | h1
          · exact e ▸ hME _ (hTm (hLb hv)) h1
          · have : f w ∈ f '' U := by
              rw [hfq, hq₁U, ← e]
              exact ⟨_, (hTm (hLb hv)).1, congrArg M (Prod.ext rfl h1.symm)⟩
            obtain ⟨u, hu, e'⟩ := this
            rw [← hf.injOn (hUb hu) (hLb hw) e'] at hi
            exact absurd hi hu.2.not_gt
      · have hwU : w ∈ U := ⟨hw.1, hi.ge⟩
        rw [hfUv w hwU]
        refine hME _ ⟨(re_mem_of_norm_le hw.1.le).1, right_mem_Icc.2 zero_le_one⟩ ?_
        rw [Complex.abs_re_eq_norm.2 hi, hw.1]
    · rw [hfcb, hcb]
      refine union_subset_union_right _ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hMm (hTm hw), rfl⟩
    · rw [htop, hfq, hq₁U]

end IsDiscMap

end Canon
