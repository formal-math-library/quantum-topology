/-
Minimality of flat structures without saddle connections and invariant leaves.
-/
import Canon.Lemmas.Surface.FlatCover.Saturated
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Minimality

Without horizontal saddle connections and invariant horizontal leaves every long horizontal
segment meets a translate of every open set of regular points, hence of every vertical segment of
a given length. As a consequence natural rectangles of a given height are not arbitrarily wide.

* `Surface.FlatCover.exists_meet`: long segments meet every invariant open set.
* `Surface.FlatCover.isMinimal_of_noSaddle`: the structure is minimal.
* `Surface.FlatCover.IsMinimal.exists_width_bound`: the width of natural rectangles.
-/

open Complex Filter Topology Set Metric

namespace Surface.FlatCover

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} [T2Space X]

/-- **Long segments are dense.** Every long horizontal segment meets a given invariant open set
which contains a regular point. -/
theorem exists_meet [PreconnectedSpace X] [ContinuousConstSMul G X] (hNS : D.NoSaddle)
    (hNIL : D.NoInvariantLeaf) {U : Set X} (hU : IsOpen U)
    (hUinv : ∀ γ : G, ∀ x ∈ U, γ • x ∈ U) {x₀ : X} (hx₀ : x₀ ∈ U)
    (hreg₀ : ∀ q, D.point q ≠ some x₀) :
    ∃ H > 0, ∀ g, D.IsHSeg g (Icc 0 H) → ∃ t ∈ Icc 0 H, g t ∈ U := by
  by_contra! hcon
  -- centres of long segments which avoid the set
  set A : ℕ → Set X := fun n => {x | ∃ g, D.IsHSeg g (Icc (-n : ℝ) n) ∧ g 0 = x ∧
    ∀ t ∈ Icc (-n : ℝ) n, g t ∉ U}
  set M := {x | (∀ q, D.point q ≠ some x) ∧ ∀ n, x ∈ closure (A n)}
  have hanti : ∀ n, A (n + 1) ⊆ A n := fun n x ⟨g, hg, h0, hU'⟩ => by
    have hsub : Icc (-n : ℝ) n ⊆ Icc (-(n + 1 : ℕ) : ℝ) (n + 1 : ℕ) :=
      Icc_subset_Icc (by push_cast; linarith) (by push_cast; linarith)
    exact ⟨g, hg.mono hsub, h0, fun t ht => hU' t (hsub ht)⟩
  have hAinv : ∀ n, ∀ γ : G, ∀ x ∈ A n, γ • x ∈ A n := fun n γ x ⟨g, hg, h0, hU'⟩ =>
    ⟨fun t => γ • g t, hg.smul γ, by rw [← h0], fun t ht h => hU' t ht (by
      simpa using hUinv γ⁻¹ _ h)⟩
  -- some regular point is a limit of centres of every length
  have hne : M.Nonempty := by
    set ρ := D.radius / 10
    have hρ : 0 < ρ := div_pos D.radius_pos (by norm_num)
    have hρ10 : 10 * ρ = D.radius := by simp only [ρ]; ring
    obtain ⟨K, hK, hKs⟩ := D.exists_compact (2 * ρ) (by linarith)
    set C : ℕ → Set X := fun n => K ∩ closure (A n ∩ {y | D.OutsideStars (2 * ρ) y})
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun n => inter_subset_inter_right _ (closure_mono (inter_subset_inter_left _ (hanti n))))
      (fun n => by
        obtain ⟨g, hg, hgU⟩ := hcon (2 * n + 10 * ρ) (by positivity)
        have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        obtain ⟨t, ht, ho⟩ := IsHSeg.exists_outsideStars (t₀ := n + 5 * ρ) hρ hρ10.le
          (hg.mono (Icc_subset_Icc (by linarith) (by linarith)))
        have hA : g t ∈ A n := ⟨fun u => g (u + t),
          hg.comp_add_const t fun u hu => ⟨by linarith [hu.1, ht.1], by linarith [hu.2, ht.2]⟩,
          by simp, fun u hu => hgU _ ⟨by linarith [hu.1, ht.1], by linarith [hu.2, ht.2]⟩⟩
        rcases hKs (g t) with ⟨γ, hγ⟩ | ⟨q, k, z, -, hz, hqz⟩
        · exact ⟨γ • g t, hγ, subset_closure ⟨hAinv n γ _ hA, ho.smul (by linarith) γ⟩⟩
        · exact absurd hqz (ho.2 q k z hz))
      (hK.inter_right isClosed_closure) fun n => hK.isClosed.inter isClosed_closure
    simp only [mem_iInter] at hx
    exact ⟨x, point_ne_of_mem_closure (by linarith : 0 < 2 * ρ)
      (closure_mono inter_subset_right (hx 0).2),
      fun n => closure_mono inter_subset_left (hx n).2⟩
  -- the limits form a saturated set
  have hsat : ∀ g s, D.IsHSeg g s → OrdConnected s →
      ∀ t ∈ s, ∀ t' ∈ s, g t ∈ M → g t' ∈ M := by
    intro g s hg hs t ht t' ht' hM
    refine ⟨hg.point_ne ht', fun n => mem_closure_iff_nhds.2 fun V hV => ?_⟩
    obtain ⟨d, hd, F, hF, hFg⟩ := IsHSeg.exists_strip (D := D) (g := g) (min_le_max (a := t) (b := t'))
      (hg.mono (hs.uIcc_subset ht ht'))
    set R := {z : ℂ | z.re ∈ Ioo (min t t' - d) (max t t' + d) ∧ |z.im| < d}
    have hR : IsOpen R := (isOpen_Ioo.preimage continuous_re).inter
      (isOpen_lt (f := fun z : ℂ => |z.im|) (g := fun _ => d) (by fun_prop) continuous_const)
    have htR : ∀ u ∈ Icc (min t t') (max t t'), (u : ℂ) ∈ R := fun u hu =>
      ⟨⟨by simp; linarith [hu.1], by simp; linarith [hu.2]⟩, by simpa using hd⟩
    have hct : Tendsto (fun w : ℂ => w + ((t' - t : ℝ) : ℂ)) (𝓝 (t : ℂ)) (𝓝 (t' : ℂ)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by push_cast; ring)
    have hFt' : ContinuousAt F t' :=
      hF.continuousOn.continuousAt (hR.mem_nhds (htR t' ⟨min_le_right _ _, le_max_right _ _⟩))
    have hnhds : ∀ᶠ w in 𝓝 (t : ℂ), w ∈ R ∧ w + ((t' - t : ℝ) : ℂ) ∈ R ∧
        F (w + ((t' - t : ℝ) : ℂ)) ∈ V :=
      (hR.eventually_mem (htR t ⟨min_le_left _ _, le_max_left _ _⟩)).and
        ((hct.eventually (hR.eventually_mem (htR t' ⟨min_le_right _ _, le_max_right _ _⟩))).and
          (hct.eventually (hFt'.preimage_mem_nhds
            (by rw [hFg t' ⟨min_le_right _ _, le_max_right _ _⟩]; exact hV))))
    have himage := image_mem_map (m := F) hnhds
    rw [D.map_nhds_eq hF hR (htR t ⟨min_le_left _ _, le_max_left _ _⟩),
      hFg t ⟨min_le_left _ _, le_max_left _ _⟩] at himage
    obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) + |t' - t|)
    obtain ⟨_, ⟨w, ⟨hwR, hwR', hwV⟩, rfl⟩, g', hg', hg'0, hg'U⟩ :=
      mem_closure_iff_nhds.1 (hM.2 N) _ himage
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hab := abs_le.1 (le_sub_iff_add_le'.2 hN)
    obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine hF hg' hwR (z := ((0 : ℝ) : ℂ))
      (mem_image_of_mem ofReal ⟨by linarith [hab.1, hab.2], by linarith [hab.1, hab.2]⟩)
      (by simp [hg'0])
    set c : ℝ := ((σ : ℤ) : ℝ) * (t' - t)
    have hσσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have hc : |c| ≤ N - n := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [c, abs_le] <;>
        constructor <;> linarith [hab.1, hab.2]
    rw [abs_le] at hc
    have hsub : uIcc 0 c ⊆ Icc (-N : ℝ) N := uIcc_subset_Icc
      ⟨by linarith [hab.1, hab.2], by linarith [hab.1, hab.2]⟩
      ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have heq := hσ (ofReal '' uIcc 0 c) (image_mono hsub)
      (isPreconnected_uIcc.image _ continuous_ofReal.continuousOn)
      (mem_image_of_mem _ left_mem_uIcc) (forall_mem_image.2 fun u hu => by
        have hu' : ((σ : ℤ) : ℝ) * u ∈ uIcc 0 (t' - t) := by
          rcases Int.units_eq_one_or σ with rfl | rfl
          · simpa [c] using hu
          · simp only [c, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
              one_mul] at hu ⊢
            rw [mem_uIcc] at hu ⊢
            rcases hu with h | h
            · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
            · exact Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩
        obtain ⟨⟨h1, h2⟩, h3⟩ := hwR
        obtain ⟨⟨h4, h5⟩, -⟩ := hwR'
        simp only [add_re, ofReal_re] at h4 h5
        rw [mem_uIcc] at hu'
        refine ⟨⟨?_, ?_⟩, by simpa using h3⟩ <;>
          simp <;> rcases hu' with h | h <;> linarith [h.1, h.2])
    have h1 := heq (mem_image_of_mem ofReal right_mem_uIcc)
    have hAc : ((σ : ℤ) : ℂ) * ((c : ℂ) - ((0 : ℝ) : ℂ)) + w = w + ((t' - t : ℝ) : ℂ) := by
      simp only [c, ofReal_zero, sub_zero, ofReal_mul, ofReal_intCast]
      linear_combination ((t' - t : ℝ) : ℂ) * sign_mul_self σ
    simp only [ofReal_re, hAc] at h1
    refine ⟨g' c, h1 ▸ hwV, fun u => g' (u + c), hg'.comp_add_const c fun u hu =>
      ⟨by linarith [hu.1, hc.1], by linarith [hu.2, hc.2]⟩, by simp, fun u hu =>
      hg'U _ ⟨by linarith [hu.1, hc.1], by linarith [hu.2, hc.2]⟩⟩
  have hx₀M := mem_of_saturated hNS hNIL (M := M) (fun x hx => hx.1)
    (fun x hx hxc => ⟨hx, fun n =>
      closure_minimal (fun y hy => hy.2 n) isClosed_closure hxc⟩)
    (fun γ x hx => ⟨point_ne_smul hx.1 γ, fun n =>
      map_mem_closure (continuous_const_smul γ) (hx.2 n) fun y hy => hAinv n γ y hy⟩)
    hsat hne hreg₀
  obtain ⟨y, hyU, g, -, hg0, hgU⟩ := mem_closure_iff.1 (hx₀M.2 0) U hU hx₀
  exact hgU 0 ⟨by simp, by simp⟩ (hg0 ▸ hyU)

/-- **Minimality.** Without horizontal saddle connections and invariant horizontal leaves every
long horizontal segment meets a translate of every vertical segment of a given length. -/
theorem isMinimal_of_noSaddle [PreconnectedSpace X] [ContinuousConstSMul G X]
    (hNS : D.NoSaddle) (hNIL : D.NoInvariantLeaf) : D.IsMinimal := by
  intro ε hε
  set ρ := min (ε / 20) (D.radius / 10)
  have hρ : 0 < ρ := lt_min (by linarith) (div_pos D.radius_pos (by norm_num))
  have hρε : ρ ≤ ε / 20 := min_le_left _ _
  have hρD : ρ ≤ D.radius / 10 := min_le_right _ _
  obtain ⟨T, e, r, hT, hcov⟩ := exists_finite_cover (D := D) (by linarith : 0 < 2 * ρ)
    (by linarith [D.radius_pos]) (by linarith : (0 : ℝ) < ε / 40)
  set V : X → Set X := fun p => (e p).source ∩ e p ⁻¹' ball (e p p) (r p)
  have hev : ∀ p ∈ T, ∀ᶠ H : ℝ in atTop, ∀ g, D.IsHSeg g (Icc 0 H) →
      ∃ t ∈ Icc 0 H, ∃ γ : G, ∃ y ∈ V p, g t = γ • y := by
    intro p hp
    obtain ⟨he, hps, hr, -, -⟩ := hT p hp
    obtain ⟨H₀, -, hH₀⟩ := exists_meet hNS hNIL (U := ⋃ γ : G, (fun x => γ • x) '' V p)
      (isOpen_iUnion fun γ => isOpenMap_smul γ _ ((e p).isOpen_inter_preimage isOpen_ball))
      (fun δ x hx => by
        obtain ⟨γ, y, hy, rfl⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨δ * γ, y, hy, mul_smul δ γ y⟩)
      (x₀ := p) (mem_iUnion.2 ⟨1, p, ⟨hps, mem_ball_self hr⟩, one_smul G p⟩)
      (point_ne_of_mem_source he hps)
    filter_upwards [eventually_ge_atTop H₀] with H hH g hg
    obtain ⟨t, ht, htU⟩ := hH₀ g (hg.mono (Icc_subset_Icc le_rfl hH))
    obtain ⟨γ, y, hy, hgy⟩ := mem_iUnion.1 htU
    exact ⟨t, ⟨ht.1, ht.2.trans hH⟩, γ, y, hy, hgy.symm⟩
  obtain ⟨H₀, hH₀, hH₀0⟩ :=
    (((eventually_all_finset T).2 hev).and (eventually_ge_atTop (0 : ℝ))).exists
  refine ⟨H₀ + ε, by linarith, fun g m hg hm => ?_⟩
  obtain ⟨t₁, ht₁, ho⟩ := IsVSeg.exists_outsideStars (t₀ := ε / 2) hρ (by linarith)
    (hm.mono (Icc_subset_Icc (by linarith) (by linarith)))
  obtain ⟨p, hp, γ₁, hs₁, hb₁⟩ := hcov _ ho
  obtain ⟨he, -, hr, hrε, hsub⟩ := hT p hp
  obtain ⟨s, hs, γ₂, y, ⟨hys, hyb⟩, hgy⟩ := hH₀ p hp (fun u => g (u + ε / 2))
    (hg.comp_add_const (ε / 2) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  set s₀ := s + ε / 2
  set b₁ := e p (γ₁ • m t₁)
  set b₂ := e p y
  rw [mem_preimage, mem_ball, dist_eq_norm] at hyb
  rw [mem_ball, dist_eq_norm] at hb₁
  have hb : ‖b₁ - b₂‖ < 2 * r p := by
    have := norm_sub_le_norm_sub_add_norm_sub b₁ (e p p) b₂
    rw [norm_sub_rev (e p p) b₂] at this
    linarith
  have hre := (abs_re_le_norm (b₁ - b₂)).trans_lt hb
  have him := (abs_im_le_norm (b₁ - b₂)).trans_lt hb
  rw [sub_re] at hre
  rw [sub_im] at him
  -- points near both centres are in the chart disc
  have hin : ∀ b : ℂ, ‖b - e p p‖ < r p → ∀ v : ℂ, ‖v‖ ≤ 2 * r p → v + b ∈ (e p).target :=
    fun b hb v hv => hsub (by
      rw [mem_ball, dist_eq_norm, add_sub_assoc]
      exact (norm_add_le _ _).trans_lt (by linarith))
  have hσn : ∀ (σ : ℤˣ) (z : ℂ), ‖((σ : ℤ) : ℂ) * z‖ = ‖z‖ := fun σ z => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hσr : ∀ σ : ℤˣ, ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := fun σ => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hσa : ∀ (σ : ℤˣ) (x : ℝ), |((σ : ℤ) : ℝ) * x| = |x| := fun σ x => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine (D.isNatural_symm he) (hg.smul γ₂⁻¹)
    ((e p).map_source hys) (z := (s₀ : ℂ))
    (mem_image_of_mem ofReal ⟨by simp only [s₀]; linarith, by simp only [s₀]; linarith⟩)
    (by
      show (e p).symm (e p y) = γ₂⁻¹ • g ((s₀ : ℂ)).re
      rw [(e p).left_inv hys, ofReal_re, show g s₀ = γ₂ • y from hgy, inv_smul_smul])
  obtain ⟨τ, hτ⟩ := exists_eqOn_comp_affine (D.isNatural_symm he) (hm.smul γ₁)
    ((e p).map_source hs₁) (z := (t₁ : ℂ) * I)
    (mem_image_of_mem (fun t : ℝ => (t : ℂ) * I) ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩)
    (by simp [(e p).left_inv hs₁])
  set u := s₀ + ((σ : ℤ) : ℝ) * (b₁.re - b₂.re)
  set v := t₁ + ((τ : ℤ) : ℝ) * (b₂.im - b₁.im)
  have hu : uIcc s₀ u ⊆ Icc (s₀ - 2 * r p) (s₀ + 2 * r p) := by
    refine uIcc_subset_Icc ⟨by linarith, by linarith⟩ ?_
    have := hσa σ (b₁.re - b₂.re)
    rw [← this, abs_lt] at hre
    exact ⟨by simp only [u]; linarith [hre.1], by simp only [u]; linarith [hre.2]⟩
  have hv : uIcc t₁ v ⊆ Icc (t₁ - 2 * r p) (t₁ + 2 * r p) := by
    refine uIcc_subset_Icc ⟨by linarith, by linarith⟩ ?_
    have := hσa τ (b₂.im - b₁.im)
    rw [abs_sub_comm, ← this, abs_lt] at him
    exact ⟨by simp only [v]; linarith [him.1], by simp only [v]; linarith [him.2]⟩
  have hu' : uIcc s₀ u ⊆ Icc 0 (H₀ + ε) := fun x hx => by
    obtain ⟨h1, h2⟩ := hu hx
    simp only [s₀] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hv' : uIcc t₁ v ⊆ Icc 0 ε := fun x hx => by
    obtain ⟨h1, h2⟩ := hv hx
    exact ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  have heq₂ := hσ (ofReal '' uIcc s₀ u) (image_mono hu')
    (isPreconnected_uIcc.image _ continuous_ofReal.continuousOn)
    (mem_image_of_mem _ left_mem_uIcc) (forall_mem_image.2 fun x hx => hin b₂ hyb _ (by
      rw [hσn, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      obtain ⟨h1, h2⟩ := hu hx
      exact ⟨by linarith, by linarith⟩))
  have heq₁ := hτ ((fun t : ℝ => (t : ℂ) * I) '' uIcc t₁ v) (image_mono hv')
    (isPreconnected_uIcc.image _ (by fun_prop)) (mem_image_of_mem _ left_mem_uIcc)
    (forall_mem_image.2 fun x hx => hin b₁ hb₁ _ (by
      rw [hσn, ← sub_mul, ← ofReal_sub, norm_mul, norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      obtain ⟨h1, h2⟩ := hv hx
      exact ⟨by linarith, by linarith⟩))
  have h2 := heq₂ (mem_image_of_mem ofReal right_mem_uIcc)
  have h1 := heq₁ (mem_image_of_mem (fun t : ℝ => (t : ℂ) * I) right_mem_uIcc)
  have hP : ((σ : ℤ) : ℂ) * ((u : ℂ) - s₀) + b₂ =
      ((τ : ℤ) : ℂ) * ((v : ℂ) * I - (t₁ : ℂ) * I) + b₁ := by
    apply Complex.ext
    · simp [u]
      linear_combination (b₁.re - b₂.re) * hσr σ
    · simp [v]
      linear_combination -(b₂.im - b₁.im) * hσr τ
  simp only [ofReal_re] at h2
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at h1
  refine ⟨γ₂ * γ₁, u, hu' right_mem_uIcc, v, hv' right_mem_uIcc, ?_⟩
  rw [mul_smul, ← inv_smul_eq_iff]
  exact h2.trans ((congrArg (e p).symm hP).trans h1.symm)

/-- **Rectangles are not wide.** In a minimal structure with a special point the natural
rectangles of a given height have bounded width. -/
theorem IsMinimal.exists_width_bound [Nonempty D.Special] (hD : D.IsMinimal) {ε : ℝ}
    (hε : 0 < ε) : ∃ W, ∀ (f : ℂ → X) (w c : ℝ), |c| = ε →
      IsNatural D.charts f {z | z.re ∈ uIcc 0 w ∧ z.im ∈ uIcc 0 c} → |w| < W := by
  obtain ⟨q⟩ := ‹Nonempty D.Special›
  set s := min (ε / 2) D.radius
  have hs : 0 < s := lt_min (half_pos hε) D.radius_pos
  have hsr : s ≤ D.radius := min_le_right _ _
  -- a short vertical segment near a special point
  have hm : D.IsVSeg (fun t => D.quarter q 0 (((t + s / 4 : ℝ) : ℂ) * I)) (Icc 0 (s / 4)) := by
    have := isVSeg_comp (D.quarter_natural q 0) 1 (((s / 4 : ℝ) : ℂ) * I) (s := Icc 0 (s / 4))
      fun t ht => ⟨((t + s / 4 : ℝ) : ℂ) * I, ofReal_mul_I_mem_quarterDisc (by linarith [ht.1])
        (by linarith [ht.2]), by simp [add_mul]⟩
    simpa [add_mul] using this
  obtain ⟨H, hH, hHm⟩ := hD (s / 4) (by linarith)
  refine ⟨H + ε, fun f w c hc hf => ?_⟩
  by_contra! hw
  set σ : ℝ := if 0 ≤ w then ε / 2 else w + ε / 2
  have hσ : ∀ t ∈ Icc 0 H, Icc (t + σ - ε / 2) (t + σ + ε / 2) ⊆ uIcc 0 w := fun t ht x hx => by
    rw [mem_uIcc]
    simp only [σ] at hx
    split_ifs at hx with h
    · rw [abs_of_nonneg h] at hw
      exact Or.inl ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
    · rw [not_le] at h
      rw [abs_of_neg h] at hw
      exact Or.inr ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
  have hball : ∀ t ∈ Icc 0 H, ball ((t : ℂ) + ((σ : ℂ) + ((c / 2 : ℝ) : ℂ) * I)) (ε / 2) ⊆
      {z | z.re ∈ uIcc 0 w ∧ z.im ∈ uIcc 0 c} := fun t ht z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := abs_lt.1 ((abs_re_le_norm _).trans_lt hz)
    have h2 := abs_lt.1 ((abs_im_le_norm _).trans_lt hz)
    simp at h1 h2
    refine ⟨hσ t ht ⟨by linarith, by linarith⟩, ?_⟩
    rw [mem_uIcc]
    rcases abs_choice c with h | h <;> rw [hc] at h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hg : D.IsHSeg (fun t : ℝ => f ((t : ℂ) + ((σ : ℂ) + ((c / 2 : ℝ) : ℂ) * I))) (Icc 0 H) := by
    simpa using isHSeg_comp hf 1 ((σ : ℂ) + ((c / 2 : ℝ) : ℂ) * I) (s := Icc 0 H) fun t ht => by
      simpa using hball t ht (mem_ball_self (half_pos hε))
  obtain ⟨γ, u, hu, t, ht, he⟩ := hHm _ _ hg hm
  have hout := (outsideStars_of_isNatural (hf.mono (hball u hu)) (half_pos hε) (min_le_left _ _)
    hsr).smul hsr γ⁻¹
  rw [he, inv_smul_smul] at hout
  exact hout.2 q 0 _ (ofReal_mul_I_mem_quarterDisc (by linarith [ht.1]) (by linarith [ht.2])) rfl

end Surface.FlatCover
