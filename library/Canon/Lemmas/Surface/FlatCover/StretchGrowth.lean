/-
A stretch map lengthens the words of deck transformations at most by its factor.
-/
import Canon.Lemmas.Surface.FlatCover.RegularPart
import Canon.Lemmas.Surface.FlatCover.StepSet
import Canon.Lemmas.Surface.FlatCover.Stretched

/-!
# Word growth of deck transformations under a stretch map

Two regular points are joined by horizontal and vertical segments.  The image of a segment under
the `n`-th iterate of a stretch map by `c > 1` is at most `c ^ n` times as long, so it is cut into
that many short ones up to a factor, and a short one changes the translation into a fixed region
by a member of a finite set.  So the iterated deck transformations are conjugate to words of
length at most a multiple of `c ^ n` in that set.

* `Surface.FlatCover.exists_word_bound`: the bound.
-/

open Complex Filter Topology Set Metric

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [T2Space X]
  [ContinuousConstSMul G X] {D : FlatCover G X}

omit [T2Space X] [ContinuousConstSMul G X] in
/-- The translations bringing the ends of a long segment into the region differ by a word as
long as the number of short pieces. -/
theorem exists_word_of_segment {U : Set X} {F : Set G} {η : ℝ} (hη : 0 < η)
    (hcover : ∀ x, (∀ q, D.point q ≠ some x) → ∃ α : G, α • x ∈ U)
    {E : FlatCover G X} (hreg : ∀ g a t, t ∈ Icc 0 a → E.IsHSeg g (Icc 0 a) →
      ∀ q, D.point q ≠ some (g t))
    (hstep : ∀ (g : ℝ → X) (a : ℝ), 0 ≤ a → a ≤ η → E.IsHSeg g (Icc 0 a) →
      ∀ α β : G, α • g 0 ∈ U → β • g a ∈ U → α * β⁻¹ ∈ F)
    {h : ℝ → X} {L : ℝ} (hL : 0 ≤ L) (hh : E.IsHSeg h (Icc 0 L)) {α β : G} (hα : α • h 0 ∈ U)
    (hβ : β • h L ∈ U) :
    ∃ l : List G, (l.length : ℝ) ≤ L / η + 3 ∧ (∀ s ∈ l, s ∈ F) ∧ l.prod = α * β⁻¹ := by
  set N : ℕ := ⌈L / η⌉₊ + 1
  have hN : 0 < (N : ℝ) := by positivity
  have hLN : L / η ≤ N := (Nat.le_ceil _).trans (by simp [N])
  set d : ℝ := L / N
  have hd0 : 0 ≤ d := div_nonneg hL hN.le
  have hdη : d ≤ η := (div_le_iff₀ hN).2 (by rw [div_le_iff₀ hη] at hLN; linarith)
  have hmem : ∀ k : ℕ, k ≤ N → ∀ u ∈ Icc 0 d, u + k * d ≤ L + d := fun k hk u hu => by
    have : (k : ℝ) * d ≤ N * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd0
    rw [show (N : ℝ) * d = L by simp [d]; field_simp] at this
    linarith [hu.2]
  have key : ∀ k : ℕ, k ≤ N → ∀ β : G, β • h (k * d) ∈ U →
      ∃ l : List G, l.length ≤ k + 1 ∧ (∀ s ∈ l, s ∈ F) ∧ l.prod = α * β⁻¹ := by
    intro k
    induction k with
    | zero =>
      intro _ β hβ
      refine ⟨[α * β⁻¹], le_rfl, fun s hs => ?_, by simp⟩
      rw [List.mem_singleton.1 hs]
      exact hstep h 0 le_rfl hη.le (hh.mono (Icc_subset_Icc le_rfl hL)) α β hα (by simpa using hβ)
    | succ k ih =>
      intro hk β hβ
      have hk' : (k : ℝ) * d + d ≤ L := by
        have : ((k + 1 : ℕ) : ℝ) * d ≤ N * d :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd0
        rw [show (N : ℝ) * d = L by simp [d]; field_simp] at this
        push_cast at this
        linarith
      have hkd : (k : ℝ) * d ∈ Icc 0 L := ⟨by positivity, by linarith⟩
      obtain ⟨γ, hγ⟩ := hcover _ (hreg h L _ hkd hh)
      obtain ⟨l, hl, hlF, hlp⟩ := ih (by omega) γ hγ
      have hseg : E.IsHSeg (fun u => h (u + k * d)) (Icc 0 d) :=
        hh.comp_add_const _ fun u hu => ⟨by linarith [hu.1, hkd.1], by linarith [hu.2]⟩
      have hγβ := hstep _ d hd0 hdη hseg γ β (by simpa using hγ)
        (by convert hβ using 3; push_cast; ring)
      refine ⟨l ++ [γ * β⁻¹], by simp; omega, fun s hs => ?_, by simp [hlp, mul_assoc]⟩
      rcases List.mem_append.1 hs with hs | hs
      exacts [hlF s hs, (List.mem_singleton.1 hs) ▸ hγβ]
  obtain ⟨l, hl, hlF, hlp⟩ := key N le_rfl β (by rwa [show (N : ℝ) * d = L by simp [d]; field_simp])
  refine ⟨l, ?_, hlF, hlp⟩
  calc (l.length : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast hl
    _ ≤ L / η + 3 := by
      have := Nat.ceil_lt_add_one (div_nonneg hL hη.le)
      push_cast [N]
      linarith

/-- **Word growth.** Under a stretch map by `c > 1` the iterated deck transformations are, up to
conjugation, words of length at most a multiple of `c ^ n` in a fixed finite set. -/
theorem exists_word_bound [PreconnectedSpace X] [Nonempty X] {Φ : X ≃ₜ X} {θ : MulAut G} {c : ℝ}
    (hΦ : D.IsStretch Φ θ c) (hc : 1 < c) :
    ∃ T : Finset G, ∀ a : G, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ (β : G) (l : List G),
      (l.length : ℝ) ≤ C * c ^ n ∧ (∀ s ∈ l, s ∈ T) ∧ l.prod = β * (θ ^ n) a * β⁻¹ := by
  obtain ⟨U, F, η, hF, hη, hcover, hstep⟩ := D.exists_stepSet
  let W : X → X → Prop := fun x y => ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (α β : G),
    α • (Φ ^ n) x ∈ U → β • (Φ ^ n) y ∈ U →
      ∃ l : List G, (l.length : ℝ) ≤ C * c ^ n ∧ (∀ s ∈ l, s ∈ F) ∧ l.prod = α * β⁻¹
  have hreg : ∀ x, (∀ q, D.point q ≠ some x) → ∀ (n : ℕ) q, D.point q ≠ some ((Φ ^ n) x) := by
    intro x hx n q
    obtain ⟨e, he, hxe⟩ := D.exists_chart x hx
    have hseg : D.IsHSeg (fun u => e.symm (((1 : ℤˣ) : ℤ) * (u : ℂ) + e x)) (Icc 0 0) :=
      isHSeg_comp (D.isNatural_symm he) 1 (e x) fun u hu => by
        obtain rfl : u = 0 := le_antisymm hu.2 hu.1
        simpa using e.map_source hxe
    have h := (hseg.stretch (hΦ.pow n)).point_ne (t := c ^ n * 0)
      (mem_image_of_mem _ ⟨le_rfl, le_rfl⟩) q
    simpa [e.left_inv hxe] using h
  have hone : ∀ n : ℕ, (1 : ℝ) ≤ c ^ n := fun n => one_le_pow₀ hc.le
  -- a segment of either foliation
  have hsegW : ∀ (E : FlatCover G X) (k : ℝ), 0 ≤ k → k ≤ c →
      (∀ n : ℕ, E.IsStretch (Φ ^ n) (θ ^ n : MulAut G) (k ^ n)) →
      (∀ g a t, t ∈ Icc (0 : ℝ) a → E.IsHSeg g (Icc 0 a) → ∀ q, D.point q ≠ some (g t)) →
      (∀ (g : ℝ → X) (a : ℝ), 0 ≤ a → a ≤ η → E.IsHSeg g (Icc 0 a) →
        ∀ α β : G, α • g 0 ∈ U → β • g a ∈ U → α * β⁻¹ ∈ F) →
      0 < k → ∀ g a, 0 ≤ a → E.IsHSeg g (Icc 0 a) → W (g 0) (g a) := by
    intro E k hk hkc hpow hEreg hEstep hk0 g a ha hg
    refine ⟨a / η + 3, by positivity, fun n α β hα hβ => ?_⟩
    have hkn : 0 < k ^ n := pow_pos hk0 n
    have hh := hg.stretch (hpow n)
    rw [Set.image_mul_left_Icc' hkn, mul_zero] at hh
    obtain ⟨l, hl, hlF, hlp⟩ := exists_word_of_segment hη hcover hEreg hEstep (α := α) (β := β)
      (mul_nonneg hkn.le ha) hh (by simpa using hα)
      (by simpa [mul_div_cancel_left₀ a hkn.ne'] using hβ)
    refine ⟨l, hl.trans ?_, hlF, hlp⟩
    have h1 : k ^ n * a / η ≤ a / η * c ^ n := by
      rw [div_mul_eq_mul_div, mul_comm a]
      gcongr
    nlinarith [hone n]
  have hH : ∀ g a, 0 ≤ a → D.IsHSeg g (Icc 0 a) → W (g 0) (g a) :=
    hsegW D c (by linarith) le_rfl (fun n => hΦ.pow n) (fun g a t ht hg => hg.point_ne ht)
      (fun g a ha haη hg => hstep g a ha haη (.inl hg)) (by linarith)
  have hV : ∀ g a, 0 ≤ a → D.rotate.IsHSeg g (Icc 0 a) → W (g 0) (g a) :=
    hsegW D.rotate c⁻¹ (by positivity) ((inv_le_one_of_one_le₀ hc.le).trans hc.le)
      (fun n => by rw [inv_pow]; exact (hΦ.pow n).rotate)
      (fun g a t ht hg q => IsHSeg.point_ne (D := D.rotate) hg ht q)
      (fun g a ha haη hg => hstep g a ha haη (.inr hg)) (by positivity)
  have htrans : ∀ x y z, (∀ q, D.point q ≠ some y) → W x y → W y z → W x z := by
    rintro x y z hy ⟨C, hC0, hC⟩ ⟨C', hC0', hC'⟩
    refine ⟨C + C', add_nonneg hC0 hC0', fun n α β hα hβ => ?_⟩
    obtain ⟨γ, hγ⟩ := hcover _ (hreg y hy n)
    obtain ⟨l, hl, hlF, hlp⟩ := hC n α γ hα hγ
    obtain ⟨l', hl', hlF', hlp'⟩ := hC' n γ β hγ hβ
    refine ⟨l ++ l', ?_, fun s hs => ?_, by rw [List.prod_append, hlp, hlp']; group⟩
    · push_cast [List.length_append]
      linarith [add_mul C C' (c ^ n)]
    · rcases List.mem_append.1 hs with hs | hs
      exacts [hlF s hs, hlF' s hs]
  -- horizontal moves in a chart disc
  have hmove : ∀ (E : FlatCover G X), (∀ g a, 0 ≤ a → E.IsHSeg g (Icc 0 a) → W (g 0) (g a)) →
      ∀ e ∈ E.charts, ∀ (o : ℂ) (r : ℝ), ball o r ⊆ e.target →
        ∀ z ∈ ball o r, ∀ w ∈ ball o r, z.im = w.im → W (e.symm z) (e.symm w) := by
    intro E hE e he o r hr z hz w hw him
    obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, ((σ : ℤ) : ℝ) * |w.re - z.re| = w.re - z.re := by
      rcases le_total 0 (w.re - z.re) with h | h
      · exact ⟨1, by simp [abs_of_nonneg h]⟩
      · exact ⟨-1, by simp [abs_of_nonpos h]⟩
    have hwz : ((σ : ℤ) : ℂ) * (|w.re - z.re| : ℝ) + z = w := by
      refine Complex.ext ?_ ?_
      · simp
        linarith
      · simp [him]
    have hseg : E.IsHSeg (fun u => e.symm (((σ : ℤ) : ℂ) * u + z)) (Icc 0 |w.re - z.re|) := by
      refine isHSeg_comp (E.isNatural_symm he) σ z fun u hu => hr ?_
      rcases (abs_nonneg (w.re - z.re)).eq_or_lt with h0 | h0
      · obtain rfl : u = 0 := le_antisymm (hu.2.trans h0.symm.le) hu.1
        simpa using hz
      · refine (convex_ball o r).segment_subset hz hw ⟨1 - u / |w.re - z.re|,
          u / |w.re - z.re|, by rw [sub_nonneg, div_le_one h0]; exact hu.2,
          div_nonneg hu.1 h0.le, by ring, ?_⟩
        simp only [Complex.real_smul]
        generalize |w.re - z.re| = d at hwz h0 ⊢
        have h0' : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
        subst hwz
        push_cast
        field_simp
        ring
    simpa [hwz] using hE _ _ (abs_nonneg _) hseg
  -- any two points near one regular point
  have hball : ∀ x, (∀ q, D.point q ≠ some x) → ∀ᶠ y in 𝓝 x, W x y ∧ W y x := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := D.exists_chart x hx
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hxe))
    filter_upwards [e.open_source.mem_nhds hxe,
      (e.continuousAt hxe).preimage_mem_nhds (ball_mem_nhds _ hε)] with y hy (hyb : e y ∈ ball _ ε)
    set o := e x
    set v : ℂ := ⟨(e y).re, o.im⟩
    have hvb : v ∈ ball o ε := by
      have hv : v - o = (((e y - o).re : ℝ) : ℂ) := Complex.ext (by simp [v]) (by simp [v])
      rw [mem_ball_iff_norm] at hyb ⊢
      rw [hv, norm_real, Real.norm_eq_abs]
      exact (abs_re_le_norm _).trans_lt hyb
    have hh := hmove D hH e he o ε hεt
    have hoe : e.symm o = x := e.left_inv hxe
    have hvreg : ∀ q, D.point q ≠ some (e.symm v) :=
      point_ne_of_mem_source he (e.map_target (hεt hvb))
    -- vertical moves are horizontal ones in the turned chart
    have hrot : ∀ z ∈ ball o ε, ∀ w ∈ ball o ε, z.re = w.re → W (e.symm z) (e.symm w) := by
      intro z hz w hw hre
      have hback : ∀ p : ℂ, (turnChart e).symm (I * p) = e.symm p := fun p => by
        show e.symm ((Homeomorph.mulLeft₀ I I_ne_zero).symm (I * p)) = e.symm p
        congr 1
        exact (Homeomorph.mulLeft₀ I I_ne_zero).symm_apply_apply p
      have hsub : ball (I * o) ε ⊆ (turnChart e).target := fun p hp => by
        show (Homeomorph.mulLeft₀ I I_ne_zero).symm p ∈ e.target
        refine hεt ?_
        have : (Homeomorph.mulLeft₀ I I_ne_zero).symm p = I⁻¹ * p := rfl
        rw [this, mem_ball_iff_norm, show I⁻¹ * p - o = I⁻¹ * (p - I * o) by
          rw [mul_sub, inv_mul_cancel_left₀ I_ne_zero], norm_mul, norm_inv, norm_I, inv_one,
          one_mul]
        exact mem_ball_iff_norm.1 hp
      have hin : ∀ p ∈ ball o ε, I * p ∈ ball (I * o) ε := fun p hp => by
        rw [mem_ball_iff_norm, ← mul_sub, norm_mul, norm_I, one_mul]
        exact mem_ball_iff_norm.1 hp
      have := hmove D.rotate hV (turnChart e) (mem_image_of_mem _ he) _ ε hsub (I * z) (hin z hz)
        (I * w) (hin w hw) (by simp [hre])
      rwa [hback, hback] at this
    have h1 := hh o (mem_ball_self hε) v hvb rfl
    have h2 := hrot v hvb (e y) hyb rfl
    have h1' := hh v hvb o (mem_ball_self hε) rfl
    have h2' := hrot (e y) hyb v hvb rfl
    rw [hoe] at h1 h1'
    rw [e.left_inv hy] at h2 h2'
    exact ⟨htrans _ _ _ hvreg h1 h2, htrans _ _ _ hvreg h2' h1'⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : X, ∀ q, D.point q ≠ some y₀ := by
    rcases isEmpty_or_nonempty D.Special with h | ⟨⟨q⟩⟩
    · exact ⟨Classical.arbitrary X, fun q => (h.false q).elim⟩
    · have := D.radius_pos
      exact ⟨_, (outsideStars_quarter (D := D) q 0 (z := ((D.radius / 2 : ℝ) : ℂ))
        ⟨by simp; linarith, by simp, ofReal_ne_zero.2 (by linarith), by
          rw [norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
        (s := 0) (norm_nonneg _)).1⟩
  set A : Set X := {x | (∀ q, D.point q ≠ some x) ∧ W y₀ x}
  have hreg_open : ∀ x, (∀ q, D.point q ≠ some x) →
      ∀ᶠ y in 𝓝 x, ∀ q, D.point q ≠ some y := fun x hx => by
    obtain ⟨e, he, hxe⟩ := D.exists_chart x hx
    exact eventually_of_mem (e.open_source.mem_nhds hxe) fun y hy => point_ne_of_mem_source he hy
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxW⟩
    filter_upwards [hball x hx, hreg_open x hx] with y hy hyr
    exact ⟨hyr, htrans _ _ _ hx hxW hy.1⟩
  have hy₀A : y₀ ∈ A := ⟨hy₀, (hball y₀ hy₀).self_of_nhds.1⟩
  have hall : ∀ x, (∀ q, D.point q ≠ some x) → W y₀ x := fun x hx =>
    (mem_of_isClosed_in_regular isPreconnected_univ isOpen_univ hAo ⟨y₀, trivial, hy₀A⟩
      (fun y _ hy hyc => by
        obtain ⟨z, hz, hzA⟩ := mem_closure_iff_nhds.1 hyc _ (hball y hy)
        exact ⟨hy, htrans _ _ _ hzA.1 hzA.2 hz.2⟩) (mem_univ x) hx).2
  refine ⟨hF.toFinset, fun a => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hall (a • y₀) (point_ne_smul hy₀ a)
  refine ⟨C, hC0, fun n => ?_⟩
  obtain ⟨α, hα⟩ := hcover _ (hreg y₀ hy₀ n)
  obtain ⟨l, hl, hlF, hlp⟩ := hC n α (α * ((θ ^ n) a)⁻¹) hα (by
    rw [(hΦ.pow n).1, ← mul_smul, inv_mul_cancel_right]
    exact hα)
  exact ⟨α, l, hl, fun s hs => hF.mem_toFinset.2 (hlF s hs), by rw [hlp]; group⟩

end Surface.FlatCover
