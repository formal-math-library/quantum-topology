/-
The band about the corners of a cut.
-/
import Canon.KnotFloer.Proofs.Fibred.SlabFlows
import Canon.Lemmas.Links5.Proofs.SuturedCut.Picture

/-!
# The band about the corners of a cut

The corners of a piece that is cut open along a sheet are at a fixed value of the gauge.  Those that
carry sutures have a band about them, which is a product.

## Main results

* `Links5.SuturedCut.exists_cornerBand`
-/

open scoped Manifold ContDiff
open Set Function Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

/-- A parameter that runs from `4` to `1 / 4` and passes `1` in the middle. -/
theorem exists_parameter : ∃ v : Icc (-1 : ℝ) 1 → ℝ, Continuous v ∧ Injective v ∧
    v ⟨0, by norm_num⟩ = 1 ∧ range v = Icc (1 / 4) 4 := by
  have h : ∀ r : Icc (-1 : ℝ) 1, 0 < 5 + 3 * r.1 := fun r => by linarith [r.2.1]
  refine ⟨fun r => (5 - 3 * r.1) / (5 + 3 * r.1),
    .div (by fun_prop) (by fun_prop) fun r => (h r).ne', fun r r' e => ?_, by norm_num, ?_⟩
  · rw [div_eq_div_iff (h r).ne' (h r').ne'] at e
    exact Subtype.ext (by linarith)
  · refine (range_subset_iff.2 fun r => ?_).antisymm fun v hv => ?_
    · exact ⟨(le_div_iff₀ (h r)).2 (by linarith [r.2.2]),
        (div_le_iff₀ (h r)).2 (by linarith [r.2.1])⟩
    · have hv' : 0 < 3 * (1 + v) := by linarith [hv.1]
      refine ⟨⟨5 * (1 - v) / (3 * (1 + v)), (le_div_iff₀ hv').2 (by linarith [hv.2]),
        (div_le_iff₀ hv').2 (by linarith [hv.1])⟩, ?_⟩
      have : 1 + v ≠ 0 := by linarith [hv.1]
      field_simp
      ring

/-- A strictly increasing function takes the values up to `4 * m 0` before `κ`, at places that
depend continuously on them. -/
theorem exists_height {X : Type*} [TopologicalSpace X] {m : ℝ → ℝ} (hmc : Continuous m)
    (hm : StrictMono m) (hm₀ : 0 < m 0) {κ D : ℝ} (hκ₀ : 0 < κ) (hκ : 4 * m 0 < m κ) (hD : κ ≤ D)
    {v : X → ℝ} (hvc : Continuous v) (hv : ∀ r, 1 / 4 ≤ v r) :
    ∃ t : X → Ioo (-1 : ℝ) 1, Continuous t ∧ (∀ r, 0 ≤ (t r).1) ∧
      ∀ r, m (D * t r) = max (m 0) (m 0 / v r) := by
  have hv₀ : ∀ r, 0 < v r := fun r => by linarith [hv r]
  have hD₀ : 0 < D := hκ₀.trans_le hD
  have hex : ∀ r, ∃ t : Ioo (-1 : ℝ) 1, 0 ≤ t.1 ∧ m (D * t) = max (m 0) (m 0 / v r) := fun r => by
    have h1 : max (m 0) (m 0 / v r) < m κ := hκ.trans_le' <| max_le (by linarith) <|
      (div_le_iff₀ (hv₀ r)).2 (by nlinarith [hv r])
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc hκ₀.le hmc.continuousOn ⟨le_max_left _ _, h1.le⟩
    have h2 : 0 ≤ t / D := div_nonneg ht.1 hD₀.le
    refine ⟨⟨t / D, by linarith, (div_lt_one hD₀).2 ?_⟩, h2, by rw [← e, mul_div_cancel₀ _ hD₀.ne']⟩
    exact (hm.lt_iff_lt.1 (e.trans_lt h1)).trans_le hD
  choose t ht₀ ht using hex
  refine ⟨t, continuous_induced_rng.2 ?_, ht₀, ht⟩
  have h1 : Continuous fun r => D * t r := (hm.isEmbedding_of_ordConnected
    (isPreconnected_range hmc).ordConnected).continuous_iff.2 <| by
      simp only [comp_def, ht]
      exact continuous_const.max (continuous_const.div hvc fun r => (hv₀ r).ne')
  exact (h1.div_const D).congr fun r => mul_div_cancel_left₀ _ hD₀.ne'

/-- A change that keeps small values and does not make large ones small keeps the sides of small
levels. -/
theorem sides_iff {a b M δ : ℝ} (h : |a| < M → b = a) (h₁ : M ≤ a → M / 2 ≤ b)
    (h₂ : a ≤ -M → b ≤ -(M / 2)) (hδ : 0 < δ) (hM : δ < M / 2) :
    (δ ≤ b ↔ δ ≤ a) ∧ (b ≤ -δ ↔ a ≤ -δ) := by
  rcases lt_or_ge |a| M with ha | ha
  · rw [h ha]
    exact ⟨.rfl, .rfl⟩
  · rcases le_abs.1 ha with ha | ha
    · have := h₁ ha
      exact ⟨iff_of_true (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
    · have := h₂ (by linarith)
      exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩

/-- Such a change also keeps small levels. -/
theorem abs_eq_iff_of_sides {a b M δ : ℝ} (h : |a| < M → b = a) (h₁ : M ≤ a → M / 2 ≤ b)
    (h₂ : a ≤ -M → b ≤ -(M / 2)) (hM : δ < M / 2) : |b| = δ ↔ |a| = δ := by
  rcases lt_or_ge |a| M with ha | ha
  · rw [h ha]
  · have hb : M / 2 ≤ |b| := le_abs.2 <| (le_abs.1 ha).imp h₁ fun ha => by
      linarith [h₂ (by linarith)]
    exact iff_of_false (by linarith) (by linarith [abs_nonneg a])

/-- On the right half of the unit circle the gauge is a function of the imaginary part. -/
theorem normSq_sub_one_eq_iff {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) {G : ℝ} (hG : G < 2) :
    Complex.normSq (z - 1) = G ↔ z.im ^ 2 = G - G ^ 2 / 4 := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have h' : Complex.normSq (z - 1) = 2 * (1 - z.re) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    linarith
  rw [h']
  refine ⟨fun e => by nlinarith, fun e => ?_⟩
  have h1 : z.re ^ 2 = (1 - G / 2) ^ 2 := by nlinarith
  have h2 := (sq_eq_sq₀ hre.le (by linarith)).1 h1
  linarith

/-- The points of the band, with the gauge `ε / m 0 * v` for `v` between `1 / 4` and `4`. -/
theorem mem_cornerBand_iff {X : Type*} {h s u g : X → ℝ} {m : ℝ → ℝ} (hm : StrictMono m)
    (hm₀ : 0 < m 0) {ε δ : ℝ} (hε : 0 < ε) {x : X} (hx : 0 ≤ h x) :
    x ∈ cornerBand h s u g m ε δ ↔ (u x < 0 ∧ s x ≤ -δ ∨ 0 < u x ∧ δ ≤ s x) ∧
      ∃ v ∈ Icc (1 / 4 : ℝ) 4, g x = ε / m 0 * v ∧ m (h x) = max (m 0) (m 0 / v) := by
  have hmx : m 0 ≤ m (h x) := hm.monotone hx
  constructor
  · rintro ⟨⟨⟨-, h1⟩, h2⟩, h3, h4, h5⟩
    have hv : g x = ε / m 0 * (m 0 * g x / ε) := by field_simp
    refine ⟨h5, m 0 * g x / ε, ⟨?_, ?_⟩, hv, ?_⟩
    · rw [le_div_iff₀ hε]
      linarith
    · rw [div_le_iff₀ hε]
      linarith
    · have hg : 0 < g x := by
        by_contra hg
        nlinarith
      have e : m 0 / (m 0 * g x / ε) = ε / g x := by field_simp
      rw [e]
      rcases h2 with h2 | h2
      · rw [h2] at h1 ⊢
        exact (max_eq_left ((div_le_iff₀' hg).2 h1)).symm
      · rw [max_eq_right]
        · rw [← h2]
          field_simp
        · rw [← h2, mul_div_cancel_left₀ _ hg.ne']
          exact hmx
  · rintro ⟨h5, v, ⟨hv, hv'⟩, e, e'⟩
    have hv₀ : 0 < v := by linarith
    have h1 : ε / m 0 * v * (m 0 / v) = ε := by field_simp
    have h2 : 0 < ε / m 0 * v := by positivity
    refine ⟨⟨⟨hx, ?_⟩, ?_⟩, ?_, ?_, h5⟩
    · rw [e, e']
      exact h1.symm.le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) h2.le)
    · rcases le_total (m 0) (m 0 / v) with h3 | h3
      · right
        rw [e, e', max_eq_right h3, h1]
      · left
        rw [max_eq_left h3] at e'
        exact hm.injective e'
    · rw [e, show 4 * m 0 * (ε / m 0 * v) = 4 * v * ε by field_simp]
      nlinarith
    · rw [e, show m 0 * (ε / m 0 * v) = v * ε by field_simp]
      nlinarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- The sides of small levels of the suture function do not change along the window and the
collar. -/
theorem sign_collar_window_iff (K : CutCollar P φ) {δ : ℝ} (hδ : 0 < δ) (hM : δ < K.margin / 2)
    (l : P.rim φ) (s t : Ioo (-1 : ℝ) 1) :
    (δ ≤ P.sign (K.collar (K.window (l, s), t)) ↔ δ ≤ P.sign l.1) ∧
      (P.sign (K.collar (K.window (l, s), t)) ≤ -δ ↔ P.sign l.1 ≤ -δ) := by
  have h1 := sides_iff (K.sign_window_eq l s) (K.margin_le_sign_window l s) (K.sign_window_le l s)
    hδ hM
  have h2 := sides_iff (K.sign_collar_eq (K.window (l, s)) t) (K.margin_le_sign_collar _ t)
    (K.sign_collar_le _ t) hδ hM
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Small levels of the suture function do not change along the window and the collar. -/
theorem abs_sign_collar_window_eq_iff (K : CutCollar P φ) {δ : ℝ} (hM : δ < K.margin / 2)
    (l : P.rim φ) (s t : Ioo (-1 : ℝ) 1) :
    |P.sign (K.collar (K.window (l, s), t))| = δ ↔ |P.sign l.1| = δ :=
  (abs_eq_iff_of_sides (K.sign_collar_eq (K.window (l, s)) t) (K.margin_le_sign_collar _ t)
    (K.sign_collar_le _ t) hM).trans <| abs_eq_iff_of_sides (K.sign_window_eq l s)
      (K.margin_le_sign_window l s) (K.sign_window_le l s) hM

/-- A point of the edge near the rim, with a small value of the gauge, lies in the window. -/
theorem exists_window_of_gauge_lt (K : CutCollar P φ) {x : N} (hx : 0 ≤ P.height x)
    (hd : P.height x < K.depth) (hg : Piece.cutGauge φ x < K.width ^ 2 / 2) :
    ∃ l s, ∃ t : Ioo (-1 : ℝ) 1, 0 ≤ t.1 ∧ K.collar (K.window (l, s), t) = x := by
  obtain ⟨⟨y, t⟩, rfl⟩ := K.mem_range_collar x hx hd
  rw [K.height_collar] at hx
  have ht : 0 ≤ t.1 := nonneg_of_mul_nonneg_right hx K.depth_pos
  by_cases hy : y ∈ range K.window
  · obtain ⟨⟨l, s⟩, rfl⟩ := hy
    exact ⟨l, s, t, ht, rfl⟩
  · exact absurd (K.gauge_collar y t hy ht) (not_le.2 hg)

/-- The gauge of a point of the collar over the window. -/
theorem gauge_collar_window_eq_iff (hφ : P.IsSheet φ) (K : CutCollar P φ) {G : ℝ} (hG : G < 2)
    (l : P.rim φ) (s : Ioo (-1 : ℝ) 1) {t : Ioo (-1 : ℝ) 1} (ht : 0 ≤ t.1) :
    Piece.cutGauge φ (K.collar (K.window (l, s), t)) = G ↔
      (K.width * s) ^ 2 = G - G ^ 2 / 4 := by
  rw [Piece.cutGauge, K.apply_collar l s t ht, ← K.im_window l s]
  exact normSq_sub_one_eq_iff (hφ.norm_eq_one _ (K.window (l, s)).2.ge) (K.re_window_pos l s) hG

/-- The side on which a point over the window lies. -/
theorem side_collar_window_iff (K : CutCollar P φ) {δ : ℝ} (hδ : 0 < δ) (hM : δ < K.margin / 2)
    (l : P.rim φ) (s : Ioo (-1 : ℝ) 1) {t : Ioo (-1 : ℝ) 1} (ht : 0 ≤ t.1) :
    ((φ (K.collar (K.window (l, s), t))).im < 0 ∧ P.sign (K.collar (K.window (l, s), t)) ≤ -δ ∨
        0 < (φ (K.collar (K.window (l, s), t))).im ∧
          δ ≤ P.sign (K.collar (K.window (l, s), t))) ↔
      (s.1 < 0 ∧ P.sign l.1 ≤ -δ ∨ 0 < s.1 ∧ δ ≤ P.sign l.1) := by
  have h := sign_collar_window_iff K hδ hM l s t
  have h' : K.width * s < 0 ↔ s.1 < 0 :=
    ⟨fun h => neg_of_mul_neg_right h K.width_pos.le, mul_neg_of_pos_of_neg K.width_pos⟩
  rw [K.apply_collar l s t ht, K.im_window, h.1, h.2, mul_pos_iff_of_pos_left K.width_pos, h']

/-- The corners in the window. -/
theorem window_mem_corners_iff (hφ : P.IsSheet φ) (K : CutCollar P φ) {m : ℝ → ℝ} (hm₀ : 0 < m 0)
    {ε δ : ℝ} (hε : ε / m 0 < 2) (hδ : 0 < δ) (hM : δ < K.margin / 2) (l : P.rim φ)
    (s : Ioo (-1 : ℝ) 1) :
    (K.window (l, s)).1 ∈ corners P.height P.sign (fun x => (φ x).im) (Piece.cutGauge φ) m ε δ ↔
      (K.width * s) ^ 2 = ε / m 0 - (ε / m 0) ^ 2 / 4 ∧
        (s.1 < 0 ∧ P.sign l.1 ≤ -δ ∨ 0 < s.1 ∧ δ ≤ P.sign l.1) := by
  have h0 : (0 : ℝ) ≤ (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1).1 := le_rfl
  have h1 := side_collar_window_iff K hδ hM l s h0
  have h2 := gauge_collar_window_eq_iff hφ K hε l s h0
  rw [K.collar_zero] at h1 h2
  rw [← h1, ← h2, eq_div_iff hm₀.ne', mul_comm]
  exact ⟨fun h => h.2, fun h => ⟨(K.window (l, s)).2, h⟩⟩

/-- The corners lie in the window. -/
theorem exists_window_of_mem_corners (K : CutCollar P φ) {m : ℝ → ℝ} (hm₀ : 0 < m 0) {ε δ : ℝ}
    (hε : ε / m 0 < K.width ^ 2 / 2) {z : N}
    (hz : z ∈ corners P.height P.sign (fun x => (φ x).im) (Piece.cutGauge φ) m ε δ) :
    ∃ c, (K.window c).1 = z := by
  obtain ⟨l, s, t, ht, e⟩ := exists_window_of_gauge_lt K hz.1.ge (hz.1.trans_lt K.depth_pos)
    (((eq_div_iff_mul_eq hm₀.ne').2 ((mul_comm _ _).trans hz.2.1)).trans_lt hε)
  have ht0 : t = ⟨0, by norm_num⟩ := Subtype.ext <|
    (mul_eq_zero.1 ((K.height_collar _ _).symm.trans (e ▸ hz.1))).resolve_left K.depth_pos.ne'
  exact ⟨(l, s), by rw [← K.collar_zero, ← ht0, e]⟩

/-- **The band about the corners** is a product.  It meets a level of the suture function only over
corners at this level. -/
theorem exists_cornerBand [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (hφ : P.IsSheet φ) : ∃ κ > 0, ∀ m : ℝ → ℝ, Continuous m →
    StrictMono m → 0 < m 0 → 4 * m 0 < m κ → ∀ δ ∈ Ioo 0 κ, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∃ d : corners P.height P.sign (fun x => (φ x).im) (Piece.cutGauge φ) m ε δ ×
          Icc (-1 : ℝ) 1 → N,
        Continuous d ∧ Injective d ∧ (∀ z, d (z, ⟨0, by norm_num⟩) = z) ∧
        range d = cornerBand P.height P.sign (fun x => (φ x).im) (Piece.cutGauge φ) m ε δ ∧
        ∀ p, |P.sign (d p)| = δ → |P.sign p.1| = δ := by
  obtain ⟨K⟩ := hφ.nonempty_cutCollar
  have hw := K.width_pos
  refine ⟨min K.depth (K.margin / 2), lt_min K.depth_pos (half_pos K.margin_pos),
    fun m hmc hm hm₀ hκ δ hδ => ⟨m 0 * (K.width ^ 2 / 8), by positivity, fun ε hε => ?_⟩⟩
  have hM : δ < K.margin / 2 := hδ.2.trans_le (min_le_right _ _)
  -- the gauge of the corners
  set γ := ε / m 0
  have hγ : 0 < γ := div_pos hε.1 hm₀
  have hγ' : 4 * γ < K.width ^ 2 / 2 := by
    have : γ < K.width ^ 2 / 8 := (div_lt_iff₀' hm₀).2 hε.2
    linarith
  have hw1 : K.width ^ 2 < 1 := by nlinarith [K.width_lt_one]
  have hp : ∀ v ∈ Icc (1 / 4 : ℝ) 4, 0 < γ * v - (γ * v) ^ 2 / 4 ∧
      γ * v - (γ * v) ^ 2 / 4 < K.width ^ 2 ∧ γ * v < 2 := fun v hv => by
    have h1 : 0 < γ * v := mul_pos hγ (by linarith [hv.1])
    have h2 : γ * v ≤ 4 * γ := by nlinarith [hv.2]
    exact ⟨by nlinarith, by nlinarith, by linarith⟩
  have hp₁ := hp 1 (by norm_num)
  rw [mul_one] at hp₁
  -- coordinates of the corners
  have hcorner := window_mem_corners_iff hφ K hm₀ hp₁.2.2 hδ.1 hM
  choose c hc using fun z : corners P.height P.sign (fun x => (φ x).im) (Piece.cutGauge φ) m ε δ =>
    exists_window_of_mem_corners K hm₀ (by linarith) z.2
  have hcc : Continuous c := K.isOpenEmbedding_window.isInducing.continuous_iff.2 <|
    continuous_induced_rng.2 <| continuous_subtype_val.congr fun z => (hc z).symm
  have hc' := fun z => (hcorner (c z).1 (c z).2).1 (hc z ▸ z.2)
  -- the heights of the band
  obtain ⟨v, hvc, hvi, hv1, hvr⟩ := exists_parameter
  have hv : ∀ r, v r ∈ Icc (1 / 4 : ℝ) 4 := fun r => hvr ▸ mem_range_self r
  obtain ⟨t, htc, ht0, ht⟩ := exists_height hmc hm hm₀ (lt_min K.depth_pos (half_pos K.margin_pos))
    hκ (min_le_left _ _) hvc fun r => (hv r).1
  -- the imaginary part
  let q : Icc (-1 : ℝ) 1 → ℝ := fun r => √((γ * v r - (γ * v r) ^ 2 / 4) / (γ - γ ^ 2 / 4))
  have hq : ∀ r, 0 < q r := fun r => Real.sqrt_pos.2 (div_pos (hp _ (hv r)).1 hp₁.1)
  have hsq : ∀ r (s : ℝ), (K.width * s) ^ 2 = γ - γ ^ 2 / 4 ↔
      (K.width * (s * q r)) ^ 2 = γ * v r - (γ * v r) ^ 2 / 4 := fun r s => by
    have h1 : q r ^ 2 = (γ * v r - (γ * v r) ^ 2 / 4) / (γ - γ ^ 2 / 4) :=
      Real.sq_sqrt (div_pos (hp _ (hv r)).1 hp₁.1).le
    rw [← mul_assoc, mul_pow _ (q r), h1, mul_div_assoc', div_eq_iff hp₁.1.ne']
    exact ⟨fun h => by rw [h, mul_comm], fun h =>
      mul_right_cancel₀ (hp _ (hv r)).1.ne' (h.trans (mul_comm _ _))⟩
  have hlt : ∀ s : ℝ, (K.width * s) ^ 2 < K.width ^ 2 → s ∈ Ioo (-1 : ℝ) 1 := fun s h => by
    rw [mul_pow, mul_lt_iff_lt_one_right (by positivity), sq_lt_one_iff_abs_lt_one] at h
    exact abs_lt.1 h
  have hs : ∀ z r, ((c z).2 : ℝ) * q r ∈ Ioo (-1 : ℝ) 1 := fun z r =>
    hlt _ (((hsq r _).1 (hc' z).1).trans_lt (hp _ (hv r)).2.1)
  have hg : ∀ z r, Piece.cutGauge φ (K.collar (K.window ((c z).1, ⟨_, hs z r⟩), t r)) = γ * v r :=
    fun z r => (gauge_collar_window_eq_iff hφ K (hp _ (hv r)).2.2 _ _ (ht0 r)).2
      ((hsq r _).1 (hc' z).1)
  refine ⟨fun p => K.collar (K.window ((c p.1).1, ⟨_, hs p.1 p.2⟩), t p.2), ?_, ?_, ?_, ?_,
    fun p h => ?_⟩
  · have h1 : Continuous q := by fun_prop
    exact K.isOpenEmbedding_collar.continuous.comp <| .prodMk
      (K.isOpenEmbedding_window.continuous.comp <| .prodMk (hcc.comp continuous_fst).fst <|
        .subtype_mk ((continuous_subtype_val.comp (hcc.comp continuous_fst).snd).mul
          (h1.comp continuous_snd)) _) (htc.comp continuous_snd)
  · rintro ⟨z, r⟩ ⟨z', r'⟩ e
    obtain rfl : r = r' := hvi <| mul_left_cancel₀ hγ.ne' <|
      (hg z r).symm.trans ((congrArg _ e).trans (hg z' r'))
    have h2 := Prod.ext_iff.1 (K.isOpenEmbedding_window.injective
      (congrArg Prod.fst (K.isOpenEmbedding_collar.injective e)))
    have h3 : c z = c z' := Prod.ext h2.1 <| Subtype.ext <|
      mul_right_cancel₀ (hq r).ne' (congrArg Subtype.val h2.2)
    exact congrArg (·, r) <| Subtype.ext <|
      (hc z).symm.trans ((congrArg (fun c => (K.window c).1) h3).trans (hc z'))
  · intro z
    have h1 : t ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ := Subtype.ext <| by
      have h2 := ht ⟨0, by norm_num⟩
      rw [hv1, div_one, max_self] at h2
      exact (mul_eq_zero.1 (hm.injective h2)).resolve_left K.depth_pos.ne'
    have h2 : q ⟨0, by norm_num⟩ = 1 := by
      simp only [q, hv1, mul_one, div_self hp₁.1.ne', Real.sqrt_one]
    simp only [h1, h2, mul_one, K.collar_zero]
    exact hc z
  · ext x
    constructor
    · rintro ⟨⟨z, r⟩, rfl⟩
      have h1 : 0 ≤ P.height (K.collar (K.window ((c z).1, ⟨_, hs z r⟩), t r)) := by
        rw [K.height_collar]
        exact mul_nonneg K.depth_pos.le (ht0 r)
      refine (mem_cornerBand_iff hm hm₀ hε.1 h1).2
        ⟨?_, v r, hv r, hg z r, by rw [K.height_collar, ht]⟩
      refine (side_collar_window_iff K hδ.1 hM _ _ (ht0 r)).2 ((hc' z).2.imp ?_ ?_)
      · exact fun h => ⟨mul_neg_of_neg_of_pos h.1 (hq r), h.2⟩
      · exact fun h => ⟨mul_pos h.1 (hq r), h.2⟩
    · intro hx
      have h0 := hx.1.1.1
      obtain ⟨h1, w, hw, h2, h3⟩ := (mem_cornerBand_iff hm hm₀ hε.1 h0).1 hx
      obtain ⟨r, rfl⟩ := hvr.symm.subset hw
      rw [← ht r] at h3
      have h4 := hm.injective h3
      obtain ⟨l, s, t', ht', rfl⟩ := exists_window_of_gauge_lt K h0
        (h4.trans_lt ((mul_lt_iff_lt_one_right K.depth_pos).2 (t r).2.2))
        (h2.trans_lt (by nlinarith [hw.2]))
      have h5 := (gauge_collar_window_eq_iff hφ K (hp _ hw).2.2 l s ht').1 h2
      have h6 := (side_collar_window_iff K hδ.1 hM l s ht').1 h1
      have h7 : s.1 / q r * q r = s := div_mul_cancel₀ _ (hq r).ne'
      have h8 := (hsq r (s / q r)).2 (by rw [h7, h5])
      have h9 : (K.window (l, ⟨s / q r, hlt _ (h8.trans_lt hp₁.2.1)⟩)).1 ∈ corners P.height P.sign
          (fun x => (φ x).im) (Piece.cutGauge φ) m ε δ := (hcorner _ _).2
        ⟨h8, h6.imp (fun h => ⟨div_neg_of_neg_of_pos h.1 (hq r), h.2⟩)
          fun h => ⟨div_pos h.1 (hq r), h.2⟩⟩
      refine ⟨(⟨_, h9⟩, r), ?_⟩
      have h10 := K.isOpenEmbedding_window.injective (Subtype.ext (hc ⟨_, h9⟩))
      have h11 : t r = t' := Subtype.ext <| mul_left_cancel₀ K.depth_pos.ne' <|
        h4.symm.trans (K.height_collar _ _)
      simp only [h10, h7, h11]
  · rw [← hc p.1, ← K.collar_zero, abs_sign_collar_window_eq_iff K hM]
    exact (abs_sign_collar_window_eq_iff K hM _ _ _).1 h

end Links5.SuturedCut

end
