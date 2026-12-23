/-
Places for small handles at the zeros of a field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledPlace

/-!
# Places for small handles exist

A handle can be put in the place of a zero of a field of the plug if it is small.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsFront.exists_lineTime`: the times of the lines on both
  sides of the page at which the pages end.
* `SeibergWitten.HeegaardPlug.PlugField.IsFront.eventually_exists_isHandlePlace`: the place.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin thin' : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {F' : PlugField o ι a b c thin' T L} {C : Set S}
  {w d δ R₀ : ℝ} {P : ℂ → S}

/-- **The times of the lines** on both sides of the front. -/
theorem PlugField.IsFront.exists_lineTime {A : Set M} {σ t₀ δ₁ : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hfr : F.IsFront A σ w δ R₀ δ₁ t₀ f P)
    (h : F.HasCollar σ w δ R₀ f C P) (hf : F.IsFlatZero σ F.scale f) (hσ : σ = 1 ∨ σ = -1)
    (hw : 0 < w) (hδ : 0 < δ) (hδ₁ : 0 < δ₁) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hr' : ∀ s, 0 < deriv r s) (hr0 : 0 < r 0) {κ : ℝ} (hκ : 0 < κ) (K : ℝ) {s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ l > 0, F.scale ^ 2 * l ^ 3 = μ ^ 2 → ∃ θ : ℂ × ℝ → ℝ,
      (∀ z t, θ (z + w, t) = θ (z, t)) ∧ (∀ z, ∀ t ≤ μ / 4, θ (z, t) = t₀ - σ * t) ∧
      (∀ p ∈ wideDomain δ₁ μ (μ * Real.log (κ / μ) - μ * (s₀ + 1)) (-δ₁) (μ * Real.log (κ / μ)),
        ContDiffAt ℝ ∞ θ p ∧ 0 < -σ * deriv (fun t => θ (p.1, t)) p.2 ∧
          (P p.1, θ p) ∈ F.page.source ∧ (0 < p.2 → F.page (P p.1, θ p) ∈ interior A) ∧
            ∃ R ∈ Ioc 0 R₀, |p.1.im| < δ * R ^ 2 ∧
              F.page (P p.1, θ p) = f (flatPoint σ F.scale w R p.1) ∧
                ∀ s ∈ Icc 0 s₀, p.2 ≤ μ * Real.log (κ / μ) - μ * s → l * r s ≤ R) ∧
      ∀ z, ∀ s ∈ Ioc 0 s₀, |z.im| < K * μ ^ 2 →
        F.page (P z, θ (z, μ * Real.log (κ / μ) - μ * s)) =
          f (flatPoint σ F.scale w (l * r s) z) := by
  have h0 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ := self_mem_nhdsWithin
  have h8 : 0 < r s₀ := hr0.trans_le ((strictMono_of_deriv_pos hr').monotone hs₀)
  -- small handles
  have h1 : ∀ᶠ l in 𝓝[>] (0 : ℝ), δ * (l * r s₀) ^ 2 < 16 * δ₁ :=
    ((by fun_prop : Continuous fun l : ℝ => δ * (l * r s₀) ^ 2).tendsto' 0 0 (by simp)
      |>.eventually_lt_const (by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h0, eventually_forall_of_scale F.scale_pos h1,
    h.exists_lineTime hf hσ hw hδ hδ₁ (fun z hz t ht =>
      hfr.exists_page_eq z t hz ⟨by linarith [ht.1], ht.2⟩) hr hr' hr0 hκ K hs₀]
    with μ hμ hμ1 hμ2 l hl hlμ
  obtain ⟨θ, hθw, hθ0, hθ, hθs⟩ := hμ2 l hl hlμ
  refine ⟨θ, hθw, hθ0, fun p hp => ?_, fun z s hs hz => (hθs z s hs hz).2⟩
  have hp4 := abs_im_lt_of_mem_wideDomain hδ₁.le hμ hp
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  rcases lt_or_ge 0 p.2 with ht | ht
  · rw [max_eq_left ht.le] at hp3
    obtain ⟨h2, h3, h4, h5, R, hR, h6, h7, h8⟩ := hθ p.1 p.2 ⟨ht, hp2⟩ hp4 (hp3.imp_left And.left)
    exact ⟨h2, h3, h5, fun _ => hfr.mem_interior p.1 R _ hR h6 h5 h7 h4, R, hR, h6, h7, h8⟩
  · obtain ⟨R, hR, h2, h3, h4⟩ := hfr.exists_page_eq p.1 p.2 hp4 ⟨hp1.le, by linarith⟩
    have h5 : θ p = t₀ - σ * p.2 := hθ0 p.1 p.2 (by linarith)
    have h6 : ∀ᶠ q in 𝓝 p, θ q = t₀ - σ * q.2 := by
      have h7 : Tendsto (fun q : ℂ × ℝ => q.2) (𝓝 p) (𝓝 p.2) := continuous_snd.tendsto p
      filter_upwards [h7.eventually_lt_const (by linarith : p.2 < μ / 4)] with q hq
      exact hθ0 q.1 q.2 hq.le
    refine ⟨?_, ?_, h5 ▸ h3, fun h => absurd h ht.not_gt, R, hR, ?_, h5 ▸ h4, fun s hs _ => ?_⟩
    · have h7 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => t₀ - σ * q.2) p := by fun_prop
      exact h7.congr_of_eventuallyEq h6
    · have h7 : ∀ᶠ t in 𝓝 p.2, θ (p.1, t) = t₀ - σ * t := by
        filter_upwards [eventually_lt_nhds (by linarith : p.2 < μ / 4)] with t ht
        exact hθ0 p.1 t ht.le
      have h8 : HasDerivAt (fun t : ℝ => t₀ - σ * t) (-σ) p.2 := by
        simpa using ((hasDerivAt_id p.2).const_mul σ).const_sub t₀
      rw [Filter.EventuallyEq.deriv_eq h7, h8.deriv]
      rcases hσ with rfl | rfl <;> norm_num
    · linarith
    · have h7 : r s ≤ r s₀ := (strictMono_of_deriv_pos hr').monotone hs.2
      by_contra h10
      have h11 : R ≤ l * r s₀ := (not_le.1 h10).le.trans (mul_le_mul_of_nonneg_left h7 hl.le)
      have h12 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.1.le h11 2) hδ.le
      linarith [hμ1 l hl hlμ]

/-- **Places for small handles** at the zeros. -/
theorem PlugField.IsFront.eventually_exists_isHandlePlace [T2Space M] {A₀ A W : Set M}
    {j : Fin g ⊕ Fin g} {ε δ₁ : ℝ}
    (hfr : F.IsFront A (zeroSign j) w δ R₀ (4 * δ₁) (3 / 2 - zeroSign j * (1 / 2 - ε))
      (Sum.elim F.lower F.upper j) P)
    (h : F.HasCollar (zeroSign j) w δ R₀ (Sum.elim F.lower F.upper j) C P) (hT : 0 < T)
    (hw : 0 < w) (hd : 0 < d) (hδ₁ : 0 < δ₁) (hδ : 4 * δ₁ < δ) (H : Handle w d)
    (hform : F'.form = F.form) (hpage : F'.page = F.page) (hheight : F'.height = F.height)
    (hprod : ∀ (z : ℂ) (t : ℝ), |z.im| < 4 * δ₁ → |t| < 4 * δ₁ →
      let q := (P z, 3 / 2 - zeroSign j * (1 / 2 - ε) - zeroSign j * t)
      F'.IsProductAt F.height F.page q ∧ F.page q ∉ F'.handles)
    (hA₀ : A₀ ∈ 𝓝 (Sum.elim F.lower F.upper j 0)) (hW : W ∈ 𝓝 (Sum.elim F.lower F.upper j 0))
    (hWP : ∀ z : ℂ, ∀ R ∈ Ioc 0 R₀, |z.im| < δ * R ^ 2 →
      Sum.elim F.lower F.upper j (flatPoint (zeroSign j) F.scale w R z) ∈ W)
    {κ₀ : ℝ} {ν : ℂ × ℝ → ℂ} (hν : IsSqueeze w (2 * δ₁) P ν)
    (hνκ : ∀ z t, |z.im| < 2 * δ₁ → 1 ≤ t → ν (z, t) = κ₀ * Real.exp (-2 * t) * I)
    (hκ₀ : 2 * δ₁ ≤ κ₀)
    (hδκ : ∀ s ∈ Icc 0 (d + 1), δ₁ * H.stretch (d + 1) ^ 2 ≤ κ₀ * H.stretch s ^ 2) {B s₀ : ℝ}
    (hBd : H.radius (d + 1) + w * H.stretch (d + 1) ^ 2 / (π * H.core ^ 2) < B + 1)
    (hs₀ : d + 1 < s₀) (hBs : B + 1 < H.radius s₀) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∃ (D : ℝ) (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M)
      (n : ℂ × ℝ → M) (γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      F'.IsHandlePlace A₀ A H (zeroSign j) P ν ε δ₁ μ B (s₀ + 2) D φ n ∧
      φ 0 = Sum.elim F.lower F.upper j 0 ∧
      (∃ l : ℝ, 0 < l ∧ F.scale ^ 2 * l ^ 3 = μ ^ 2 ∧ l * (B + 1) < 1 ∧
        (∀ p : ℂ × ℝ, φ (spacePoint p) = Sum.elim F.lower F.upper j (l * p.1, l * p.2)) ∧
        (∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (B + 1), ∀ k, mfderiv (𝓡 3) (𝓡 3) φ p
          (EuclideanSpace.single k (1 : ℝ)) = (l * F.scale) • F.frame k (φ p)) ∧
        ∀ p ∈ lineDomain δ₁ μ (-δ₁) D, ∃ R ∈ Ioc 0 R₀, |p.1.im| < δ * R ^ 2 ∧
          n p = Sum.elim F.lower F.upper j (flatPoint (zeroSign j) F.scale w R p.1) ∧
            ∀ s ∈ Icc 0 s₀, p.2 ≤ D - μ * s → l * H.radius s ≤ R) ∧
      (∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (B + 1), ∃ c > 0,
        F'.vector (F'.field (φ p)) (φ p) =
          (zeroSign j * c) • mfderiv (𝓡 3) (𝓡 3) φ p !₂[p 0, p 1, -2 * p 2]) ∧
      φ.target ∪ n '' wideDomain (2 * δ₁) μ (D - μ * (s₀ + 2)) (-2 * δ₁) D ⊆ W ∧
      IsSmoothForm (𝓡 3) γ ∧ (∀ x ∉ φ '' closedBall 0 H.core, γ x = 0) ∧
      (∀ x, ∀ u : Fin 3 → ℝ, u ⬝ᵥ u ≤ 1 → |γ x fun _ => F'.vector u x| ≤ μ) ∧
      ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (B + 1), ∀ v v' : EuclideanSpace ℝ (Fin 3),
        extDeriv (𝓡 3) (F'.form + γ) (φ p)
          ![mfderiv (𝓡 3) (𝓡 3) φ p v, mfderiv (𝓡 3) (𝓡 3) φ p v'] =
            zeroSign j * μ ^ 2 * extDeriv (𝓡 3) H.form p ![v, v'] := by
  have hσ : zeroSign j = 1 ∨ zeroSign j = -1 := by
    rcases j with i | i
    exacts [Or.inl rfl, Or.inr rfl]
  have hσσ : zeroSign j * zeroSign j = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hf : F.IsFlatZero (zeroSign j) F.scale (Sum.elim F.lower F.upper j) := by
    rcases j with i | i
    exacts [F.isFlatZero_lower i, F.isFlatZero_upper i]
  have hfF : (Sum.elim F.lower F.upper j).target ⊆ F.handles := by
    rcases j with i | i
    exacts [subset_union_left.trans (F.balls_subset i), subset_union_right.trans (F.balls_subset i)]
  set f := Sum.elim F.lower F.upper j
  set σ := zeroSign j
  -- the numbers
  have hr := H.strictMono_radius
  have hc := H.core_pos
  have hs1 := H.stretch_pos (d + 1)
  have hκ₀' : 0 < κ₀ := by linarith
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := 0) (b := s₀)).bddAbove_image
    (H.contDiff_stretch.continuous.pow 2).continuousOn
  have hK (s : ℝ) (hs : s ∈ Icc 0 s₀) : H.stretch s ^ 2 < K₀ + 1 :=
    (hK₀ (mem_image_of_mem _ hs)).trans_lt (lt_add_one _)
  set K := K₀ + 1
  set κ := √κ₀ / (H.stretch (d + 1) * Real.exp (-(d + 1)))
  have hκ : 0 < κ := by positivity
  have hR₀ : 0 < R₀ := by
    obtain ⟨R, hR, -⟩ := hfr.exists_page_eq 0 0 (by simpa) ⟨by linarith, by linarith⟩
    exact hR.1.trans_le hR.2
  have hl0 : ∀ᶠ l in 𝓝[>] (0 : ℝ), l * (B + 1) < 1 ∧ l * B < R₀ ∧
      l * (H.radius s₀ + w * K / (π * H.core ^ 2)) < 1 := by
    have h1 (x : ℝ) {y : ℝ} (hy : 0 < y) : ∀ᶠ l in 𝓝[>] (0 : ℝ), l * x < y :=
      ((continuous_mul_const x).tendsto' 0 0 (zero_mul x)).eventually_lt_const hy
        |>.filter_mono nhdsWithin_le_nhds
    exact (h1 _ one_pos).and ((h1 _ hR₀).and (h1 _ one_pos))
  have hμ0 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ := self_mem_nhdsWithin
  have hμ1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ < δ₁ := (eventually_lt_nhds hδ₁).filter_mono nhdsWithin_le_nhds
  have hμ2 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), s₀ + 1 ≤ Real.log (κ / μ) :=
    (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hκ)).eventually_ge_atTop _
  filter_upwards [hμ0, hμ1, hμ2, eventually_forall_of_scale F.scale_pos hl0,
    hfr.exists_lineTime h hf hσ hw (by linarith) (by positivity) H.contDiff_radius
      H.deriv_radius_pos (H.radius_pos le_rfl) hκ K (by linarith : 0 ≤ s₀),
    F.eventually_exists_scaledChart F'.isPositiveFrame H j (inter_mem hA₀ hW) (B + 1)]
    with μ hμ hμ1 hμ2 hl0 hμ3 hμ4
  obtain ⟨l, hl, hlμ⟩ : ∃ l > 0, F.scale ^ 2 * l ^ 3 = μ ^ 2 := by
    have hρ := F.scale_pos
    refine ⟨(μ ^ 2 / F.scale ^ 2) ^ (((3 : ℕ) : ℝ)⁻¹), by positivity, ?_⟩
    rw [Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
    field_simp
  obtain ⟨hlB, hlR, hlK⟩ := hl0 l hl hlμ
  obtain ⟨θ, hθw, hθ0, hθ, hθs⟩ := hμ3 l hl hlμ
  obtain ⟨φ, γ, hφ, hφB, hφN, hφf, hφe, hφH, hφv, hγ, hγ0, hγμ, hγd⟩ := hμ4 l hl hlμ
  have hφf' (p : ℂ × ℝ) : φ (spacePoint p) = f (l * exp ((0 : ℝ) * I) * p.1, l * p.2) := by
    simpa using hφf p
  set D := μ * Real.log (κ / μ) with hD
  set n : ℂ × ℝ → M := fun p => F'.page (P p.1, θ p) with hn
  have hflat {p : ℂ × ℝ} (hp : p ∈ wideDomain (4 * δ₁) μ (D - μ * (s₀ + 1)) (-(4 * δ₁)) D) :
      ∃ R ∈ Ioc 0 R₀, |p.1.im| < δ * R ^ 2 ∧ n p = f (flatPoint σ F.scale w R p.1) ∧
        ∀ s ∈ Icc 0 s₀, p.2 ≤ D - μ * s → l * H.radius s ≤ R := by
    obtain ⟨-, -, -, -, R, hR, h1, h2, h3⟩ := hθ _ hp
    exact ⟨R, hR, h1, by simpa only [hn, hpage] using h2, h3⟩
  have hlK' (z : ℂ) (s : ℝ) (hs : s ∈ Icc 0 s₀) (hz : |z.im| < K) :
      l * ‖neckPoint w H.radius (z, s)‖ < 1 :=
    (mul_le_mul_of_nonneg_left (H.norm_neckPoint_le hw.le hs hz.le) hl.le).trans_lt hlK
  have hlB' {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ ball 0 (B + 1)) : l * ‖q‖ < 1 :=
    (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hq) hl).trans hlB
  have hplace : F'.IsHandlePlace A₀ A H σ P ν ε δ₁ μ B (s₀ + 2) D φ n := by
    refine F'.isHandlePlace (D := D) (θ := θ) h.isCollar
      (fun z t hz ht => ?_) hσ hw hd H hδ₁ hδ hμ hμ1
      (fun z t hz ht => ?_) hν hνκ hκ₀ hδκ ?_ hs₀ ?_ hBs (fun z hz => ?_) hK hθw
      (fun z t ht => hθ0 _ _ ht) (fun p hp => ?_) hφ hφB (hφN.trans inter_subset_left) hφH
      (fun r hr => ?_) (fun p hp q hq hpq s hs hps => ?_) (fun z s hs hz => ?_)
      fun z s hs hz hφp => ?_
    · rw [hpage] at ht
      have h1 := h.extDeriv_apply z t hz ht
      rw [hpage, hform]
      exact h1
    · obtain ⟨h1, h2⟩ := hprod z t hz ht
      obtain ⟨R, hR, h3, h4, h5⟩ := hfr.exists_page_eq z t hz (abs_le.1 ht.le)
      have h6 : |z.im| < δ * R ^ 2 := hz.trans (by linarith)
      have h7 := f.map_source (h.exists_page_eq z R hR.1 hR.2 h6).1
      rw [hheight, hpage]
      exact ⟨h1, h2, F.eventually_height_eq_zero hT h4
        (mem_of_superset (h5 ▸ f.open_target.mem_nhds h7) hfF)⟩
    · have h1 : -2 * (D / μ) = Real.log (μ / κ) + Real.log (μ / κ) := by
        rw [hD, ← inv_div κ μ, Real.log_inv]
        field_simp
        ring
      have h2 := Real.sq_sqrt hκ₀'.le
      rw [h1, Real.exp_add, Real.exp_log (by positivity), ← h2]
      simp only [κ]
      field_simp
    · exact mul_le_mul_of_nonneg_left hμ2 hμ.le
    · exact mem_ball_zero_iff.2 ((H.norm_neckPoint_le hw.le ⟨by linarith, le_rfl⟩ hz).trans_lt hBd)
    · obtain ⟨h1, h2, h3, h4, -⟩ := hθ _ hp
      rw [hpage]
      exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨-, t, h1, h2⟩ := h.exists_page_eq 0 (l * r) (mul_pos hl hr.1)
        ((mul_lt_mul_of_pos_left hr.2 hl).trans hlR).le (by
          have h1 : 0 < l * r := mul_pos hl hr.1
          have h2 : 0 < δ := by linarith
          simpa using by positivity)
      rw [hpage]
      refine ⟨t, h1, h2.trans ((congrArg f ?_).trans (hφf _).symm)⟩
      simpa using flatPoint_scale F.scale_pos hl hlμ hσσ 0 hr.1 0
    · obtain ⟨R, hR, h1, h2, h3⟩ := hflat hp
      have h4 := le_norm_of_flatPoint_eq hf.source_eq hl hφf' hR.1.le
        (h.exists_page_eq p.1 R hR.1 hR.2 h1).1 (hlB' hq) (h2.symm.trans hpq)
      exact le_of_mul_le_mul_left ((h3 s hs hps).trans h4) hl
    · have h1 : |(z.re + σ * μ ^ 2 * z.im * I : ℂ).im| < K * μ ^ 2 := by
        have h2 : (z.re + σ * μ ^ 2 * z.im * I : ℂ).im = σ * μ ^ 2 * z.im := by
          simp [← ofReal_pow]
        have h3 : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
        rw [h2, abs_mul, abs_mul, h3, one_mul, abs_of_pos (by positivity), mul_comm]
        gcongr
      rw [hpage, neckPoint, hφf]
      refine (hθs _ s hs h1).trans (congrArg f ?_)
      simpa using flatPoint_scale F.scale_pos hl hlμ hσσ 0 (H.radius_pos hs.1.le) z
    · obtain ⟨q, hq, hqp⟩ : ∃ q ∈ ball 0 (B + 1), φ q = φ (neckPoint w H.radius (z, s)) :=
        ⟨φ.symm _, hφB ▸ φ.map_target hφp, φ.right_inv hφp⟩
      exact eq_of_scaled_eq hf.source_eq hl hφf' (hlB' hq) (hlK' z s hs hz) hqp ▸ hφB ▸ hq
  refine ⟨D, φ, n, γ, hplace, ?_, ⟨l, hl, hlμ, hlB, hφf, hφe, fun p hp => hflat
      (wideDomain_subset (by linarith) le_rfl (by linarith) le_rfl
        (lineDomain_subset_wideDomain hp))⟩, fun p hp => ?_,
    union_subset (hφN.trans inter_subset_right) ?_, hγ, hγ0, hγμ,
    fun p hp v v' => hform ▸ hγd p hp v v'⟩
  · have h1 : spacePoint 0 = 0 := by
      ext i
      fin_cases i <;> simp [spacePoint]
    rw [← h1, hφf]
    exact congrArg f (Prod.ext (mul_zero _) (mul_zero _))
  · obtain ⟨c, hc, h1⟩ := ExactField.exists_vector_eq_smul_vector (F := F.toExactField)
      (N := F'.toExactField) (x := φ p) (by rw [hform])
    have h2 := F.scale_pos
    refine ⟨c / (2 * F.scale), by positivity, h1.trans ?_⟩
    rw [hφv p hp, smul_smul]
    congr 1
    ring
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨R, hR, h1, h2, -⟩ :=
      hflat (wideDomain_subset (by linarith) (by linarith) (by linarith) le_rfl hp)
    exact h2 ▸ hWP _ R hR h1

end SeibergWitten.HeegaardPlug
