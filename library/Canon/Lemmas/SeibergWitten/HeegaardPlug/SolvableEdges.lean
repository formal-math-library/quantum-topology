/-
The linearised equation along the edges of the pages.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.SlowTurn
import Canon.Lemmas.SeibergWitten.DiscSurface.ArtificialWall
import Canon.Lemmas.SeibergWitten.DiscSurface.WallUnion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetFields
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.DualErrors
import Canon.Lemmas.SeibergWitten.VortexSurface.DualParts
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableEdge
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableErrors

/-!
# The linearised equation along the edges of the pages

Behind an edge of a page the surface of a holomorphic disc runs along the lines and the axis of a
handle. There its linearised equation has a wall with a barrier, and it can be solved up to finitely
many fields in the page. So it can be solved up to a small error if these fields are nearly values
of the equation.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isSolvableOn_edge`: the linearised equation and its
  adjoint along an edge, for bounded times.
-/

open Complex HeegaardFloer Manifold MeasureTheory Metric Set SymmetricProductSpace Topology
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- Charts behind an edge of a page, with an artificial wall in the page. -/
private theorem IsDiscPlan.exists_strip (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (j : Fin g ⊕ Fin g) : ∃ (K₁ : ℝ) (N₀ : Set (ℂ × ℂ)) (G₀ : ℂ × ℂ → ℂ × S)
      (J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), 1 ≤ K₁ ∧ IsSheetChart q N₀ G₀ J₀ ∧
      (∀ z : ℂ, z.re ∈ Ioo 0 ℓ → (z, 0) ∈ N₀ ∧ (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧
        (points (q (G₀ (z, 0)).1)).Nodup ∧ c.symm 0 ∉ points (q (G₀ (z, 0)).1)) ∧
      ∀ ℓ₁ : ℝ, 0 < ℓ₁ → 6 * ℓ₁ ≤ ℓ → ∀ α : ℝ, 0 ≤ α → ∃ t₀ > 0, ∀ {t : ℝ}
        (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t), t ≤ t₀ → ∃ (r c₁ : ℝ) (F₁ : ℂ → ℝ × M)
          (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (B : Set ℝ) (m c' : ℂ → ℝ) (A A' Q : ℂ → ℂ →L[ℝ] ℂ) (x₀ x₁ : ℝ),
          |r| ≤ ℓ₁ / 16 ∧ c₁ ∈ Icc (1 / 2) 1 ∧
          IsSurfaceChart D.field.isFrame D.v K₁ {z | z.re ∈ Ioo (x₁ - 2 * (2 * D.μ)) ℓ₁} F₁ E A A'
            Q ∧
          IsWallOperator (2 * K₁) K₁ ℓ₁ (2 * D.μ) (zeroSign j) 1 (-1) univ B m c' A A' Q ∧
          IsBarrier α (2 * D.μ) univ B m x₀ x₁ ∧
          (∀ z : ℂ, z.re ∈ Ioo 0 ℓ₁ → Q z = curveTerm J₀ (z + r) ∧
            let G₁ x := F.pageMap (narrowPoint ε D.μ (G₀ x))
            F₁ z = G₁ (z + r, 0) ∧ ∀ y : ℂ,
              mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z + r, 0) ((0 : ℂ), y) =
                tangentVector D.field.frame (G₁ (z + r, 0)) (E z y)) ∧
          (∀ z, (F₁ z).1 = c₁ * z.im) ∧
          (∀ z : ℂ, z.re ∈ Ioo (x₁ - 2 * (2 * D.μ)) ℓ₁ →
            F₁ z ∈ D.region ∧ D.σ (F₁ z).1 (F₁ z).2 = 0) ∧
          ∀ s : ℝ, (∀ t' ∈ Ioo (-(ℓ₁ / 16)) (D.field.delay j), ∃ x ∈ Ioo x₀ (ℓ₁ / 8),
              F₁ ⟨x, s / c₁⟩ = (s, D.field.line j (D.curve j (s, t'), t'))) ∧
            ∀ r ∈ Ioc b₁ (H.radius 0), ∃ x ∈ Ioo x₀ (ℓ₁ / 8),
              F₁ ⟨x, s / c₁⟩ = (s, D.field.handle j (spacePoint (r, 0))) := by
  obtain ⟨_, -, key⟩ := exists_edgeChart (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T)
    (L := L) h.circumference_pos h.two_lt H h.one_le (by linarith [h.add_le, h.nine_le]) h.lt
    (by linarith [h.add_le_tubeLength, h.nine_le]) h.speed_eq
    (fun t ht => h.rate_eq t ⟨ht.1, by linarith [ht.2, h.nine_le]⟩)
  obtain ⟨K₁, α₀, N₀, G₀, J₀, hK₁, hG₀, hN₀, hGz, μ₀, hμ₀, key⟩ := (key j).2 h.one_le_bound
    h.exponent_pos h.edge_mem_Ioc.1 h.edge_mem_Ioc.2 h.edge_le
    (fun z hz => ⟨(h.collar j z hz).1, (h.collar j z hz).2.1⟩) (h.isSqueeze j) (h.contDiffOn j)
    (fun z hz => ⟨(h.norm_le j z hz).1, (h.norm_le j z hz).2.2⟩)
    fun z hz => (h.mem_points_iff j z hz _).2 ⟨j, rfl, rfl⟩
  have hδ : 0 < δ := h.edge_mem_Ioc.1.trans_le h.edge_le
  have hσ := zeroSign_eq j
  refine ⟨K₁, N₀, G₀, J₀, hK₁, hG₀, fun z hz => ⟨(hN₀ z).2 hz, ?_⟩, fun ℓ₁ hℓ₁ hℓ α hα => ?_⟩
  · rw [(hGz z hz).1]
    refine ⟨?_, h.nodup j z hz, fun h1 => ?_⟩
    · have h1 : z.re < 1 := hz.2.trans_le h.edge_mem_Ioc.2
      rcases hσ with h2 | h2 <;> rw [h2] <;> constructor <;> simp <;> linarith [hz.1]
    · obtain ⟨i, -, hi⟩ := (h.mem_points_iff j z hz _).1 h1
      exact (h.collar i (X i z) (by linarith [(h.norm_le i z hz).1])).2.2 ⟨0, by simp, hi.symm⟩
  refine ⟨min (min μ₀ ε) (min (ℓ₁ / 32) (1 / (α + |α₀| + 1))), lt_min (lt_min hμ₀ h.mem_Ioc.1)
    (lt_min (by positivity) (by positivity)), fun {t} D ht => ?_⟩
  have hS := D.isDiscSection.isCurveSetting
  have hε := h.mem_Ioc
  have hμt := D.le.trans ht
  have hμε : D.μ ≤ ε := hμt.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨F₁, E, B₁, m, c', A₁, A₁', Q, x₀, x₁, hF, hW, hbar, hpage, hline, haxis, hplace, hsurf,
    -⟩ :=
    key D.pos (hμt.trans ((min_le_left _ _).trans (min_le_left _ _))) hμε hε.2 D.isRaised
      D.radius_le D.isDiscSection.isGuided (D.isDiscSection.curve_eq j) hS.dotProduct_self
      D.isDiscSection.eventually_field_eq
  set c₁ : ℝ := 1 - 2 * ε + 2 * D.μ with hc₁
  have hμ := D.pos
  have hμℓ : D.μ ≤ ℓ₁ / 32 := hμt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc1 : c₁ ∈ Icc (1 / 2) 1 := ⟨by linarith [hε.2], by linarith⟩
  have hc0 : 0 < c₁ := one_half_pos.trans_le hc1.1
  have hK0 : 0 < K₁ := one_pos.trans_le hK₁
  have hr : D.μ / c₁ ≤ ℓ₁ / 16 := by
    rw [div_le_iff₀ hc0]
    nlinarith [hc1.1]
  -- an artificial wall
  have hW1 : IsWallOperator K₁ K₁ (3 * ℓ₁) (2 * D.μ) (zeroSign j) 1 (-1)
      {z | z.im ∈ univ ∧ z.re < 3 * ℓ₁} B₁ m c' A₁ A₁' Q := by
    refine (hW univ K₁ fun x _ => mul_le_of_le_one_right hK0.le (Real.exp_le_one_iff.2 ?_)).mono
      (fun z hz => ⟨hz.1, hz.2.trans_le (by linarith)⟩) le_rfl (by positivity) (by linarith)
      fun z hz => ⟨hz.2.le, hK0.le⟩
    have := h.exponent_pos
    nlinarith [abs_nonneg x]
  obtain ⟨B₂, m₂, c₂, A₂, A₂', Q₂, hW2, hB, heq⟩ :=
    hW1.exists_extension isOpen_univ hK₁ hK0.le le_rfl hℓ₁ (by positivity)
  have ht' : t ≤ 1 / (α + |α₀| + 1) := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht1 : t ≤ 1 := ht'.trans ((div_le_one (by positivity)).2 (by linarith [abs_nonneg α₀]))
  have hbar1 := hbar α hα (by
    have h1 := one_div_le_one_div_of_le (hμ.trans_le D.le) ht'
    rw [one_div_one_div, one_div] at h1
    linarith [D.inv_le_integral, le_abs_self α₀])
  have hmem {z : ℂ} (hz : z.re ∈ Ioo (x₁ - 2 * (2 * D.μ)) ℓ₁) :
      z.re ∈ Ioo (x₁ - 8 * D.μ) (ℓ / 2) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hF2 {z : ℂ} (hz : z.re ∈ Ioo (x₁ - 8 * D.μ) (ℓ / 2)) :
      ((c₁ * z.im, (F₁ z).2) : ℝ × M) = F₁ z := Prod.ext (hsurf z hz).1.symm rfl
  -- the points in the page are on the lines, too
  have hdelay : 0 < D.field.delay j := (by have := h.two_lt; positivity :
    0 < D.μ * (d + 2)).trans (D.field.lt_delay j)
  have hpt {z : ℂ} (hz : z.re ∈ Ico 0 ℓ₁) : F₁ z = (c₁ * z.im,
      D.field.line j (D.curve j (c₁ * z.im, -(c₁ * z.re)), -(c₁ * z.re))) ∧
        (D.curve j (c₁ * z.im, -(c₁ * z.re)), -(c₁ * z.re)) ∈
          lineDomain δ D.μ (-δ) (D.field.delay j) := by
    have h1 : -(c₁ * z.re) ∈ Ioc (-ℓ₁) 0 := by
      constructor <;> nlinarith [hc1.1, hc1.2, hz.1, hz.2]
    have h2 := D.isDiscSection.curve_eq j (c₁ * z.im) (-(c₁ * z.re)) ⟨by linarith [h1.1], h1.2⟩
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = z + D.μ / c₁ := ⟨_, rfl⟩
    have hwre : w.re = z.re + D.μ / c₁ := by rw [hw, ← ofReal_div, add_re, ofReal_re]
    have hwim : w.im = z.im := by rw [hw, ← ofReal_div, add_im, ofReal_im, add_zero]
    have h3 : (D.μ - (-(c₁ * z.re) : ℝ) + (c₁ * z.im : ℝ) * I) / c₁ = w := by
      rw [div_eq_iff (ofReal_ne_zero.2 hc0.ne')]
      refine Complex.ext ?_ ?_
      · simp [hwre]
        field_simp
        ring
      · simp [hwim, mul_comm]
    rw [h3] at h2
    have h4 := (h.norm_le j w (by
      rw [hwre]
      exact ⟨by linarith [hz.1, div_pos hμ hc0], by linarith [hz.2]⟩)).1
    rw [h2]
    refine ⟨?_, ⟨by linarith [h1.1, h.edge_le], by linarith [h1.2]⟩, ?_⟩
    · rcases hz.1.eq_or_lt with h5 | h5
      · have h6 := (hline (c₁ * z.im) 0 ⟨le_rfl, hdelay⟩).2
        have h7 : (-(0 : ℝ) + (c₁ * z.im : ℝ) * I) / c₁ = z := by
          rw [div_eq_iff (ofReal_ne_zero.2 hc0.ne')]
          refine Complex.ext ?_ ?_
          · simp [← h5]
          · simp [mul_comm]
        rw [h7] at h6
        rw [← h2, h6, ← h5, mul_zero, neg_zero]
      · have hw0 : w.re ∈ Ioo 0 ℓ := by
          rw [hwre]
          exact ⟨by linarith [div_pos hμ hc0], by linarith [hz.2]⟩
        have h6 : F₁ z = F.pageMap (narrowPoint ε D.μ (G₀ (w, 0))) := by
          rw [hw]
          exact (hpage z ⟨h5, by linarith [hz.2]⟩).1
        rw [(hGz w hw0).1] at h6
        rw [h6, D.field.line_eq_page j (X j w) _ (by linarith)
          ⟨by linarith [h1.1, h.edge_le], by linarith [h1.2]⟩]
        refine Prod.ext ?_ ?_
        · show _ - F.height (P j (X j w)) = _
          rw [D.field.height_eq_zero j _ (by linarith), sub_zero]
          simp [narrowPoint, hwim, hc₁]
        · refine congrArg (fun r => F.page (P j (X j w), r)) ?_
          have h7 : c₁ * (D.μ / c₁) = D.μ := mul_div_cancel₀ _ hc0.ne'
          simp [narrowPoint, hwre]
          linear_combination zeroSign j * h7
    · rw [max_eq_right h1.2, mul_zero, zero_div, Real.exp_zero, mul_one]
      linarith
  refine ⟨D.μ / c₁, c₁, fun z => (c₁ * z.im, (F₁ z).2), E, B₂, m₂, c₂, A₂, A₂', Q₂, x₀, x₁,
    (abs_of_pos (div_pos hμ hc0)).trans_le hr, hc1,
    (hF.mono (isOpen_Ioo.preimage continuous_re) (fun z hz => hmem hz) le_rfl).congr fun z hz =>
      ⟨hF2 (hmem hz), rfl, (heq z hz.2.le).2⟩, by simpa using hW2, ?_, fun z hz => ?_, fun _ => rfl,
    fun z hz => ?_, fun s => ⟨fun t' ht' => ?_, fun r hr => ?_⟩⟩
  · have hm (z : ℂ) {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
        ∫ s in x..y, m₂ (s + z.im * I) = ∫ s in x..y, m (s + (⟨0, z.im⟩ : ℂ).im * I) := by
      refine intervalIntegral.integral_congr fun s hs => (heq _ ?_).1
      have h1 := hs.2.trans (max_le hx hy)
      simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
      linarith
    have h0 (z : ℂ) : (⟨0, z.im⟩ : ℂ) ∈ {z : ℂ | z.re < ℓ / 2} := by
      show 0 < ℓ / 2
      linarith
    have hx₁ := hbar1.le.trans hbar1.nonpos
    refine ⟨hbar1.le, hbar1.nonpos, disjoint_left.2 fun x hx hx' => disjoint_left.1 hbar1.disjoint
      ((hB x ((mem_Iio.1 hx').trans_le hbar1.nonpos)).1 hx) hx', fun z _ => ?_, fun z _ => ?_⟩
    · rw [hm z hx₁ hbar1.nonpos]
      exact hbar1.le_integral _ (h0 z)
    · rw [hm z hx₁ le_rfl]
      exact hbar1.log_le_integral _ (h0 z)
  · obtain ⟨h1, h2, h3⟩ := hpage z ⟨hz.1, by linarith [hz.2]⟩
    rw [ofReal_div]
    exact ⟨(heq z hz.2.le).2.2.2.trans h2, (hF2 ⟨by linarith [hbar1.le, hbar1.nonpos, hz.1],
      by linarith [hz.2]⟩).trans h1, h3⟩
  · have hz' := hmem hz
    obtain ⟨-, h2, h3⟩ := hsurf z hz'
    have h4 : ‖F.winding (F₁ z).2‖ = 1 := by
      rcases lt_or_ge z.re 0 with h5 | h5
      · rcases hplace z ⟨hz'.1, h5⟩ with ⟨r, hr, hrz⟩ | ⟨p, hp, hpz⟩
        · have h6 : H.radius 0 < H.radius (d + 1) :=
            H.strictMono_radius (by linarith [h.two_lt])
          rw [← hrz]
          exact D.field.norm_winding_axis hδ ⟨by linarith [hr.1, h.one_le],
            by linarith [hr.2, D.radius_le]⟩
        · rw [← hpz]
          exact D.field.norm_winding_line hμ ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
      · obtain ⟨h6, h7⟩ := hpt ⟨h5, hz.2⟩
        rw [h6]
        exact D.field.norm_winding_line hμ h7
    have h5 := D.mem_region (F₁ z) h2 h3 (h4.symm ▸ ht1)
    show (fun p : ℝ × M => p ∈ D.region ∧ D.σ p.1 p.2 = 0) (c₁ * z.im, (F₁ z).2)
    rw [hF2 hz']
    exact ⟨h5, (D.isDiscSection.eq_zero_iff _ (D.region_subset h5)
      (norm_ne_zero_iff.1 (h4.trans_ne one_ne_zero))).2 h2⟩
  · have h1 : c₁ * (s / c₁) = s := mul_div_cancel₀ _ hc0.ne'
    rcases lt_or_ge t' 0 with h2 | h2
    · have h3 : -(c₁ * (-t' / c₁)) = t' := by
        field_simp
      have h4 : -t' / c₁ ∈ Ioo 0 (ℓ₁ / 8) := by
        refine ⟨div_pos (neg_pos.2 h2) hc0, (div_lt_iff₀ hc0).2 ?_⟩
        nlinarith [hc1.1, ht'.1]
      refine ⟨-t' / c₁, ⟨hbar1.nonpos.trans_lt h4.1, h4.2⟩, ?_⟩
      have h5 := (hpt (z := ⟨-t' / c₁, s / c₁⟩) ⟨h4.1.le, by linarith [h4.2]⟩).1
      simp only [h1, h3] at h5 ⊢
      rw [h5]
    · obtain ⟨h3, h4⟩ := hline s t' ⟨h2, ht'.2⟩
      refine ⟨-t' / c₁, ⟨h3, (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h2) hc0.le).trans_lt
        (by positivity)⟩, ?_⟩
      have h5 : (-t' + s * I) / c₁ = (⟨-t' / c₁, s / c₁⟩ : ℂ) := by
        refine Complex.ext ?_ ?_ <;> simp
      rw [h5] at h4
      simp only [h1]
      rw [h4]
  · obtain ⟨x, hx, hx', h1⟩ := haxis s r ⟨h.lt.le.trans hr.1.le, hr.2⟩
    have h2 : (x + s / c₁ * I : ℂ) = ⟨x, s / c₁⟩ := by
      refine Complex.ext ?_ ?_ <;> simp
    rw [h2] at h1
    refine ⟨x, ⟨hx' hr.1, hx.2.trans_lt (by positivity)⟩, ?_⟩
    simp only [mul_div_cancel₀ _ hc0.ne']
    rw [h1]

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The edges**: for bounded times the linearised equation can be solved near an edge of the pages
and behind it, up to the barrier. -/
theorem IsDiscPlan.exists_isSolvableOn_edge {n : ℕ} (G : Fin n → ℂ × ℂ → ℂ × S) (f : Fin n → ℂ → ℂ)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (hden : HasDenseValues F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X) (j : Fin g ⊕ Fin g) (R₁ : ℝ) {δ' : ℝ}
    (hδ' : 0 < δ') : ∃ K' ℓ' t : ℝ, 0 < ℓ' ∧ 0 < t ∧
      ∀ D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t, ∃ E : Set (ℝ × M),
        D.IsInvertibleOn G f E K' δ' ∧ ∀ s : ℝ, |s| ≤ R₁ →
          (∀ t' ∈ Ioo (-ℓ') (D.field.delay j), (s, D.field.line j (D.curve j (s, t'), t')) ∈ E) ∧
          ∀ r ∈ Ioc b₁ (H.radius 0), (s, D.field.handle j (spacePoint (r, 0))) ∈ E := by
  obtain ⟨K₁, N₀, G₀, J₀, hK₁, hG₀, hN₀, hstrip⟩ := h.exists_strip j
  have hK0 : 0 < K₁ := one_pos.trans_le hK₁
  have hℓ := h.edge_mem_Ioc
  obtain ⟨c₁, hc₁, C₁, hC₁, h1⟩ := exists_isNearlySolvable_of_edge (Y := M) (K := 2 * K₁)
    (by positivity)
  obtain ⟨c₂, hc₂, C₂, hC₂, h2⟩ := exists_isNearlyDualSolvable_of_edge (Y := M) (K := 2 * K₁)
    (by positivity)
  set C := max C₁ C₂
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  set ε' := δ' / 2 / (C * (K₁ ^ 6) ^ 2 + 1)
  have hε' : 0 < ε' := by positivity
  have hCε : C * (K₁ ^ 6) ^ 2 * ε' ≤ δ' / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    gcongr
    linarith
  obtain ⟨a₂, h1⟩ := h1 ε' hε'
  obtain ⟨a₃, h2⟩ := h2 ε' hε'
  -- the width of the strip in the page
  obtain ⟨ℓ₁, hℓ₁, hℓ₁ℓ, hℓ₁c₁, hℓ₁c₂⟩ : ∃ ℓ₁ > 0, 6 * ℓ₁ ≤ ℓ ∧ K₁ * ℓ₁ ≤ c₁ ∧ K₁ * ℓ₁ ≤ c₂ := by
    refine ⟨min (ℓ / 6) (min c₁ c₂ / K₁), lt_min (by linarith [hℓ.1])
      (div_pos (lt_min hc₁ hc₂) hK0), ?_, ?_, ?_⟩
    · linarith [min_le_left (ℓ / 6) (min c₁ c₂ / K₁)]
    · exact ((mul_le_mul_of_nonneg_left (min_le_right _ _) hK0.le).trans_eq
        (mul_div_cancel₀ _ hK0.ne')).trans (min_le_left _ _)
    · exact ((mul_le_mul_of_nonneg_left (min_le_right _ _) hK0.le).trans_eq
        (mul_div_cancel₀ _ hK0.ne')).trans (min_le_right _ _)
  have hℓ₁1 : ℓ₁ ≤ 1 := by linarith [hℓ.2]
  -- a slow cut-off function
  obtain ⟨β, hβ, hβc, hβ1, hβR⟩ : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      (∀ x, β x ∈ Icc 0 1 ∧ |deriv β x| ≤ ε') ∧ ∀ x, |x| ≤ 2 * (R₁ + 1) → β x = 1 := by
    obtain ⟨φ, hφ, hφ1, hφ2⟩ := FarFloer.Taubes.exists_slowCutoff
    obtain ⟨n, hn⟩ := exists_nat_ge (max (2 * (R₁ + 1)) (1 / ε'))
    obtain ⟨R, hR⟩ := hφ2 n
    refine ⟨φ n, hφ n, .intro (isCompact_closedBall 0 R) fun x hx => hR x ?_, fun x =>
      ⟨(hφ1 n x).1, (hφ1 n x).2.2.trans ?_⟩, fun x hx =>
        (hφ1 n x).2.1 (hx.trans ((le_max_left _ _).trans hn))⟩
    · simpa using hx
    · rw [div_le_comm₀ (by positivity) hε']
      linarith [(le_max_right (2 * (R₁ + 1)) (1 / ε')).trans hn]
  have hσ : |zeroSign j| = 1 := by rcases zeroSign_eq j with h3 | h3 <;> simp [h3]
  have hS₀ : ContDiffOn ℝ ∞ (curveTerm J₀) {z | z.im ∈ univ ∧ z.re ∈ Ioo (ℓ₁ / 16) ℓ₁} := by
    have h3 : ContDiffOn ℝ ∞ (fun z : ℂ => fderiv ℝ J₀ (z, 0))
        {z | z.im ∈ univ ∧ z.re ∈ Ioo (ℓ₁ / 16) ℓ₁} :=
      (hG₀.contDiffOn.fderiv_of_isOpen hG₀.isOpen (m := ∞) (by simp)).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz =>
          (hN₀ z ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩).1
    exact contDiffOn_const.clm_comp (contDiffOn_const.clm_comp (h3.clm_comp contDiffOn_const))
  have hK6 : 1 ≤ K₁ ^ 6 := one_le_pow₀ hK₁
  obtain ⟨B₁, T₁, hB₁, hB₁s, hT₁, hT₁J, r₁, hr₁, h1⟩ := h1 K₁ ℓ₁ hK0.le hℓ₁ hℓ₁1 hℓ₁c₁ hσ hK6
    isOpen_univ hS₀ hβ hβc hβ1 (subset_univ _)
  obtain ⟨B₂, T₂, hB₂, hB₂s, hT₂, hT₂J, r₂, hr₂, h2⟩ := h2 K₁ ℓ₁ hK0.le hℓ₁ hℓ₁1 hℓ₁c₂ hσ hK6
    isOpen_univ hS₀ hβ hβc hβ1 (subset_univ _)
  -- what is left over in the page
  have htest {b : ℂ → ℂ →L[ℝ] ℂ} {T₀ : Set (ℂ → ℂ)} (hb : ContDiff ℝ ∞ b)
      (hT₀ : ∀ f ∈ T₀, IsPlaneTest {z | z.im ∈ univ ∧ z.re ∈ Ioo (ℓ₁ / 16) ℓ₁} f) :
      ∀ f ∈ (fun (f : ℂ → ℂ) z => b z (f z)) '' T₀, IsPlaneTest {z | (z, 0) ∈ N₀} f ∧
        ∀ z ∈ tsupport f, (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧ (points (q (G₀ (z, 0)).1)).Nodup ∧
          c.symm 0 ∉ points (q (G₀ (z, 0)).1) := by
    rintro _ ⟨f, hf, rfl⟩
    have h3 := (hT₀ f hf).clm_apply hb
    have h4 (z : ℂ) (hz : z ∈ tsupport fun z => b z (f z)) := hN₀ z
      ⟨by linarith [(h3.tsupport_subset hz).2.1], by linarith [(h3.tsupport_subset hz).2.2]⟩
    exact ⟨⟨h3.contDiff, h3.hasCompactSupport, fun z hz => (h4 z hz).1⟩, fun z hz => (h4 z hz).2⟩
  obtain ⟨K₂, hK₂, t₂, ht₂, h3⟩ :=
    hden.exists_of_finite hG₀ (hT₁.image _) (htest hB₁ hT₁J) (half_pos hδ')
  obtain ⟨K₃, hK₃, t₃, ht₃, h4⟩ : ∃ K₃, 0 ≤ K₃ ∧ ∃ t₃ > 0,
      HasDenseDuals F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X G f → ∀ {t : ℝ}
        (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t), t ≤ t₃ →
        ∀ f₀ ∈ (fun (f : ℂ → ℂ) z => B₂ z (f z)) '' T₂, ∀ (s₀ : ℝ → M → ℍ[ℝ])
          (s : Fin n → ℝ → M → ℍ[ℝ]), D.IsDualField G₀ f₀ 0 s₀ →
          (∀ i, D.IsDualField (G i) (f i) t (s i)) →
            IsNearlyDualValue D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot s
              (curveRegion D.σ D.radius D.foot D.region) K₃ (δ' / 2) s₀ := by
    by_cases hdd : HasDenseDuals F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X G f
    · obtain ⟨K₃, hK₃, t₃, ht₃, h4⟩ :=
        hdd.exists_of_finite hG₀ (hT₂.image _) (htest hB₂ hT₂J) (half_pos hδ')
      exact ⟨K₃, hK₃, t₃, ht₃, fun _ => h4⟩
    · exact ⟨0, le_rfl, 1, one_pos, fun h => absurd h hdd⟩
  obtain ⟨t₁, ht₁, hstrip⟩ := hstrip ℓ₁ hℓ₁ hℓ₁ℓ (max (max a₂ a₃) 0) (le_max_right _ _)
  obtain ⟨t, ht, htt₁, htt₂, htt₃, htr₁, htr₂⟩ :
      ∃ t > 0, t ≤ t₁ ∧ t ≤ t₂ ∧ t ≤ t₃ ∧ 2 * t ≤ r₁ ∧ 2 * t ≤ r₂ := by
    refine ⟨min (min t₁ t₂) (min t₃ (min r₁ r₂ / 2)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩ <;>
    linarith [(min_le_right (min t₁ t₂) _).trans (min_le_right t₃ (min r₁ r₂ / 2)),
      min_le_left r₁ r₂, min_le_right r₁ r₂]
  refine ⟨C * K₁ ^ 6 + max K₂ K₃, ℓ₁ / 16, t, by positivity, ht, fun D => ?_⟩
  obtain ⟨r, c₀, F₁, E, B, m, c', A, A', Q, x₀, x₁, hr, hc₀, hF, hW, hbar, hpage, hF1, hreg,
    hplace⟩ := hstrip D htt₁
  have hS := D.isDiscSection.isCurveSetting
  have hn := contMDiff_direction D.field.isFrame D.u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : M) := dotProduct_direction_self D.field.isFrame D.u (hS.field_ne_zero y)
  have hμ := D.pos
  have hr' := abs_le.1 hr
  -- the chart
  set U : Set ℂ := {z | z.im ∈ univ ∧ z.re ∈ Ioo (x₁ - 2 * (2 * D.μ)) (7 / 8 * ℓ₁)}
  have hU : IsOpen U :=
    (isOpen_univ.preimage continuous_im).inter (isOpen_Ioo.preimage continuous_re)
  have hUs : U ⊆ {z | z.re ∈ Ioo (x₁ - 2 * (2 * D.μ)) ℓ₁} :=
    fun z hz => ⟨hz.2.1, by linarith [hz.2.2]⟩
  have hFU := hF.mono hU hUs le_rfl
  have h0 (z : ℂ) (hz : z ∈ U) : F₁ z ∈ interior D.domain ∧ D.σ (F₁ z).1 (F₁ z).2 = 0 :=
    (hreg z (hUs hz)).imp_left fun h => D.region_subset h
  obtain ⟨k', hk, hk'⟩ := hFU.exists_isCurveChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hK₁ h0
  obtain ⟨α, hα⟩ := hFU.exists_isDualChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hK₁ h0 hk'
  have hx₁ := hbar.le.trans hbar.nonpos
  have hsheet {b : ℂ → ℂ →L[ℝ] ℂ} (hb : tsupport b ⊆
      {z | z.im ∈ tsupport β ∧ z.re ∈ Icc (ℓ₁ / 4) (ℓ₁ / 2)}) (f₀ : ℂ → ℂ) :
      (∀ z : ℂ, z + r ∈ tsupport b → z ∈ U) ∧ (∀ z : ℂ, z + r ∈ tsupport (fun z => b z (f₀ z)) →
        z ∈ U) ∧ D.IsSheetOn G₀ (fun z => b z (f₀ z)) F₁ E r := by
    have h5 (z : ℂ) (hz : z + r ∈ tsupport b) : z.re ∈ Ioo 0 (7 / 8 * ℓ₁) := by
      have h6 := (hb hz).2
      rw [add_re, ofReal_re] at h6
      exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
    have h6 : tsupport (fun z => b z (f₀ z)) ⊆ tsupport b :=
      closure_mono fun z hz h7 => hz (by simp [h7])
    have h7 (z : ℂ) (hz : z + r ∈ tsupport b) : z ∈ U :=
      ⟨mem_univ _, by linarith [(h5 z hz).1], (h5 z hz).2⟩
    refine ⟨h7, fun z hz => h7 z (h6 hz), fun z hz => ⟨?_, ?_⟩⟩
    · filter_upwards [(isOpen_Ioo.preimage continuous_re).mem_nhds (h5 z (h6 hz))] with y hy using
        (hpage y ⟨hy.1, by linarith [hy.2]⟩).2.1
    · exact (hpage z ⟨(h5 z (h6 hz)).1, by linarith [(h5 z (h6 hz)).2]⟩).2.2
  -- the part of the surface
  set V : Set ℂ := {z | |z.im| < 2 * (R₁ + 1) ∧ z.re ∈ Ioo x₀ (ℓ₁ / 8)}
  have hV : IsOpen V := (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).inter
    (isOpen_Ioo.preimage continuous_re)
  have hVU : V ⊆ U := fun z hz => ⟨mem_univ _, by linarith [hz.2.1, hbar.le], by linarith [hz.2.2]⟩
  have hev (p : ℝ × M) (hp : p ∈ F₁ '' V) :
      ∀ᶠ x : ℝ × M in 𝓝 p, D.σ x.1 x.2 = 0 → x ∈ F₁ '' V := by
    obtain ⟨z, hz, rfl⟩ := hp
    exact hFU.eventually_mem_image hS h0 (hVU hz) (hV.mem_nhds hz)
  have hZV {Z : Set (ℝ × M)} (hZE : ∀ p ∈ Z, D.σ p.1 p.2 = 0 → p ∈ F₁ '' V) (p : ℝ × M)
      (hp : p ∈ Z) (hp0 : D.σ p.1 p.2 = 0) :
      ∃ z, β z.im = 1 ∧ z.re ∈ Icc x₀ (ℓ₁ / 8) ∧ F₁ z = p := by
    obtain ⟨z, hz, hzp⟩ := hZE p hp hp0
    exact ⟨z, hβR _ hz.1.le, Ioo_subset_Icc_self hz.2, hzp⟩
  have hplace' {s : ℝ} (hs : |s| ≤ R₁) {y : M}
      (h : ∃ x ∈ Ioo x₀ (ℓ₁ / 8), F₁ ⟨x, s / c₀⟩ = (s, y)) : (s, y) ∈ F₁ '' V := by
    obtain ⟨x, hx, h⟩ := h
    have hc := one_half_pos.trans_le hc₀.1
    refine ⟨_, ⟨?_, hx⟩, h⟩
    show |s / c₀| < _
    rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc]
    nlinarith [hc₀.1, abs_nonneg s]
  have hFim (z : ℂ) (_ : z.im ∈ univ) : |z.im| ≤ 2 * |(F₁ z).1| + 1 := by
    rw [hF1, abs_mul, abs_of_pos (one_half_pos.trans_le hc₀.1)]
    nlinarith [hc₀.1, abs_nonneg z.im]
  have hQ (z : ℂ) (_ : z.im ∈ univ) (hz : z.re ∈ Ioo (ℓ₁ / 8) (7 / 8 * ℓ₁)) :
      Q z = curveTerm J₀ (z + r) := (hpage z ⟨by linarith [hz.1], by linarith [hz.2]⟩).1
  have hZ' (z : ℂ) (_ : z.im ∈ univ) (hz : z.re ∈ Icc (x₁ - 2 * D.μ) (5 / 8 * ℓ₁)) :
      F₁ z ∈ D.region := (hreg z ⟨by linarith [hz.1], by linarith [hz.2]⟩).1
  have hbar' {a : ℝ} (ha : a ≤ max a₂ a₃) : IsBarrier a (2 * D.μ) univ B m x₀ x₁ :=
    ⟨hbar.le, hbar.nonpos, hbar.disjoint, fun z hz =>
      (ha.trans (le_max_left _ _)).trans (hbar.le_integral z hz), hbar.log_le_integral⟩
  refine ⟨F₁ '' V, ⟨⟨hev, fun Z hZ hZZ hZE => ?_⟩, fun hdd s hs => ⟨hev, fun Z hZ hZZ hZE => ?_⟩⟩,
    fun s hs => ⟨fun t' ht' => hplace' hs ((hplace s).1 t' ht'),
      fun r hr => hplace' hs ((hplace s).2 r hr)⟩⟩
  · have h5 := (h1 (by positivity) (by linarith [D.le]) hr hW (hbar' (le_max_left _ _)) hQ
      hS.isRetraction hk hFim (hZV hZE) hZ').mono (K' := C * K₁ ^ 6) (δ' := δ' / 2) (by positivity)
        (by gcongr; exact le_max_left _ _) (by positivity)
        (hCε.trans' (by gcongr; exact le_max_left _ _)) subset_rfl
    rw [← add_halves δ']
    refine h5.isSolvable hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self
      hS.isNormalSection hS.isRetraction hS.exists_norm_le ⟨hZ, hZZ.trans D.region_subset⟩
      ⟨D.isClosed_region, D.region_subset⟩ ⟨by positivity, by positivity, by positivity,
        by positivity⟩ ?_
    rintro s ⟨hs, -, hs0, f₀, hf₀, hsf⟩
    obtain ⟨h6, h7, h8⟩ := hsheet hB₁s f₀
    have hs1 (t : ℝ) (y : M) (h9 : D.σ t y = 0) (hy : s t y ≠ 0) : ∃ z ∈ U, F₁ z = (t, y) := by
      by_contra h10
      exact hy (hs0 t y h9 fun ⟨z, hz, hzt⟩ => h10 ⟨z, h6 z hz, hzt⟩)
    obtain ⟨η, w, e1, e2, e3, e4, e5, e6, e7⟩ := h3 D htt₂ _ ⟨f₀, hf₀, rfl⟩ s
      (h8.isSheetField hU hFU.contMDiffOn hk' h7 hs hs1 fun z hz => hsf z hz.1 hz.2)
    refine ⟨hs, fun t y h9 hy => ?_, η, w, e1, e2, e3, e4, e5,
      e6.trans (pow_le_pow_left₀ hK₂ (le_max_left _ _) 2), e7⟩
    obtain ⟨z, hz, h10⟩ := hs1 t y h9 hy
    exact h10 ▸ (hreg z (hUs hz)).1
  · have h5 := (h2 (by positivity) (by linarith [D.le]) hr hW (hbar' (le_max_right _ _)) hQ
      hS.isRetraction hk hα ⟨D.isClosed_region, D.region_subset.trans interior_subset⟩ hFim
      (hZV hZE) hZ').mono (K' := C * K₁ ^ 6) (δ' := δ' / 2) (by positivity)
        (by gcongr; exact le_max_right _ _) (hCε.trans' (by gcongr; exact le_max_right _ _))
        subset_rfl
    rw [← add_halves δ']
    refine h5.isDualSolvable hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self
      hS.isNormalSection hS.isRetraction hS.exists_norm_le ⟨D.isClosed_region, D.region_subset⟩
      ⟨hZ, hZZ.trans D.region_subset⟩ ⟨D.isClosed_region, D.region_subset⟩ ⟨by positivity,
        by positivity, by positivity, by positivity⟩ (fun i => (hs i).isTestField.1.continuous) ?_
    rintro s₀ ⟨hs₀, hs₀n, hs0, f₀, hf₀, hsf⟩
    obtain ⟨h6, h7, h8⟩ := hsheet hB₂s f₀
    have hs1 (t : ℝ) (y : M) (h9 : D.σ t y = 0) (hy : s₀ t y ≠ 0) : (t, y) ∈ D.region := by
      by_contra h10
      refine hy (hs0 t y h9 fun ⟨z, hz, hzt⟩ => h10 ?_)
      exact hzt ▸ (hreg z (hUs (h6 z hz))).1
    obtain ⟨w, a, e1, e2, e3, e4, e5⟩ := h4 hdd D htt₃ _ ⟨f₀, hf₀, rfl⟩ s₀ s
      (h8.isDualField hα hs₀ hs₀n hs1 fun φ g h9 h10 => hsf φ g h9 fun z hz hz' =>
        h10 z ⟨hz, hz'⟩) hs
    exact ⟨hs₀, hs1, w, a, e1, e2, e3, e4.trans (pow_le_pow_left₀ hK₃ (le_max_right _ _) 2), e5⟩

end SeibergWitten.HeegaardPlug
