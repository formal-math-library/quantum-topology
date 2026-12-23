/-
The surface of a holomorphic disc is closed.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck
import Canon.Lemmas.SymmetricProduct.LimitPoints

/-!
# Surfaces of discs are closed

The surface of a holomorphic disc runs in the pages, then along the lines behind the pages, and ends
on the axes of the handles. It is closed: if points of the disc tend to the basepoint, the time
tends to minus infinity, where the disc tends to a tuple of points on the curves.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.isClosed_disc`: the surface in the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.isClosed_lines`: the surface behind the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.isClosed_surface`: the whole surface.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

namespace PlugField

variable (F : PlugField o ι a b c thin T L)

/-- Between the times `1` and `2` the lines of all points but the basepoint run in the pages. -/
private theorem mem_source {p : S} (hp : p ≠ c.symm 0) {t : ℝ} (ht : t ∈ Ioo 1 2) :
    (p, t) ∈ F.page.source := by
  rw [F.page_source]
  exact ⟨hp, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => absurd ht.1 h.not_gt,
    fun h => absurd ht.2 h.not_gt⟩

/-- The height of the pages is continuous off the basepoint. -/
theorem continuousAt_height (hT : 0 < T) {p : S} (hp : p ≠ c.symm 0) :
    ContinuousAt F.height p := by
  have h₁ (q : S) (hq : (q, (3 / 2 : ℝ)) ∈ F.page.source) :
      F.height q = T / (2 * π) * Real.log ‖F.winding (F.page (q, 3 / 2))‖ := by
    have h₂ : (2 * π / T * (F.height q + (3 / 2 : ℝ) * I) : ℂ).re = 2 * π / T * F.height q := by
      have h₃ : (2 * π / T * (F.height q + (3 / 2 : ℝ) * I) : ℂ) =
          ((2 * π / T * F.height q : ℝ) : ℂ) + (2 * π / T * (3 / 2) : ℝ) * I := by
        push_cast
        ring
      rw [h₃]
      simp
    rw [F.winding_page _ hq, norm_exp, h₂, Real.log_exp]
    field_simp
  have h₂ : (p, (3 / 2 : ℝ)) ∈ F.page.source := F.mem_source hp ⟨by norm_num, by norm_num⟩
  have h₃ : ContinuousAt (fun q : S => (q, (3 / 2 : ℝ))) p := by fun_prop
  have h₄ : ContinuousAt (fun q => F.winding (F.page (q, 3 / 2))) p :=
    F.contMDiff_winding.continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun q : S => (q, (3 / 2 : ℝ))) (F.page.continuousAt h₂) h₃)
  have h₅ : F.winding (F.page (p, 3 / 2)) ≠ 0 := by
    rw [F.winding_page _ h₂]
    exact exp_ne_zero _
  refine ((h₄.norm.log (norm_ne_zero_iff.2 h₅)).const_mul (T / (2 * π))).congr ?_
  filter_upwards [h₃.eventually (F.page.open_source.mem_nhds h₂)] with q hq
  exact (h₁ q hq).symm

/-- **The surface of a disc in the pages is closed**, if at one end of the strip the tuples do not
come near the basepoint. -/
theorem isClosed_disc [T2Space M] [T2Space S] [CompactSpace S] (hT : 0 < T) {s t : ℝ} (hs : 0 < s)
    (ht : t < 1) {q : ℂ → SymmetricProductSpace S g} (hq : ContinuousOn q (re ⁻¹' Icc s t))
    {x : SymmetricProductSpace S g} (hx : Tendsto q (comap im atBot ⊓ 𝓟 (re ⁻¹' Icc s t)) (𝓝 x))
    (h0 : c.symm 0 ∉ points x) :
    IsClosed {y | ∃ ζ : ℂ, ζ.re ∈ Icc s t ∧ ∃ p ∈ points (q ζ), p ≠ c.symm 0 ∧
      discMap F.height F.page (ζ, p) = y} := by
  set E : Set (ℂ × S) := {w | w.1.re ∈ Icc s t ∧ w.2 ∈ points (q w.1) ∧ w.2 ≠ c.symm 0} with hE
  refine isClosed_iff_ultrafilter.2 fun y u hu hy => ?_
  have h₁ : discMap F.height F.page '' E ∈ u := by
    filter_upwards [hy]
    rintro _ ⟨ζ, hζ, p, hp, hp0, rfl⟩
    exact ⟨(ζ, p), ⟨hζ, hp, hp0⟩, rfl⟩
  set v := Ultrafilter.ofComapInfPrincipal h₁ with hv
  have hEv : E ∈ v := Ultrafilter.ofComapInfPrincipal_mem h₁
  have hvy : Tendsto (discMap F.height F.page) v (𝓝 y) := by
    have h₂ := Ultrafilter.ofComapInfPrincipal_eq_of_map h₁
    refine le_trans ?_ hu
    rw [← h₂]
    rfl
  obtain ⟨p, -, hp⟩ := isCompact_univ.ultrafilter_le_nhds (v.map Prod.snd) (by simp)
  have hE₁ : ∀ᶠ w in (v : Filter (ℂ × S)), w.1.re ∈ Icc s t := mem_of_superset hEv fun w hw => hw.1
  obtain ⟨r, hr, hr'⟩ := isCompact_Icc.ultrafilter_le_nhds (v.map fun w : ℂ × S => w.1.re)
    (le_principal_iff.2 hE₁)
  change Tendsto (Prod.snd : ℂ × S → S) v (𝓝 p) at hp
  change Tendsto (fun w : ℂ × S => w.1.re) v (𝓝 r) at hr'
  have h₂ : Tendsto (fun w : ℂ × S => w.1.im - F.height w.2) v (𝓝 y.1) :=
    (continuous_fst.tendsto y).comp hvy
  have h₃ : ∀ᶠ w in (v : Filter (ℂ × S)), w.2 ∈ points (q w.1) :=
    mem_of_superset hEv fun w hw => hw.2.1
  by_cases hp0 : p = c.symm 0
  · -- near the basepoint the disc is near its end
    have h₄ : Tendsto (fun w : ℂ × S => F.height w.2) v atBot :=
      F.tendsto_height.comp (tendsto_nhdsWithin_iff.2 ⟨hp0 ▸ hp,
        mem_of_superset hEv fun w hw => hw.2.2⟩)
    have h₅ : Tendsto (fun w : ℂ × S => w.1.im) v atBot :=
      (h₂.add_atBot h₄).congr fun w => by ring
    have h₆ : Tendsto (fun w : ℂ × S => q w.1) v (𝓝 x) :=
      hx.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 h₅,
        tendsto_principal.2 hE₁⟩)
    exact absurd (hp0 ▸ mem_points_of_tendsto h₆ hp h₃) h0
  have h₄ : Tendsto (fun w : ℂ × S => w.1.im) v (𝓝 (y.1 + F.height p)) :=
    (h₂.add ((F.continuousAt_height hT hp0).tendsto.comp hp)).congr fun w => by simp
  have h₅ : Tendsto (fun w : ℂ × S => w.1) v (𝓝 ⟨r, y.1 + F.height p⟩) :=
    (equivRealProdCLM.symm.continuous.tendsto (r, y.1 + F.height p)).comp (hr'.prodMk_nhds h₄)
  refine ⟨⟨r, y.1 + F.height p⟩, hr, p, mem_points_of_tendsto ((hq _ hr).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h₅, hE₁⟩)) hp h₃, hp0,
    Prod.ext (add_sub_cancel_right _ _) (tendsto_nhds_unique ?_ ((continuous_snd.tendsto y).comp
      hvy))⟩
  have h₆ := F.mem_source hp0 (t := 2 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  exact (F.page.continuousAt h₆).tendsto.comp (hp.prodMk_nhds (hr'.const_sub 2))

end PlugField

namespace AlignedField

variable {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)

/-- The points of the axis at a distance less than `B` have coordinates at the zeros. -/
theorem axis_mem_source {r : ℝ} (hr : |r| < B) : spacePoint (r, 0) ∈ (N.handle j).source := by
  have h₁ : |‖spacePoint (r, 0)‖| = |r| := by
    rw [← sq_eq_sq_iff_abs_eq_abs, norm_spacePoint_sq]
    simp
  rwa [(N.isScaled j).source_eq, mem_ball_zero_iff, ← abs_norm, h₁]

/-- The coordinates at the zeros are continuous on the axis. -/
theorem continuousAt_axis {r : ℝ} (hr : |r| < B) :
    ContinuousAt (fun r : ℝ => N.handle j (spacePoint (r, 0))) r := by
  have h₁ : Continuous fun r : ℝ => spacePoint (r, 0) := by
    unfold spacePoint
    fun_prop
  exact ContinuousAt.comp (f := fun r : ℝ => spacePoint (r, 0))
    ((N.handle j).continuousAt (N.axis_mem_source j hr)) h₁.continuousAt

/-- At the ends of the necks the lines `0` run in the axes of the handles. -/
theorem line_eq_axis (hμ : 0 < μ) (hB : H.radius 1 < B) {t : ℝ}
    (ht : t ∈ Ico (N.delay j - μ) (N.delay j)) :
    N.line j (0, t) = N.handle j (spacePoint (H.radius ((N.delay j - t) / μ), 0)) := by
  have h₁ : 0 < (N.delay j - t) / μ := div_pos (sub_pos.2 ht.2) hμ
  have h₂ : (N.delay j - t) / μ ≤ 1 := by
    rw [div_le_one hμ]
    linarith [ht.1]
  have h₃ : neckPoint w H.radius (0, (N.delay j - t) / μ) =
      spacePoint (H.radius ((N.delay j - t) / μ), 0) := by
    simp [neckPoint]
  have h₄ := N.line_eq_handle j 0 _ h₁ (by simpa using pow_pos (H.stretch_pos _) 2) <| by
    rw [h₃, ← (N.isScaled j).source_eq]
    refine N.axis_mem_source j ?_
    rw [abs_of_pos (H.radius_pos h₁.le)]
    exact (H.strictMono_radius.monotone h₂).trans_lt hB
  rw [← h₃, ← h₄]
  congr 1
  refine Prod.ext (by simp) ?_
  field_simp
  ring

/-- **The lines of a moving curve behind the pages** and the axis, at which they arrive, form a
closed set. -/
theorem isClosed_lines [T2Space M] {ξ : ℝ × ℝ → ℂ} (hμ : 0 < μ) (hB : H.radius 1 < B)
    (hξ : ContinuousOn ξ (univ ×ˢ Ico 0 (N.delay j)))
    (hD : ∀ s, ∀ t ∈ Ico 0 (N.delay j), (ξ (s, t), t) ∈ lineDomain δ μ (-δ) (N.delay j))
    (h0 : ∀ s, ∀ t ∈ Ico (N.delay j - μ) (N.delay j), ξ (s, t) = 0) :
    IsClosed ({x : ℝ × M | ∃ t ∈ Ico 0 (N.delay j), N.line j (ξ (x.1, t), t) = x.2} ∪
      {x | ∃ r ∈ Icc 0 (H.radius 0), N.handle j (spacePoint (r, 0)) = x.2}) := by
  have hR : H.radius 0 < H.radius 1 := H.strictMono_radius one_pos
  have hR0 := H.radius_pos le_rfl
  have hC : IsClosed {x : ℝ × M | ∃ r ∈ Icc 0 (H.radius 0),
      N.handle j (spacePoint (r, 0)) = x.2} := by
    have h₁ : IsCompact ((fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc 0 (H.radius 0)) :=
      isCompact_Icc.image_of_continuousOn fun r hr =>
        (N.continuousAt_axis j (by rw [abs_of_nonneg hr.1]; linarith [hr.2])).continuousWithinAt
    exact h₁.isClosed.preimage continuous_snd
  refine isClosed_iff_ultrafilter.2 fun y u hu hy => ?_
  rcases Ultrafilter.union_mem_iff.1 hy with hy | hy
  swap
  · exact .inr (isClosed_iff_ultrafilter.1 hC y u hu hy)
  have h₁ : (fun p : ℝ × ℝ => (p.1, N.line j (ξ p, p.2))) '' (univ ×ˢ Ico 0 (N.delay j)) ∈ u := by
    filter_upwards [hy]
    rintro x ⟨t, ht, hx⟩
    exact ⟨(x.1, t), ⟨trivial, ht⟩, Prod.ext rfl hx⟩
  set v := Ultrafilter.ofComapInfPrincipal h₁ with hv
  have hE : ∀ᶠ p in (v : Filter (ℝ × ℝ)), p ∈ univ ×ˢ Ico 0 (N.delay j) :=
    Ultrafilter.ofComapInfPrincipal_mem h₁
  have hvy : Tendsto (fun p : ℝ × ℝ => (p.1, N.line j (ξ p, p.2))) v (𝓝 y) := by
    refine le_trans ?_ hu
    rw [← Ultrafilter.ofComapInfPrincipal_eq_of_map h₁]
    rfl
  obtain ⟨t, ht, ht'⟩ := isCompact_Icc.ultrafilter_le_nhds (v.map (Prod.snd : ℝ × ℝ → ℝ))
    (le_principal_iff.2 (hE.mono fun p hp => Ico_subset_Icc_self hp.2))
  change Tendsto (Prod.snd : ℝ × ℝ → ℝ) v (𝓝 t) at ht'
  have h₂ : Tendsto (fun p : ℝ × ℝ => N.line j (ξ p, p.2)) v (𝓝 y.2) :=
    (continuous_snd.tendsto y).comp hvy
  have h₃ : Tendsto (fun p : ℝ × ℝ => p) v (𝓝 (y.1, t)) :=
    ((continuous_fst.tendsto y).comp hvy).prodMk_nhds ht'
  rcases ht.2.lt_or_eq with htD | rfl
  · refine .inl ⟨t, ⟨ht.1, htD⟩, tendsto_nhds_unique ?_ h₂⟩
    have h₄ : Tendsto ξ v (𝓝 (ξ (y.1, t))) :=
      (hξ _ ⟨trivial, ht.1, htD⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h₃, hE⟩)
    exact ((N.isLineStrip j).contMDiffAt _ (hD y.1 t ⟨ht.1, htD⟩)).continuousAt.tendsto.comp
      (h₄.prodMk_nhds ht')
  · -- at the end the lines run into the axis
    refine .inr ⟨H.radius 0, ⟨hR0.le, le_rfl⟩, tendsto_nhds_unique ?_ h₂⟩
    have h₄ : Tendsto (fun p : ℝ × ℝ => H.radius ((N.delay j - p.2) / μ)) v (𝓝 (H.radius 0)) := by
      have h₅ := (ht'.const_sub (N.delay j)).div_const μ
      rw [sub_self, zero_div] at h₅
      exact (H.contDiff_radius.continuous.tendsto 0).comp h₅
    refine ((N.continuousAt_axis j (by rw [abs_of_pos hR0]; linarith)).tendsto.comp h₄).congr' ?_
    filter_upwards [hE, ht'.eventually (lt_mem_nhds (sub_lt_self _ hμ))] with p hp hp'
    rw [Function.comp_apply, ← N.line_eq_axis j hμ hB ⟨hp'.le, hp.2.2⟩,
      h0 p.1 p.2 ⟨hp'.le, hp.2.2⟩]

variable {N} {K κ ℓ η : ℝ} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- At the ends of the pages the strips about the curves are in the collars. -/
theorem IsGuided.mul_height_le {q : ℂ → SymmetricProductSpace S g} (h : N.IsGuided K κ ℓ η q G ξ V)
    (hμ : 0 < μ) (hη : 0 < η) (hj : 0 < N.delay j) : η * N.height j 0 ≤ δ := by
  have h₁ : Tendsto (fun t => η * N.height j t) (𝓝[>] 0) (𝓝 (η * N.height j 0)) := by
    have h₂ : Continuous fun t => η * N.height j t := by
      have := H.contDiff_stretch.continuous
      unfold height neckHeight
      fun_prop
    exact (h₂.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h₁ ?_
  filter_upwards [Ioo_mem_nhdsGT hj] with t ht
  have h₂ : 0 < η * N.height j t :=
    mul_pos hη (mul_pos (pow_pos hμ 2) (pow_pos (H.stretch_pos _) 2))
  have h₃ : |((η * N.height j t : ℝ) * I : ℂ).im| = η * N.height j t := by
    rw [im_ofReal_mul, I_im, mul_one, abs_of_pos h₂]
  have h₄ := (h.mem_lineDomain j ((η * N.height j t : ℝ) * I, t) ht h₃.le).2
  rw [h₃] at h₄
  exact h₄.le.trans (mul_exp_max_le
    ((mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (h₂.trans h₄)).le hμ t)

/-- The strips about the curves are in the domains of the lines. -/
theorem IsGuided.mem_lineDomain_of_lt {q : ℂ → SymmetricProductSpace S g}
    (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) {z : ℂ} {t : ℝ} (ht : t ∈ Ico 0 (N.delay j))
    (hz : |z.im| < η * N.height j t) : (z, t) ∈ lineDomain δ μ (-δ) (N.delay j) := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · -- at the end of the page
    have h₁ := hz.trans_le (h.mul_height_le j hμ ((mul_pos_iff_of_pos_right
      (mul_pos (pow_pos hμ 2) (pow_pos (H.stretch_pos _) 2))).1 ((abs_nonneg _).trans_lt hz)) ht.2)
    exact ⟨⟨neg_neg_of_pos ((abs_nonneg _).trans_lt h₁), ht.2⟩, by simpa using h₁⟩
  · exact h.mem_lineDomain j _ ⟨ht0, ht.2⟩ hz.le

/-- The curves run in the domains of the lines. -/
theorem IsGuided.curve_mem {q : ℂ → SymmetricProductSpace S g} (h : N.IsGuided K κ ℓ η q G ξ V)
    (hμ : 0 < μ) (s : ℝ) {t : ℝ} (ht : t ∈ Ico 0 (N.delay j)) :
    |(ξ j (s, t)).im| < η * N.height j t ∧
      (ξ j (s, t), t) ∈ lineDomain δ μ (-δ) (N.delay j) := by
  have h₁ := ((h.isGuide j).norm_curve_le s t ht).1
  have h₂ : 0 < N.height j t := mul_pos (pow_pos hμ 2) (pow_pos (H.stretch_pos _) 2)
  have h₃ : |(ξ j (s, t)).im| < η * N.height j t := by
    linarith [mul_lt_mul_of_pos_right h.mul_lt h₂, abs_nonneg (ξ j (s, t)).im,
      abs_nonneg (fderiv ℝ (ξ j) (s, t) (1, 0)).im]
  exact ⟨h₃, h.mem_lineDomain_of_lt j hμ ht h₃⟩

/-- **The surface of a disc is closed.** -/
theorem IsGuided.isClosed_surface [RiemannSurface S] [CompactSpace S] [T2Space M]
    (hD : IsPlugDiagram a b c T) {x y : SymmetricProductSpace S g}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : N.IsGuided K κ ℓ η (fun ζ => stripForm u (ζ.re, ζ.im)) G ξ V) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B) :
    IsClosed (N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) ξ) := by
  have hl : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2]
  -- the part in the pages
  have h₁ (ζ : ℂ) : ((ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ)).re =
      (ζ.re - ε + μ) / (1 - 2 * ε + 2 * μ) := by
    rw [div_ofReal_re, sub_re, ofReal_re]
    ring
  have h₂ (ζ : ℂ) : ((ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ)).im =
      ζ.im / (1 - 2 * ε + 2 * μ) := by
    rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
  have h₃ {ζ : ℂ} (hζ : ζ.re ∈ Icc ε (1 - ε)) :
      ((ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ)).re ∈ Icc (0 : ℝ) 1 := by
    rw [h₁]
    exact ⟨div_nonneg (by linarith [hζ.1]) hl.le, (div_le_one hl).2 (by linarith [hζ.2])⟩
  have h₄ : Continuous fun ζ : ℂ => (ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ) := by fun_prop
  have h₅ := F.isClosed_disc (s := ε) (t := 1 - ε) (by linarith [hD.lt]) hε.1 (by linarith [hε.1])
    (q := narrowDisc ε μ fun ζ => stripForm u (ζ.re, ζ.im)) (x := x) ?_ ?_ ?_
  · -- the lines and the axes
    have h₆ (j : Fin g ⊕ Fin g) := N.isClosed_lines j (ξ := ξ j) hμ ?_ ?_ ?_
      (h.isGuide j).curve_eq_zero
    · convert h₅.union (isClosed_iUnion_of_finite h₆) using 1
      ext z
      simp only [surface, mem_union, mem_iUnion, mem_ofPred_eq, exists_or, or_assoc]
    · have := H.strictMono_radius.monotone (by linarith : (1 : ℝ) ≤ d + 1)
      linarith
    · exact (h.isGuide j).contDiffOn_curve.continuousOn.mono
        (prod_mono_right (Ico_subset_Ioo_left (neg_neg_of_pos hℓ)))
    · exact fun s t ht => (h.curve_mem j hμ s ht).2
  · exact (StripDisc.continuousOn_stripForm u).comp
      (continuous_re.prodMk continuous_im |>.comp h₄).continuousOn fun ζ hζ => ⟨h₃ hζ, trivial⟩
  · refine (GLUB.tendsto_stripForm_atBot hu).comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_,
      tendsto_principal.2 ?_⟩)
    · refine ((tendsto_comap.atBot_div_const hl).mono_left inf_le_left).congr fun ζ => ?_
      exact (h₂ ζ).symm
    · exact mem_inf_of_right fun ζ hζ => ⟨h₃ hζ, trivial⟩
  · obtain ⟨f, hf, hx⟩ : x ∈ torus (range ∘ a) :=
      hu.1 ⟨-I, by simp⟩ rfl ▸ hu.2.2.1 ⟨-I, by simp⟩ (by simp) (by simp)
    rw [← hx]
    intro h0
    obtain ⟨k, hk⟩ := mem_points_mk.1 h0
    exact disjoint_left.1 (hD.disjoint_lower k) (hk ▸ hf k) ⟨0, by simp, rfl⟩

end AlignedField

end SeibergWitten.HeegaardPlug
