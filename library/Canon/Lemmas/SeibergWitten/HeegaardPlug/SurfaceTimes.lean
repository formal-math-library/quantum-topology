/-
The times of the points of the surface of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSetting
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedTime

/-!
# The times of the surface of a disc

The points of the surface of a holomorphic disc have a complex time. Its real part is zero except
over the middle of the pages. Therefore functions of the time can tell the parts of the surface.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_function_of_times`
* `SeibergWitten.HeegaardPlug.DiscSetting.exists_winding_eq`
-/

open Complex FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set SymmetricProductSpace
open Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

/-- **Functions of the time** on the three-manifold, cut off near the short orbit. -/
theorem PlugField.exists_function_of_times [T2Space M] [CompactSpace M]
    (F : PlugField o ι a b c thin T L) (hT : 0 < T) {J J' : Set ℝ} (hJ : IsCompact J)
    (hJ' : IsOpen J') (hJJ' : J ⊆ J') : ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧
      (∀ (y : M) (h t : ℝ), F.winding y = exp (2 * π / T * (h + t * I)) → 0 ≤ h → t ∈ J →
        ∀ᶠ z in 𝓝 y, f z = 1) ∧
      ∀ y, (∀ h t : ℝ, F.winding y = exp (2 * π / T * (h + t * I)) → t ∈ J' →
        ‖F.winding y‖ ≤ 1 / 2) → ∀ᶠ z in 𝓝 y, f z = 0 := by
  have hω := F.contMDiff_winding.continuous
  have h0 : (2 * π / T : ℂ) ≠ 0 := div_ne_zero (by simp) (ofReal_ne_zero.2 hT.ne')
  obtain ⟨R, hR⟩ := F.exists_norm_winding_le
  let E (p : ℝ × ℝ) : ℂ := p.1 * exp (2 * π / T * (p.2 * I))
  have hE (p : ℝ × ℝ) (hp : 0 ≤ p.1) : ‖E p‖ = p.1 := by
    have h1 : (2 * π / T * (p.2 * I) : ℂ) = ((2 * π / T * p.2 : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [norm_mul, h1, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hp]
  have hE' (h t : ℝ) : exp (2 * π / T * (h + t * I)) = E (Real.exp (2 * π / T * h), t) := by
    rw [mul_add, exp_add]
    simp [E]
  have hK : IsCompact (E '' Icc 1 R ×ˢ J) :=
    (isCompact_Icc.prod hJ).image (by fun_prop)
  have hU : IsOpen (exp '' ((fun z : ℂ => 2 * π / T * z) '' (im ⁻¹' J'))) :=
    isOpenMap_exp _ ((Homeomorph.mulLeft₀ _ h0).isOpenMap _ (hJ'.preimage continuous_im))
  have hU' : IsOpen {y | 1 / 2 < ‖F.winding y‖} := isOpen_lt continuous_const hω.norm
  obtain ⟨f, hf0, hf1, hfI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    ((hU.preimage hω).inter hU').isClosed_compl (hK.isClosed.preimage hω) <|
      disjoint_compl_left_iff_subset.2 <| by
      rintro y ⟨p, hp, hpy⟩
      have hp1 : 0 < p.1 := one_pos.trans_le hp.1.1
      have h1 : Real.exp (2 * π / T * (T / (2 * π) * Real.log p.1)) = p.1 := by
        rw [← mul_assoc, div_mul_div_cancel₀' (by positivity), div_self hT.ne', one_mul,
          Real.exp_log hp1]
      refine ⟨⟨_, ⟨⟨T / (2 * π) * Real.log p.1, p.2⟩, hJJ' hp.2, rfl⟩, ?_⟩, ?_⟩
      · have h2 := hE' (T / (2 * π) * Real.log p.1) p.2
        rw [h1] at h2
        rw [← hpy, ← h2]
        exact congrArg (fun z => exp (2 * π / T * z)) (mk_eq_add_mul_I _ _)
      · change 1 / 2 < ‖F.winding y‖
        rw [← hpy, hE p hp1.le]
        linarith [hp.1.1]
  rw [eventually_nhdsSet_iff_forall] at hf0 hf1
  refine ⟨f, f.contMDiff, hfI, fun y h t hy hh ht => hf1 y ⟨(Real.exp (2 * π / T * h), t),
    ⟨⟨Real.one_le_exp (by positivity), ?_⟩, ht⟩, by rw [hy, hE']⟩, fun y hy => hf0 y fun h => ?_⟩
  · have h1 := hR y
    rwa [hy, hE', hE _ (Real.exp_pos _).le] at h1
  · obtain ⟨⟨_, ⟨z, hz, rfl⟩, h1⟩, h2⟩ := h
    exact absurd (hy z.re z.im (by rw [re_add_im]; exact h1.symm) hz) (not_le.2 h2)

variable [RiemannSurface S] [Nonempty S] {F : PlugField o ι a b c thin T L} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ}
  {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- **The complex times of the surface** of a disc. The real part is zero near the edges of the
pages and behind them. -/
theorem DiscSetting.exists_winding_eq (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) (hμ : D.μ ≤ ℓ / 16) {p : ℝ × M}
    (hp : p ∈ D.surface) : ∃ h τ : ℝ, F.winding p.2 = exp (2 * π / T * (h + τ * I)) ∧
      τ ∈ Ioo (3 / 4) (9 / 4) ∧
      (min (2 - ε - τ) (τ - 1 - ε) ≤ (1 - 2 * ε) * (ℓ / 4) → h = 0) := by
  have hε := hP.mem_Ioc
  have hℓ := hP.edge_mem_Ioc
  have hδ : 0 < δ := hℓ.1.trans_le hP.edge_le
  have hμ0 := D.pos
  have hpage {x : S} {τ : ℝ} (hx : (x, τ) ∈ F.page.source) : τ ∈ Ioo (3 / 4) (9 / 4) :=
    (F.page_source ▸ hx : (x, τ) ∈ pageDomain a b {c.symm 0} (3 / 4) (9 / 4)).2.1
  obtain (⟨ζ, hζ, x, hx, hxc, rfl⟩ | ⟨j, t', ht', h1⟩) | ⟨j, r, hr, h1⟩ := hp
  · -- over the pages
    have h1 : (x, 2 - ζ.re) ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo hxc
      ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩
    refine ⟨F.height x, 2 - ζ.re, F.winding_page _ h1, hpage h1, fun h2 => ?_⟩
    set x' := min (2 - ε - (2 - ζ.re)) (2 - ζ.re - 1 - ε) with hx'
    have h3 : 0 ≤ x' := le_min (by linarith [hζ.1]) (by linarith [hζ.2])
    obtain ⟨i⟩ : Nonempty (Fin g) := by
      obtain ⟨q', hq'⟩ := mk_surjective (narrowDisc ε D.μ q ζ)
      rw [← hq', mem_points_mk] at hx
      exact hx.nonempty
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin g ⊕ Fin g, 1 / 2 + zeroSign j₀ * (1 / 2 - ε + -x') = ζ.re := by
      rcases min_choice (2 - ε - (2 - ζ.re)) (2 - ζ.re - 1 - ε) with h4 | h4
      · exact ⟨.inr i, by rw [hx', h4, show zeroSign (.inr i) = -1 from rfl]; ring⟩
      · exact ⟨.inl i, by rw [hx', h4, show zeroSign (.inl i) = 1 from rfl]; ring⟩
    have h4 : -x' ∈ Ioc (-ℓ) 0 := ⟨by nlinarith [hε.1, hℓ.1], by linarith⟩
    have h5 : (⟨1 / 2 + zeroSign j₀ * (1 / 2 - ε + -x'), ζ.im⟩ : ℂ) = ζ := Complex.ext hj₀ rfl
    obtain ⟨j, -, hj⟩ := (D.isDiscSection.isGuided.points_eq j₀ ζ.im _ h4 x).1 (h5.symm ▸ hx)
    rw [D.isDiscSection.curve_eq j _ _ h4] at hj
    rw [hj]
    refine D.field.height_eq_zero j _ ((hP.norm_le j _ ?_).1.trans_lt (half_lt_self hδ))
    have h6 : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [hε.2]
    rw [div_ofReal_re, add_re, sub_re, re_ofReal_mul, I_re, mul_zero, add_zero, ofReal_re,
      ofReal_re]
    refine ⟨div_pos (by linarith) h6, (div_lt_iff₀ h6).2 ?_⟩
    nlinarith [hε.2, hℓ.1]
  · -- on the lines
    have h2 := (D.isDiscSection.isGuided.curve_mem j hμ0 p.1 ht').2
    obtain ⟨τ, h3, h4⟩ := D.field.exists_page_eq_line j _ h2
    refine ⟨0, τ, ?_, hpage h3, fun _ => rfl⟩
    rw [← h1, ← h4, F.winding_page _ h3, D.field.height_eq_zero j _ (h2.2.trans_le
      (mul_le_of_le_one_right hδ.le (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
        (by linarith [le_max_right t' 0]) hμ0.le))))]
  · -- on the rays
    obtain rfl | hr0 := hr.1.eq_or_lt
    · obtain ⟨τ, hτ, h2⟩ := F.winding_handles _ (D.field.handle_zero_mem_handles j)
      refine ⟨0, τ, ?_, hτ, fun _ => rfl⟩
      rw [← h1, spacePoint_zero, h2, ofReal_zero, zero_add]
    · have h2 : r < D.size := by
        have h3 := H.strictMono_radius (show 0 < d + 1 by linarith [hP.two_lt])
        rw [D.isRaised.radius_eq] at hr
        linarith [hr.2, D.radius_le]
      obtain ⟨τ, h3, h4⟩ := D.field.exists_page_eq_axis j r ⟨hr0, h2⟩
      refine ⟨0, τ, ?_, hpage h3, fun _ => rfl⟩
      rw [← h1, ← h4, F.winding_page _ h3, D.field.height_eq_zero j 0 (by simpa using hδ)]

/-- The points of the surface over the pages are the points of the tuples. -/
theorem DiscSetting.mem_points_of_mem_surface (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) {s : ℝ} {x : S × ℝ}
    (hx : x ∈ F.page.source) (hx2 : x.2 ∈ Ioo (1 + ε) (2 - ε)) (h : (s, F.page x) ∈ D.surface) :
    x.1 ∈ points (narrowDisc ε D.μ q ⟨2 - x.2, s + F.height x.1⟩) := by
  have h2 := D.field.page_notMem D.pos D.page_notMem hx hx2
  have hε := hP.mem_Ioc
  obtain (⟨ζ, hζ, p, hp, hpc, h3⟩ | ⟨j, t', ht', h3⟩) | ⟨j, r, hr, h3⟩ := h
  · have h4 : (p, 2 - ζ.re) ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo hpc
      ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩
    obtain rfl : (p, 2 - ζ.re) = x := F.page.injOn h4 hx (congrArg Prod.snd h3)
    have h5 : ζ.im - F.height p = s := congrArg Prod.fst h3
    have h6 : (⟨2 - (2 - ζ.re), s + F.height p⟩ : ℂ) = ζ :=
      Complex.ext (sub_sub_cancel _ _) (by rw [← h5, sub_add_cancel])
    exact h6.symm ▸ hp
  · exact (h2 j (.inr ⟨_, ⟨(D.isDiscSection.isGuided.curve_mem j D.pos s ht').2, ht'.1⟩, h3⟩)).elim
  · refine (h2 j (.inl ?_)).elim
    rw [← show D.field.handle j (spacePoint (r, 0)) = F.page x from h3]
    refine (D.field.handle j).map_source (D.field.axis_mem_source j ?_)
    rw [D.isRaised.radius_eq] at hr
    rw [abs_of_nonneg hr.1]
    linarith [hr.2, D.radius_le, H.strictMono_radius (show 0 < d + 1 by linarith [hP.two_lt])]

end SeibergWitten.HeegaardPlug
