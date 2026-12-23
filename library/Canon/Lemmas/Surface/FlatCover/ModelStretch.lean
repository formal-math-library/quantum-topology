/-
The square of a map stretching a pair of measured foliations stretches its flat model.
-/
import Canon.Lemmas.Surface.FlatCover.ModelExists
import Canon.Lemmas.Surface.ComplementConnected
import Mathlib.Analysis.Complex.Convex

/-!
# Stretch maps of the flat model

A map which stretches a pair of measured foliations reads as `(x, y) ↦ (σ c x + a, τ y / c + b)`
in natural coordinates.  The product `σ τ` does not depend on the coordinates and is constant
because the surface stays connected without its singular points, so the square of the map reads
as `± (c² x, y / c²)` up to translations.

* `Surface.FlatStars.isPreconnected_compl_singular`: the regular part is preconnected.
* `Surface.FlatModel.isStretch_of_reading`, `Surface.FlatModel.IsStretch.rotate`.
* `Surface.isStretch_trans_self`: the square of a stretched map and its inverse.
-/

open Complex Filter Topology Set Metric

namespace Surface

/-! ### Stretch maps from their readings -/

namespace FlatModel

variable {S : Type*} [TopologicalSpace S] {M : FlatModel S}

/-- A map which reads as `± (k x, y / k) + d` near every regular point is a stretch map. -/
theorem isStretch_of_reading {ψ : S ≃ₜ S} {k : ℝ} (hk : k ≠ 0)
    (h : ∀ e ∈ M.charts, ∀ x ∈ e.source, ∃ e' ∈ M.charts, ψ x ∈ e'.source ∧
      ∃ (σ : ℤˣ) (d : ℂ), ∀ᶠ w in 𝓝 x,
        e' (ψ w) = ((σ : ℤ) : ℂ) * ⟨k * (e w).re, (e w).im / k⟩ + d) :
    M.IsStretch ψ k := by
  rintro f U hf _ ⟨z, hz, rfl⟩
  obtain ⟨e, he, σ, c, hs, hev⟩ := hf z hz
  obtain ⟨e', he', hs', τ, d, hτ⟩ := h e he _ hs
  have hz' : (⟨k * z.re / k, z.im / k * k⟩ : ℂ) = z :=
    Complex.ext (mul_div_cancel_left₀ _ hk) (div_mul_cancel₀ _ hk)
  refine ⟨e', he', τ * σ, ((τ : ℤ) : ℂ) * ⟨k * c.re, c.im / k⟩ + d,
    by simpa only [hz'] using hs', ?_⟩
  have hcont : Tendsto (fun w : ℂ => (⟨w.re / k, w.im * k⟩ : ℂ))
      (𝓝[(fun z : ℂ => (⟨k * z.re, z.im / k⟩ : ℂ)) '' U] ⟨k * z.re, z.im / k⟩) (𝓝[U] z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun w : ℂ => (⟨w.re / k, w.im * k⟩ : ℂ) := by
        have h1 : (fun w : ℂ => (⟨w.re / k, w.im * k⟩ : ℂ)) = fun w =>
            ((w.re / k : ℝ) : ℂ) + ((w.im * k : ℝ) : ℂ) * I :=
          funext fun w => Complex.mk_eq_add_mul_I _ _
        rw [h1]
        fun_prop
      simpa only [hz'] using this.tendsto (⟨k * z.re, z.im / k⟩ : ℂ)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      obtain ⟨u, hu, rfl⟩ := hw
      have : (⟨k * u.re / k, u.im / k * k⟩ : ℂ) = u :=
        Complex.ext (mul_div_cancel_left₀ _ hk) (div_mul_cancel₀ _ hk)
      rwa [this]
  have hψ : ∀ᶠ y in 𝓝[U] z, e' (ψ (f y)) =
      ((τ : ℤ) : ℂ) * ⟨k * (e (f y)).re, (e (f y)).im / k⟩ + d ∧ ψ (f y) ∈ e'.source :=
    (IsNatural.continuousWithinAt hf hz).eventually
      (hτ.and (ψ.continuous.continuousAt.eventually (e'.open_source.mem_nhds hs')))
  filter_upwards [hcont.eventually (hev.and hψ)] with w ⟨⟨_, hw⟩, ⟨hw', hw''⟩⟩
  refine ⟨hw'', ?_⟩
  rw [hw', hw]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
    · apply Complex.ext <;> simp <;> field_simp <;> ring

/-- A stretch map stretches the model with the foliations exchanged by the inverse factor. -/
theorem IsStretch.rotate {φ : S ≃ₜ S} {c : ℝ} (h : M.IsStretch φ c) :
    M.rotate.IsStretch φ c⁻¹ := by
  intro f U hf
  have h1 := h _ _ (FlatCover.isNatural_turnChart.1 hf)
  refine FlatCover.isNatural_turnChart.2 ?_
  convert h1 using 1
  · refine funext fun z => congrArg φ (congrArg f ?_)
    exact Complex.ext (by simp) (by simp; ring)
  · rw [image_image, image_image]
    refine image_congr fun z _ => ?_
    apply Complex.ext <;> simp <;> ring

end FlatModel

/-! ### The regular part is connected -/

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {F : TransverseMeasuredFoliations ι}

namespace FlatStars

/-- The surface without its singular points is preconnected. -/
theorem isPreconnected_compl_singular [T2Space Sbar] [PreconnectedSpace Sbar]
    (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite) (M : FlatStars F) :
    IsPreconnected F.singularᶜ := by
  have key : ∀ T : Set Sbar, T.Finite → T ⊆ flatSpecial F → IsPreconnected Tᶜ := by
    intro T hT
    induction T, hT using Set.Finite.induction_on with
    | empty => exact fun _ => by simpa using isPreconnected_univ
    | @insert q T hqT hTfin ih =>
      intro hsub
      rw [show (insert q T)ᶜ = Tᶜ \ {q} by ext; simp [and_comm]]
      obtain ⟨d, hd, hdsub⟩ := nhds_basis_ball.mem_iff.1
        ((M.star ⟨q, hsub (mem_insert _ _)⟩).open_target.mem_nhds
          (M.apply_self ⟨q, _⟩ ▸ (M.star _).map_source (M.mem_source ⟨q, hsub (mem_insert _ _)⟩)))
      set e := M.star ⟨q, hsub (mem_insert _ _)⟩ with he
      have hq0 : e q = 0 := M.apply_self ⟨q, _⟩
      have hqs : q ∈ e.source := M.mem_source ⟨q, _⟩
      refine isPreconnected_diff_singleton_of_isOpen (ih ((subset_insert _ _).trans hsub))
        (e.isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := d)))
        ⟨hqs, by simpa [hq0] using hd⟩ ?_ ?_
      · rintro y ⟨hy, -⟩ hyT
        have hyq := M.eq_of_mem_source hy
          (M.mem_source ⟨y, hsub (mem_insert_of_mem _ hyT)⟩)
        exact hqT ((show q = y from congrArg Subtype.val hyq) ▸ hyT)
      · have himg : (e.source ∩ e ⁻¹' ball 0 d) \ {q} = e.symm '' (ball 0 d \ {0}) := by
          refine Subset.antisymm ?_ ?_
          · rintro y ⟨⟨hy, hyd⟩, hyq⟩
            exact ⟨e y, ⟨hyd, fun h => hyq (e.injOn hy hqs (by rw [h, hq0]))⟩, e.left_inv hy⟩
          · rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
            refine ⟨⟨e.map_target (hdsub hu), by simpa [e.right_inv (hdsub hu)] using hu⟩,
              fun h => hu0 ?_⟩
            rw [← e.right_inv (hdsub hu), h, hq0]
            exact mem_singleton _
        rw [himg]
        refine IsPreconnected.image ?_ _ (e.symm.continuousOn.mono fun u hu => hdsub hu.1)
        have hexp : ball (0 : ℂ) d \ {0} = exp '' {w | w.re < Real.log d} := by
          ext u
          refine ⟨fun ⟨hu, hu0⟩ => ⟨log u, ?_, exp_log hu0⟩, ?_⟩
          · show (log u).re < _
            rw [log_re]
            exact Real.log_lt_log (norm_pos_iff.2 hu0) (mem_ball_zero_iff.1 hu)
          · rintro ⟨w, hw, rfl⟩
            refine ⟨mem_ball_zero_iff.2 ?_, exp_ne_zero _⟩
            rw [norm_exp, ← Real.exp_log hd]
            exact Real.exp_lt_exp.2 hw
        rw [hexp]
        exact (convex_halfSpace_re_lt _).isPreconnected.image _ continuous_exp.continuousOn
  rw [← hι.isInducing.isPreconnected_image]
  convert key _ ((F.finite_singular.image ι).union hfin) subset_rfl using 1
  ext y
  simp only [mem_image, mem_compl_iff, mem_union, not_or, mem_range, not_not]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun ⟨x', hx', e⟩ => hx (hι.injective e ▸ hx'), x, rfl⟩
  · rintro ⟨h1, x, rfl⟩
    exact ⟨x, fun hx => h1 ⟨x, hx, rfl⟩, rfl⟩

end FlatStars

/-! ### The sign of a stretched map -/

/-- The product of the two signs of a stretched map does not depend on the coordinates. -/
theorem stretch_sign_eq {φ : S ≃ₜ S} {c : ℝ} (hc : c ≠ 0) {x : S}
    {e e' f f' : OpenPartialHomeomorph S ℂ} (he : e ∈ F.charts) (he' : e' ∈ F.charts)
    (hf : f ∈ F.charts) (hf' : f' ∈ F.charts) (hex : x ∈ e.source) (hfx : x ∈ f.source)
    (hex' : φ x ∈ e'.source) (hfx' : φ x ∈ f'.source) {σ τ σ' τ' : ℤˣ} {a b a' b' : ℝ}
    (h : ∀ᶠ w in 𝓝 x, (e' (φ w)).re = (σ : ℤ) * c * (e w).re + a ∧
      (e' (φ w)).im = (τ : ℤ) * c⁻¹ * (e w).im + b)
    (h' : ∀ᶠ w in 𝓝 x, (f' (φ w)).re = (σ' : ℤ) * c * (f w).re + a' ∧
      (f' (φ w)).im = (τ' : ℤ) * c⁻¹ * (f w).im + b') :
    σ * τ = σ' * τ' := by
  obtain ⟨ρ, r, hρ⟩ := F.compatible e he f hf x ⟨hex, hfx⟩
  obtain ⟨ρ', r', hρ'⟩ := F.compatible e' he' f' hf' (φ x) ⟨hex', hfx'⟩
  have hall := (h.and h').and (hρ.and (φ.continuous.continuousAt.eventually hρ'))
  rw [← e.left_inv hex] at hall
  have hz := ((e.continuousAt_symm (e.map_source hex)).eventually hall).and
    (e.open_target.mem_nhds (e.map_source hex))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hz
  set t : ℝ := r₀ / 2
  have ht : t ≠ 0 := (half_pos hr₀).ne'
  have hval : ∀ z ∈ ball (e x) r₀,
      ((σ' : ℤ) : ℝ) * c * (((ρ : ℤ) : ℝ) * z.re + r.re) + a' =
          ((ρ' : ℤ) : ℝ) * ((σ : ℤ) * c * z.re + a) + r'.re ∧
        ((τ' : ℤ) : ℝ) * c⁻¹ * (((ρ : ℤ) : ℝ) * z.im + r.im) + b' =
          ((ρ' : ℤ) : ℝ) * ((τ : ℤ) * c⁻¹ * z.im + b) + r'.im := by
    intro z hzb
    obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩, h7⟩ := hball z hzb
    rw [h6, h5, e.right_inv h7] at h3 h4
    rw [e.right_inv h7] at h1 h2
    simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, zero_mul, sub_zero,
      add_zero] at h3 h4
    rw [h1] at h3
    rw [h2] at h4
    exact ⟨h3.symm, h4.symm⟩
  have h0 := hval _ (mem_ball_self hr₀)
  have h1 := hval (e x + (t : ℂ)) (by simp [t, abs_of_pos hr₀, hr₀])
  have h2 := hval (e x + (t : ℂ) * I) (by simp [t, abs_of_pos hr₀, hr₀])
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one,
    sub_zero, add_zero] at h0 h1 h2
  have e1 : ((σ' : ℤ) : ℝ) * (ρ : ℤ) = (ρ' : ℤ) * (σ : ℤ) :=
    mul_right_cancel₀ (mul_ne_zero hc ht) (by linear_combination h1.1 - h0.1)
  have e2 : ((τ' : ℤ) : ℝ) * (ρ : ℤ) = (ρ' : ℤ) * (τ : ℤ) :=
    mul_right_cancel₀ (mul_ne_zero (inv_ne_zero hc) ht) (by linear_combination h2.2 - h0.2)
  norm_cast at e1 e2
  have hu : ∀ u : ℤˣ, u * u = 1 := Int.units_mul_self
  calc σ * τ = (ρ' * σ) * (ρ' * τ) := by rw [mul_mul_mul_comm, hu, one_mul]
    _ = (σ' * ρ) * (τ' * ρ) := by rw [← e1, ← e2]
    _ = σ' * τ' := by rw [mul_mul_mul_comm, hu, mul_one]

/-- The product of the two signs of a stretched map is the same at all points. -/
theorem exists_stretch_sign (hF : IsPreconnected F.singularᶜ) {φ : S ≃ₜ S} {c : ℝ} (hc : c ≠ 0)
    (hφ : F.IsStretchedBy φ c) : ∃ δ : ℤˣ, ∀ e ∈ F.charts, ∀ e' ∈ F.charts, ∀ x ∈ e.source,
      φ x ∈ e'.source → ∃ (σ : ℤˣ) (a b : ℝ), ∀ᶠ w in 𝓝 x,
        (e' (φ w)).re = (σ : ℤ) * c * (e w).re + a ∧
          (e' (φ w)).im = ((δ * σ : ℤˣ) : ℤ) * c⁻¹ * (e w).im + b := by
  let A : ℤˣ → Set S := fun δ => {x | ∃ e ∈ F.charts, ∃ e' ∈ F.charts, x ∈ e.source ∧
    φ x ∈ e'.source ∧ ∃ (σ : ℤˣ) (a b : ℝ), ∀ᶠ w in 𝓝 x,
      (e' (φ w)).re = (σ : ℤ) * c * (e w).re + a ∧
        (e' (φ w)).im = ((δ * σ : ℤˣ) : ℤ) * c⁻¹ * (e w).im + b}
  have hA : ∀ δ, IsOpen (A δ) := fun δ => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro x ⟨e, he, e', he', hx, hx', σ, a, b, h⟩
    filter_upwards [eventually_eventually_nhds.2 h, e.open_source.mem_nhds hx,
      φ.continuous.continuousAt.eventually (e'.open_source.mem_nhds hx')] with w hw hwe hwe'
    exact ⟨e, he, e', he', hwe, hwe', σ, a, b, hw⟩
  have hA' : ∀ δ δ', δ ≠ δ' → Disjoint (A δ) (A δ') := fun δ δ' hne => by
    refine disjoint_left.2 ?_
    rintro x ⟨e, he, e', he', hx, hx', σ, a, b, h⟩ ⟨f, hf, f', hf', hy, hy', σ', a', b', h'⟩
    refine hne ?_
    have := stretch_sign_eq hc he he' hf hf' hx hy hx' hy' h h'
    rwa [mul_left_comm, Int.units_mul_self, mul_one, mul_left_comm, Int.units_mul_self,
      mul_one] at this
  have hcover : F.singularᶜ ⊆ A 1 ∪ A (-1) := fun x hx => by
    obtain ⟨e, he, hxe⟩ := F.exists_chart x hx
    obtain ⟨e', he', hxe'⟩ := F.exists_chart (φ x) fun hs =>
      hx (φ.injective.mem_set_image.1 (hφ.1.symm ▸ hs))
    obtain ⟨σ, τ, a, b, h⟩ := hφ.2 e he e' he' x hxe hxe'
    have hmem : x ∈ A (τ * σ) := ⟨e, he, e', he', hxe, hxe', σ, a, b, by
      rwa [mul_assoc, Int.units_mul_self, mul_one]⟩
    rcases Int.units_eq_one_or (τ * σ) with hh | hh <;> rw [hh] at hmem
    · exact Or.inl hmem
    · exact Or.inr hmem
  obtain ⟨δ, hδ⟩ : ∃ δ, F.singularᶜ ⊆ A δ := by
    by_cases h : (F.singularᶜ ∩ A 1).Nonempty
    · exact ⟨1, hF.subset_left_of_subset_union (hA 1) (hA (-1)) (hA' _ _ (by decide)) hcover h⟩
    · exact ⟨-1, fun x hx => (hcover hx).resolve_left fun hx' => h ⟨x, hx, hx'⟩⟩
  refine ⟨δ, fun e he e' he' x hx hx' => ?_⟩
  obtain ⟨f, hf, f', hf', hy, hy', σ', a', b', h'⟩ :=
    hδ fun hs => disjoint_left.1 (F.disjoint_singular e he) hx hs
  obtain ⟨σ, τ, a, b, h⟩ := hφ.2 e he e' he' x hx hx'
  have := stretch_sign_eq hc he he' hf hf' hx hy hx' hy' h h'
  rw [mul_left_comm, Int.units_mul_self, mul_one] at this
  obtain rfl : τ = δ * σ := by
    rw [← this, mul_comm σ, mul_assoc, Int.units_mul_self, mul_one]
  exact ⟨σ, a, b, h⟩

/-- The square of a stretched map and its inverse stretch a flat model with the same charts. -/
theorem isStretch_trans_self (hF : IsPreconnected F.singularᶜ) {φ : S ≃ₜ S} {c : ℝ} (hc : c ≠ 0)
    (hφ : F.IsStretchedBy φ c) {M : FlatModel S} (hM : M.charts = F.charts) :
    M.IsStretch (φ.trans φ) (c ^ 2) ∧ M.IsStretch (φ.trans φ).symm (c ^ 2)⁻¹ := by
  obtain ⟨δ, hδ⟩ := exists_stretch_sign hF hc hφ
  have hreg : ∀ {x : S}, φ x ∉ F.singular ↔ x ∉ F.singular := fun {x} => by
    conv_lhs => rw [← hφ.1]
    rw [φ.injective.mem_set_image]
  have key : ∀ e ∈ F.charts, ∀ x ∈ e.source, ∀ e'' ∈ F.charts, φ (φ x) ∈ e''.source →
      ∃ (σ : ℤˣ) (d : ℂ), ∀ᶠ w in 𝓝 x, e'' (φ (φ w)) =
        ((σ : ℤ) : ℂ) * ⟨c ^ 2 * (e w).re, (e w).im / c ^ 2⟩ + d := by
    intro e he x hx e'' he'' hx''
    obtain ⟨e', he', hx'⟩ := F.exists_chart (φ x)
      (hreg.2 fun hs => disjoint_left.1 (F.disjoint_singular e he) hx hs)
    obtain ⟨σ, a, b, h⟩ := hδ e he e' he' x hx hx'
    obtain ⟨σ', a', b', h'⟩ := hδ e' he' e'' he'' (φ x) hx' hx''
    refine ⟨σ' * σ, ⟨(σ' : ℤ) * c * a + a', ((δ * σ' : ℤˣ) : ℤ) * c⁻¹ * b + b'⟩, ?_⟩
    filter_upwards [h, φ.continuous.continuousAt.eventually h'] with w ⟨h1, h2⟩ ⟨h3, h4⟩
    apply Complex.ext
    · rw [h3, h1]
      simp
      ring
    · rw [h4, h2]
      rcases Int.units_eq_one_or δ with rfl | rfl <;> simp <;> field_simp <;> ring
  refine ⟨FlatModel.isStretch_of_reading (pow_ne_zero 2 hc) ?_,
    FlatModel.isStretch_of_reading (inv_ne_zero (pow_ne_zero 2 hc)) ?_⟩ <;>
    rw [hM] <;> intro e he x hx
  · obtain ⟨e'', he'', hx''⟩ := F.exists_chart (φ (φ x))
      (hreg.2 (hreg.2 fun hs => disjoint_left.1 (F.disjoint_singular e he) hx hs))
    exact ⟨e'', he'', hx'', key e he x hx e'' he'' hx''⟩
  · set y := φ.symm (φ.symm x) with hy
    have hxy : φ (φ y) = x := by simp [hy]
    obtain ⟨e'', he'', hy''⟩ := F.exists_chart y (hreg.1 (hreg.1 (by
      rw [hxy]; exact fun hs => disjoint_left.1 (F.disjoint_singular e he) hx hs)))
    obtain ⟨σ, d, h⟩ := key e'' he'' y hy'' e he (hxy.symm ▸ hx)
    refine ⟨e'', he'', hy'', σ, -((σ : ℤ) : ℂ) * ⟨d.re / c ^ 2, d.im * c ^ 2⟩, ?_⟩
    have hcont : Tendsto (fun w => φ.symm (φ.symm w)) (𝓝 x) (𝓝 y) :=
      (φ.symm.continuous.comp φ.symm.continuous).continuousAt
    filter_upwards [hcont.eventually h] with w hw
    simp only [Homeomorph.apply_symm_apply] at hw
    rw [hw]
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      (apply Complex.ext <;> simp <;> field_simp <;> ring)

end Surface
