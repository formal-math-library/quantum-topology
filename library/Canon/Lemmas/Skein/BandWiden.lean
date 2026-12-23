/-
Widening a band of a family of bands inside a wide strip, over a window of its core.
-/
import Canon.Lemmas.Skein.StripSurgery
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Widening a band over a window

Let a band `b i₀` of a family of bands be, over a window of its core, the thin middle part
`g (x, κ t)` of a wide embedded strip `g` which meets the family in this thin part only.  Then
the band can be widened, over a smaller window, to the full width of the strip, by an isotopy of
bands which keeps the cores and changes nothing outside the window: the strip of half-width
`κ + u χ(x) θ(t) (K - κ)`, for a cut-off function `χ` along the window and a cut-off function
`θ` across the band, is a family of bands for every `u ∈ [0, 1]`.

## Main results

* `Skein.exists_bandIsotopic_widen`: the widening, with the isotopy of bands.
* `Skein.injective_fderiv_widthMap`: the differential of a map of the plane which rescales the
  second variable by a factor depending on the first.
* `Skein.eventually_coord_eq_of_gap_lt`: the window coordinate of `Skein.StripSurgery.coord` is
  locally affine.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

open StripSurgery (coord gap)

/-- A smooth plateau function on the line, with values in `[0, 1]`: it is `1` on `[a', b']` and
`0` outside `(a, b)`. -/
theorem exists_contDiff_plateau_Ioo {a a' b' b : ℝ} (h1 : a < a') (h2 : b' < b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ τ, 0 ≤ χ τ) ∧ (∀ τ, χ τ ≤ 1) ∧
      (∀ τ ∈ Icc a' b', χ τ = 1) ∧ ∀ τ, τ ∉ Ioo a b → χ τ = 0 := by
  refine ⟨fun τ => Real.smoothTransition ((τ - a) / (a' - a)) *
    Real.smoothTransition ((b - τ) / (b - b')), ?_, fun τ => ?_, fun τ => ?_, fun τ hτ => ?_,
    fun τ hτ => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · have h3 : 1 ≤ (τ - a) / (a' - a) := by
      rw [le_div_iff₀ (sub_pos.2 h1)]
      linarith [hτ.1]
    have h4 : 1 ≤ (b - τ) / (b - b') := by
      rw [le_div_iff₀ (sub_pos.2 h2)]
      linarith [hτ.2]
    simp only [Real.smoothTransition.one_of_one_le h3, Real.smoothTransition.one_of_one_le h4,
      mul_one]
  · rcases not_and_or.1 hτ with h | h
    · have h3 : (τ - a) / (a' - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      simp only [Real.smoothTransition.zero_of_nonpos h3, zero_mul]
    · have h3 : (b - τ) / (b - b') ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      simp only [Real.smoothTransition.zero_of_nonpos h3, mul_zero]

/-- Near a parameter whose distance to the integers, after the shift by `t₀`, is less than
`1/2`, the window coordinate is an affine function. -/
theorem eventually_coord_eq_of_gap_lt {t₀ τ₀ : ℝ} (c : ℝ) (h : gap (τ₀ - t₀) < 1 / 2) :
    ∀ᶠ τ in 𝓝 τ₀, coord t₀ c τ = (τ - t₀ - round (τ₀ - t₀)) / c := by
  have hev : ∀ᶠ x in 𝓝 (τ₀ - t₀), round x = round (τ₀ - t₀) :=
    StripSurgery.eventually_round_eq h
  have hcont : ContinuousAt (fun τ : ℝ => τ - t₀) τ₀ := by fun_prop
  filter_upwards [hcont.eventually hev] with τ hτ'
  rw [coord, hτ']

/-- The map `(τ, t) ↦ ((τ - a) / c, W τ * t)` of the plane, which rescales the second variable
by a factor depending on the first, has injective differential where the factor is not zero. -/
theorem injective_fderiv_widthMap {W : ℝ → ℝ} {a c : ℝ} (hc : c ≠ 0) {p : ℝ × ℝ}
    (hW : DifferentiableAt ℝ W p.1) (h0 : W p.1 ≠ 0) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => ((q.1 - a) / c, W q.1 * q.2)) p ∧
      Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => ((q.1 - a) / c, W q.1 * q.2)) p) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 - a) / c)
      (c⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simp only [div_eq_inv_mul]
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const a).const_mul c⁻¹
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => W q.1 * q.2)
      (W p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        p.2 • (deriv W p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    have h := (hW.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    exact h
  have h3 := h1.prodMk h2
  refine ⟨h3.differentiableAt, ?_⟩
  rw [h3.fderiv]
  intro v w hvw
  have e1 := congrArg Prod.fst hvw
  have e2 := congrArg Prod.snd hvw
  simp only [ContinuousLinearMap.prod_apply, smul_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at e1 e2
  have hv1 : v.1 = w.1 := by
    have := mul_left_cancel₀ (inv_ne_zero hc) e1
    exact this
  rw [hv1] at e2
  have hv2 : v.2 = w.2 := by
    have : W p.1 * v.2 = W p.1 * w.2 := by linarith
    exact mul_left_cancel₀ h0 this
  exact Prod.ext hv1 hv2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Widening a band over a window.**  Let `b` be a family of bands and `g : ℝ × ℝ → M` a wide
strip such that over the window `|x| ≤ r₂` of the band `b i₀`, read by `τ = t₀ + c₀ x`, the band
is the thin strip `g (x, κ t)` (for `|t| ≤ 2`).  If `g` is an embedding of the box
`[-r₁, r₁] × [-K, K]` into the interior of `M` which meets the bands only in this thin strip,
then the family of bands is joined by an isotopy of bands to a family with the same cores which
over the inner window `|x| ≤ r₀` is the strip `g (x, K t)` of full width.  Outside the window
`|x| ≤ r₁`, `|t| ≤ 3/2` of the band `b i₀` nothing is changed, and the new points of the bands
lie on the wide strip. -/
theorem exists_bandIsotopic_widen [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b)
    (i₀ : Fin n) {t₀ c₀ : ℝ} (hc₀ : c₀ ≠ 0) {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g)
    {κ K r₀ r₁ r₂ : ℝ} (hκ : 0 < κ) (hκK : κ ≤ K) (h01 : r₀ < r₁) (h12 : r₁ < r₂)
    (hr₂ : |c₀| * r₂ < 1 / 2)
    (hform : ∀ x ∈ Icc (-r₂) r₂, ∀ t ∈ Icc (-2 : ℝ) 2, b i₀ (t₀ + c₀ * x, t) = g (x, κ * t))
    (hginj : InjOn g (Icc (-r₂) r₂ ×ˢ Icc (-K) K))
    (hgder : ∀ q ∈ Icc (-r₁) r₁ ×ˢ Icc (-K) K,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g q))
    (hgint : ∀ q ∈ Icc (-r₁) r₁ ×ˢ Icc (-K) K, I.IsInteriorPoint (g q))
    (hsep : ∀ q ∈ Icc (-r₁) r₁ ×ˢ Icc (-K) K, ∀ i s t, |t| ≤ 1 → b i (s, t) = g q →
      i = i₀ ∧ |coord t₀ c₀ s| ≤ r₂)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (L' : FramedLink I M), IsBandFamily I b' ∧
      (L' : Set M) = bandSet b' ∧ L.BandIsotopic L' ∧ (∀ i s, b' i (s, 0) = b i (s, 0)) ∧
      (∀ x ∈ Icc (-r₀) r₀, ∀ t ∈ Icc (-1 : ℝ) 1, b' i₀ (t₀ + c₀ * x, t) = g (x, K * t)) ∧
      (∀ i s t, ¬(i = i₀ ∧ |coord t₀ c₀ s| ≤ r₁ ∧ |t| ≤ 3 / 2) → b' i (s, t) = b i (s, t)) ∧
      ∀ i s t, |t| ≤ 1 → b' i (s, t) = b i (s, t) ∨
        (i = i₀ ∧ b' i (s, t) ∈ g '' (Icc (-r₁) r₁ ×ˢ Icc (-K) K)) := by
  classical
  obtain ⟨χ, hχ, hχ0, hχ1, hχone, hχzero⟩ :=
    exists_contDiff_plateau_Ioo (a := -r₁) (a' := -r₀) (b' := r₀) (b := r₁) (by linarith) h01
  obtain ⟨θ, hθ, hθ0, hθ1, hθone, hθzero⟩ :=
    exists_contDiff_plateau_Ioo (a := -(3 / 2 : ℝ)) (a' := -(5 / 4 : ℝ)) (b' := 5 / 4)
      (b := 3 / 2) (by norm_num) (by norm_num)
  -- the width of the strip at the time `u`, and the family
  obtain ⟨wd, hwd⟩ : ∃ wd : ℝ → ℝ → ℝ → ℝ, ∀ u x t, wd u x t = κ + u * (χ x * θ t) * (K - κ) :=
    ⟨fun u x t => κ + u * (χ x * θ t) * (K - κ), fun _ _ _ => rfl⟩
  obtain ⟨Φ, hΦact, hΦpas⟩ : ∃ Φ : ℝ → Fin n → ℝ × ℝ → M,
      (∀ u i s t, (i = i₀ ∧ |coord t₀ c₀ s| ≤ r₁ ∧ |t| ≤ 3 / 2) →
        Φ u i (s, t) = g (coord t₀ c₀ s, wd u (coord t₀ c₀ s) t * t)) ∧
      ∀ u i s t, ¬(i = i₀ ∧ |coord t₀ c₀ s| ≤ r₁ ∧ |t| ≤ 3 / 2) → Φ u i (s, t) = b i (s, t) :=
    ⟨fun u i q => if i = i₀ ∧ |coord t₀ c₀ q.1| ≤ r₁ ∧ |q.2| ≤ 3 / 2 then
        g (coord t₀ c₀ q.1, wd u (coord t₀ c₀ q.1) q.2 * q.2) else b i q,
      fun u i s t h => if_pos h, fun u i s t h => if_neg h⟩
  have hc₀' : 0 < |c₀| := abs_pos.2 hc₀
  -- the band is the thin strip over the window
  have hF1 : ∀ τ t, |coord t₀ c₀ τ| ≤ r₂ → |t| ≤ 2 →
      b i₀ (τ, t) = g (coord t₀ c₀ τ, κ * t) := by
    intro τ t hτ ht
    have h1 := StripSurgery.mul_coord hc₀ t₀ τ
    have h2 := apply_add_int_of_periodic (hb.2.1 i₀) (round (τ - t₀))
      (t₀ + c₀ * coord t₀ c₀ τ) t
    rw [h1] at h2
    rw [h2]
    exact hform _ (abs_le.1 hτ) _ (abs_le.1 ht)
  -- the family is given by the wide strip on the whole window
  have hF2 : ∀ u τ t, |coord t₀ c₀ τ| ≤ r₂ → |t| ≤ 2 →
      Φ u i₀ (τ, t) = g (coord t₀ c₀ τ, wd u (coord t₀ c₀ τ) t * t) := by
    intro u τ t hτ ht
    by_cases hact : i₀ = i₀ ∧ |coord t₀ c₀ τ| ≤ r₁ ∧ |t| ≤ 3 / 2
    · exact hΦact u i₀ τ t hact
    · rw [hΦpas u i₀ τ t hact, hF1 τ t hτ ht]
      have hz : χ (coord t₀ c₀ τ) * θ t = 0 := by
        by_cases h1 : |coord t₀ c₀ τ| ≤ r₁
        · have h2 : ¬ |t| ≤ 3 / 2 := fun h2 => hact ⟨rfl, h1, h2⟩
          rw [hθzero t (fun h3 => h2 (abs_le.2 ⟨h3.1.le, h3.2.le⟩)), mul_zero]
        · rw [hχzero _ (fun h3 => h1 (abs_le.2 ⟨h3.1.le, h3.2.le⟩)), zero_mul]
      rw [hwd, hz, mul_zero, zero_mul, add_zero]
  have hgap : ∀ τ, |coord t₀ c₀ τ| < r₂ → gap (τ - t₀) < 1 / 2 := by
    intro τ hτ
    rw [StripSurgery.abs_coord, div_lt_iff₀ hc₀'] at hτ
    linarith [mul_comm r₂ |c₀|]
  -- the family is smooth
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2 := by
    intro i
    by_cases hi : i = i₀
    swap
    · have he : (fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2) = fun p => b i p.2 := by
        funext p
        exact hΦpas p.1 i p.2.1 p.2.2 fun h => hi h.1
      rw [he]
      exact (hb.1 i).comp contDiff_snd.contMDiff
    rw [hi]
    rintro ⟨u₀, τ₀, s₀⟩
    by_cases hin : |coord t₀ c₀ τ₀| < r₂ ∧ |s₀| < 2
    · have hev1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (u₀, τ₀, s₀),
          coord t₀ c₀ p.2.1 = (p.2.1 - t₀ - round (τ₀ - t₀)) / c₀ := by
        have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1) (u₀, τ₀, s₀) := by fun_prop
        exact hc.eventually (eventually_coord_eq_of_gap_lt c₀ (hgap τ₀ hin.1))
      have hev2 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (u₀, τ₀, s₀),
          |coord t₀ c₀ p.2.1| < r₂ ∧ |p.2.2| < 2 := by
        have hopen : IsOpen {p : ℝ × ℝ × ℝ | |coord t₀ c₀ p.2.1| < r₂ ∧ |p.2.2| < 2} :=
          (isOpen_lt ((StripSurgery.continuous_abs_coord t₀).comp
            (continuous_fst.comp continuous_snd)) continuous_const).inter
            (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd))
              continuous_const)
        exact hopen.mem_nhds hin
      have heq : (fun p : ℝ × ℝ × ℝ => Φ p.1 i₀ p.2) =ᶠ[𝓝 (u₀, τ₀, s₀)] fun p =>
          g ((p.2.1 - t₀ - round (τ₀ - t₀)) / c₀,
            (κ + p.1 * (χ ((p.2.1 - t₀ - round (τ₀ - t₀)) / c₀) * θ p.2.2) * (K - κ)) *
              p.2.2) := by
        filter_upwards [hev1, hev2] with p h1 h2
        have h3 := hF2 p.1 p.2.1 p.2.2 h2.1.le h2.2.le
        rw [hwd, h1] at h3
        exact h3
      refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
      have hinner : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
          ((p.2.1 - t₀ - round (τ₀ - t₀)) / c₀,
            (κ + p.1 * (χ ((p.2.1 - t₀ - round (τ₀ - t₀)) / c₀) * θ p.2.2) * (K - κ)) *
              p.2.2) := by
        fun_prop
      exact (hg.comp hinner.contMDiff).contMDiffAt
    · have hclosed : IsClosed {p : ℝ × ℝ × ℝ | |coord t₀ c₀ p.2.1| ≤ r₁ ∧ |p.2.2| ≤ 3 / 2} :=
        (isClosed_le ((StripSurgery.continuous_abs_coord t₀).comp
          (continuous_fst.comp continuous_snd)) continuous_const).inter
          (isClosed_le (continuous_abs.comp (continuous_snd.comp continuous_snd))
            continuous_const)
      have hnot : (u₀, τ₀, s₀) ∉ {p : ℝ × ℝ × ℝ | |coord t₀ c₀ p.2.1| ≤ r₁ ∧ |p.2.2| ≤ 3 / 2} :=
        fun h => hin ⟨lt_of_le_of_lt h.1 h12, lt_of_le_of_lt h.2 (by norm_num)⟩
      have heq : (fun p : ℝ × ℝ × ℝ => Φ p.1 i₀ p.2) =ᶠ[𝓝 (u₀, τ₀, s₀)] fun p => b i₀ p.2 := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with p hp
        exact hΦpas p.1 i₀ p.2.1 p.2.2 fun h => hp ⟨h.2.1, h.2.2⟩
      exact ContMDiffAt.congr_of_eventuallyEq
        ((hb.1 i₀).comp contDiff_snd.contMDiff).contMDiffAt heq
  -- the width stays between `κ` and `K`
  have hW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x t, κ ≤ wd u x t ∧ wd u x t ≤ K := by
    intro u hu x t
    rw [hwd]
    have h1 : 0 ≤ χ x * θ t := mul_nonneg (hχ0 x) (hθ0 t)
    have h2 : χ x * θ t ≤ 1 := mul_le_one₀ (hχ1 x) (hθ0 t) (hθ1 t)
    have h3 : 0 ≤ u * (χ x * θ t) := mul_nonneg hu.1 h1
    have h4 : u * (χ x * θ t) ≤ 1 := mul_le_one₀ hu.2 h1 h2
    have h5 : 0 ≤ K - κ := sub_nonneg.2 hκK
    constructor
    · nlinarith
    · nlinarith
  have hW1 : ∀ u x t, |t| ≤ 1 → wd u x t = κ + u * χ x * (K - κ) := by
    intro u x t ht
    have h1 : θ t = 1 := hθone t ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    rw [hwd, h1, mul_one]
  -- the values of the family on the strip `|t| ≤ 1`
  have hval : ∀ u i s t, |t| ≤ 1 →
      (i = i₀ ∧ |coord t₀ c₀ s| ≤ r₁ ∧
        Φ u i (s, t) = g (coord t₀ c₀ s, wd u (coord t₀ c₀ s) t * t)) ∨
      (¬(i = i₀ ∧ |coord t₀ c₀ s| ≤ r₁) ∧ Φ u i (s, t) = b i (s, t)) := by
    intro u i s t ht
    by_cases h : i = i₀ ∧ |coord t₀ c₀ s| ≤ r₁
    · exact Or.inl ⟨h.1, h.2, hΦact u i s t ⟨h.1, h.2, ht.trans (by norm_num)⟩⟩
    · exact Or.inr ⟨h, hΦpas u i s t fun h' => h ⟨h'.1, h'.2.1⟩⟩
  -- the points of the widened strip lie in the box
  have hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |coord t₀ c₀ s| ≤ r₁ → |t| ≤ 1 →
      ((coord t₀ c₀ s, wd u (coord t₀ c₀ s) t * t) : ℝ × ℝ) ∈ Icc (-r₁) r₁ ×ˢ Icc (-K) K := by
    intro u hu s t hs ht
    obtain ⟨h1, h2⟩ := hW u hu (coord t₀ c₀ s) t
    refine ⟨abs_le.1 hs, abs_le.1 ?_⟩
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le hκ h1)]
    calc wd u (coord t₀ c₀ s) t * |t| ≤ K * 1 :=
          mul_le_mul h2 ht (abs_nonneg t) (le_trans hκ.le (le_trans h1 h2))
      _ = K := mul_one K
  have hsub : Icc (-r₁) r₁ ×ˢ Icc (-K) K ⊆ Icc (-r₂) r₂ ×ˢ Icc (-K) K :=
    prod_mono (Icc_subset_Icc (by linarith) (by linarith)) subset_rfl
  have hthin : ∀ s t, |coord t₀ c₀ s| ≤ r₂ → |t| ≤ 1 →
      ((coord t₀ c₀ s, κ * t) : ℝ × ℝ) ∈ Icc (-r₂) r₂ ×ˢ Icc (-K) K := by
    intro s t hs ht
    refine ⟨abs_le.1 hs, abs_le.1 ?_⟩
    rw [abs_mul, abs_of_pos hκ]
    calc κ * |t| ≤ κ * 1 := mul_le_mul_of_nonneg_left ht hκ.le
      _ = κ := mul_one κ
      _ ≤ K := hκK
  -- a point of the widened strip is not a point of the rest of the bands
  have hAP : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t j s' t', |coord t₀ c₀ s| ≤ r₁ → |t| ≤ 1 → |t'| ≤ 1 →
      ¬(j = i₀ ∧ |coord t₀ c₀ s'| ≤ r₁) →
      g (coord t₀ c₀ s, wd u (coord t₀ c₀ s) t * t) ≠ b j (s', t') := by
    intro u hu s t j s' t' hs ht ht' hn heq
    obtain ⟨hj, hs'⟩ := hsep _ (hbox u hu s t hs ht) j s' t' ht' heq.symm
    rw [hj, hF1 s' t' hs' (ht'.trans (by norm_num))] at heq
    have h1 := hginj (hsub (hbox u hu s t hs ht)) (hthin s' t' hs' ht') heq
    have h2 : coord t₀ c₀ s = coord t₀ c₀ s' := congrArg Prod.fst h1
    exact hn ⟨hj, by rw [← h2]; exact hs⟩
  have hbandfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (Φ u) := by
    intro u hu
    refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_,
      fun i j s t s' t' ht ht' heq => ?_, fun i s t ht => ?_⟩
    · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ => (u, q) :=
        (contDiff_const.prodMk contDiff_id).contMDiff
      exact (hsm i).comp h1
    · by_cases hact : i = i₀ ∧ |coord t₀ c₀ s| ≤ r₁ ∧ |t| ≤ 3 / 2
      · have hact' : i = i₀ ∧ |coord t₀ c₀ (s + 1)| ≤ r₁ ∧ |t| ≤ 3 / 2 := by
          rw [StripSurgery.coord_add_one]
          exact hact
        rw [hΦact u i s t hact, hΦact u i (s + 1) t hact', StripSurgery.coord_add_one]
      · have hact' : ¬(i = i₀ ∧ |coord t₀ c₀ (s + 1)| ≤ r₁ ∧ |t| ≤ 3 / 2) := by
          rw [StripSurgery.coord_add_one]
          exact hact
        rw [hΦpas u i s t hact, hΦpas u i (s + 1) t hact', hb.2.1 i s t]
    · by_cases hact : i = i₀ ∧ |coord t₀ c₀ s| ≤ r₁
      · obtain ⟨hi, hs⟩ := hact
        rw [hi]
        have hs2 : |coord t₀ c₀ s| < r₂ := lt_of_le_of_lt hs h12
        obtain ⟨Wf, hWf⟩ : ∃ Wf : ℝ → ℝ, ∀ τ, Wf τ =
            κ + u * χ ((τ - t₀ - round (s - t₀)) / c₀) * (K - κ) := ⟨_, fun _ => rfl⟩
        have hWfs : ContDiff ℝ ∞ Wf := by
          have h1 : Wf = fun τ => κ + u * χ ((τ - t₀ - round (s - t₀)) / c₀) * (K - κ) :=
            funext hWf
          rw [h1]
          fun_prop
        have hcs : coord t₀ c₀ s = (s - (t₀ + round (s - t₀))) / c₀ := by
          rw [StripSurgery.coord, sub_sub]
        have heq : Φ u i₀ =ᶠ[𝓝 (s, t)]
            fun q => g ((q.1 - (t₀ + round (s - t₀))) / c₀, Wf q.1 * q.2) := by
          have hev1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t),
              coord t₀ c₀ q.1 = (q.1 - t₀ - round (s - t₀)) / c₀ :=
            (continuous_fst.continuousAt (x := (s, t))).eventually
              (eventually_coord_eq_of_gap_lt c₀ (hgap s hs2))
          have hev2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), |coord t₀ c₀ q.1| < r₂ ∧ |q.2| < 5 / 4 := by
            have hopen : IsOpen {q : ℝ × ℝ | |coord t₀ c₀ q.1| < r₂ ∧ |q.2| < 5 / 4} :=
              (isOpen_lt ((StripSurgery.continuous_abs_coord t₀).comp continuous_fst)
                continuous_const).inter
                (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
            exact hopen.mem_nhds ⟨hs2, lt_of_le_of_lt ht (by norm_num)⟩
          filter_upwards [hev1, hev2] with q h1 h2
          have h3 := hF2 u q.1 q.2 h2.1.le (h2.2.le.trans (by norm_num))
          have h4 : θ q.2 = 1 := hθone q.2 (abs_le.1 h2.2.le)
          rw [hwd, h4, mul_one, h1] at h3
          rw [h3, hWf, sub_sub]
        rw [heq.mfderiv_eq]
        have hWs : Wf s ≠ 0 := by
          have h1 := (hW u hu (coord t₀ c₀ s) t).1
          rw [hW1 u _ t ht, StripSurgery.coord] at h1
          rw [hWf]
          exact (lt_of_lt_of_le hκ h1).ne'
        obtain ⟨hσd, hσi⟩ := injective_fderiv_widthMap (W := Wf) (a := t₀ + round (s - t₀))
          hc₀ (p := (s, t)) (hWfs.differentiable (by simp) s) hWs
        have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g
            ((s - (t₀ + round (s - t₀))) / c₀, Wf s * t) := hg.mdifferentiableAt (by simp)
        have hcomp := mfderiv_comp (s, t) hgd hσd.mdifferentiableAt
        rw [mfderiv_eq_fderiv] at hcomp
        have hcomp' : mfderiv 𝓘(ℝ, ℝ × ℝ) I
            (fun q : ℝ × ℝ => g ((q.1 - (t₀ + round (s - t₀))) / c₀, Wf q.1 * q.2)) (s, t) =
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I g ((s - (t₀ + round (s - t₀))) / c₀, Wf s * t)).comp
              (fderiv ℝ (fun q : ℝ × ℝ => ((q.1 - (t₀ + round (s - t₀))) / c₀, Wf q.1 * q.2))
                (s, t)) := hcomp
        rw [hcomp']
        refine (hgder _ ?_).comp hσi
        have h5 := hbox u hu s t hs ht
        rw [hW1 u _ t ht, hcs] at h5
        rw [hWf, ← sub_sub]
        rw [← sub_sub] at h5
        exact h5
      · have heq : Φ u i =ᶠ[𝓝 (s, t)] b i := by
          by_cases hi : i = i₀
          · have hs : r₁ < |coord t₀ c₀ s| := not_le.1 fun h => hact ⟨hi, h⟩
            have hopen : IsOpen {q : ℝ × ℝ | r₁ < |coord t₀ c₀ q.1|} :=
              isOpen_lt continuous_const
                ((StripSurgery.continuous_abs_coord t₀).comp continuous_fst)
            filter_upwards [hopen.mem_nhds hs] with q hq
            exact hΦpas u i q.1 q.2 fun h => not_le.2 hq h.2.1
          · exact Filter.Eventually.of_forall fun q => hΦpas u i q.1 q.2 fun h => hi h.1
        rw [heq.mfderiv_eq]
        exact hb.2.2.1 i s t ht
    · rcases hval u i s t ht with ⟨hi, hs, hv⟩ | ⟨hn, hv⟩ <;>
        rcases hval u j s' t' ht' with ⟨hj, hs', hv'⟩ | ⟨hn', hv'⟩
      · rw [hv, hv'] at heq
        have h1 := hginj (hsub (hbox u hu s t hs ht)) (hsub (hbox u hu s' t' hs' ht')) heq
        have h2 : coord t₀ c₀ s = coord t₀ c₀ s' := congrArg Prod.fst h1
        have h3 : wd u (coord t₀ c₀ s) t * t = wd u (coord t₀ c₀ s') t' * t' :=
          congrArg Prod.snd h1
        rw [hW1 u _ t ht, hW1 u _ t' ht', ← h2] at h3
        have h4 : 0 < κ + u * χ (coord t₀ c₀ s) * (K - κ) := by
          have h5 := (hW u hu (coord t₀ c₀ s) t).1
          rw [hW1 u _ t ht] at h5
          exact lt_of_lt_of_le hκ h5
        exact ⟨hi.trans hj.symm, mul_left_cancel₀ h4.ne' h3,
          StripSurgery.exists_int_of_coord_eq hc₀ h2⟩
      · rw [hv, hv'] at heq
        exact absurd heq (hAP u hu s t j s' t' hs ht ht' hn')
      · rw [hv, hv'] at heq
        exact absurd heq.symm (hAP u hu s' t' i s t hs' ht' ht hn)
      · rw [hv, hv'] at heq
        exact hb.2.2.2.1 i j s t s' t' ht ht' heq
    · rcases hval u i s t ht with ⟨hi, hs, hv⟩ | ⟨hn, hv⟩
      · rw [hv]
        exact hgint _ (hbox u hu s t hs ht)
      · rw [hv]
        exact hb.2.2.2.2 i s t ht
  have h0 : Φ 0 = b := by
    funext i q
    obtain ⟨s, t⟩ := q
    by_cases hact : i = i₀ ∧ |coord t₀ c₀ s| ≤ r₁ ∧ |t| ≤ 3 / 2
    · obtain ⟨hi, hs, ht⟩ := hact
      rw [hΦact 0 i s t ⟨hi, hs, ht⟩, hwd, zero_mul, zero_mul, add_zero, hi]
      exact (hF1 s t (hs.trans h12.le) (ht.trans (by norm_num))).symm
    · exact hΦpas 0 i s t hact
  have h01' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hb1 := hbandfam 1 h01'
  refine ⟨Φ 1, ⟨bandSet (Φ 1), n, Φ 1, hb1, rfl⟩, hb1, rfl,
    ⟨n, Φ, hsm, hbandfam, by rw [h0]; exact hL, rfl⟩, fun i s => ?_, fun x hx t ht => ?_,
    fun i s t h => hΦpas 1 i s t h, fun i s t ht => ?_⟩
  · by_cases hact : i = i₀ ∧ |coord t₀ c₀ s| ≤ r₁ ∧ |(0 : ℝ)| ≤ 3 / 2
    · rw [hΦact 1 i s 0 hact, mul_zero, hact.1]
      have h1 := hF1 s 0 (hact.2.1.trans h12.le) (by norm_num)
      rw [mul_zero] at h1
      exact h1.symm
    · exact hΦpas 1 i s 0 hact
  · have hx1 : |x| ≤ r₀ := abs_le.2 hx
    have hx' : |c₀ * x| < 1 / 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg x, hc₀']
    have hcx : coord t₀ c₀ (t₀ + c₀ * x) = x := by
      have h1 := StripSurgery.coord_apply hc₀ t₀ hx' 0
      simpa using h1
    have hact : i₀ = i₀ ∧ |coord t₀ c₀ (t₀ + c₀ * x)| ≤ r₁ ∧ |t| ≤ 3 / 2 :=
      ⟨rfl, by rw [hcx]; exact hx1.trans h01.le, (abs_le.2 ht).trans (by norm_num)⟩
    rw [hΦact 1 i₀ _ t hact, hcx, hwd, hχone x hx,
      hθone t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    congr 2
    ring
  · rcases hval 1 i s t ht with ⟨hi, hs, hv⟩ | ⟨hn, hv⟩
    · exact Or.inr ⟨hi, by rw [hv]; exact ⟨_, hbox 1 h01' s t hs ht, rfl⟩⟩
    · exact Or.inl hv

end Skein
