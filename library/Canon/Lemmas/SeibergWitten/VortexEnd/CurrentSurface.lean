/-
The section of a current is a section of a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSection
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.EndSection
import Canon.Lemmas.SeibergWitten.VortexSurface.PolynomialLimit
import Canon.Lemmas.SeibergWitten.VortexSurface.SolutionDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseZeros

/-!
# Sections of currents

A section whose zeros are a current, given at both ends by polynomials in the tubes about closed
orbits, comes to rest at the ends, and off the tubes its zeros are uniformly transverse.

## Main result

* `SeibergWitten.VortexEnd.isSurfaceSection_of_hasPolynomialEnd`
-/

open Complex EmbeddedContact.Ends Filter Manifold SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} [Finite ι] {T : ι → LinearTube e}

/-- An end that is given by polynomials. -/
theorem isSheetedEnd_of_eventually {m : ι → ℕ} {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ}
    (hc : ∀ i j, ∃ δ > 0, HasDecay δ (c i j)) {n : ι → ℤ} {σ : ℝ → Y → ℍ[ℝ]} {ς : ℝ}
    (hσ : ∀ i, ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 → σ (ς * s) (T i p) =
      orbitSpinor (exp (2 * Real.pi * I * n i * p.1 / (T i).period) *
        endPolynomial (T i) (c i) s p)) {ν : ι → ℝ} {S : ℝ}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} (ha : ∀ i, 1 < m i → HasSheets (T i) (ν i) ς S (c i) (a i)) :
    IsSheetedEnd T ν ς a σ := by
  obtain ⟨S', h⟩ := eventually_atTop.1 (eventually_all.2 hσ)
  refine ⟨c, n, max S S', fun i => ⟨hc i, fun hi => ⟨(ha i hi).isSheets.mono (le_max_left _ _),
    fun s t z hs => (ha i hi).eval_eq s t z ((le_max_left _ _).trans_lt hs)⟩, fun s p hs hp => ?_⟩⟩
  exact h s ((le_max_right _ _).trans hs.le) i p hp

/-- If the section is bounded below off the tubes for large times, then also off smaller tubes. -/
private theorem exists_le_norm_of_hasPolynomialEnd {m : ι → ℕ}
    {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} {n : ι → ℤ} {x : Y → ℍ[ℝ]} {σ : ℝ → Y → ℍ[ℝ]} {ς : ℝ}
    (hx : HasPolynomialEnd T c n x fun s => σ (ς * s))
    (h : ∃ b > 0, ∀ᶠ s in atTop, ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 2)) →
      b ≤ ‖σ (ς * s) y‖) :
    ∃ b > 0, ∀ᶠ s in atTop, ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 3)) →
      b ≤ ‖σ (ς * s) y‖ := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨b', h1⟩ := Finite.exists_ge fun i =>
    (⟨((T i).radius / 3) ^ m i, mem_Ioi.2 (pow_pos (div_pos (T i).radius_pos three_pos) _)⟩ :
      Ioi (0 : ℝ))
  refine ⟨min b b', lt_min hb b'.2, ?_⟩
  filter_upwards [h, eventually_all.2 hx.eventually_eq_tube] with s h2 h3 y hy
  by_cases h4 : ∃ i, y ∈ (T i).image ((T i).radius / 2)
  · obtain ⟨i, p, hp, rfl⟩ := h4
    have hp' : (T i).radius / 3 ≤ ‖p.2‖ := not_lt.1 fun h => hy i ⟨p, h, rfl⟩
    have h5 : ‖exp (2 * Real.pi * I * n i * p.1 / (T i).period)‖ = 1 := by
      rw [show 2 * Real.pi * I * n i * p.1 / (T i).period =
        (2 * Real.pi * n i * p.1 / (T i).period : ℝ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    have h6 : (b' : ℝ) ≤ ((T i).radius / 3) ^ m i := h1 i
    rw [h3 i p hp, norm_orbitSpinor, norm_mul, h5, one_mul, endPolynomial_eq_pow _ _ _ hp',
      norm_pow]
    exact (min_le_right _ _).trans
      (h6.trans (pow_le_pow_left₀ (by linarith [(T i).radius_pos]) hp' _))
  · exact (min_le_left _ _).trans (h2 y (not_exists.1 h4))

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}

/-- **The section of a current** is the section of a surface. -/
theorem isSurfaceSection_of_hasPolynomialEnd
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {k m m' : ι → ℕ} {ν : ι → ℝ}
    (hν : ∀ i, 1 < m i ∨ 1 < m' i → ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0)
    {Z : Set (ℝ × Y)} (hk : ∀ p ∈ Z, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) {σ : ℝ → Y → ℍ[ℝ]}
    (hσ : ∀ p, IsSectionAt he u v T k Z σ p) {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ}
    {c' : (i : ι) → Fin (m' i) → ℝ × ℝ → ℂ} (hc : IsPolynomialEnd he u v T k Z (-1) c)
    (hc' : IsPolynomialEnd he u v T k Z 1 c') {x x' : Y → ℍ[ℝ]} {n n' : ι → ℤ}
    (hx : HasPolynomialEnd T c n x fun s => σ (-s)) (hx' : HasPolynomialEnd T c' n' x' σ) {S₁ : ℝ}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    (ha : ∀ i, 1 < m i → HasSheets (T i) (ν i) (-1) S₁ (c i) (a i))
    (ha' : ∀ i, 1 < m' i → HasSheets (T i) (ν i) 1 S₁ (c' i) (a' i)) :
    IsSurfaceSection he u (fun _ => v) T k m m' ν ∅ Z a a' σ := by
  have hr (i : ι) := (T i).radius_pos
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2 :=
    fun p => (hσ p).eventually_contMDiffAt.self_of_nhds
  have h1' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ (-p.1) p.2 :=
    h1.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
  obtain ⟨w, hw⟩ := hx.exists_hasEnd he hd h1' hc.exists_hasDecay
  obtain ⟨w', hw'⟩ := hx'.exists_hasEnd he hd h1 hc'.exists_hasDecay
  -- the zeros off the tubes
  have h2 (p : ℝ × Y) (hp : σ p.1 p.2 = 0) : p ∈ Z ∨ ∃ i t, k i ≠ 0 ∧ p.2 = T i (t, 0) :=
    (hσ p).eventually_eq_zero_iff.self_of_nhds.1 hp
  obtain ⟨b, hb, h3⟩ := exists_le_norm_of_hasPolynomialEnd (by simpa only [neg_one_mul] using hx)
    (HasPolynomialEnd.exists_le_norm h1.continuous h2 hc (by simpa only [neg_one_mul] using hx))
  obtain ⟨b', hb', h3'⟩ := exists_le_norm_of_hasPolynomialEnd (by simpa only [one_mul] using hx')
    (HasPolynomialEnd.exists_le_norm h1.continuous h2 hc' (by simpa only [one_mul] using hx'))
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (h3.and h3')
  have h5 (t : ℝ) (y : Y) (ht : s₀ ≤ |t|) (hy : ∀ i, y ∉ (T i).image ((T i).radius / 3)) :
      min b b' ≤ ‖σ t y‖ := by
    rcases le_abs.1 ht with ht | ht
    · exact (min_le_right _ _).trans (by simpa using (hs₀ t ht).2 y hy)
    · exact (min_le_left _ _).trans (by simpa using (hs₀ (-t) ht).1 y hy)
  refine ⟨.const he hv, fun _ => hv1, (hasBoundedDerivs_of_hasEnd he h1
    (hw.contMDiff (he := he) h1') (hw'.contMDiff (he := he) h1) hw hw').isSteady he hw hw',
    fun t y => (hσ (t, y)).eventually_imQ_mul.self_of_nhds, fun p _ => hσ p, ?_, hν, hk,
    isSheetedEnd_of_eventually hc.exists_hasDecay
      (by simpa only [neg_one_mul] using hx.eventually_eq_tube) ha,
    isSheetedEnd_of_eventually hc'.exists_hasDecay
      (by simpa only [one_mul] using hx'.eventually_eq_tube) ha',
    fun i r hr' => ⟨min b b', s₀, lt_min hb hb', fun s p hs hp hp' => h5 s _ hs.le fun j hj => ?_⟩⟩
  · have hK : IsClosed {y | ∀ i, y ∉ (T i).image ((T i).radius / 3)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => ((T i).isOpen_image he (by linarith [hr i])).isClosed_compl
    obtain ⟨b₀, hb₀, h4⟩ := exists_le_norm_normalVector (he := he) (u := u) (v := fun _ => v)
      hn.continuous (hv.continuous.comp continuous_snd) h1
      ((isCompact_Icc (a := -s₀) (b := s₀)).prod hK.isCompact) fun p hp hp0 =>
        (hσ p).isTransverseAt hn (hv.comp contMDiff_snd) (fun _ => hv1) ((h2 p hp0).resolve_right
          fun ⟨i, t, _, h⟩ => hp.2 i ⟨(t, 0), by simpa using hr i, h.symm⟩)
    refine ⟨min b₀ (min b b'), lt_min hb₀ (lt_min hb hb'), fun t y hy hσy z hz => ?_⟩
    have ht : |t| ≤ s₀ := le_of_not_ge fun ht =>
      (h5 t y ht hy).not_gt (hσy.trans_le (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg z)).trans
      (h4 (t, y) ⟨abs_le.1 ht, hy⟩ (hσy.trans_le (min_le_left _ _)) z hz)
  · replace hp' := hp'.trans_lt hr'
    obtain ⟨q, hq, h⟩ := hj
    have hq' : ‖q.2‖ < (T j).radius := lt_trans hq (by linarith [hr j])
    obtain rfl : j = i := by
      by_contra hij
      exact disjoint_left.1 (hd hij) ⟨q, hq', h⟩ ⟨p, hp', rfl⟩
    have h6 : ‖p.2‖ < (T j).radius / 3 := (((T j).eq_iff _ _ hq' hp').1 h).1 ▸ hq
    linarith [hr j]

end SeibergWitten.VortexEnd
