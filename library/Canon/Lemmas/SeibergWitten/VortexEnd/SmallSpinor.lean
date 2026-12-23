/-
The spinors of approximate solutions along a surface are small only near the surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.RootDistance
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexSurface.SeamUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexMass

/-!
# Where the spinor is small

The spinors of approximate solutions of the Seiberg-Witten equations along a surface are of the size
`ρ`, except near the zeros of a section. There they are of the size `ρ² |σ|`.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_min_le_norm_add_one`
-/

open Complex Filter Manifold Polynomial SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A closed set off the core of a tube is at a positive distance from it. -/
private theorem eventually_le_norm_snd (T : LinearTube e) {A : Set Y} (hA : IsClosed A)
    (h : ∀ t, T (t, 0) ∉ A) : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → T p ∈ A →
      d ≤ ‖p.2‖ := by
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, ∀ t ∈ Icc 0 T.period, T (t, z) ∉ A := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h2 : ContinuousAt (fun x : ℂ × ℝ => T (x.2, x.1)) (0, t) :=
      ContinuousAt.comp (g := T) (f := fun x : ℂ × ℝ => (x.2, x.1))
        (LinearTube.contMDiffAt (by simpa using T.radius_pos)).continuousAt (by fun_prop)
    exact h2.eventually (hA.isOpen_compl.mem_nhds (h t))
  obtain ⟨d, hd, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Ioc_mem_nhdsGT hd] with d' hd' p hp hpA
  refine hd'.2.trans ?_
  by_contra! h
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico T.period_pos p.1 0
  have h2 : T (p.1 + n • T.period, p.2) = T p :=
    (T.eq_iff (p.1 + n • T.period, p.2) p hp hp).2 ⟨rfl, -n, by simp⟩
  exact h1 p.2 (by simpa using h) _ ⟨hn.1, by simpa using hn.2.le⟩ (h2 ▸ hpA)

/-- The spinors at the ends with many sheets. -/
private theorem IsSheetedEnd.eventually_min_le_norm_spinor {ι : Type*} [Finite ι]
    {T : ι → LinearTube e} (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {κ : ℝ}
    (hκ : 0 < κ) {ν : ι → ℝ} {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {m : ι → ℕ}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]} (h : IsSheetedEnd T ν ς a σ) :
    ∃ S₀ : ℝ, ∀ d > 0, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᶠ ρ in atTop, ∀ i, 1 < m i → ∀ {S K : ℝ}
      {g : ℂ → ℂ → ℝ} {R : Set (ℝ × ℝ × ℂ)} {A φ : ℝ → Y → ℍ[ℝ]}, S₀ ≤ S →
        IsNearPotential κ ρ (T i).period (ς * ν i * (T i).period) S 1 (sheetPolynomial ρ (a i)) g →
        IsNearTubeField he u (T i) κ (ν i) ρ 1 K R (fun b => sheetPolynomial ρ (a i) (ς * b))
          (fun b => g (ς * b)) A φ → ∀ s p, (s, p) ∈ R → S < ς * s → d ≤ ‖p.2‖ →
            ‖p.2‖ < (T i).radius / 2 →
              c * (ρ * min 1 (ρ * ‖σ s (T i p)‖)) ≤ ‖φ s (T i p)‖ + 1 := by
  obtain ⟨c, d, S₁, h⟩ := h
  choose! S₂ h1 using fun i (hi : 1 < m i) => ((h i).2.1 hi).exists_min_le_norm_spinor hn1 hκ
  obtain ⟨S₀, hS₀⟩ := Finite.exists_le S₂
  refine ⟨max S₀ S₁, fun δ hδ => ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi => h1 i hi δ hδ]
    with c' hc'
  filter_upwards [eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi => hc' i hi]
    with ρ h2 i hi S K g R A φ hS hg hA s p hR hs hp hp'
  obtain ⟨hS', hS₁⟩ := max_le_iff.1 hS
  have h3 := (h i).2.2 (ς * s) p (by linarith) hp'
  have h4 : ς * (ς * s) = s := by rcases hς with rfl | rfl <;> ring
  rw [h4] at h3
  rw [h3, norm_orbitSpinor, norm_mul, norm_phase, one_mul]
  exact h2 i hi ((hS₀ i).trans hS') hg hA s p hR hs hp (by linarith [(T i).radius_pos])

variable {J : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ}
  {μ : ℝ → Y → ℝ} {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

/-- **The spinors of the start** are small only near the zeros of the section, off the cores. -/
theorem StillSet.HasSurface.exists_min_le_norm_add_one
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ}
    (hf : IsProfile κ f) :
    ∃ S₀ : ℝ, ∀ {S l r ε₀ ε ε' K : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]},
      let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      S₀ ≤ S → 0 < l → (∀ i, 2 * r ≤ (T i).radius) → IsNormalSection he u v Ω σ P B →
      IsPositiveMultiple Ω ε' σ₀ σ → ε ≤ 1 → ∀ A, IsClosed A → (∀ y ∈ A, ∀ i t, T i (t, 0) ≠ y) →
        ∃ c > 0, ∀ᶠ ρ in atTop, ∀ B' φ : ℝ → Y → ℍ[ℝ],
          IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε₀ ε K f σ P B a a' B' φ →
          ∀ t, ∀ y ∈ A, y ∉ interior N.carrier →
            c * (ρ * min 1 (ρ * ‖σ₀ t y‖)) ≤ ‖φ t y‖ + 1 := by
  have hVT (i : ι) : Disjoint V ((T i).image (T i).radius) :=
    (h.disjoint_domain i).mono_left subset_union_left
  obtain ⟨S₀, hk⟩ := h.toIsSurfaceSection.exists_isSheets hVT
  obtain ⟨S₁, hl⟩ := h.isSheetedEnd_left.eventually_min_le_norm_spinor hn1 hκ (.inr rfl)
  obtain ⟨S₂, hr⟩ := h.isSheetedEnd_right.eventually_min_le_norm_spinor hn1 hκ (.inl rfl)
  refine ⟨max S₁ S₂, fun {S l r ε₀ ε ε' K σ P B} => ?_⟩
  intro Ω hS hl0 hr0 hσ hp hε A hA hAT
  obtain ⟨hS₁, hS₂⟩ := max_le_iff.1 hS
  obtain ⟨d, hdA, hd⟩ := ((eventually_all.2 fun i => eventually_le_norm_snd (T i) hA fun t ht =>
    hAT _ ht i t rfl).and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  -- the part where the zeros are simple
  have h1 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᶠ ρ in atTop, ∀ {B' φ : ℝ → Y → ℍ[ℝ]},
      IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε₀ ε K f σ P B a a' B' φ → ∀ s y, (s, y) ∈ Ω →
        c * (ρ * min 1 (ρ * ‖σ₀ s y‖)) ≤ ‖φ s y‖ + 1 := by
    obtain ⟨C, hC, hCσ⟩ := hp.exists_norm_le
    obtain ⟨m₀, hm₀, hm⟩ := h.exists_pos
    obtain ⟨D, δ, hD⟩ := hf.exists_radialBounds hκ
    have hD0 := one_pos.trans_le hD.one_le
    filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < √m₀ * √(2 * κ) / (2 * D * (C + 1)))]
      with c hc
    filter_upwards [eventually_ge_atTop 0] with ρ hρ B' φ hst s y hy
    have h1 := mul_exp_le_norm_vortexSpinor (κ := κ) (g := f) (ρ := ρ) (h.dotProduct_self s y)
      (hσ.imQ_mul s y) (hσ.imQ_mul_spinor s y)
    set x := ρ * ‖σ s y‖ with hx
    have hx0 : 0 ≤ x := by positivity
    have h2 : min 1 x ≤ 2 * D * (x * Real.exp (f x)) := by
      have h2 := mul_le_mul_of_nonneg_right (hD.exp_neg_le x hx0) (Real.exp_pos (f x)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      have h3 : min 1 x * (1 + x) ≤ 2 * x := by
        rcases le_total 1 x with h3 | h3
        · rw [min_eq_left h3]
          linarith
        · rw [min_eq_right h3]
          nlinarith
      calc min 1 x ≤ min 1 x * (D * (1 + x) * Real.exp (f x)) :=
            le_mul_of_one_le_right (by positivity) h2
        _ = min 1 x * (1 + x) * (D * Real.exp (f x)) := by ring
        _ ≤ 2 * x * (D * Real.exp (f x)) := by gcongr
        _ = _ := by ring
    have h3 : min 1 (ρ * ‖σ₀ s y‖) ≤ (C + 1) * min 1 x := by
      rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
      refine min_le_min (by linarith) ?_
      have h3 := mul_le_mul_of_nonneg_left (hCσ _ hy).1 hρ
      dsimp only at h3
      linarith
    have h4 : √m₀ * ‖vortexSpinor κ f ρ σ B s y‖ ≤ ‖φ s y‖ + 1 := by
      have h4 := (hst.norm_sub_le _ hy.1 hy.2).2
      dsimp only at h4
      have h5 := norm_le_norm_add_norm_sub (φ s y) (√(μ s y) • vortexSpinor κ f ρ σ B s y)
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h5
      refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hm s y)) (norm_nonneg _)).trans ?_
      linarith
    calc _ ≤ √m₀ * √(2 * κ) / (2 * D * (C + 1)) *
          (ρ * ((C + 1) * (2 * D * (x * Real.exp (f x))))) := by
          gcongr
          exacts [hc.2, h3.trans (by gcongr)]
      _ = √m₀ * (√(2 * κ) * ρ * (x * Real.exp (f x))) := by field_simp
      _ ≤ √m₀ * ‖vortexSpinor κ f ρ σ B s y‖ := by gcongr
      _ ≤ _ := h4
  -- the multiple cores
  have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᶠ ρ in atTop, ∀ i, 1 < k i → ∀ {B' φ : ℝ → Y → ℍ[ℝ]},
      IsTubeStart he u T k m m' ν κ ρ S l r 1 ε K a a' B' φ → ∀ s p, |s| < S + l →
        ‖p.2‖ < r → d ≤ ‖p.2‖ → c * (ρ * min 1 (ρ * ‖σ₀ s (T i p)‖)) ≤ ‖φ s (T i p)‖ + 1 := by
    choose c₀ hc₀ h2 using fun i => exists_prod_min_le_norm_spinor (he := he) hn1 hκ (k i)
    filter_upwards [eventually_all.2 fun i => Ioc_mem_nhdsGT (hc₀ i)] with c hc
    filter_upwards [eventually_ge_atTop d⁻¹] with ρ hρ i hi B' φ hst s p hs hp hpd
    have hρ0 : 0 < ρ := (inv_pos.2 hd).trans_le hρ
    have h3 := h2 i hρ0.le (hst.isNearTubeField_core i hi) s p ⟨hs, by linarith [norm_nonneg p.2]⟩
      0 (by simp) (by simp)
    have h4 : ‖exp (-(ν i * p.1 * I)) * p.2 - 0‖ = ‖p.2‖ := by
      rw [sub_zero, norm_mul, ← ofReal_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
    simp only [Pi.zero_apply, h4, min_eq_left ((inv_le_iff_one_le_mul₀ hd).1 hρ |>.trans
      (mul_le_mul_of_nonneg_left hpd hρ0.le)), Finset.prod_const_one] at h3
    refine le_trans ?_ h3
    gcongr
    exacts [(hc₀ i).le, (hc i).2, min_le_left _ _]
  obtain ⟨c, ⟨h1, h2, h3, h4⟩, hc⟩ := ((h1.and (h2.and ((hl d hd).and (hr d hd)))).and
    self_mem_nhdsWithin).exists
  refine ⟨c, hc, ?_⟩
  filter_upwards [h1, h2, h3, h4] with ρ h1 h2 h3 h4 B' φ hst t y hyA hyV
  by_contra hnot
  have h5 {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius / 2) (hpy : T i p = y) : d ≤ ‖p.2‖ :=
    hdA i p (by linarith [(T i).radius_pos]) (hpy ▸ hyA)
  have h6 {i : ι} {p : ℝ × ℂ} (hi : 1 < m i) (ht : t ≤ -(S + l)) (hp : ‖p.2‖ < (T i).radius / 2)
      (hpy : T i p = y) : False := by
    obtain ⟨g, hg, hgv, hA⟩ := hst.exists_left i hi
    subst hpy
    exact hnot (h3 i hi (R := {q | q.1 < -S ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius}) hS₁
      (by simpa using hg.mono hε) (by simpa using hA) t p
      ⟨by linarith, by linarith [(T i).radius_pos]⟩ (by linarith) (h5 hp rfl) hp)
  have h7 {i : ι} {p : ℝ × ℂ} (hi : 1 < m' i) (ht : S + l ≤ t) (hp : ‖p.2‖ < (T i).radius / 2)
      (hpy : T i p = y) : False := by
    obtain ⟨g, hg, hgv, hA⟩ := hst.exists_right i hi
    subst hpy
    exact hnot (h4 i hi (R := {q | S < q.1 ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius}) hS₂
      (by simpa using hg.mono hε) (by simpa using hA) t p
      ⟨by linarith, by linarith [(T i).radius_pos]⟩ (by linarith) (h5 hp rfl) hp)
  refine hnot (h1 hst t y ⟨fun i => ⟨?_, ?_, ?_⟩, hyV⟩)
  · rintro hi ⟨p, hp, hpy⟩
    have hp' : ‖p.2‖ < (T i).radius / 2 := lt_of_lt_of_le hp (by linarith [hr0 i])
    obtain ht | ht := lt_or_ge |t| (S + l)
    · obtain rfl : T i p = y := hpy
      exact hnot (h2 i hi hst.toIsTubeStart t p ht hp (h5 hp' rfl))
    obtain ⟨hm, hm', -⟩ := (hk i).2.2 hi
    obtain ht | ht := le_abs.1 ht
    · exact h7 hm' ht hp' hpy
    · exact h6 hm (by linarith) hp' hpy
  · rintro hi ht ⟨p, hp, hpy⟩
    exact h6 hi (by linarith) (lt_of_lt_of_eq hp (by ring)) hpy
  · rintro hi ht ⟨p, hp, hpy⟩
    exact h7 hi ht.le (lt_of_lt_of_eq hp (by ring)) hpy

end SeibergWitten.VortexEnd
