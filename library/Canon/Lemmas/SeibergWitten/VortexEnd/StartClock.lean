/-
A clock for the approximate solutions near a current.
-/
import Canon.Lemmas.SeibergWitten.LargeField.TubeDiscs
import Canon.Lemmas.SeibergWitten.VortexEnd.NormalTube
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexLine.CutVacuum
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveClock
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionRules

/-!
# Clocks at the start

Let a current be simple near a point, and not tangent to the time there. Then there is a function
that measures the time of the approximate solutions near this current.

## Main result

* `SeibergWitten.VortexEnd.exists_isClock_of_isStart`
-/

open Filter Set SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

/-- A larger constant. -/
theorem _root_.SeibergWitten.VortexSurface.IsClock.mono {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {K K' ρ : ℝ} {φ : ℝ → Y → ℍ[ℝ]}
    {b : ℝ → Y → ℝ} (h : IsClock e K ρ φ b) (hK : K ≤ K') (hρ : 0 < ρ) : IsClock e K' ρ φ b := by
  have h1 : 0 ≤ K := nonneg_of_mul_nonneg_left ((pathMean_nonneg _).trans h.pathMean_le)
    (by positivity)
  have h2 := pos_of_mul_pos_right ((by positivity : 0 < ρ ^ 4).trans_le h.le_integral) h1
  exact ⟨h.isTestField, h.pathMean_le.trans (by gcongr), h.pathMean_deriv_le.trans (by gcongr),
    h.integral_abs_le.trans (by gcongr), h.integral_abs_deriv_le.trans (by gcongr),
    h.le_integral.trans (mul_le_mul_of_nonneg_right hK h2.le)⟩

/-- A curve that is longer than the multiple of another one moves if this one does. -/
private theorem deriv_ne_zero_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {t d : ℝ} (hd : 0 < d) (hf : f t = 0) (hf1 : deriv f t ≠ 0)
    (hg : DifferentiableAt ℝ g t) (hg0 : g t = 0) (h : ∀ᶠ s in 𝓝 t, d * ‖f s‖ ≤ ‖g s‖) :
    deriv g t ≠ 0 := by
  intro h1
  have h2 := hg.hasDerivAt.isLittleO
  rw [h1] at h2
  simp only [hg0, sub_zero, smul_zero] at h2
  have h3 : HasDerivAt f 0 t := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [hf, sub_zero, smul_zero]
    refine (Asymptotics.IsBigO.of_bound d⁻¹ ?_).trans_isLittleO h2
    filter_upwards [h] with s hs
    rwa [inv_mul_eq_div, le_div_iff₀' hd]
  exact hf1 h3.deriv

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} [Finite ι] {T : ι → LinearTube e}
  {k m m' : ι → ℕ}

/-- A point off the multiple orbits has a neighbourhood where the current is simple. -/
private theorem exists_simpleRegion_mem_nhds {p₀ : ℝ × Y}
    (h : ∀ i t, k i ≠ 0 → p₀.2 ≠ T i (t, 0)) : ∃ r₁ > 0, ∀ S r a : ℝ, |p₀.1| < S → 0 < r → r ≤ r₁ →
      simpleRegion T k m m' S r a ∈ 𝓝 p₀ := by
  have h1 (i : ι) : ∃ K ∈ 𝓝 p₀.2, ∀ᶠ r : ℝ in 𝓝[>] 0, 1 < k i → ∀ y ∈ K, y ∉ (T i).image r := by
    by_cases hi : 1 < k i
    · obtain ⟨K, hK, hK1, hK2⟩ := exists_compact_subset (T i).isCompact_orbit.isClosed.isOpen_compl
        (x := p₀.2) (by
          rintro ⟨p, hp, h2⟩
          exact h i p.1 (by lia) (by rw [← h2, ← show p.2 = 0 from hp]))
      exact ⟨K, mem_interior_iff_mem_nhds.1 hK1,
        ((T i).eventually_forall_notMem_image hK fun y hy => hK2 hy).mono fun r h _ => h⟩
    · exact ⟨univ, univ_mem, .of_forall fun r h => absurd h hi⟩
  choose K hK h1 using h1
  obtain ⟨r₁, hr₁, h2⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.1 (eventually_all.2 h1)
  refine ⟨r₁, hr₁, fun S r a hS hr hr' => ?_⟩
  filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds hS,
    continuous_snd.continuousAt.eventually (eventually_all.2 hK)] with p h3 h4 i
  have h5 : |p.1| < S := h3
  exact ⟨fun hi => h2 ⟨hr, hr'⟩ i hi _ (h4 i), fun _ h6 => absurd h6 (by linarith [neg_abs_le p.1]),
    fun _ h6 => absurd h6 (by linarith [le_abs_self p.1])⟩

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ν : ι → ℝ} {κ : ℝ} {f : ℂ → ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}

/-- **Clocks at the start of a current** that is simple and moves at the point `p₀`. -/
theorem exists_isClock_of_isStart
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hκ : 0 < κ)
    (hf : IsProfile κ f) {σ₀ : ℝ → Y → ℍ[ℝ]} {p₀ : ℝ × Y}
    (h : ∀ i t, k i ≠ 0 → p₀.2 ≠ T i (t, 0)) (h0 : σ₀ p₀.1 p₀.2 = 0)
    (h1 : deriv (fun s => σ₀ s p₀.2) p₀.1 ≠ 0) : ∃ S₁ r₁ : ℝ, 0 < r₁ ∧
      ∀ {S l r c d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
        S₁ ≤ S → 0 ≤ l → r ≤ r₁ → IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
        IsPositiveMultiple (simpleRegion T k m m' (S + 2 * l) r (1 / 2)) c σ₀ σ →
        ∃ K ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ b : ℝ → Y → ℝ, (∀ t y, K ≤ |t| → b t y = 0) ∧
          ∀ (ε M : ℝ) (A φ : ℝ → Y → ℍ[ℝ]),
            IsStart he u v T k m m' ν κ ρ S (2 * l) r 1 ε M f σ P B a a' A φ →
              IsClock e K ρ φ b := by
  obtain ⟨r₁, hr₁, h2⟩ := exists_simpleRegion_mem_nhds (m := m) (m' := m') h
  refine ⟨|p₀.1| + 1, r₁, hr₁, fun {S l r c d σ P B foot R} hS hl hr hN hσ => ?_⟩
  have h3 := h2 (S + 2 * l) r (1 / 2) (by linarith) hN.pos hr
  have h4 := hN.isNormalSection
  obtain ⟨C, δ, hδ, h5⟩ := hσ
  have h6 {p : ℝ × Y} (hp : p ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2)) :
      δ / 2 * ‖σ₀ p.1 p.2‖ ≤ ‖σ p.1 p.2‖ ∧ (σ₀ p.1 p.2 = 0 → σ p.1 p.2 = 0) := by
    obtain ⟨q, hq, -, h6, -⟩ := h5 p hp
    refine ⟨?_, fun h7 => by simpa [h7] using h6⟩
    have h7 := norm_sub_norm_le (q • σ₀ p.1 p.2) (σ p.1 p.2)
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (hδ.le.trans hq)] at h7
    nlinarith [mul_le_mul_of_nonneg_right hq (norm_nonneg (σ₀ p.1 p.2))]
  have h7 : ContDiff ℝ ∞ fun s => σ s p₀.2 :=
    (h4.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have h8 : deriv (fun s => σ s p₀.2) p₀.1 ≠ 0 :=
    deriv_ne_zero_of_le (half_pos hδ) h0 h1 (h7.differentiable (by simp) _)
      ((h6 (mem_of_mem_nhds h3)).2 h0) ((by fun_prop : ContinuousAt (fun s : ℝ => (s, p₀.2))
        p₀.1).eventually h3 |>.mono fun s hs => (h6 hs).1)
  obtain ⟨K, ρ₀, h9⟩ := (h4.mono (Ω' := simpleRegion T k m m' (S + 2 * l) r (1 / 2) ∩
    {p | |p.1| < |p₀.1| + 1}) inter_subset_left).exists_isClock (contMDiff_direction he u hu hu0)
      (fun y => dotProduct_direction_self he u (hu0 y)) (hv.comp contMDiff_snd) (fun _ => hv1) hf hκ
      (inter_mem h3 ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds (lt_add_one |p₀.1|)))
      ((h6 (mem_of_mem_nhds h3)).2 h0) h8
  refine ⟨max K (|p₀.1| + 1), max ρ₀ 1, fun ρ hρ => ?_⟩
  obtain ⟨b, hb, h9⟩ := h9 ρ ((le_max_left _ _).trans hρ)
  refine ⟨b, fun t y ht => ?_, fun ε M A φ hA => ?_⟩
  · by_contra h10
    exact absurd (hb (subset_tsupport (fun p : ℝ × Y => b p.1 p.2) (show (t, y) ∈ _ from h10))).2
      (not_lt.2 ((le_max_right _ _).trans ht))
  · exact (h9 φ hA.contMDiff_spinor fun p hp => (hA.norm_sub_le p hp.1).2).mono (le_max_left _ _)
      (one_pos.trans_le ((le_max_right _ _).trans hρ))

end SeibergWitten.VortexEnd
