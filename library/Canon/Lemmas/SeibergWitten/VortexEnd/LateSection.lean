/-
Sections with zeros along a current are not small off the closed orbits at large times.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor

/-!
# Sections with zeros along a current at large times

At the ends the zeros of a section with zeros along a current tend to closed orbits. So at large
times its length is bounded below near every other point.

## Main results

* `SeibergWitten.VortexSurface.HasPolynomialEnd.exists_eventually_le_norm`: one end.
* `SeibergWitten.VortexEnd.IsCurrentSection.exists_le_norm`: both ends.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten

open VortexLine VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {y₀ : Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Points that are not on the orbit stay away from it. -/
theorem VortexLine.LinearTube.exists_eventually_le (T : LinearTube e) (hy : ∀ t, y₀ ≠ T (t, 0)) :
    ∃ r > 0, ∀ᶠ y in 𝓝 y₀, ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → T p = y → r ≤ ‖p.2‖ := by
  obtain ⟨r, h0, hr, h⟩ : ∃ r, 0 < r ∧ r ≤ T.radius ∧ y₀ ∉ T.image r := by
    by_cases h : y₀ ∈ T.image T.radius
    · obtain ⟨q, hq : ‖q.2‖ < T.radius, rfl⟩ := h
      refine ⟨‖q.2‖, norm_pos_iff.2 fun h => hy q.1 (congrArg T (Prod.ext rfl h)), hq.le, ?_⟩
      rintro ⟨p, hp : ‖p.2‖ < ‖q.2‖, h⟩
      rw [((T.eq_iff p q (hp.trans hq) hq).1 h).1] at hp
      exact lt_irrefl _ hp
    · exact ⟨_, T.radius_pos, le_rfl, h⟩
  obtain ⟨K, hK, h1, h2⟩ := (T.shrink h0 hr).exists_isCompact (half_lt_self h0)
  refine ⟨r / 2, half_pos h0, ?_⟩
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h' => h (h1 h')] with y hy p _ hp
  exact le_of_not_gt fun h' => hy (hp ▸ h2 p h'.le)

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube e}

/-- The lower coefficients of the polynomials of an end tend to zero. -/
theorem VortexSurface.eventually_norm_sum_le {m : ℕ} {c : Fin m → ℝ × ℝ → ℂ}
    (hc : ∀ j, ∃ δ > 0, EmbeddedContact.Ends.HasDecay δ (c j)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ < R → ‖∑ j, c j (s, p.1) * p.2 ^ (j : ℕ)‖ ≤ ε := by
  have h1 : Tendsto (fun q => ∑ j, ‖c j q‖ * |R| ^ (j : ℕ)) (comap Prod.fst atTop) (𝓝 0) := by
    choose δ hδ hc using hc
    simpa using tendsto_finsetSum Finset.univ fun j _ =>
      ((hc j).tendsto (hδ j)).norm.mul_const (|R| ^ (j : ℕ))
  filter_upwards [eventually_comap.1 (h1.eventually_le_const hε)] with s hs p hp
  refine (norm_sum_le_of_le _ fun j _ => ?_).trans (hs (s, p.1) rfl)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hp.le.trans (le_abs_self R)) _)
    (norm_nonneg _)

/-- **At large times** a section with a polynomial end is not small off the closed orbits. -/
theorem VortexSurface.HasPolynomialEnd.exists_eventually_le_norm {m : ι → ℕ}
    {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} {d : ι → ℤ} {x : Y → ℍ[ℝ]} {σ : ℝ → Y → ℍ[ℝ]}
    (h : HasPolynomialEnd T c d x σ) (hx : IsOrbitSection he u v T m x)
    (hc : ∀ i j, ∃ δ > 0, EmbeddedContact.Ends.HasDecay δ (c i j))
    (hy : ∀ i t, m i ≠ 0 → y₀ ≠ T i (t, 0)) :
    ∃ C > 0, ∀ᶠ q in atTop ×ˢ 𝓝 y₀, C ≤ ‖σ q.1 q.2‖ := by
  have h1 (i : ι) : ∃ r > 0, ∀ᶠ y in 𝓝 y₀, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → T i p = y →
      r ≤ ‖p.2 ^ m i‖ := by
    by_cases hm : m i = 0
    · exact ⟨1, one_pos, .of_forall fun y p _ _ => by rw [hm, pow_zero, norm_one]⟩
    · obtain ⟨r, hr, h1⟩ := (T i).exists_eventually_le fun t => hy i t hm
      refine ⟨r ^ m i, pow_pos hr _, h1.mono fun y hy p hp hpy => ?_⟩
      rw [norm_pow]
      exact pow_le_pow_left₀ hr.le (hy p hp hpy) _
  choose r hr h1 using h1
  have h0 : 0 < ‖x y₀‖ := norm_pos_iff.2 fun h => by
    obtain ⟨i, t, hm, h2⟩ := hx.exists_eq y₀ h
    exact hy i t hm h2
  have h2 : ∀ᶠ C : ℝ in 𝓝[>] 0, 0 < C ∧ C < ‖x y₀‖ ∧ ∀ i, C ≤ r i / 2 :=
    eventually_mem_nhdsWithin.and (((eventually_lt_nhds h0).and (eventually_all.2 fun i =>
      eventually_le_nhds (half_pos (hr i)))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨C, hC, h2, h3⟩ := h2.exists
  refine ⟨C, hC, ?_⟩
  have h4 := (h.eventually_eq.and ((eventually_all.2 h.eventually_eq_tube).and (eventually_all.2
    fun i => eventually_norm_sum_le (hc i) (T i).radius (half_pos (hr i))))).prod_mk
      ((eventually_all.2 h1).and (hx.contMDiff.continuous.norm.continuousAt.eventually_const_lt h2))
  filter_upwards [h4] with ⟨s, y⟩ ⟨⟨h5, h6, h7⟩, h8, h9⟩
  by_cases h10 : ∃ i, y ∈ (T i).image ((T i).radius / 2)
  · obtain ⟨i, p, hp : ‖p.2‖ < (T i).radius / 2, rfl⟩ := h10
    have hp' := hp.trans (half_lt_self (T i).radius_pos)
    have h11 : ‖exp (2 * Real.pi * I * d i * p.1 / (T i).period)‖ = 1 := by
      rw [show 2 * Real.pi * I * d i * p.1 / (T i).period =
        (2 * Real.pi * d i * p.1 / (T i).period : ℝ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    change C ≤ ‖σ s (T i p)‖
    rw [h6 i p hp, norm_orbitSpinor, norm_mul, h11, one_mul, endPolynomial]
    have h12 : ‖(T i).cutoff (2 * p.2) • ∑ j, c i j (s, p.1) * p.2 ^ (j : ℕ)‖ ≤ r i / 2 := by
      rw [norm_smul, LinearTube.cutoff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
        (h7 i p hp')
    have h13 := norm_sub_le_norm_add (p.2 ^ m i)
      ((T i).cutoff (2 * p.2) • ∑ j, c i j (s, p.1) * p.2 ^ (j : ℕ))
    linarith [h3 i, h8 i p hp' rfl]
  · change C ≤ ‖σ s y‖
    rw [h5 y fun i hi => h10 ⟨i, hi⟩]
    exact h9.le

/-- **At large times** the section of a current is not small off the closed orbits. -/
theorem VortexEnd.IsCurrentSection.exists_le_norm {k m m' : ι → ℕ} {ν : ι → ℝ} {Z : Set (ℝ × Y)}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {x x' : Y → ℍ[ℝ]}
    {σ : ℝ → Y → ℍ[ℝ]} (h : VortexEnd.IsCurrentSection he u v T k m m' ν Z a a' x x' σ)
    (hy : ∀ i t, m i ≠ 0 ∨ m' i ≠ 0 → y₀ ≠ T i (t, 0)) :
    ∃ W ∈ 𝓝 y₀, ∃ S c : ℝ, 0 < c ∧ ∀ y ∈ W, ∀ t, S ≤ |t| → c ≤ ‖σ t y‖ := by
  obtain ⟨c, c', n, n', -, hc, hc', h1, h2, -⟩ := h.exists_end
  obtain ⟨C, hC, h3⟩ := h1.exists_eventually_le_norm h.isOrbitSection.1 hc.exists_hasDecay
    fun i t hi => hy i t (.inl hi)
  obtain ⟨C', hC', h4⟩ := h2.exists_eventually_le_norm h.isOrbitSection.2 hc'.exists_hasDecay
    fun i t hi => hy i t (.inr hi)
  obtain ⟨p, hp, q, hq, h5⟩ := eventually_prod_iff.1 (h3.and h4)
  obtain ⟨S, hS⟩ := eventually_atTop.1 hp
  refine ⟨{y | q y}, hq, S, min C C', lt_min hC hC', fun y hy t ht => ?_⟩
  obtain ⟨h6, h7⟩ := h5 (hS _ ht) hy
  rcases le_total 0 t with h8 | h8
  · rw [abs_of_nonneg h8] at h7
    exact (min_le_right _ _).trans h7
  · rw [abs_of_nonpos h8, neg_neg] at h6
    exact (min_le_left _ _).trans h6

end SeibergWitten
