/-
The length of approximate solutions along a surface that ends at the zeros of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Zeros
import Canon.Lemmas.SeibergWitten.VortexEnd.SpinorLength
import Canon.Lemmas.SeibergWitten.ZeroLine.PlaneVacuum
import Canon.Lemmas.SeibergWitten.ZeroLine.VacuumPair

/-!
# The length of approximate solutions

Consider approximate solutions of the Seiberg-Witten equations along a surface, for a perturbation
with zeros. Where a section with the same zeros is not small the spinor is nearly as long as the
vacuum. Near the zeros of the perturbation this holds for the solutions on the planes.

## Main results

* `SeibergWitten.ZeroLine.exists_mul_sqrt_le_norm_sections`: the solutions on the planes.
* `SeibergWitten.ZeroLine.IsNearSlices.le_norm_sq`: spinors near these solutions.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_le_norm_sq`: the approximate solutions.
-/

open Complex Filter SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine Set
open scoped ContDiff Manifold Quaternion

namespace SeibergWitten.ZeroLine

/-- **The solutions on the planes are nearly as long as the vacuum** away from the zero of `α`. -/
theorem exists_mul_sqrt_le_norm_sections {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) : ∃ L : ℝ,
    ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ c m g → ∀ z,
      L * ‖m‖ ^ (2 / 3 : ℝ) ≤ |c| + ‖m‖ * ‖z‖ → (0 < c → L ≤ (c + ‖m‖ * ‖z‖) * ‖z‖ ^ 2) →
        (1 - η) * √(c ^ 2 + 4 * ‖m * z‖ ^ 2) ≤
          ‖profileSection g z‖ ^ 2 + ‖betaSection m g z‖ ^ 2 := by
  obtain ⟨L, hL⟩ := exists_norm_sub_vacuum_le hκ (by positivity : 0 < η / 4)
  refine ⟨max L 1, fun {c m g} hm hg z h1 h2 => ?_⟩
  obtain ⟨h3, h4, -⟩ := hL hm hg z
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans h1)
    fun hc => (le_max_left _ _).trans (h2 hc)
  have hcs : |c| ≤ √(c ^ 2 + 4 * ‖m * z‖ ^ 2) :=
    Real.abs_le_sqrt (by linarith [sq_nonneg ‖m * z‖])
  set s := √(c ^ 2 + 4 * ‖m * z‖ ^ 2)
  obtain ⟨hc1, hc2⟩ := abs_le.1 hcs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have key {x w : ℂ} {y : ℝ} (hw : w ≠ 0) (hy : 0 ≤ y) (hys : y ≤ s)
      (h : ‖x * ‖w‖ - w * √y‖ ≤ η / 4 * √s * ‖w‖) : y - η / 2 * s ≤ ‖x‖ ^ 2 := by
    have h5 := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le h)
    rw [norm_mul, norm_mul, norm_real, norm_real, norm_norm,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm ‖x‖, ← mul_sub,
      mul_comm (η / 4 * √s)] at h5
    have h6 := le_of_mul_le_mul_left h5 (norm_pos_iff.2 hw)
    have h7 := Real.sqrt_le_sqrt hys
    have h8 := Real.sq_sqrt hy
    have h9 := Real.sq_sqrt hs0
    have h10 := Real.sqrt_nonneg y
    have h11 := norm_nonneg x
    have h12 := Real.sqrt_nonneg s
    rcases le_total √y ‖x‖ with h13 | h13
    · have := pow_le_pow_left₀ h10 h13 2
      nlinarith
    · nlinarith [mul_le_mul h6 (add_le_add h7 (h13.trans h7)) (by positivity) (by positivity)]
  have h5 : (s + c) / 2 - η / 2 * s ≤ ‖profileSection g z‖ ^ 2 := by
    rcases eq_or_ne z 0 with rfl | hz
    · have h6 : c ≤ 0 := by
        by_contra! h6
        have h7 := h2 h6
        rw [norm_zero, zero_pow two_ne_zero, mul_zero] at h7
        linarith [le_max_right L 1]
      have h7 : s = -c := by
        simp [s, Real.sqrt_sq_eq_abs, abs_of_nonpos h6]
      nlinarith [sq_nonneg ‖profileSection g 0‖]
    · exact key hz (by linarith) (by linarith) h3
  have h6 := key hm (by linarith) (by linarith) h4
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
  {f : ℝ × ℂ → Y} {ε : ℝ} {μ : ℂ} {c : ℝ → ℝ}

/-- **The length of a spinor** near the solutions on the planes. -/
theorem IsNearSlices.le_norm_sq {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    (h : IsNearSlices he u v m n w D f (1 / 2) ε μ c g A φ) (hε : ε ≤ 1 / 32) (t : ℝ) {p : ℝ × ℂ}
    (hp : p ∈ D) :
    59 / 64 * (‖profileSection (g p.1) p.2‖ ^ 2 + ‖betaSection μ (g p.1) p.2‖ ^ 2) ≤
      ‖φ t (f p)‖ ^ 2 := by
  obtain ⟨x, y, h1, h2, h3⟩ := h.exists_pair t p hp
  have h4 : φ t (f p) = partsSpinor m n w (x 1) (y 1) := by
    simpa [flatPair, partsSpinor] using congrArg WithLp.snd h1
  rw [h4, norm_partsSpinor_sq h.isFlatFrame]
  have h5 : √(2 * (1 / 2)) = 1 := by norm_num
  rw [h5, ofReal_one, one_mul] at h2 h3
  generalize profileSection (g p.1) p.2 = α at *
  generalize betaSection μ (g p.1) p.2 = β at *
  have h6 : ‖x 1 - α‖ ≤ ε * ‖β‖ := (PiLp.norm_apply_le _ 1).trans h2
  have h7 : ‖y 1 - β‖ ≤ ε * ‖β‖ := (PiLp.norm_apply_le _ 1).trans h3
  have h8 := mul_le_mul_of_nonneg_right hε (norm_nonneg β)
  have h9 := norm_sub_norm_le α (x 1)
  have h10 := norm_sub_norm_le β (y 1)
  rw [norm_sub_rev] at h9 h10
  have h11 := norm_nonneg (x 1)
  have h12 := norm_nonneg α
  have h13 := norm_nonneg β
  have h14 : (31 / 32 * ‖β‖) ^ 2 ≤ ‖y 1‖ ^ 2 := by gcongr; linarith
  have h15 : ‖α‖ ^ 2 - ‖α‖ * ‖β‖ / 16 ≤ ‖x 1‖ ^ 2 := by
    rcases le_total ‖α‖ ‖x 1‖ with h16 | h16
    · nlinarith [pow_le_pow_left₀ h12 h16 2, mul_nonneg h12 h13]
    · nlinarith
  nlinarith [sq_nonneg (5 * ‖α‖ - 2 * ‖β‖)]

/-- **The length of the field** near a line. -/
theorem IsFlatLine.norm_imQ_le {F : Y → Fin 3 → ℝ} (h : IsFlatLine he u v m n w D f μ c F)
    {p : ℝ × ℂ} (hp : p ∈ D) (hε : 0 ≤ ε) (hc : |deriv c p.1| ≤ ε * ‖μ‖) :
    ‖imQ (F (f p))‖ ≤ (1 + ε / 2) * √(c p.1 ^ 2 + 4 * ‖μ * p.2‖ ^ 2) := by
  have h1 : ‖2 * I * acrossField c μ p‖ ≤ (1 + ε / 2) * (2 * ‖μ * p.2‖) := by
    have h2 : ‖acrossField c μ p‖ ≤ ‖μ * p.2‖ + |deriv c p.1| * ‖p.2‖ / 2 := by
      refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul, norm_div, norm_I, Complex.norm_two]
      linarith [mul_le_mul_of_nonneg_left (abs_re_le_norm p.2) (abs_nonneg (deriv c p.1))]
    rw [norm_mul] at h2 ⊢
    rw [norm_mul, norm_mul, norm_I, Complex.norm_two]
    linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg p.2)]
  rw [norm_imQ_eq, h.field_apply p hp, dotProduct_field h.isFlatRegion.dotProduct_line
    h.isFlatRegion.dotProduct_plane h.isFlatRegion.dotProduct_eq_zero]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [mul_nonneg (by positivity : 0 ≤ ε + ε ^ 2 / 4) (sq_nonneg (c p.1))]

end SeibergWitten.ZeroLine

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The length of a perturbation is nearly that of the field. -/
private theorem norm_imQ_le_of_norm_sub_le {w F : Fin 3 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖w - r • F‖ ≤ 1) : ‖imQ w‖ ≤ r * ‖imQ F‖ + 2 := by
  have h1 : imQ w = imQ (w - r • F) + r • imQ F := by
    change imQCLM w = imQCLM (w - r • F) + r • imQCLM F
    rw [map_sub, map_smul, sub_add_cancel]
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hr]
  linarith [norm_imQ_le (w - r • F)]

/-- The length of approximate solutions in flat coordinates. -/
private theorem FlatChart.eventually_le_norm_sq {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) : ∀ᶠ ρ : ℝ in atTop, ∀ {ε : ℝ} {g : ℝ → ℂ → ℝ}
      {A φ : ℝ → Y → ℍ[ℝ]}, ε ≤ 1 / 32 →
      IsNearSlices he u Z.line Z.side Z.spin Z.turn Z.region Z.toFun (1 / 2) ε (ρ ^ 2 * Z.rate)
        (fun t => ρ ^ 2 * Z.length t) g A φ →
      ∀ (t : ℝ) (p : ℝ × ℂ) (w : Fin 3 → ℝ), p ∈ Z.region → (0 < Z.length p.1 → c ≤ ‖p.2‖) →
        ‖w - ρ ^ 2 • F (Z.toFun p)‖ ≤ 1 → δ * ρ ^ 2 ≤ ‖imQ w‖ →
          7 / 8 * ‖imQ w‖ ≤ ‖φ t (Z.toFun p)‖ ^ 2 := by
  obtain ⟨L, hL⟩ := exists_mul_sqrt_le_norm_sections one_half_pos (by norm_num : (0 : ℝ) < 1 / 64)
  have hr := norm_pos_iff.2 Z.isFlatLine.rate_ne_zero
  have h1 : ∀ᶠ R : ℝ in atTop, 0 < R ∧ 400 ≤ δ * R ∧ L ≤ δ * R / 4 * c ^ 2 ∧
      L * (R * ‖Z.rate‖) ^ (2 / 3 : ℝ) ≤ δ * R / 4 := by
    filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop hδ).eventually_ge_atTop 400,
      (tendsto_id.const_mul_atTop (by positivity : 0 < δ / 4 * c ^ 2)).eventually_ge_atTop L,
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop
        (by positivity : 0 < δ / 4)).eventually_ge_atTop (L * ‖Z.rate‖ ^ (2 / 3 : ℝ))]
        with R hR h1 h2 h3
    refine ⟨hR, h1, h2.trans_eq (by rw [id_eq]; ring), ?_⟩
    rw [Real.mul_rpow hR.le hr.le]
    have h4 : R ^ (1 / 3 : ℝ) * R ^ (2 / 3 : ℝ) = R := by
      rw [← Real.rpow_add hR]
      norm_num
    have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ R ^ (2 / 3 : ℝ))
    rw [mul_assoc (δ / 4), h4] at h5
    linarith
  filter_upwards [(tendsto_pow_atTop two_ne_zero).eventually h1]
    with ρ ⟨hρ0, hρ1, hρ2, hρ3⟩ ε g A φ hε h t p w hp hpc hw hw'
  have hρ : (ρ : ℂ) ^ 2 = (ρ ^ 2 : ℝ) := by push_cast; rfl
  have h2 : |deriv Z.length p.1| ≤ 1 / 32 * ‖Z.rate‖ := by
    have h3 := h.abs_deriv_le p.1
    rw [deriv_const_mul_field, abs_mul, norm_mul, abs_of_pos hρ0, hρ, norm_real,
      Real.norm_of_nonneg hρ0.le] at h3
    have h4 := mul_le_mul_of_nonneg_right hε hr.le
    refine le_trans (le_of_mul_le_mul_left (h3.trans_eq ?_) hρ0) h4
    ring
  have h3 := norm_imQ_le_of_norm_sub_le hρ0.le hw
  have h4 := mul_le_mul_of_nonneg_left (Z.isFlatLine.norm_imQ_le (Z.closure_subset
    (subset_closure hp)) (by norm_num) h2) hρ0.le
  have h5 := hL h.rate_ne_zero (h.isPotential p.1) p.2
  have h6 := h.le_norm_sq hε t hp
  have h7 : √((ρ ^ 2 * Z.length p.1) ^ 2 + 4 * ‖ρ ^ 2 * Z.rate * p.2‖ ^ 2) =
      ρ ^ 2 * √(Z.length p.1 ^ 2 + 4 * ‖Z.rate * p.2‖ ^ 2) := by
    rw [← Real.sqrt_sq hρ0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ0.le, mul_assoc,
      norm_mul, hρ, norm_real, Real.norm_of_nonneg hρ0.le]
    ring_nf
  rw [h7, norm_mul (_ ^ 2), hρ, norm_real, Real.norm_of_nonneg hρ0.le, abs_mul,
    abs_of_pos hρ0] at h5
  have h8 : √(Z.length p.1 ^ 2 + 4 * ‖Z.rate * p.2‖ ^ 2) ≤
      |Z.length p.1| + 2 * (‖Z.rate‖ * ‖p.2‖) := by
    rw [norm_mul]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← sq_abs (Z.length p.1)]
    have : 0 ≤ |Z.length p.1| * (‖Z.rate‖ * ‖p.2‖) := by positivity
    linarith
  have h9 := mul_le_mul_of_nonneg_left h8 hρ0.le
  have h10 := mul_nonneg hρ0.le (abs_nonneg (Z.length p.1))
  have h11 : δ * ρ ^ 2 / 4 ≤ ρ ^ 2 * |Z.length p.1| + ρ ^ 2 * ‖Z.rate‖ * ‖p.2‖ := by linarith
  have h12 := h5 (hρ3.trans h11) fun h12 => by
    have h13 : 0 < Z.length p.1 := pos_of_mul_pos_right h12 hρ0.le
    rw [abs_of_pos h13] at h11
    exact hρ2.trans (mul_le_mul h11 (pow_le_pow_left₀ hc.le (hpc h13) 2) (by positivity)
      (by positivity))
  rw [hρ] at h6
  linarith

variable [CompactSpace Y] {J ι : Type*} [Finite J] [Finite ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

/-- **The spinor of the start** of a surface is nearly as long as that of the vacuum where a section
`s` with the same zeros is not small. -/
theorem StillSet.HasSurface.exists_le_norm_sq
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f)
    {s : ℝ → Y → ℍ[ℝ]} (hs : ∀ δ > 0, ∃ c > 0, ∀ t y, δ ≤ ‖s t y‖ →
      (y ∉ interior N.carrier → c ≤ ‖σ₀ t y‖) ∧ ∀ j, ∀ p ∈ closure (N.chart j).region,
        (N.chart j).toFun p = y → 0 < (N.chart j).length p.1 → c ≤ ‖p.2‖) :
    ∃ S₀ : ℝ, ∀ {S l r ε ε₀ ε' K : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]},
      let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      S₀ ≤ S → 0 < l → (∀ i, 2 * r ≤ (T i).radius) → IsNormalSection he u v Ω σ P B →
      IsPositiveMultiple Ω ε' σ₀ σ → ε ≤ 1 / 32 → ε₀ ≤ 1 → ∀ δ : ℝ, 0 < δ → ∃ ρ₀ : ℝ,
        ∀ (ρ : ℝ) (w : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
          N.IsPerturbation v μ (1 / 2) ρ 1 0 w →
          IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r 1 ε ε₀ K f σ P B a a' A φ → ∀ t y,
            δ ≤ ‖s t y‖ → δ * ρ ^ 2 ≤ √(w t y ⬝ᵥ w t y) →
              7 / 8 * √(w t y ⬝ᵥ w t y) ≤ ‖φ t y‖ ^ 2 := by
  obtain ⟨S₀, hS₀⟩ := h.exists_le_norm_alphaPart hn hn1 one_half_pos hf
  refine ⟨S₀, fun {S l r ε ε₀ ε' K σ P B} => ?_⟩
  intro Ω hS hl hr hσ hp hε hε₀ δ hδ
  obtain ⟨c, hc, hs⟩ := hs δ hδ
  obtain ⟨m₀, hm₀, hm⟩ := h.exists_pos
  obtain ⟨ρ₁, h1⟩ := hS₀ hS hl hr hσ hp hε₀ (min c (1 / 64)) (by positivity)
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.1 ((eventually_ge_atTop ρ₁).and
    ((eventually_all.2 fun j => (N.chart j).eventually_le_norm_sq hδ hc).and
      (((tendsto_pow_atTop two_ne_zero).const_mul_atTop hm₀).eventually_ge_atTop (20 : ℝ) |>.and
        (((tendsto_pow_atTop two_ne_zero).const_mul_atTop hδ).eventually_ge_atTop (400 : ℝ) |>.and
          (eventually_ge_atTop 0)))))
  refine ⟨ρ₀, fun ρ w A φ hρ hw hst t y hy hwy => ?_⟩
  obtain ⟨h2, h3, h4, h5, h6⟩ := hρ₀ ρ hρ
  obtain ⟨hs1, hs2⟩ := hs t y hy
  rw [← norm_imQ_eq] at hwy ⊢
  have h21 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have hF (hyN : y ∈ N.domain) : ‖w t y - ρ ^ 2 • N.field y‖ ≤ 1 := by
    simpa only [h21, one_mul] using hw.norm_sub_field_le t y hyN
  by_cases hyN : y ∈ interior N.carrier
  · obtain hyc | hyj := N.carrier_subset (interior_subset hyN)
    · -- the core
      have hyc := interior_subset hyc
      have h7 := norm_imQ_le_of_norm_sub_le (sq_nonneg ρ) (hF (.inl hyc))
      have h8 := (hst.norm_sub_vacuum_le t y hyc).2
      have h9 := congrArg norm (N.eventually_vacuum.self_of_nhdsSet y hyc).2.2.2
      rw [norm_mul, norm_mul, norm_star, norm_imQ (hn1 y), mul_one] at h9
      have h10 := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le h8)
      rw [h21, Real.sqrt_one, mul_one, norm_smul, Real.norm_of_nonneg h6] at h10
      have h11 : 17 ≤ ρ * ‖N.vacuum y‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        nlinarith
      nlinarith [norm_nonneg (φ t y)]
    · -- the flat coordinates
      obtain ⟨j, p, hpj, rfl⟩ := mem_iUnion.1 hyj
      obtain ⟨g, hg⟩ := hst.exists_isNearSlices j
      exact h3 j hε hg t p _ hpj (hs2 j p (subset_closure hpj) rfl)
        (hF (.inr (mem_iUnion.2 ⟨j, p, subset_closure hpj, rfl⟩))) hwy
  · have h7 := h1 ρ h2 A φ hst t y hyN ((min_le_left _ _).trans (hs1 hyN))
    have h8 := hw.norm_sub_le t y hyN
    rw [h21, one_mul, Pi.zero_apply, sub_zero] at h8
    have h9 := norm_imQ_le_of_norm_sub_le (mul_nonneg (sq_nonneg ρ) (hm₀.le.trans (hm t y))) h8
    rw [norm_imQ (h.dotProduct_self t y), mul_one] at h9
    have h10 := norm_alphaPart_sub_le (h.dotProduct_self t y) (hn1 y) (φ := φ t y) (ψ := 0)
      (by simp)
    rw [sub_zero, sub_zero] at h10
    rw [h21, one_mul] at h7
    have h11 : 63 / 64 * (ρ * √(μ t y)) ≤ ‖φ t y‖ := by
      refine le_trans ?_ (h7.trans h10)
      gcongr
      linarith [min_le_right c (1 / 64)]
    have h12 := pow_le_pow_left₀ (by positivity) h11 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (hm₀.le.trans (hm t y))] at h12
    have h13 := mul_le_mul_of_nonneg_right (hm t y) (sq_nonneg ρ)
    linarith

end SeibergWitten.VortexEnd
