/-
The explicit field and the solutions on the planes near the ray of a perturbation.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.PlaneVortexLimit
import Canon.Lemmas.SeibergWitten.ZeroLine.RayVortex

/-!
# The explicit field near the ray and the solutions on the planes

Near the ray, where the component of the perturbation along the line is positive, both the explicit
field and the solutions on the planes across the line are close to a radial vortex. So they are
close to each other.

## Main definition

* `SeibergWitten.ZeroLine.IsStart`: the data of the explicit field.

## Main results

* `SeibergWitten.ZeroLine.exists_norm_sub_ray_le`: the solutions on the planes.
* `SeibergWitten.ZeroLine.exists_near_ray`: the explicit field.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The connection in other units. -/
theorem realConnection_scale (g : ℂ → ℝ) (s k : ℝ) (z : ℂ) :
    realConnection (fun w => g (s * w) + k) z = s * realConnection g (s * z) := by
  have h1 : (fun w : ℂ => ((g (s * w) + k : ℝ) : ℂ)) =
      fun w => (fun w => (g w : ℂ)) (s • w) + (k : ℂ) := by
    funext w
    push_cast
    simp
  have h2 : fderiv ℝ (fun w : ℂ => (fun w => (g w : ℂ)) (s • w)) z =
      s • fderiv ℝ (fun w => (g w : ℂ)) (s * z) := by
    rw [← real_smul]
    exact fderiv_comp_smul (𝕜 := ℝ) (f := fun w : ℂ => (g w : ℂ)) (x := z) s
  rw [realConnection, realConnection, wirtingerBar, wirtingerBar, h1, fderiv_add_const, h2]
  simp
  ring

/-- **The solutions on the planes near the ray** are radial vortices. -/
theorem exists_norm_sub_ray_le {g₀ : ℂ → ℝ} (hg₀ : IsProfile (1 / 2) g₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {μ : ℂ} {g : ℂ → ℝ} {ρ : ℝ}, μ ≠ 0 → 0 < ρ → ‖μ‖ ≤ δ * ρ →
      IsPotential (1 / 2) (ρ ^ 2) (ρ ^ 2 * μ) g → ∀ z, ‖μ‖ * ‖z‖ ≤ δ →
        ‖profileSection g z - ρ * profileSection g₀ (ρ * z)‖ ≤ ε * (‖μ‖ * (1 + ρ * ‖z‖)) ∧
          ‖betaSection (ρ ^ 2 * μ) g z - betaSection μ g₀ (ρ * z)‖ ≤ ε * (‖μ‖ * (1 + ρ * ‖z‖)) ∧
            ‖realConnection g z - ρ * realConnection g₀ (ρ * z)‖ ≤ ε * (‖μ‖ * (1 + ρ * ‖z‖)) := by
  obtain ⟨δ, hδ, H⟩ := exists_norm_sub_vortex_le (by norm_num) hg₀ hε
  refine ⟨δ, hδ, fun {μ g ρ} hμ hρ hμρ hg z hz => ?_⟩
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have h1 : IsPotential (1 / 2) 1 (μ / ρ) fun w => g ((ρ⁻¹ : ℝ) * w) + 2 * Real.log ρ⁻¹ := by
    have h2 := hg.scale (inv_pos.2 hρ)
    convert h2 using 1
    · field_simp
    · push_cast
      field_simp
  obtain ⟨h2, h3, h4⟩ := H (div_ne_zero hμ hρ0) h1 (by
    rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
    exact (div_le_iff₀ hρ).2 hμρ) (ρ * z) (by
    rw [← mul_assoc, div_mul_cancel₀ _ hρ0, norm_mul]
    exact hz)
  have h5 : ((ρ⁻¹ : ℝ) : ℂ) * (ρ * z) = z := by
    rw [ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hρ0, one_mul]
  have h6 : Real.exp (2 * Real.log ρ⁻¹) = (ρ⁻¹) ^ 2 := by
    rw [← Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (inv_pos.2 hρ)]
  have h7 : ε * (‖μ / ρ‖ * (1 + ‖(ρ : ℂ) * z‖)) * ρ = ε * (‖μ‖ * (1 + ρ * ‖z‖)) := by
    rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    field_simp
  have h8 {a b : ℂ} (h : ‖a - b‖ ≤ ε * (‖μ / ρ‖ * (1 + ‖(ρ : ℂ) * z‖))) :
      ‖ρ * a - ρ * b‖ ≤ ε * (‖μ‖ * (1 + ρ * ‖z‖)) := by
    rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hρ.le, mul_comm, ← h7]
    exact mul_le_mul_of_nonneg_right h hρ.le
  refine ⟨?_, ?_, ?_⟩
  · refine (le_of_eq ?_).trans (h8 h2)
    simp only [profileSection, h5, Real.exp_add, h6]
    congr 2
    push_cast
    field_simp
  · refine (le_of_eq ?_).trans (h8 h3)
    simp only [betaSection, h5, neg_add, Real.exp_add, Real.exp_neg (2 * _), h6]
    congr 2
    · push_cast
      field_simp
    · field_simp
  · refine (le_of_eq ?_).trans (h8 h4)
    rw [realConnection_scale, h5, ← mul_assoc, ofReal_inv, mul_inv_cancel₀ hρ0, one_mul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D S : Set (ℝ × ℂ)}
  {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {F : Y → Fin 3 → ℝ} {v' d : ℝ → Y → Fin 3 → ℝ}
  {l : ℝ → Y → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}

/-- The data of the explicit field on a region: the perturbation `F` has the length `l` and the
direction `v'`, and the section `σ` and the correction `B` are the parts of a constant spinor. -/
structure IsStart (m n : Fin 3 → ℝ) (w : ℍ[ℝ]) (f : ℝ × ℂ → Y) (μ : ℂ) (F : Y → Fin 3 → ℝ)
    (S : Set (ℝ × ℂ)) (v' : ℝ → Y → Fin 3 → ℝ) (l : ℝ → Y → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) : Prop where
  pos (t : ℝ) (p : ℝ × ℂ) (hp : p ∈ S) : 0 < l t (f p)
  field_eq (t : ℝ) (p : ℝ × ℂ) (hp : p ∈ S) : F (f p) = l t (f p) • v' t (f p)
  dotProduct_eq (t : ℝ) (p : ℝ × ℂ) (hp : p ∈ S) : v' t (f p) ⬝ᵥ v' t (f p) = 1
  form_eq (t : ℝ) (p : ℝ × ℂ) (hp : p ∈ S) : P t (f p) = 0
  section_eq (t : ℝ) (p : ℝ × ℂ) (hp : p ∈ S) : σ t (f p) =
    ‖μ‖⁻¹ • alphaPart (v' t (f p)) n (-(imQ m * w * lineValue n (μ / ‖μ‖)))
  correction_eq (t : ℝ) (p : ℝ × ℂ) (hp : p ∈ S) : B t (f p) =
    (2 * ‖μ‖) • betaPart (v' t (f p)) n (-(imQ m * w * lineValue n (μ / ‖μ‖)))

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The spinor with its correction. -/
theorem norm_correctedSpinor_sub_le {g₀ : ℂ → ℝ} {C δ : ℝ} (hC : HasRadialBounds g₀ C δ) {M Q : ℝ}
    {t ρ : ℝ} {y : Y} (hρ : 1 ≤ ρ) (hB : ‖B t y‖ ≤ 2 * M) (hv' : v' t y ⬝ᵥ v' t y = 1)
    (hd : ‖imQ (d t y)‖ ≤ Q) : ‖correctedSpinor (1 / 2) ρ v' d (vortexSpinor (1 / 2) g₀ ρ σ B) t y -
      vortexSpinor (1 / 2) g₀ ρ σ B t y‖ ≤ Q * (C + C ^ 2 * M) / ρ := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hC0 := hC.nonneg
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hQ : 0 ≤ Q := (norm_nonneg _).trans hd
  have hM : 0 ≤ M := by linarith [norm_nonneg (B t y)]
  have h4 : √(2 * (1 / 2)) = (1 : ℝ) := by norm_num
  have h5 : √(1 / 2 / 2) = (1 / 2 : ℝ) := by
    rw [show (1 / 2 / 2 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : ‖vortexSpinor (1 / 2) g₀ ρ σ B t y‖ ≤ (C + C ^ 2 * M) * ρ := by
    have h2 := hC.radius_mul_exp_le hr
    have h3 := hC.one_sub_mul_exp_neg_le_const hr
    have h6 := hC.one_sub_mul_exp_neg_nonneg hr
    rw [vortexSpinor, h4, h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc (1 / 2 : ℝ),
      Real.norm_of_nonneg (by positivity)]
    have h7 := mul_le_mul_of_nonneg_left h2 hρ0.le
    have h8 := mul_le_mul h3 hB (norm_nonneg _) (by positivity)
    have h9 := mul_le_mul_of_nonneg_left hρ (show 0 ≤ C ^ 2 * M by positivity)
    linarith
  rw [correctedSpinor, sub_sub_cancel_left, norm_neg, norm_smul, norm_mul, norm_mul, norm_imQ hv',
    mul_one, Real.norm_of_nonneg (by positivity)]
  have h2 := mul_le_mul hd h1 (norm_nonneg _) hQ
  rw [le_div_iff₀ hρ0]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hρ0.le).trans ?_
  field_simp
  linarith [mul_nonneg hQ hC0]

/-- The data in the coordinates, near the ray. -/
theorem IsStart.eventually_eq (h : IsStart m n w f μ F S v' l σ P B)
    (hF : IsFlatLine he u v m n w D f μ c F) (hS : IsOpen S) (hSD : S ⊆ D) {p : ℝ × ℂ} (hp : p ∈ S)
    (hc : ∀ᶠ t in 𝓝 p.1, c t = 1) {L : ℝ × ℂ → ℝ}
    (hL : L = fun q => √(1 + 4 * (‖μ‖ * ‖q.2‖) ^ 2)) : ∀ᶠ q in 𝓝 p, q ∈ S ∧ ∀ s,
      l s (f q) = L q ∧ σ s (f q) =
          partsSpinor m n w (conj (μ * conj q.2) * μ / (‖μ‖ ^ 2 * L q : ℝ))
            (((L q - 1) / (2 * ‖μ‖ ^ 2 * L q) : ℝ) * μ) ∧
        B s (f q) = partsSpinor m n w (-(2 * conj (μ * conj q.2) * μ / L q))
          (((L q + 1) / L q : ℝ) * μ) := by
  filter_upwards [hS.mem_nhds hp, continuousAt_fst.eventually hc.eventually_nhds] with q hq hq'
  refine ⟨hq, fun s => ?_⟩
  have h1 : c q.1 = 1 := hq'.self_of_nhds
  have h2 : deriv c q.1 = 0 := by
    rw [EventuallyEq.deriv_eq (f := fun _ => 1) hq', deriv_const]
  have h3 : acrossField c μ q = μ * conj q.2 := by simp [acrossField, h2]
  obtain ⟨h4, h5, h6⟩ := hF.parts_eq (hSD hq) (L := L q) (h.pos s q hq) (h.field_eq s q hq)
    (h.dotProduct_eq s q hq) (by rw [hL, h1, h3, norm_mul, norm_conj, one_pow])
  rw [h3, h1] at h5 h6
  exact ⟨h4, (h.section_eq s q hq).trans h5, (h.correction_eq s q hq).trans h6⟩

/-- **The explicit field near the ray** is near the solutions on the planes. -/
theorem exists_near_ray {g₀ : ℂ → ℝ} (hg₀ : IsProfile (1 / 2) g₀) {ε : ℝ} (hε : 0 < ε) {μ : ℂ}
    (hμ : μ ≠ 0) (Q : ℝ) : ∃ δ ρ₀ : ℝ, 0 < δ ∧ 0 < ρ₀ ∧ ∀ {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]}
      {D S : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {c : ℝ → ℝ} {F : Y → Fin 3 → ℝ}
      {v' d : ℝ → Y → Fin 3 → ℝ} {l : ℝ → Y → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]},
      IsFlatLine he u v m n w D f μ c F → IsOpen S → S ⊆ D → IsStart m n w f μ F S v' l σ P B →
      ∀ p ∈ S, (∀ᶠ t in 𝓝 p.1, c t = 1) → ‖p.2‖ ≤ δ → ∀ t, ‖imQ (d t (f p))‖ ≤ Q → ∀ ρ, ρ₀ ≤ ρ →
      ∀ {g : ℂ → ℝ}, IsPotential (1 / 2) (ρ ^ 2) (ρ ^ 2 * μ) g →
        ‖-(1 / 2 : ℝ) • star (vortexForm he u v' g₀ ρ P σ t (f p) + strengthForm e v' l t (f p)) +
          imQ m * lineValue v (realConnection g p.2)‖ ≤ ε * ‖betaSection (ρ ^ 2 * μ) g p.2‖ ∧
        ‖√(l t (f p)) • correctedSpinor (1 / 2) ρ v' d (vortexSpinor (1 / 2) g₀ ρ σ B) t (f p) -
          partsSpinor m n w (profileSection g p.2) (betaSection (ρ ^ 2 * μ) g p.2)‖ ≤
            ε * ‖betaSection (ρ ^ 2 * μ) g p.2‖ := by
  obtain ⟨C, δ₀, hC⟩ := hg₀.exists_radialBounds (by norm_num)
  have hμ0 := norm_pos_iff.2 hμ
  have hC1 := hC.one_le
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min (1 / (2 * C)) (ε / (16 * C)) := ⟨_, rfl⟩
  have hε0 : 0 < ε' := by rw [hε']; positivity
  obtain ⟨δ₁, hδ₁, H⟩ := exists_norm_sub_ray_le hg₀ hε0
  refine ⟨min (δ₁ / ‖μ‖) (min (1 / (3 * ‖μ‖)) (ε / (352 * C ^ 3 * ‖μ‖))),
    max 1 (max (‖μ‖ / δ₁) (32 * |Q| * C * (C + C ^ 2 * ‖μ‖) / (ε * ‖μ‖))), by positivity,
    by positivity, fun {v m n w D S f c F v' d l σ P B} hF hS hSD h p hp hc hy t hd ρ hρ g hg => ?_⟩
  simp only [le_min_iff, max_le_iff] at hy hρ
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨hρ1, hρ2, hρ3⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hQ : |Q| = Q := abs_of_nonneg ((norm_nonneg _).trans hd)
  rw [le_div_iff₀ hμ0] at hy1
  rw [le_div_iff₀ (by positivity)] at hy2 hy3
  rw [div_le_iff₀ hδ₁] at hρ2
  rw [hQ, div_le_iff₀ (by positivity)] at hρ3
  obtain ⟨h1, h2, h3⟩ := H hμ hρ0 (by linarith) hg p.2 (by linarith)
  obtain ⟨T, hT⟩ : ∃ T, T = ‖μ‖ * (1 + ρ * ‖p.2‖) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hMT : ‖μ‖ ≤ T := by
    rw [hT]
    exact le_mul_of_one_le_right hμ0.le (le_add_of_nonneg_right (by positivity))
  rw [← hT] at h1 h2 h3
  -- the size of the solutions on the planes
  have hε1 : ε' * (2 * C) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), hε']
    exact min_le_left _ _
  have hε2 : ε' * (16 * C) ≤ ε := by
    rw [← le_div_iff₀ (by positivity), hε']
    exact min_le_right _ _
  have h4 : T ≤ 2 * C * ‖betaSection (ρ ^ 2 * μ) g p.2‖ := by
    have h5 : T ≤ C * ‖betaSection μ g₀ (ρ * p.2)‖ := by
      have h6 := hC.mul_exp_le (ρ * ‖p.2‖) (by positivity)
      have h7 : g₀ (ρ * p.2) = g₀ (ρ * ‖p.2‖ : ℝ) := hg₀.eq_of_norm_eq _ _ (by simp)
      rw [betaSection, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h7,
        Real.exp_neg, hT]
      have h8 := Real.exp_pos (g₀ (ρ * ‖p.2‖ : ℝ))
      rw [mul_left_comm C, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ h8).2 h6) hμ0.le
    have h6 := norm_sub_norm_le (betaSection μ g₀ (ρ * p.2)) (betaSection (ρ ^ 2 * μ) g p.2)
    rw [norm_sub_rev] at h6
    have h7 := mul_le_mul_of_nonneg_left (h6.trans h2) (show 0 ≤ 2 * C by positivity)
    have h8 := mul_le_mul_of_nonneg_right hε1 hT0.le
    linarith
  have hev := h.eventually_eq hF hS hSD hp hc rfl
  have hM : 8 * (‖μ‖ * ‖p.2‖) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hμ0.le (norm_nonneg p.2)]
  set L : ℝ × ℂ → ℝ := fun q => √(1 + 4 * (‖μ‖ * ‖q.2‖) ^ 2) with hL
  have hL0 (q : ℝ × ℂ) : 0 < L q := Real.sqrt_pos.2 (by positivity)
  have hray (q : ℝ × ℂ) : conj (μ * conj q.2) * μ / (‖μ‖ ^ 2 * L q : ℝ) = q.2 / L q := by
    have k1 : (‖μ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ0.ne'
    have k2 : (L q : ℂ) ≠ 0 := ofReal_ne_zero.2 (hL0 q).ne'
    rw [map_mul, conj_conj]
    push_cast
    field_simp
    linear_combination q.2 * conj_mul' μ
  obtain ⟨h5, h6, h7⟩ := hev.self_of_nhds.2 t
  have hy0 : 22 * C ^ 2 * ‖μ‖ * ‖p.2‖ ≤ ε / (16 * C) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hε3 : ε' ≤ ε / (16 * C) := by rwa [le_div_iff₀ (by positivity)]
  have hT1 : ε / (16 * C) * T ≤ ε / 8 * ‖betaSection (ρ ^ 2 * μ) g p.2‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h4 hε.le]
  constructor
  · have h8 : ‖-(1 / 2 : ℝ) • star (vortexForm he u v' g₀ ρ P σ t (f p) +
        strengthForm e v' l t (f p)) + imQ m * lineValue v (ρ * realConnection g₀ (ρ * p.2))‖ ≤
          13 * C * ‖μ‖ ^ 2 * ‖p.2‖ := by
      rcases eq_or_ne p.2 0 with h0 | h0
      · rw [form_eq_zero hF.isFlatRegion hg₀ (hSD hp) h0 (h.dotProduct_eq t p hp) (h.form_eq t p hp)
          hL (hev.mono fun q hq s => (hq.2 s).1) (hev.mono fun q hq s => ?_), h0, mul_zero,
          hg₀.realConnection_eq]
        · simp [lineValue]
        · have k1 : L q ^ 2 = 1 ^ 2 + 4 * ‖μ * conj q.2‖ ^ 2 := by
            rw [hL, Real.sq_sqrt (by positivity), norm_mul, norm_conj, one_pow]
          have k2 := hL0 q
          rw [(hq.2 s).2.1, norm_section_sq hF.isFlatFrame hμ (hL0 q) k1]
          rw [norm_mul, norm_conj] at k1
          field_simp
          linarith
      · refine norm_form_sub_le hF.isFlatRegion hF.direction_eq hF.isFlatFrame hg₀ hC hμ (hSD hp) h0
          hM hρ0 (h.dotProduct_eq t p hp) ?_ (h.form_eq t p hp) hL
          (hev.mono fun q hq s => (hq.2 s).1)
          (hev.mono fun q hq s => by rw [← hray]; exact (hq.2 s).2.1)
        rw [h.section_eq t p hp, mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart
          (h.dotProduct_eq t p hp) hF.isFlatFrame.spinorDirection]
    have h9 : -(1 / 2 : ℝ) • star (vortexForm he u v' g₀ ρ P σ t (f p) +
        strengthForm e v' l t (f p)) + imQ m * lineValue v (realConnection g p.2) =
          (-(1 / 2 : ℝ) • star (vortexForm he u v' g₀ ρ P σ t (f p) +
            strengthForm e v' l t (f p)) + imQ m * lineValue v (ρ * realConnection g₀ (ρ * p.2))) +
          imQ m * lineValue v (realConnection g p.2 - ρ * realConnection g₀ (ρ * p.2)) := by
      rw [sub_eq_add_neg, lineValue_add, lineValue_neg]
      noncomm_ring
    rw [h9]
    refine (norm_add_le_of_le h8 ((norm_imQ_mul_lineValue hF.isFlatFrame _).trans_le h3)).trans ?_
    have h10 : 13 * C * ‖μ‖ ^ 2 * ‖p.2‖ ≤ ε / (16 * C) * T := by
      refine le_trans ?_ (mul_le_mul hy0 hMT hμ0.le (by positivity))
      have h11 : 13 * C ≤ 22 * C ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h11 (show 0 ≤ ‖μ‖ ^ 2 * ‖p.2‖ by positivity)]
    have h11 := mul_le_mul_of_nonneg_right hε3 hT0.le
    linarith [mul_nonneg hε.le (norm_nonneg (betaSection (ρ ^ 2 * μ) g p.2))]
  · have k1 : ‖√(L p) • vortexSpinor (1 / 2) g₀ ρ σ B t (f p) - partsSpinor m n w
        (ρ * profileSection g₀ (ρ * p.2)) (betaSection μ g₀ (ρ * p.2))‖ ≤
          22 * C ^ 2 * ‖μ‖ ^ 2 * ‖p.2‖ * (1 + ρ * ‖p.2‖) :=
      norm_spinor_sub_le hF.isFlatFrame hg₀ hC hμ hM rfl hρ0 rfl h6 h7
    have k2 : L p ^ 2 = 1 ^ 2 + 4 * ‖μ * conj p.2‖ ^ 2 := by
      rw [hL, Real.sq_sqrt (by positivity), norm_mul, norm_conj, one_pow]
    have k3 : ‖B t (f p)‖ ≤ 2 * ‖μ‖ := by
      rw [h7]
      exact norm_correction_sq hF.isFlatFrame (hL0 p) k2
    have k4 := norm_correctedSpinor_sub_le (σ := σ) hC hρ1 k3 (h.dotProduct_eq t p hp) hd
    have k5 : √(L p) ≤ 2 := by
      rw [norm_mul, norm_conj] at k2
      refine Real.sqrt_le_iff.2 ⟨zero_le_two, ?_⟩
      nlinarith [hL0 p]
    have k6 : √(l t (f p)) •
        correctedSpinor (1 / 2) ρ v' d (vortexSpinor (1 / 2) g₀ ρ σ B) t (f p) -
          partsSpinor m n w (profileSection g p.2) (betaSection (ρ ^ 2 * μ) g p.2) =
          √(L p) • (correctedSpinor (1 / 2) ρ v' d (vortexSpinor (1 / 2) g₀ ρ σ B) t (f p) -
            vortexSpinor (1 / 2) g₀ ρ σ B t (f p)) +
          (√(L p) • vortexSpinor (1 / 2) g₀ ρ σ B t (f p) - partsSpinor m n w
            (ρ * profileSection g₀ (ρ * p.2)) (betaSection μ g₀ (ρ * p.2))) -
          partsSpinor m n w (profileSection g p.2 - ρ * profileSection g₀ (ρ * p.2))
            (betaSection (ρ ^ 2 * μ) g p.2 - betaSection μ g₀ (ρ * p.2)) := by
      rw [h5, partsSpinor_sub, smul_sub]
      abel
    rw [k6]
    refine (norm_sub_le_of_le (norm_add_le_of_le ?_ k1)
      ((norm_partsSpinor_le hF.isFlatFrame _ _).trans (add_le_add h1 h2))).trans
        (?_ : ε / (16 * C) * T + _ + _ ≤ _)
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul k5 k4 (norm_nonneg _) zero_le_two).trans ?_
      have k7 := mul_le_mul_of_nonneg_left hMT (show 0 ≤ ρ * ε by positivity)
      rw [mul_div_assoc', div_le_iff₀ hρ0, div_mul_eq_mul_div, div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      linarith
    · have k7 : 22 * C ^ 2 * ‖μ‖ ^ 2 * ‖p.2‖ * (1 + ρ * ‖p.2‖) =
          22 * C ^ 2 * ‖μ‖ * ‖p.2‖ * T := by
        rw [hT]
        ring
      rw [k7]
      have k8 := mul_le_mul_of_nonneg_right hy0 hT0.le
      have k9 := mul_le_mul_of_nonneg_right hε3 hT0.le
      linarith [mul_nonneg hε.le (norm_nonneg (betaSection (ρ ^ 2 * μ) g p.2))]

end SeibergWitten.ZeroLine
