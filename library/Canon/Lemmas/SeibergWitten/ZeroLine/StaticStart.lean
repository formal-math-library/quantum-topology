/-
Exact static solutions of the Seiberg-Witten equations near a given approximate solution on an open
set.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticCutoff
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticSlices

/-!
# Exact solutions near a start

Let a large perturbation have a line of zeros, and let an approximate static solution be given on an
open set which contains no zeros of the perturbation, near the solutions on the planes across the
line. Then there is an exact solution everywhere, and on compact subsets of the open set it is as
near to the given one as the equations are solved by it.

## Main result

* `SeibergWitten.ZeroLine.exists_static_near_start`: the exact solution.
-/

open Complex Filter Metric Set Topology SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ} {m : ℂ} {c : ℝ → ℝ}

/-- Cut-off functions that do not change under the half turn. -/
private theorem exists_cutoff {S L : Set (ℝ × ℂ)} (hS : IsOpen S)
    (hSt : ∀ t z, (t, z) ∈ S → (t, -z) ∈ S) (hL : IsCompact L) (hLS : L ⊆ S) :
    ∃ χ : ℝ × ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ q, χ q ∈ Icc 0 1) ∧ (∀ t z, χ (t, -z) = χ (t, z)) ∧
      (∃ K, IsCompact K ∧ K ⊆ S ∧ ∀ q ∉ K, χ q = 0) ∧
        ∃ d, 0 < d ∧ ∀ p ∈ L, ∀ q, ‖p - q‖ < d → ∀ᶠ q' in 𝓝 q, χ q' = 1 := by
  have h1 : Continuous fun q : ℝ × ℂ => (q.1, -q.2) := by fun_prop
  obtain ⟨χ, hχ, h01, h2, K, hK, hKS, h3⟩ := Manifold.exists_contDiff_eq_one_near
    (hL.union (hL.image h1)) hS (union_subset hLS (image_subset_iff.2 fun q hq => hSt _ _ (hLS hq)))
  obtain ⟨W, hW, hLW, hWχ⟩ := mem_nhdsSet_iff_exists.1 h2
  obtain ⟨d, hd, hdW⟩ := hL.exists_thickening_subset_open (hW.inter (hW.preimage h1))
    (fun p hp => ⟨hLW (.inl hp), hLW (.inr (mem_image_of_mem _ hp))⟩)
  refine ⟨fun q => χ q * χ (q.1, -q.2), hχ.mul (hχ.comp (contDiff_fst.prodMk contDiff_snd.neg)),
    fun q => ⟨mul_nonneg (h01 _).1 (h01 _).1, mul_le_one₀ (h01 _).2 (h01 _).1 (h01 _).2⟩,
    fun t z => by simp [mul_comm], ⟨K, hK, hKS, fun q hq => by simp [h3 q hq]⟩, d, hd,
    fun p hp q hq => ?_⟩
  filter_upwards [(hW.inter (hW.preimage h1)).mem_nhds (hdW (mem_thickening_iff.2 ⟨p, hp, by
    rwa [dist_comm, dist_eq_norm]⟩))] with q' hq'
  have h4 : χ q' = 1 := hWχ hq'.1
  have h5 : χ (q'.1, -q'.2) = 1 := hWχ hq'.2
  rw [h4, h5, one_mul]

/-- The size of a large perturbation on a compact set without zeros. -/
private theorem exists_sqrt_fieldSize_bounds {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hc : Continuous c) (hm : m ≠ 0) (h0 : ∀ p ∈ K, p.2 = 0 → c p.1 ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ ρ, 1 ≤ ρ → ∀ p ∈ K,
      ρ ≤ R * √(fieldSize (ρ ^ 2 * c p.1) (ρ ^ 2 * m) p.2) ∧
        √(fieldSize (ρ ^ 2 * c p.1) (ρ ^ 2 * m) p.2) ≤ R * ρ := by
  have hm0 := norm_pos_iff.2 hm
  have h1 : ContinuousOn (fun p : ℝ × ℂ => |c p.1| + ‖m‖ * ‖p.2‖) K := by fun_prop
  obtain ⟨a, ha, h2⟩ := hK.exists_forall_le' h1 (a := 0) fun p hp => by
    rcases eq_or_ne p.2 0 with h3 | h3
    · have := abs_pos.2 (h0 p hp h3)
      positivity
    · have := norm_pos_iff.2 h3
      positivity
  obtain ⟨M, h3⟩ := hK.exists_bound_of_continuousOn h1
  obtain ⟨R, hR1, hR2, hR3⟩ : ∃ R, 1 ≤ R ∧ a⁻¹ ≤ R ∧ M + ‖m‖ ^ (2 / 3 : ℝ) ≤ R :=
    ⟨max 1 (max a⁻¹ (M + ‖m‖ ^ (2 / 3 : ℝ))), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hR : R ≤ R ^ 2 := by nlinarith
  refine ⟨R, hR1, fun ρ hρ p hp => ?_⟩
  have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  have h4 : fieldSize (ρ ^ 2 * c p.1) (ρ ^ 2 * m) p.2 =
      ρ ^ 2 * (|c p.1| + ‖m‖ * ‖p.2‖) + (ρ ^ 2 * ‖m‖) ^ (2 / 3 : ℝ) := by
    have h5 : ‖(ρ ^ 2 * m : ℂ)‖ = ρ ^ 2 * ‖m‖ := by
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (by linarith)]
    rw [fieldSize, h5, abs_mul, abs_of_pos (by positivity : 0 < ρ ^ 2)]
    ring
  have h5 : (ρ ^ 2 * ‖m‖) ^ (2 / 3 : ℝ) ≤ ρ ^ 2 * ‖m‖ ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hm0.le]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le hρ2 (by norm_num)).trans_eq (Real.rpow_one _)
  have h6 := h2 p hp
  have h7 := (le_abs_self _).trans (h3 p hp)
  constructor
  · rw [← div_le_iff₀' (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [h4, div_pow, div_le_iff₀ (by positivity)]
    have h8 : 1 ≤ R * a := by rwa [inv_le_iff_one_le_mul₀ ha] at hR2
    have h9 : 1 ≤ (|c p.1| + ‖m‖ * ‖p.2‖) * R ^ 2 := by
      refine h8.trans ?_
      rw [mul_comm]
      gcongr
    have h10 : 0 ≤ (ρ ^ 2 * ‖m‖) ^ (2 / 3 : ℝ) * R ^ 2 := by positivity
    have h11 := mul_le_mul_of_nonneg_left h9 (sq_nonneg ρ)
    linarith
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [h4]
    have h8 := mul_le_mul_of_nonneg_left ((add_le_add h7 le_rfl).trans (hR3.trans hR)) (sq_nonneg ρ)
    linarith

/-- The static equations depend on the pair near the point only. -/
private theorem staticValue_congr {w : ℝ × ℂ → ℂ} {p : ℝ × ℂ}
    {U V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
    (h : U =ᶠ[𝓝 p] V) : staticValue κ c w U p = staticValue κ c w V p := by
  unfold staticValue
  rw [h.fderiv_eq, h.eq_of_nhds]

/-- The exact static solution near a pair that is cut off. -/
private theorem exists_static_near_glued (hκ : 0 < κ) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ {m : ℂ}
    {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {ε : ℝ}, m ≠ 0 → ContDiff ℝ ∞ c →
    (∀ t, IsPotential κ (c t) m (g t)) → ε ≤ ε₀ → (∀ t, |deriv c t| ≤ ε * ‖m‖) →
    ∀ {S K : Set (ℝ × ℂ)} {χ : ℝ × ℂ → ℝ}, IsOpen S → (∀ t z, (t, z) ∈ S → (t, -z) ∈ S) →
    IsClosed K → K ⊆ S → ContDiff ℝ ∞ χ → (∀ q, χ q ∈ Icc 0 1) → (∀ t z, χ (t, -z) = χ (t, z)) →
    (∀ q ∉ K, χ q = 0) →
    ∀ {U : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))},
      ContDiffOn ℝ ∞ U S → (∀ t z, (t, z) ∈ S → U (t, -z) = halfTurn (U (t, z))) →
      (∀ q ∈ S, ‖U q - planePair κ m g q‖ ≤ ε * ‖betaSection m (g q.1) q.2‖) →
      (∀ q ∈ K, ‖fderiv ℝ χ q‖ ≤ √(fieldSize (c q.1) m q.2)) →
      (∀ q ∈ K, ‖staticValue κ c (acrossField c m) U q‖ ≤
        ε * (‖m‖ * (‖q.2‖ + (√(fieldSize (c q.1) m q.2))⁻¹) + max (-c q.1) 0)) →
      ∃ V, ContDiff ℝ ∞ V ∧ (∀ q, staticValue κ c (acrossField c m) V q = 0) ∧
        (∀ q, ‖V q - planePair κ m g q‖ ≤ C * ε * ‖betaSection m (g q.1) q.2‖) ∧
        ∀ p η, χ p = 1 → (∀ q, (χ =ᶠ[𝓝 q] 1) → ‖staticValue κ c (acrossField c m) U q‖ ≤
            η * (1 + √(fieldSize (c p.1) m p.2) * ‖p - q‖) ^ 3 * fieldSize (c q.1) m q.2) →
          (∀ q, ¬(χ =ᶠ[𝓝 q] 1) →
            C * ε ≤ η * (1 + √(fieldSize (c p.1) m p.2) * ‖p - q‖) ^ 3) →
          ‖V p - U p‖ ≤ C * η * √(fieldSize (c p.1) m p.2) := by
  obtain ⟨ε₁, C, hε₁, hC, hT⟩ := exists_static_near_slices hκ
  obtain ⟨N, hN, hG⟩ := exists_norm_staticValue_glued_le hκ
  refine ⟨min 1 (ε₁ / N), 1 + C * N + C + 3 * N, by positivity, by positivity,
    fun {m c g ε} hm hc hg hε hcε {S K χ} hS hSt hK hKS hχ h01 hχt hχK {U} hU hUt hU1 hχ1 hU2 => ?_⟩
  have hm0 := norm_pos_iff.2 hm
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hcε 0)) hm0
  have hP := contDiff_planePair hκ hm hc hg
  let W (q : ℝ × ℂ) := planePair κ m g q + χ q • (U q - planePair κ m g q)
  have hWP {q : ℝ × ℂ} (hq : q ∉ K) : W =ᶠ[𝓝 q] planePair κ m g := by
    filter_upwards [hK.isOpen_compl.mem_nhds hq] with q' hq'
    simp [W, hχK q' hq']
  have hW : ContDiff ℝ ∞ W := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : q ∈ K
    · exact hP.contDiffAt.add (hχ.contDiffAt.smul
        ((hU.contDiffAt (hS.mem_nhds (hKS hq))).sub hP.contDiffAt))
    · exact hP.contDiffAt.congr_of_eventuallyEq (hWP hq)
  have hPt (t : ℝ) (z : ℂ) : planePair κ m g (t, -z) = halfTurn (planePair κ m g (t, z)) :=
    isEquivariant_planePair hκ hm hg t z
  have hWt : IsEquivariant W := fun t z => by
    change W (t, -z) = halfTurn (W (t, z))
    simp only [W, hχt, hPt, map_add, map_smul]
    by_cases hq : (t, z) ∈ S
    · rw [hUt t z hq, map_sub]
    · rw [hχK _ fun h => hq (hKS h), zero_smul, zero_smul]
  have hW1 (q : ℝ × ℂ) : ‖W q - planePair κ m g q‖ ≤ ε * ‖betaSection m (g q.1) q.2‖ := by
    simp only [W, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (h01 q).1]
    by_cases hq : q ∈ K
    · exact (mul_le_of_le_one_left (norm_nonneg _) (h01 q).2).trans (hU1 q (hKS hq))
    · rw [hχK q hq, zero_mul]
      positivity
  have hW2 (q : ℝ × ℂ) : ‖staticValue κ c (acrossField c m) W q‖ ≤ N * ε *
      (‖m‖ * (‖q.2‖ + (√(fieldSize (c q.1) m q.2))⁻¹) + max (-c q.1) 0) := by
    obtain ⟨h1, h2⟩ := hG (q := q) hm hc hg (hε.trans (min_le_left _ _)) (hcε q.1) rfl
    by_cases hq : q ∈ K
    · exact h2 ((hU.contDiffAt (hS.mem_nhds (hKS hq))).differentiableAt (by simp))
        (hχ.differentiable (by simp) q) (h01 q) (hU1 q (hKS hq)) (hχ1 q hq) (hU2 q hq)
    · rwa [staticValue_congr (hWP hq)]
  have hw : ContDiff ℝ ∞ (acrossField c m) := by
    have h1 : ContDiff ℝ ∞ (deriv c) := hc.deriv'
    exact (contDiff_const.mul (conjCLE.contDiff.comp contDiff_snd)).add (contDiff_const.mul
      (ofRealCLM.contDiff.comp ((h1.comp contDiff_fst).mul (reCLM.contDiff.comp contDiff_snd))))
  have hNε : ε ≤ N * ε := le_mul_of_one_le_left hε0 hN
  obtain ⟨V, hV, hV0, hV1, hV2⟩ := hT hm hc hg (ε := N * ε)
    ((le_div_iff₀' (by positivity)).1 (hε.trans (min_le_right _ _)))
    (fun t => (hcε t).trans (by gcongr)) hw (fun t z => by simp [acrossField]; ring) hW hWt
    (fun q => (hW1 q).trans (by gcongr)) hW2
  refine ⟨fun q => W q + V q, hW.add hV, hV0, fun q => ?_, fun p η hp h1 h2 => ?_⟩
  · rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add (hW1 q) (hV1 q)).trans ?_)
    have h3 : 0 ≤ (C + 3 * N) * (ε * ‖betaSection m (g q.1) q.2‖) := by positivity
    linarith
  · have h3 : W p + V p - U p = V p := by
      simp [W, hp]
    rw [h3]
    refine (hV2 p η fun q => ?_).trans ?_
    · by_cases hq : χ =ᶠ[𝓝 q] 1
      · have h4 : W =ᶠ[𝓝 q] U := by
          filter_upwards [hq] with q' hq'
          simp [W, hq']
        rw [staticValue_congr h4]
        exact h1 q hq
      · have h4 := mul_le_mul_of_nonneg_left (error_le_fieldSize hm (c q.1) q.2)
          (show 0 ≤ N * ε by positivity)
        have h5 := mul_le_mul_of_nonneg_right (h2 q hq) (fieldSize_pos hm (c q.1) q.2).le
        have h6 : 0 ≤ (1 + C * N + C) * (ε * fieldSize (c q.1) m q.2) :=
          mul_nonneg (by positivity) (mul_nonneg hε0 (fieldSize_pos hm _ _).le)
        linarith [hW2 q]
    · have h4 : 0 ≤ η := by
        by_cases hq : χ =ᶠ[𝓝 p] 1
        · have h5 := (norm_nonneg _).trans (h1 p hq)
          rw [mul_assoc] at h5
          exact nonneg_of_mul_nonneg_left h5 (by have := fieldSize_pos hm (c p.1) p.2; positivity)
        · exact nonneg_of_mul_nonneg_left ((h2 p hq).trans' (by positivity)) (by positivity)
      gcongr
      linarith [mul_pos hC (one_pos.trans_le hN)]

/-- The error of the start changes slowly. -/
private theorem decay_le {ρ : ℝ} (hρ : 0 ≤ ρ) (p q : ℝ × ℂ) :
    ((1 + ρ * ‖q.2‖) ^ 3)⁻¹ + ρ⁻¹ ≤
      (1 + ρ * ‖p - q‖) ^ 3 * (((1 + ρ * ‖p.2‖) ^ 3)⁻¹ + ρ⁻¹) := by
  have h1 : ‖p.2‖ ≤ ‖q.2‖ + ‖p - q‖ :=
    (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl (norm_snd_le (p - q)))
  have h2 : 1 + ρ * ‖p.2‖ ≤ (1 + ρ * ‖p - q‖) * (1 + ρ * ‖q.2‖) := by
    have h3 := mul_le_mul_of_nonneg_left h1 hρ
    have h4 : 0 ≤ ρ * ‖p - q‖ * (ρ * ‖q.2‖) := by positivity
    linarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 3
  have h4 : 1 ≤ (1 + ρ * ‖p - q‖) ^ 3 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  rw [mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left (by positivity) h4)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact h3.trans_eq (by ring)

/-- **Exact static solutions near a start** that is given on an open set only. -/
theorem exists_static_near_start {κ : ℝ} (hκ : 0 < κ) : ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 < C₀ ∧
    ∀ {μ : ℂ} {c : ℝ → ℝ} {ε : ℝ}, μ ≠ 0 → ContDiff ℝ ∞ c → 0 < ε → ε ≤ ε₀ →
    (∀ t, |deriv c t| ≤ ε * ‖μ‖) → ∀ {S L : Set (ℝ × ℂ)}, IsOpen S →
    (∀ t z, (t, z) ∈ S → (t, -z) ∈ S) → IsCompact L → L ⊆ S → (∀ p ∈ S, p.2 = 0 → c p.1 ≠ 0) →
    ∀ C₁ : ℝ, ∃ C₂ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ {g : ℝ → ℂ → ℝ},
      (∀ t, IsPotential κ (ρ ^ 2 * c t) (ρ ^ 2 * μ) (g t)) →
      ∀ {U : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))},
        ContDiffOn ℝ ∞ U S → (∀ t z, (t, z) ∈ S → U (t, -z) = halfTurn (U (t, z))) →
        (∀ p ∈ S, ‖U p - planePair κ (ρ ^ 2 * μ) g p‖ ≤
          ε * ‖betaSection (ρ ^ 2 * μ) (g p.1) p.2‖) →
        (∀ p ∈ S, ‖staticValue κ (fun t => ρ ^ 2 * c t)
          (acrossField (fun t => ρ ^ 2 * c t) (ρ ^ 2 * μ)) U p‖ ≤
            C₁ * (((1 + ρ * ‖p.2‖) ^ 3)⁻¹ + ρ⁻¹)) →
        ∃ V : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
          ContDiff ℝ ∞ V ∧ (∀ p, staticValue κ (fun t => ρ ^ 2 * c t)
            (acrossField (fun t => ρ ^ 2 * c t) (ρ ^ 2 * μ)) V p = 0) ∧
          (∀ p, ‖V p - planePair κ (ρ ^ 2 * μ) g p‖ ≤
            C₀ * ε * ‖betaSection (ρ ^ 2 * μ) (g p.1) p.2‖) ∧
          ∀ p ∈ L, ‖V p - U p‖ ≤ C₂ * ρ⁻¹ * (((1 + ρ * ‖p.2‖) ^ 3)⁻¹ + ρ⁻¹) := by
  obtain ⟨ε₀, C, hε₀, hC, hT⟩ := exists_static_near_glued hκ
  refine ⟨ε₀, C, hε₀, hC, fun {μ c ε} hμ hc hε hε' hcε {S L} hS hSt hL hLS h0 C₁ => ?_⟩
  obtain ⟨χ, hχ, h01, hχt, ⟨K, hK, hKS, hχK⟩, d, hd, hχd⟩ := exists_cutoff hS hSt hL hLS
  obtain ⟨R, hR, hRF⟩ := exists_sqrt_fieldSize_bounds hK hc.continuous hμ fun p hp => h0 p (hKS hp)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hχ.continuous_fderiv (by simp)).continuousOn
  obtain ⟨A, hA1, hA2⟩ : ∃ A, |C₁| * R ^ 5 ≤ A ∧ C * ε * R ^ 3 / d ^ 3 ≤ A :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  have hμ0 := norm_pos_iff.2 hμ
  refine ⟨C * A * R, max 1 (max (R * M) (2 * |C₁| * R / (ε * ‖μ‖))),
    fun ρ hρ {g} hg {U} hU hUt hU1 hU2 => ?_⟩
  obtain ⟨hρ1, hρ2, hρ3⟩ := by simpa only [max_le_iff] using hρ
  have hρ0 : 0 < ρ := by linarith
  have hm : (ρ ^ 2 * μ : ℂ) ≠ 0 := by
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    positivity
  have hm1 : ‖(ρ ^ 2 * μ : ℂ)‖ = ρ ^ 2 * ‖μ‖ := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ0.le]
  obtain ⟨V, hV, hV0, hV1, hV2⟩ := hT (c := fun t => ρ ^ 2 * c t) hm (contDiff_const.mul hc) hg hε'
    (fun t => by
      rw [deriv_const_mul _ (hc.differentiable (by simp) t), abs_mul, hm1,
        abs_of_pos (by positivity : 0 < ρ ^ 2)]
      linarith [mul_le_mul_of_nonneg_left (hcε t) (sq_nonneg ρ)])
    hS hSt hK.isClosed hKS hχ h01 hχt hχK hU hUt hU1
    (fun q hq => (hM q hq).trans (le_of_mul_le_mul_left (hρ2.trans (hRF ρ hρ1 q hq).1)
      (by linarith))) (fun q hq => by
      have h1 : C₁ * (((1 + ρ * ‖q.2‖) ^ 3)⁻¹ + ρ⁻¹) ≤ 2 * |C₁| := by
        have h2 : ((1 + ρ * ‖q.2‖) ^ 3)⁻¹ + ρ⁻¹ ≤ 1 + 1 := add_le_add
          (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
          (inv_le_one_of_one_le₀ hρ1)
        refine (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)).trans ?_
        linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg C₁)]
      have h2 : 2 * |C₁| ≤ ε * (‖(ρ ^ 2 * μ : ℂ)‖ *
          (√(fieldSize (ρ ^ 2 * c q.1) (ρ ^ 2 * μ) q.2))⁻¹) := by
        rw [hm1, ← div_eq_mul_inv, ← mul_div_assoc,
          le_div_iff₀ (Real.sqrt_pos.2 (fieldSize_pos hm _ _))]
        rw [div_le_iff₀ (by positivity)] at hρ3
        have h3 := mul_le_mul_of_nonneg_left (hRF ρ hρ1 q hq).2
          (show 0 ≤ 2 * |C₁| by positivity)
        have h4 := mul_le_mul_of_nonneg_right hρ3 hρ0.le
        linarith
      refine (hU2 q (hKS hq)).trans (h1.trans (h2.trans ?_))
      rw [mul_add ‖(ρ ^ 2 * μ : ℂ)‖]
      have h3 : 0 ≤ max (-(ρ ^ 2 * c q.1)) 0 := le_max_right _ _
      have h4 : 0 ≤ ‖(ρ ^ 2 * μ : ℂ)‖ * ‖q.2‖ := by positivity
      gcongr
      linarith)
  refine ⟨V, hV, hV0, hV1, fun p hp => ?_⟩
  have hK1 {q : ℝ × ℂ} (hq : χ q = 1) : q ∈ K := by
    by_contra h
    exact zero_ne_one ((hχK q h).symm.trans hq)
  have hp1 : χ p = 1 := (hχd p hp p (by simpa using hd)).self_of_nhds
  obtain ⟨hF1, hF2⟩ := hRF ρ hρ1 p (hK1 hp1)
  obtain ⟨H, hH, hH0⟩ : ∃ H, H = ((1 + ρ * ‖p.2‖) ^ 3)⁻¹ + ρ⁻¹ ∧ ρ⁻¹ ≤ H :=
    ⟨_, rfl, le_add_of_nonneg_left (by positivity)⟩
  have hH1 : 0 < H := hH0.trans_lt' (by positivity)
  have hA0 : 0 ≤ A := hA1.trans' (by positivity)
  rw [← hH]
  refine (hV2 p (A * H / ρ ^ 2) hp1 (fun q hq => ?_) fun q hq => ?_).trans ?_
  · have h1 := hU2 q (hKS (hK1 hq.self_of_nhds))
    have h2 := decay_le hρ0.le p q
    have h3 := (hRF ρ hρ1 q (hK1 hq.self_of_nhds)).1
    rw [← hH] at h2
    have h4 : ρ ^ 2 ≤ R ^ 2 * fieldSize (ρ ^ 2 * c q.1) (ρ ^ 2 * μ) q.2 := by
      rw [← Real.sq_sqrt (fieldSize_pos hm (ρ ^ 2 * c q.1) q.2).le, ← mul_pow]
      gcongr
    generalize √(fieldSize (ρ ^ 2 * c p.1) (ρ ^ 2 * μ) p.2) = r at *
    have h5 : 1 + ρ * ‖p - q‖ ≤ R * (1 + r * ‖p - q‖) := by
      linarith [mul_le_mul_of_nonneg_right hF1 (norm_nonneg (p - q))]
    have h6 : 0 ≤ 1 + r * ‖p - q‖ := (pos_of_mul_pos_right (h5.trans_lt' (by positivity))
      (by linarith)).le
    have h7 := fieldSize_pos hm (ρ ^ 2 * c q.1) q.2
    generalize fieldSize (ρ ^ 2 * c q.1) (ρ ^ 2 * μ) q.2 = G at *
    calc _ ≤ |C₁| * ((1 + ρ * ‖p - q‖) ^ 3 * H) := h1.trans
          ((mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)).trans (by gcongr))
      _ ≤ |C₁| * ((R * (1 + r * ‖p - q‖)) ^ 3 * H) * (R ^ 2 * G / ρ ^ 2) := by
        refine (mul_le_mul_of_nonneg_left (by gcongr) (abs_nonneg _)).trans
          (le_mul_of_one_le_right (by positivity) ?_)
        rwa [one_le_div₀ (by positivity)]
      _ = |C₁| * R ^ 5 * (H / ρ ^ 2 * (1 + r * ‖p - q‖) ^ 3 * G) := by ring
      _ ≤ A * (H / ρ ^ 2 * (1 + r * ‖p - q‖) ^ 3 * G) := by gcongr
      _ = _ := by ring
  · have h1 : d ≤ ‖p - q‖ := by
      by_contra h
      exact hq (hχd p hp q (not_le.1 h))
    generalize √(fieldSize (ρ ^ 2 * c p.1) (ρ ^ 2 * μ) p.2) = r at *
    have h2 : ρ * d ≤ R * (1 + r * ‖p - q‖) := by
      have h3 := mul_le_mul hF1 h1 hd.le (hρ0.le.trans hF1)
      linarith
    have h3 : C * ε * R ^ 3 ≤ A * d ^ 3 := by rwa [div_le_iff₀ (by positivity)] at hA2
    calc C * ε ≤ A * d ^ 3 / R ^ 3 := by rwa [le_div_iff₀ (by positivity)]
      _ = A * ρ⁻¹ / ρ ^ 2 * ((ρ * d) ^ 3 / R ^ 3) := by field_simp
      _ ≤ A * H / ρ ^ 2 * (1 + r * ‖p - q‖) ^ 3 := by
        gcongr
        rw [div_le_iff₀' (by positivity), ← mul_pow]
        gcongr
  · generalize √(fieldSize (ρ ^ 2 * c p.1) (ρ ^ 2 * μ) p.2) = r at *
    calc C * (A * H / ρ ^ 2) * r ≤ C * (A * H / ρ ^ 2) * (R * ρ) := by gcongr
      _ = C * A * R * ρ⁻¹ * H := by field_simp

end SeibergWitten.ZeroLine
