/-
The planes along the zeros of a section that comes to rest at both ends.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ConnectionDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.Plane
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# Planes that come to rest

The tangent planes of a holomorphic curve have been extended to a neighbourhood of the curve. If the
section with these zeros comes to rest at both ends of the product, so do the planes.

## Main result

* `SeibergWitten.VortexSurface.IsNormalSection.exists_steady_plane`
-/

open Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}

/-- **Planes that come to rest**, for a section that does. Where it rests they are orthogonal to the
direction of the time. -/
theorem IsNormalSection.exists_steady_plane (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : IsSteady e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ' : IsSteady e σ) (hd : 0 < d) :
    ∃ (m : ℝ → Y → Fin 3 → ℝ) (d' : ℝ), IsSteady e m ∧ (∀ t y, m t y ⬝ᵥ m t y ≤ 1) ∧ 0 < d' ∧
      d' ≤ d ∧ (∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d' → m t y ⬝ᵥ m t y = 1) ∧
      ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d' →
        (pathDeriv e σ t y (unit 0) = 0 → ‖m t y + v t y‖ ≤ C * ‖σ t y‖) ∧
        ∀ w : ℍ[ℝ], imQ (v t y) * w = w * imQ (direction he u y) →
          ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
            C * ‖σ t y‖ * ‖w‖ := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv.contMDiff hv.exists_norm_le
  obtain ⟨C₁, hC₁, h1⟩ := hσ.exists_norm_normalVector_add_le hn1 hv1 hK
  obtain ⟨C₂, h2⟩ := hσ.exists_normalVector_le
  obtain ⟨d', hd', hdd, h3, C, h4⟩ := hσ.exists_unitPart_planeValue hn hn1 hv.toHasBoundedDerivs hv1
    (lt_min hd (lt_min one_pos (by positivity : 0 < 1 / (2 * (|C₂| + 1)))))
  obtain ⟨hdd, hd1, hd2⟩ := (le_min_iff.trans (and_congr_right' le_min_iff)).1 hdd
  have h5 : IsSteady e fun t y => (((v t y, direction he u y),
      fun k => pathDeriv e σ t y (unit k)) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 4 → ℍ[ℝ])) := by
    have h5 := ((hv.clm he (.inl ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).add he
      ((IsSteady.const he hn).clm he (.inr ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))).clm he
        (.inl ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) (Fin 4 → ℍ[ℝ]))
    have h6 := (IsSteady.sum he Finset.univ fun k => (hσ'.pathDeriv he k).clm he
      (.single ℝ (fun _ => ℍ[ℝ]) k)).clm he (.inr ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) (Fin 4 → ℍ[ℝ]))
    refine (congrArg (IsSteady e) ?_).mp (h5.add he h6)
    funext t y
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun k => ?_) <;> simp [Prod.fst_sum, Prod.snd_sum]
  have h6 : IsSteady e fun t y => unitPart (planeValue (v t y) (direction he u y)
      fun k => pathDeriv e σ t y (unit k)) := by
    obtain ⟨L, hL⟩ := h5.exists_norm_le []
    exact h5.comp he isOpen_univ (contDiff_unitPart.comp contDiff_planeValue).contDiffOn
      (isCompact_closedBall 0 L) (subset_univ _) fun t y => mem_closedBall_zero_iff.2 (hL t y)
  refine ⟨_, d', h6, fun t y => unitPart_dotProduct_self_le _, hd', hdd, h3, 2 * (|C| + 2 * C₁),
    fun t y hp hs => ⟨fun h0 => ?_, fun w hw => (h4 t y hp hs w hw).trans ?_⟩⟩
  · obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v t y) (direction he u y)
    obtain ⟨w, hw⟩ : ∃ w, w = ‖alphaPart (v t y) (direction he u y) q‖⁻¹ •
      alphaPart (v t y) (direction he u y) q := ⟨_, rfl⟩
    have hw1 : ‖w‖ = 1 := by
      rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]
    replace hw : imQ (v t y) * w = w * imQ (direction he u y) := by
      rw [hw, mul_smul_comm, imQ_mul_alphaPart (hv1 t y) (hn1 y), smul_mul_assoc]
    have hre (w : ℍ[ℝ]) : (normalVector e σ t y w).re = 0 := by
      rw [normalVector, Fin.sum_univ_four, h0, inner_zero_left, zero_smul, zero_add]
      simp only [Quaternion.re_add, Quaternion.re_smul]
      simp [unit]
    have h7 := h1 t y hp w hw
    have h8 := h4 t y hp hs w hw
    have h9 := h2 t y hp w hw
    have h10 := hre w
    have h11 := hre (w * imQ (direction he u y))
    rw [hw1] at h7 h8 h9
    set a := normalVector e σ t y w
    set b := normalVector e σ t y (w * imQ (direction he u y))
    set m := unitPart (planeValue (v t y) (direction he u y) fun k => pathDeriv e σ t y (unit k))
    have h12 : ‖imQ (v t y) * a + a * imQ (v t y)‖ ≤ 2 * (C₁ * ‖σ t y‖) := by
      have h12 : star a = -a := Quaternion.star_eq_neg.2 h10
      have h13 : imQ (v t y) * a + a * imQ (v t y) =
          ((2 * (b + imQ (v t y) * a).re : ℝ) : ℍ[ℝ]) := by
        have h13 := Quaternion.self_add_star' (imQ (v t y) * a)
        rw [star_mul, h12, star_imQ, neg_mul_neg] at h13
        rw [h13, Quaternion.re_add, h11, zero_add]
      have h14 := abs_real_inner_le_norm (b + imQ (v t y) * a) 1
      rw [Quaternion.inner_def, star_one, mul_one, norm_one, mul_one] at h14
      rw [h13, Quaternion.norm_coe, norm_mul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (h14.trans (h7.trans_eq (mul_one _))) zero_le_two
    have h13 : 1 / 2 ≤ ‖a‖ := by
      have h13 : |C₂| * ‖σ t y‖ ≤ 1 / 2 := by
        have h13 := (hs.le.trans hd2)
        rw [le_div_iff₀ (by positivity)] at h13
        nlinarith [norm_nonneg (σ t y)]
      have h14 : C₂ * ‖σ t y‖ ^ 2 ≤ 1 / 2 := by
        nlinarith [norm_nonneg (σ t y), le_abs_self C₂, hs.le.trans hd1, abs_nonneg C₂]
      rw [one_pow, mul_one] at h9
      nlinarith [(abs_le.1 h9).1, norm_nonneg a]
    have h14 : a * imQ (m + v t y) = (a * imQ m - imQ (v t y) * a) +
        (imQ (v t y) * a + a * imQ (v t y)) := by
      rw [← imQCLM_apply, map_add, mul_add, imQCLM_apply, imQCLM_apply]
      abel
    have h15 := norm_add_le_of_le h8 h12
    rw [← h14, norm_mul] at h15
    have h16 : ‖m + v t y‖ ≤ ‖imQ (m + v t y)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => abs_apply_le_norm_imQ _ k
    nlinarith [norm_nonneg (imQ (m + v t y)), le_abs_self C, norm_nonneg (σ t y)]
  · gcongr
    linarith [le_abs_self C, abs_nonneg C]

end SeibergWitten.VortexSurface
