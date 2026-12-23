/-
Coordinates for fields that are near each other.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.LineTrace

/-!
# Coordinates for a field nearby

Coordinates with bounded derivatives for a moving field are coordinates for fields that are near it.
The almost complex structures are near each other, too.

## Main result

* `SeibergWitten.MovingPath.exists_isFieldChart_of_near`
-/

open Complex EmbeddedContact Manifold Metric Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Coordinates for a field nearby.** -/
theorem exists_isFieldChart_of_near (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (D K : ℝ) : ∃ K' : ℝ, 1 ≤ K' ∧ K ≤ K' ∧ ∀ (r : ℝ) (l : ℝ → Y → ℝ) (v v' : ℝ → Y → Fin 3 → ℝ)
      (V : Set (ℂ × ℂ)) (Φ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), K' ≤ r → IsOpen V →
      Convex ℝ V → IsFieldChart he v K V Φ J →
      (∀ p ∈ V, (∀ x, ‖J p x - I • x‖ ≤ ‖x‖ / 16) ∧
        r * ‖v' (Φ p).1 (Φ p).2 - v (Φ p).1 (Φ p).2‖ ≤ K) →
      (∀ p ∈ V, IsFieldAt e D l v' (Φ p).1 (Φ p).2) →
      ∃ J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, IsFieldChart he v' K' V Φ J' ∧
        ∀ p ∈ V, ∀ x, r * ‖J p x - J' p x‖ ≤ K' * ‖x‖ := by
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℝ, 0 < N ∧ ∀ w, ‖imQ w‖ ≤ N * ‖w‖ := imQCLM.bound
  have hK' := abs_nonneg K
  have hKN : 0 ≤ N * |K| ^ 3 := by positivity
  have hKD : 0 ≤ |K| * (N * (|K| * |D|) * |K| + 3 * |K|) := by positivity
  obtain ⟨C, hC, hC1, hC2, hC3⟩ : ∃ C, 1 ≤ C ∧ |K| ≤ C ∧ 16 * (N * |K| ^ 3) ≤ C ∧
      |K| * (N * (|K| * |D|) * |K| + 3 * |K|) ≤ C :=
    ⟨1 + |K| + 16 * (N * |K| ^ 3) + |K| * (N * (|K| * |D|) * |K| + 3 * |K|), by linarith,
      by linarith, by linarith, by linarith⟩
  have hKC : K ≤ C := (le_abs_self K).trans hC1
  refine ⟨C, hC, hKC, fun r l v v' V Φ J hr hV hVc hΦ hJ hv' => ?_⟩
  have hr0 : 0 < r := by linarith
  have hi p (hp : p ∈ V) := isInvertible_boxQuaternion he (hΦ.isBox.injective_boxDeriv p hp)
  let J' (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := (boxQuaternion he Φ p).inverse ∘L
    ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (v' (Φ p).1 (Φ p).2)) ∘L boxQuaternion he Φ p
  have h1 {p : ℂ × ℂ} (hp : p ∈ V) (x : ℂ × ℂ) :
      boxQuaternion he Φ p (J' p x) = imQ (v' (Φ p).1 (Φ p).2) * boxQuaternion he Φ p x :=
    (hi p hp).self_apply_inverse _
  have h2 {p : ℂ × ℂ} (hp : p ∈ V) (x : ℂ × ℂ) : r * ‖J p x - J' p x‖ ≤ N * |K| ^ 3 * ‖x‖ := by
    have hK := hΦ.nonneg hp
    rw [abs_of_nonneg hK]
    have h3 := hΦ.norm_le p hp (J p x - J' p x)
    have h4 := hN' (v (Φ p).1 (Φ p).2 - v' (Φ p).1 (Φ p).2)
    rw [map_sub, h1 hp, hΦ.boxQuaternion_apply p hp, ← sub_mul, norm_mul, ← imQCLM_apply,
      ← imQCLM_apply, ← map_sub, imQCLM_apply] at h3
    rw [norm_sub_rev] at h4
    have h5 := mul_le_mul_of_nonneg_left (hJ p hp).2 hN.le
    calc r * ‖J p x - J' p x‖ ≤ r * (K * (N * ‖v' (Φ p).1 (Φ p).2 - v (Φ p).1 (Φ p).2‖ *
          (K * ‖x‖))) := by
          gcongr
          refine h3.trans ?_
          gcongr
          exact (boxQuaternion he Φ p).le_of_opNorm_le (hΦ.norm_boxQuaternion_le hp) x
      _ = K ^ 2 * (N * (r * ‖v' (Φ p).1 (Φ p).2 - v (Φ p).1 (Φ p).2‖)) * ‖x‖ := by ring
      _ ≤ K ^ 2 * (N * K) * ‖x‖ := by gcongr
      _ = _ := by ring
  have h3 {p : ℂ × ℂ} (hp : p ∈ V) (x : ℂ × ℂ) : ‖J' p x - I • x‖ ≤ ‖x‖ / 8 := by
    have h4 : 16 * (N * |K| ^ 3) * ‖x‖ ≤ r * ‖x‖ := by gcongr; linarith
    have h5 : 16 * ‖J p x - J' p x‖ ≤ ‖x‖ := le_of_mul_le_mul_left (by linarith [h2 hp x]) hr0
    have h6 := norm_sub_le_norm_sub_add_norm_sub (J' p x) (J p x) (I • x)
    rw [norm_sub_rev (J' p x) (J p x)] at h6
    linarith [(hJ p hp).1 x]
  refine ⟨J', ⟨hΦ.contMDiffOn, hΦ.injOn, ?_, ⟨fun p hp x => ?_, fun p hp => h3 hp,
    fun p q hp hq => ?_⟩, fun p hp => h1 hp, fun p hp x => (hΦ.norm_le p hp x).trans (by gcongr),
      fun p hp k hk => (hΦ.norm_iteratedFDeriv_le p hp k hk).trans hKC⟩,
        fun p hp x => (h2 hp x).trans (by gcongr; linarith)⟩
  · have hB := hΦ.contDiffOn_boxQuaternion hV
    exact fun p hp => (((hi p hp).contDiffAt_map_inverse.comp_contDiffWithinAt p (hB p hp)).clm_comp
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp_contDiffOn (imQCLM.contDiff.comp_contDiffOn
        (contDiffOn_family (hv' p hp).smooth_direction hΦ.contMDiffOn)) p hp).clm_comp (hB p hp)))
  · refine (hi p hp).injective ?_
    rw [h1 hp, h1 hp, ← mul_assoc, imQ_mul_self_of_dotProduct_self
      (hv' p hp).eventually_dotProduct_self.self_of_nhds, neg_one_mul, map_neg]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have h4 : boxQuaternion he Φ p ((J' p - J' q) x) =
        (imQ (v' (Φ p).1 (Φ p).2) - imQ (v' (Φ q).1 (Φ q).2)) * boxQuaternion he Φ p x +
          imQ (v' (Φ q).1 (Φ q).2) * (boxQuaternion he Φ p - boxQuaternion he Φ q) x -
            (boxQuaternion he Φ p - boxQuaternion he Φ q) (J' q x) := by
      rw [sub_apply, map_sub, h1 hp, sub_apply, sub_apply, h1 hq]
      noncomm_ring
    have h5 := hΦ.norm_boxQuaternion_sub_le hV hVc hq hp
    have h6 := hΦ.norm_comp_sub_le hV hVc hq hp (hv' p hp).smooth_direction (D := |D|) fun x hx =>
      (derivSize_mono (by norm_num) _ _ _).trans
        ((hv' x hx).derivSize_direction_le.trans (le_abs_self D))
    have h7 : ‖J' q x‖ ≤ 2 * ‖x‖ := by
      have h8 := norm_le_norm_add_norm_sub' (J' q x) (I • x)
      rw [norm_smul, norm_I, one_mul] at h8
      linarith [h3 hq x, norm_nonneg x]
    have hK := hΦ.nonneg hp
    rw [abs_of_nonneg hK] at hC3
    have h8 : ‖(imQ (v' (Φ p).1 (Φ p).2) - imQ (v' (Φ q).1 (Φ q).2)) * boxQuaternion he Φ p x‖ ≤
        N * (K * |D| * ‖p - q‖) * (K * ‖x‖) := by
      rw [norm_mul, ← imQCLM_apply, ← imQCLM_apply, ← map_sub]
      gcongr
      · exact (hN' _).trans (by gcongr)
      · exact (boxQuaternion he Φ p).le_of_opNorm_le (hΦ.norm_boxQuaternion_le hp) x
    have h9 : ‖imQ (v' (Φ q).1 (Φ q).2) * (boxQuaternion he Φ p - boxQuaternion he Φ q) x‖ ≤
        K * ‖p - q‖ * ‖x‖ := by
      rw [norm_mul, norm_imQ (hv' q hq).eventually_dotProduct_self.self_of_nhds, one_mul]
      exact ContinuousLinearMap.le_of_opNorm_le _ h5 x
    have h10 : ‖(boxQuaternion he Φ p - boxQuaternion he Φ q) (J' q x)‖ ≤
        K * ‖p - q‖ * (2 * ‖x‖) :=
      (ContinuousLinearMap.le_of_opNorm_le _ h5 _).trans (by gcongr)
    refine (hΦ.norm_le p hp _).trans ?_
    rw [h4]
    calc _ ≤ K * (N * (K * |D| * ‖p - q‖) * (K * ‖x‖) + K * ‖p - q‖ * ‖x‖ +
          K * ‖p - q‖ * (2 * ‖x‖)) := by
          gcongr
          exact norm_sub_le_of_le (norm_add_le_of_le h8 h9) h10
      _ = K * (N * (K * |D|) * K + 3 * K) * ‖p - q‖ * ‖x‖ := by ring
      _ ≤ _ := by gcongr

end SeibergWitten.MovingPath
