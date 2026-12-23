/-
Points where a solution is short are near its zeros, for a large field that moves.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SheetSection
import Canon.Lemmas.SeibergWitten.VortexPosition.NearAxis

/-!
# Small points of solutions for a moving field

In coordinates the part of a solution along the vacuum is a vortex section. So near a point where it
is short there is one of its zeros. The constant only depends on bounds for the derivatives of the
field and of the coordinates, and on the mass of the solution.

## Main result

* `SeibergWitten.MovingPath.exists_alphaField_eq_zero`: near a point where a solution is short there
  is a zero.
-/

open Complex EmbeddedContact Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath

/-- Integrals on a smaller scale. -/
theorem exists_setIntegral_comp_smul_le {s : ℝ} (hs : 0 < s) : ∃ C, 0 < C ∧
    ∀ (g : ℂ × ℂ → ℝ) (c : ℂ × ℂ) (U V : Set (ℂ × ℂ)), MeasurableSet U → MeasurableSet V →
      MapsTo (fun p => c + s • p) U V → (∀ p, 0 ≤ g p) → IntegrableOn g V →
      ∫ p in U, g (c + s • p) ≤ C * ∫ p in V, g p := by
  let T : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := .smulLeft (Units.mk0 s hs.ne')
  have h1 : 0 < |T.toContinuousLinearMap.det| := abs_pos.2 (T.toLinearEquiv.isUnit_det'.ne_zero)
  refine ⟨|T.toContinuousLinearMap.det|⁻¹, by positivity, fun g c U V hU hV hUV hg hi => ?_⟩
  have h2 := integral_image_affine (a := c) (T := T) hU g
  rw [← div_eq_inv_mul, le_div_iff₀' h1]
  refine h2.symm.trans_le (setIntegral_mono_set hi (.of_forall hg) (LE.le.eventuallyLE ?_))
  exact image_subset_iff.2 hUV

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The mass of a solution grows with the set. -/
theorem setIntegral_defect_le {D κ r : ℝ} (hr : 1 ≤ r) {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {U V : Set (ℂ × ℂ)} (hV : IsOpen V) (hV2 : V ⊆ ball 0 2)
    {Φ : ℂ × ℂ → ℝ × Y} (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V)
    (hz : ∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2) (hUV : U ⊆ V) :
    ∫ p in U, r * |defect l z (Φ p).1 (Φ p).2| ≤ ∫ p in V, r * |defect l z (Φ p).1 (Φ p).2| :=
  setIntegral_mono_set (integrableOn_defect hr hV hV2 hΦ hz)
    (.of_forall fun p => by positivity) hUV.eventuallyLE

variable [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
include hdir hn

/-- **Small points are near zeros**: near a point where a solution is short there is a zero of its
part along the vacuum. -/
theorem exists_alphaField_eq_zero (D κ K : ℝ) {t : ℝ} (ht : 0 < t) : ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℝ) (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y)
      (Φ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (c : ℂ × ℂ), C ≤ r →
      ball c t ⊆ ball 0 2 → IsFieldChart he v K (ball c t) Φ J →
      (∀ p ∈ ball c t, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
        IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2) →
      ∫ p in ball c t, r * |defect l z (Φ p).1 (Φ p).2| ≤ K →
      ‖alphaField he u v z (Φ c).1 (Φ c).2‖ ^ 2 < 3 / 4 * l (Φ c).1 (Φ c).2 →
      ∃ p ∈ closedBall c (C / √r), alphaField he u v z (Φ p).1 (Φ p).2 = 0 := by
  obtain ⟨c₀, hc₀, h0⟩ := exists_unit_section_of_le (he := he) hdir hn D
  have hK := abs_nonneg K
  obtain ⟨s, hs, hs1, hst, hsc⟩ : ∃ s, 0 < s ∧ s ≤ 1 ∧ 2 * s ≤ t ∧ s * |K| ≤ c₀ := by
    refine ⟨min 1 (min (t / 2) (c₀ / (|K| + 1))), by positivity, min_le_left _ _, ?_, ?_⟩
    · linarith [(min_le_right 1 (min (t / 2) (c₀ / (|K| + 1)))).trans (min_le_left _ _)]
    · have h1 := (min_le_right 1 (min (t / 2) (c₀ / (|K| + 1)))).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : 0 < min 1 (min (t / 2) (c₀ / (|K| + 1))) := by positivity
      linarith
  obtain ⟨K₁, h1⟩ := exists_isVortexSection (he := he) hdir hn D κ (K / s)
  obtain ⟨S, hS, h2⟩ := exists_setIntegral_comp_smul_le hs
  obtain ⟨M, hM⟩ := exists_integral_windingForm_le (he := he) hn D κ (S * |K|) K₁
  obtain ⟨C, hC⟩ := exists_eq_zero_of_norm_sq_lt (2 * |K₁| + |K| / s + |M|)
  have hC0 := abs_nonneg C
  have hK₁ := abs_nonneg K₁
  have hC2 := sq_nonneg C
  refine ⟨1 + |K₁| + |C| + C ^ 2, by positivity, fun r l v z Φ J c hr hc hΦ hz hm hα => ?_⟩
  have hr0 : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have hr1 : 1 ≤ r := by linarith
  have hb : ball (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  have hU : MapsTo (fun p => c + s • p) (ball 0 2) (ball c t) := fun p hp => by
    rw [mem_ball_zero_iff] at hp
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith
  have hΦ' := hΦ.comp_smul isOpen_ball isOpen_ball hs hs1 hU
  obtain ⟨q, hq, hq1⟩ := h0 l v _ hΦ'.contMDiffOn fun p hp => ⟨(hz _ (hU hp)).1, fun x => by
    rw [hΦ.boxQuaternion_comp_smul isOpen_ball (hU hp), smul_apply, norm_smul,
      Real.norm_of_nonneg hs.le]
    refine (mul_le_mul_of_nonneg_left (hΦ.norm_boxQuaternion_apply_le (hU hp) x) hs.le).trans ?_
    rw [← mul_assoc]
    gcongr
    exact (mul_le_mul_of_nonneg_left (le_abs_self K) hs.le).trans hsc⟩
  have h3 := (h1 r (by linarith [le_abs_self K₁]) l v z (ball 0 2) _ _ q isOpen_ball
    (convex_ball 0 2) subset_rfl hΦ' hq hq1 fun p hp => hz _ (hU hp)).1.mono hb
  set w := fieldCoordinate he u l z (fun p => Φ (c + s • p)) q
  have hw (p : ℂ × ℂ) (hp : p ∈ ball 0 2) : ‖w p‖ =
      ‖alphaField he u v z (Φ (c + s • p)).1 (Φ (c + s • p)).2‖ /
        √(l (Φ (c + s • p)).1 (Φ (c + s • p)).2) :=
    norm_fieldCoordinate hn (hz _ (hU hp)).1.eventually_dotProduct_self.self_of_nhds (hq1 p hp).1
      (hq1 p hp).2
  have h4 := hM r hr1 l v z (ball 0 1) _ _ q isOpen_ball hb (hΦ'.contMDiffOn.mono hb)
    (fun p hp => hq1 p (hb hp)) (fun p hp => hz _ (hU (hb hp)))
    ((h2 (fun p => r * |defect l z (Φ p).1 (Φ p).2|) c (ball 0 1) (ball c t) measurableSet_ball
      measurableSet_ball (hU.mono_left hb) (fun p => by positivity)
        (integrableOn_defect hr1 isOpen_ball hc hΦ.contMDiffOn hz)).trans
          (mul_le_mul_of_nonneg_left (hm.trans (le_abs_self K)) hS.le)) h3
  have h5 : 0 ≤ |K| / s := by positivity
  have h6 := hw 0 (mem_ball_self two_pos)
  have hl := (hz c (mem_ball_self ht)).1.length_bounds.2.1
  rw [smul_zero, add_zero] at h6
  obtain ⟨p, hp, hp0⟩ := hC _ r w _ (by linarith [le_abs_self C])
    ((hΦ'.isNearlyStandard.mono hb).of_le (by
      linarith [div_le_div_of_nonneg_right (le_abs_self K) hs.le, abs_nonneg M]))
    (h3.of_le (by linarith) (by linarith [abs_nonneg M]))
    (h4.trans (by linarith [le_abs_self M])) 0 (mem_ball_self one_half_pos)
    (by rwa [h6, div_pow, Real.sq_sqrt hl.le, div_lt_iff₀ hl])
  rw [mem_closedBall_zero_iff] at hp
  have h7 : C / √r ≤ 1 := by
    rw [div_le_one hr0]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have h8 : p ∈ ball 0 2 := mem_ball_zero_iff.2 (by linarith)
  refine ⟨c + s • p, ?_, ?_⟩
  · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    refine (mul_le_of_le_one_left (norm_nonneg p) hs1).trans (hp.trans ?_)
    gcongr
    linarith [le_abs_self C]
  · have h9 := hw p h8
    rw [hp0, norm_zero, eq_comm, div_eq_zero_iff, or_iff_left
      (Real.sqrt_pos.2 (hz _ (hU h8)).1.length_bounds.2.1).ne', norm_eq_zero] at h9
    exact h9

end SeibergWitten.MovingPath
