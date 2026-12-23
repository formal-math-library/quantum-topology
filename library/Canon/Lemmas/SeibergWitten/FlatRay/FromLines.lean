/-
Solutions of the Seiberg-Witten equations on a three-manifold near a flat zero of the field.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.FixedScale
import Canon.Lemmas.SeibergWitten.MovingField.CoordinateEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroLimit

/-!
# From lines to flat space

Let the perturbation of the Seiberg-Witten equations on the product of a line with a three-manifold
grow, and let the zeros of the solutions tend to a surface. Near a zero of the field, in flat
coordinates and at a fixed scale, the solutions are then solutions on `ℂ × ℂ` whose zeros tend to a
ray.

## Main results

* `SeibergWitten.FlatRay.isFlatProfile_cube`: small third powers are flat.
* `SeibergWitten.MovingField.exists_eventually_isLongOffRay`: the length of lines off a ray.
* `SeibergWitten.MovingField.exists_eventually_isNearRay`: **from a line to flat space**.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric SeibergWitten.ZeroLine Set Topology
open scoped ContDiff Manifold Matrix Pointwise Quaternion

noncomputable section

namespace SeibergWitten.FlatRay

open SeibergWitten.MovingField

variable {κ l c : ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

/-- Small third powers are flat. -/
theorem isFlatProfile_cube {c δ L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (h : 6 * c * (L + 1) ^ 3 ≤ δ) :
    IsFlatProfile δ L fun t => c * t ^ 3 := by
  refine ⟨contDiff_const.mul (contDiff_id.pow 3), fun t ht n hn => ?_⟩
  have h1 : |t| ^ (3 - n) ≤ (L + 1) ^ 3 :=
    (pow_le_pow_left₀ (abs_nonneg t) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.sub_le 3 n))
  have h2 : ((Nat.descFactorial 3 n : ℕ) : ℝ) ≤ 6 := by
    interval_cases n <;> norm_num [Nat.descFactorial]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, abs_mul, abs_mul, abs_pow, Nat.abs_cast,
    abs_of_nonneg hc]
  calc c * (Nat.descFactorial 3 n * |t| ^ (3 - n)) ≤ c * (6 * (L + 1) ^ 3) := by gcongr
    _ ≤ δ := by linarith

/-- Third powers at another scale. -/
private theorem zoomProfile_cube (hl : l ≠ 0) :
    zoomProfile 0 l (fun t => c * t ^ 3) = fun t => c * l ^ 2 * t ^ 3 := by
  funext t
  rw [zoomProfile, zero_add]
  field_simp

/-- The component across the first factor of the field near a ray. -/
private theorem raySnd_eq (k : ℝ → ℝ) (p : ℂ × ℂ) : raySnd k p =
    -(I / 2) * (((1 - deriv k p.1.im) * p.2.re : ℝ) + (-p.2.im : ℝ) * I) := by
  rw [raySnd]
  congr 1
  apply Complex.ext <;> simp
  ring

/-- The length of the field near a ray. -/
private theorem rayLength_eq (k : ℝ → ℝ) (p : ℂ × ℂ) : rayLength k p =
    √(k p.1.im ^ 2 + ((1 - deriv k p.1.im) * p.2.re) ^ 2 + p.2.im ^ 2) := by
  have h1 : ‖raySnd k p‖ ^ 2 = (((1 - deriv k p.1.im) * p.2.re) ^ 2 + p.2.im ^ 2) / 4 := by
    rw [raySnd_eq, norm_mul, mul_pow, norm_neg, norm_div, norm_I, Complex.sq_norm (_ + _),
      normSq_add_mul_I]
    norm_num
    ring
  rw [rayLength, h1, rayFst]
  congr 1
  ring

/-- A translation of a connection after a change of the scale. -/
private theorem zoomForm_translate (b : ℂ) :
    zoomForm b 1 (zoomForm 0 l A) = zoomForm (l * b) l A := by
  funext p
  simp [zoomForm, smul_add, Prod.mk_zero_zero]

/-- A translation of a spinor after a change of the scale. -/
private theorem zoomSection_translate (b : ℂ) :
    zoomSection b 1 (zoomSection 0 l α) = zoomSection (l * b) l α := by
  funext p
  simp [zoomSection, smul_add, Prod.mk_zero_zero]

/-- The energy of the derivative in the time, at another scale. -/
private theorem integral_zoom_eq (hl : 0 < l) (b : ℂ) (Q : Set (ℂ × ℂ)) :
    ∫ p in Q, (∑ j, MovingField.curvature (zoomForm b l A) 0 j p ^ 2 + l ^ 3 * κ *
      (‖covariantDeriv (zoomForm b l A) (zoomSection b l α) p (axis 0)‖ ^ 2 +
        ‖covariantDeriv (zoomForm b l A) (zoomSection b l β) p (axis 0)‖ ^ 2)) =
    ∫ p in (fun p => (b, 0) + l • p) '' Q, (∑ j, MovingField.curvature A 0 j p ^ 2 + κ *
      (‖covariantDeriv A α p (axis 0)‖ ^ 2 + ‖covariantDeriv A β p (axis 0)‖ ^ 2)) := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  set g : ℂ × ℂ → ℝ := fun p => ∑ j, MovingField.curvature A 0 j p ^ 2 + κ *
      (‖covariantDeriv A α p (axis 0)‖ ^ 2 + ‖covariantDeriv A β p (axis 0)‖ ^ 2)
  have h1 (j : Fin 4) (p : ℂ × ℂ) : MovingField.curvature (zoomForm b l A) 0 j p =
      l ^ 2 * MovingField.curvature A 0 j ((b, 0) + l • p) :=
    connectionCurvature_comp_scale _ _ _ _
  have h2 (η : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
      ‖covariantDeriv (zoomForm b l A) (zoomSection b l η) p (axis 0)‖ ^ 2 =
        l * ‖covariantDeriv A η ((b, 0) + l • p) (axis 0)‖ ^ 2 := by
    have h3 : covariantDeriv (zoomForm b l A) (zoomSection b l η) p (axis 0) =
        ((√l)⁻¹ * l) • covariantDeriv A η ((b, 0) + l • p) (axis 0) :=
      covariantDeriv_comp_scale _ _ _
    rw [h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hl.le]
    field_simp
  have h3 : (fun p => (b, 0) + l • p) '' Q = (fun p => (b, 0) + p) '' (l • Q) := by
    rw [← image_smul, image_image]
  rw [h3, (measurePreserving_add_left volume ((b, 0) : ℂ × ℂ)).setIntegral_image_emb
    (MeasurableEquiv.addLeft ((b, 0) : ℂ × ℂ)).measurableEmbedding]
  have h4 := Measure.setIntegral_comp_smul_of_pos volume (fun p => g ((b, 0) + p)) Q hl
  rw [Module.finrank_prod, finrank_real_complex, smul_eq_mul, eq_inv_mul_iff_mul_eq₀
    (by positivity)] at h4
  rw [← h4, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [h1, h2, g, mul_pow, ← Finset.mul_sum]
  ring

end SeibergWitten.FlatRay

namespace SeibergWitten.MovingField

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.FlatRay
open SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {f : ℝ × ℂ → Y}

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The components of a field in flat coordinates. -/
private theorem dotProduct_field {D : Set (ℝ × ℂ)} (hf : IsFlatRegion e v m D f) {X : Fin 3 → ℝ}
    {a b c ρ : ℝ} (hX : X = ρ • (a • v + b • m - c • (v ⨯₃ m))) :
    X ⬝ᵥ v = ρ * a ∧ X ⬝ᵥ m = ρ * b ∧ X ⬝ᵥ (v ⨯₃ m) = ρ * -c ∧
      X ⬝ᵥ X = ρ ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h1 := hf.dotProduct_line
  have h2 := hf.dotProduct_plane
  have h3 := hf.dotProduct_eq_zero
  have h4 : m ⬝ᵥ v = 0 := by rw [dotProduct_comm, h3]
  have h5 : (v ⨯₃ m) ⬝ᵥ (v ⨯₃ m) = 1 := by
    rw [cross_dot_cross, h1, h2, h3, h4]
    norm_num
  have h6 : v ⬝ᵥ (v ⨯₃ m) = 0 := dot_self_cross v m
  have h7 : m ⬝ᵥ (v ⨯₃ m) = 0 := dot_cross_self v m
  have h6' : (v ⨯₃ m) ⬝ᵥ v = 0 := by rw [dotProduct_comm, h6]
  have h7' : (v ⨯₃ m) ⬝ᵥ m = 0 := by rw [dotProduct_comm, h7]
  subst hX
  simp only [smul_dotProduct, add_dotProduct, sub_dotProduct, dotProduct_smul, dotProduct_add,
    dotProduct_sub, h1, h2, h3, h4, h5, h6, h7, h6', h7', smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

variable [MeasurableSpace Y] [BorelSpace Y] {R a c l L : ℝ} (hf : IsFlatRegion e v m (ball 0 R) f)
  (hi : InjOn f (ball 0 R)) (hw : IsFlatFrame v n 1 (imQ m) w)
  (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ q ∈ ball 0 R, direction he u (f q) = n) (ha : 0 < a) (hl : 0 < l) {r : ℕ → ℝ}
  (hr : Tendsto r atTop atTop) {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hW : ∀ i t, ∀ p ∈ ball 0 R, W i t (f p) = (r i * a) •
    ((c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m)))
  {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R,
    η ≤ ‖p.2‖ ∨ p.1 ≤ -η → δ ≤ ‖σ t (f p)‖) {z : ℕ → ℝ → MonopoleFloer.Field Y} {E : ℝ}
  (hz : HasZeroLimitOver he u (f '' ball 0 R) E r W σ z)
include hf hi hw hu hn ha hl hr hW hσ hz

/-- Near a flat zero of the field, at a fixed scale, lines for large perturbations are nearly as
long as the field off a ray. -/
theorem exists_eventually_isLongOffRay (hL : l * L ≤ R) (hlR : 2 * l ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s : ℝ,
      IsLongOffRay (2 * E / (a * l ^ 3)) ε L (l ^ 3 * (r i * a / 2)) (fun t => c * l ^ 2 * t ^ 3)
        (zoomForm s l (coordinateForm v m f (z i)))
        (zoomSection s l (coordinatePart (r i * a / 2) n w f (z i)))
        (zoomSection s l (coordinatePart (r i * a / 2) n (-(imQ m * w)) f (z i))) := by
  obtain ⟨δ', hδ', hσ⟩ := hσ (l * ε) (by positivity)
  filter_upwards [hz.eventually_flow, hz.eventually_integral_le,
    hz.eventually_isVacuumOff (min δ' (a * l * ε)) (by positivity), hr.eventually_gt_atTop 0]
    with i hz hE hs hr s
  set κ := r i * a / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set A := coordinateForm v m f (z i)
  set α := coordinatePart κ n w f (z i)
  set β := coordinatePart κ n (-(imQ m * w)) f (z i)
  set k : ℝ → ℝ := fun t => c * t ^ 3
  have hk' (t : ℝ) : deriv k t = 3 * c * t ^ 2 := by
    simp only [k, deriv_const_mul_field, deriv_pow_field]
    push_cast
    ring
  -- the field in the coordinates
  have hW1 (t : ℝ) (q : ℝ × ℂ) (hq : q ∈ ball 0 R) := dotProduct_field hf (hW i t q hq)
  have hκ2 : r i * a = 2 * κ := by ring
  rw [hκ2] at hW1
  have h1 : IsSolutionOn κ (rayFst k) (raySnd k) {p | (p.1.im, p.2) ∈ ball 0 R} A α β := by
    refine (isSolutionOn_coordinates hf hw hu hn hz.1 hz.2 hκ0).congr (fun p hp => ?_)
      fun p hp => ?_
    · rw [(hW1 _ _ hp).1, rayFst, mul_div_cancel_left₀ _ (by positivity)]
    · have h3 : ((2 * κ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
      rw [(hW1 _ _ hp).2.1, (hW1 _ _ hp).2.2.1, raySnd_eq, hk', eq_div_iff h3]
      push_cast
      ring
  have h2 (p : ℂ × ℂ) (hp : (p.1.im, p.2) ∈ ball 0 R) :
      √(W i p.1.re (f (p.1.im, p.2)) ⬝ᵥ W i p.1.re (f (p.1.im, p.2))) =
        2 * κ * rayLength k p := by
    rw [(hW1 _ _ hp).2.2.2, rayLength_eq, hk', Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hq (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) :
      (((s : ℂ), (0 : ℂ)) + l • p).1.im = l * p.1.im ∧
      ‖(((s : ℂ), (0 : ℂ)) + l • p).2‖ = l * ‖p.2‖ ∧
      ((((s : ℂ), (0 : ℂ)) + l • p).1.im, (((s : ℂ), (0 : ℂ)) + l • p).2) ∈
        ball (0 : ℝ × ℂ) R := by
    have h3 : (((s : ℂ), (0 : ℂ)) + l • p).1.im = l * p.1.im := by simp
    have h4 : ‖(((s : ℂ), (0 : ℂ)) + l • p).2‖ = l * ‖p.2‖ := by
      rw [Prod.snd_add, zero_add, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hl.le]
    have h5 := (abs_im_le_norm p.1).trans_lt (mem_ball_zero_iff.1 hp.1)
    have h6 := mem_ball_zero_iff.1 hp.2
    refine ⟨h3, h4, ?_⟩
    rw [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff, h3, h4, Real.norm_eq_abs, abs_mul,
      abs_of_pos hl]
    constructor <;> nlinarith
  refine ⟨?_, fun Q hQ hQL => ?_, fun p hp hε => ?_⟩
  · have h4 := isSolutionOn_zoom h1 hl s
    rw [ofReal_im, zoomProfile_cube hl.ne'] at h4
    exact h4.mono fun p hp => (hq p hp).2.2
  · rw [integral_zoom_eq hl]
    have h4 := hQ.image (f := fun p : ℂ × ℂ => ((s : ℂ), (0 : ℂ)) + l • p) (by fun_prop)
    obtain ⟨S, hS0, hS⟩ := h4.isBounded.subset_ball_lt 0 0
    have h5 : E * r i = 2 * E / (a * l ^ 3) * (l ^ 3 * κ) := by
      rw [hκ]
      field_simp
    rw [← h5]
    refine integral_coordinates_le he hf hw hi hz.1 hκ0 hS0.le (hE S) h4 fun p hp => ⟨?_, ?_⟩
    · exact (abs_re_le_norm _).trans_lt ((norm_fst_le p).trans_lt (mem_ball_zero_iff.1 (hS hp)))
    · obtain ⟨p, hp, rfl⟩ := hp
      exact (hq p (hQL hp)).2.2
  · obtain ⟨h4, h5, h6⟩ := hq p hp
    have h7 := rayLength_zoomProfile (k := k) s p hl
    rw [ofReal_im, zoomProfile_cube hl.ne'] at h7
    rw [h7, norm_zoomSection_sq _ _ hl, norm_zoomSection_sq _ _ hl, ← mul_add,
      norm_sq_coordinatePart_add hw hκ0]
    set q := ((s : ℂ), (0 : ℂ)) + l • p
    have h8 := hs q.1.re _ (mem_image_of_mem f h6) ((min_le_left _ _).trans (hσ _ _ h6 ?_))
    · rw [h2 q h6] at h8
      have h9 : min δ' (a * l * ε) * r i ≤ a * l * ε * r i :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
      have h10 : a * l * ε * r i = 2 * κ * (l * ε) := by
        rw [hκ]
        ring
      have h11 : rayLength k q ≤ ‖(z i q.1.re).2 (f (q.1.im, q.2))‖ ^ 2 / (2 * κ) + l * ε := by
        rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
        linarith
      have h12 := mul_le_mul_of_nonneg_left h11 (inv_pos.2 hl).le
      rwa [mul_add, inv_mul_cancel_left₀ hl.ne'] at h12
    · rw [h4, h5]
      refine hε.imp (fun h => mul_le_mul_of_nonneg_left h hl.le) fun h => ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left h hl.le

/-- **From a line to flat space**: near a flat zero of the field, at a fixed scale, the zeros of
lines for large perturbations tend to a ray. -/
theorem exists_eventually_isNearRay (hc : 0 < c) (hL : 2 ≤ L) (hlR : l * (L + 4) < R)
    (hlc : 6 * (c * (2 * l) ^ 2) * (L / 2 + 3) ^ 3 ≤ 1 / 100) :
    ∃ D : ℝ, ∀ η > 0, ∀ᶠ i in atTop, ∀ s : ℝ,
      IsNearRay D η L (l ^ 3 * (r i * a / 2)) (fun t => c * l ^ 2 * t ^ 3)
        (zoomForm s 1 (zoomForm 0 l (coordinateForm v m f (z i))))
        (zoomSection s 1 (zoomSection 0 l (coordinatePart (r i * a / 2) n w f (z i))))
        (zoomSection s 1 (zoomSection 0 l
          (coordinatePart (r i * a / 2) n (-(imQ m * w)) f (z i)))) := by
  have hl2 : 0 < 2 * l := by positivity
  obtain ⟨D', H⟩ := exists_isNearRay_zoom (2 * E / (a * (2 * l) ^ 3)) (L / 2 + 2)
    (c * (2 * l) ^ 2 / 64) (by linarith) (by positivity)
  refine ⟨D', fun η hη => ?_⟩
  obtain ⟨ε, K, hε, hK, H⟩ := H η hη
  filter_upwards [exists_eventually_isLongOffRay hf hi hw hu hn ha hl2 hr hW hσ hz (L := L / 2 + 2)
    (by linarith) (by nlinarith) hε, hr.eventually_ge_atTop (K * 2 / (a * (2 * l) ^ 3))]
    with i h hK s
  have h3 := H (by
    rw [div_le_iff₀ (by positivity)] at hK
    linarith) (isFlatProfile_cube (by positivity) (by linarith) (by convert hlc using 2; ring))
    (fun t ht _ => ?_) (h (l * s))
  · rw [zoomForm_zoomForm, zoomSection_zoomSection _ hl2.le,
      zoomSection_zoomSection _ hl2.le, zoomProfile_cube (by norm_num)] at h3
    rw [zoomForm_translate, zoomSection_translate, zoomSection_translate]
    convert h3 using 1 <;> push_cast <;> ring_nf
  · have h4 : (1 / 4 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ c * (2 * l) ^ 2)
    constructor <;> linarith

end SeibergWitten.MovingField
