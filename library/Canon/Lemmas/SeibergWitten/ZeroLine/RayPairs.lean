/-
Slow and fast parts of test fields near the ray of vortices of a zero of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.NearPairs
import Canon.Lemmas.SeibergWitten.ZeroLine.NearlyFast
import Canon.Lemmas.SeibergWitten.ZeroLine.RayFields

/-!
# Slow and fast parts near the ray of vortices

In the coordinates of a flat region a small variation near the ray of vortices is a pair of
functions on the product of two complex planes, which nearly solves the linearised Seiberg-Witten
equations. So the estimates for such pairs hold for its slow and its fast part.

## Main results

* `SeibergWitten.ZeroLine.integral_norm_sq_eq`: square means in the coordinates of a flat region.
* `SeibergWitten.ZeroLine.IsNearSlices.exists_pair_le_of_ray`: the pair of functions.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The width of a solution near a zero is at most that of the piece. -/
theorem rpow_le_norm_mul {m : ℂ} {l : ℝ} (hl : 0 ≤ l) (h : 1 ≤ ‖m‖ * l ^ 3) :
    ‖m‖ ^ (2 / 3 : ℝ) ≤ ‖m‖ * l := by
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg m)]
  norm_num
  rw [mul_pow]
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg ‖m‖)
  linarith

/-- Sums of norms of functions with compact support. -/
private theorem hasCompactSupport_sum {E : Type*} [NormedAddCommGroup E] {p : Fin 4 → ℂ × ℂ → E}
    (hp : ∀ i, HasCompactSupport (p i)) : HasCompactSupport fun q => ∑ i, ‖p i q‖ := by
  have h1 := ((hp 0).norm.add (hp 1).norm).add ((hp 2).norm.add (hp 3).norm)
  refine h1.mono fun q hq hq' => hq ?_
  have h2 : ‖p 0 q‖ + ‖p 1 q‖ + (‖p 2 q‖ + ‖p 3 q‖) = 0 := hq'
  change ∑ i, ‖p i q‖ = 0
  rw [Fin.sum_univ_four]
  linarith

/-- The norms of the slow and the fast part of a pair. -/
private theorem norm_slowHalf_halfIsometry {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]}
    (h : IsFlatFrame v n 1 (imQ m) w) (hvm : v ⬝ᵥ m = 0) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (a : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    ‖slowHalf s v (-v) n (h.halfIsometry s a)‖ = ‖a.fst‖ ∧
      ‖h.halfIsometry s a - slowHalf s v (-v) n (h.halfIsometry s a)‖ = ‖a.snd‖ := by
  rw [slowHalf_halfIsometry h hvm hs, ← map_sub, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  have h4 : a - WithLp.toLp 2 (a.fst, 0) = WithLp.toLp 2 (0, a.snd) :=
    WithLp.ofLp_injective 2 (Prod.ext (sub_self _) (sub_zero _))
  exact ⟨WithLp.norm_toLp_fst .., h4 ▸ WithLp.norm_toLp_snd ..⟩

/-- The norm of a pair. -/
private theorem norm_pair_le (a : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    ‖a‖ ≤ ‖a.fst‖ + ‖a.snd‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [WithLp.prod_norm_sq_eq_of_L2, add_sq]
  linarith [mul_nonneg (norm_nonneg a.fst) (norm_nonneg a.snd)]

/-- The integrands of the estimate are integrable. -/
private theorem exists_integrands {w : ℂ × ℂ → ℝ} (hw : Continuous w) (hw0 : ∀ p, 0 ≤ w p)
    {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
    (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
    (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2) : ∃ E G : ℂ → ℂ → ℝ,
      Integrable (fun p : ℂ × ℂ => E p.1 p.2) ∧ Integrable (fun p : ℂ × ℂ => G p.1 p.2) ∧
      (∀ b z, ‖fderiv ℝ (fun b => x b z) b‖ ^ 2 ≤ E b z ∧
        ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 ≤ E b z ∧ ‖fderiv ℝ (y b) z‖ ^ 2 ≤ E b z ∧
        w (b, z) * ‖y b z‖ ^ 2 ≤ E b z) ∧
      (∀ b z, ‖z‖ ^ 2 * (w (b, z) * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) ≤ G b z ∧
        ‖z‖ ^ 2 * ‖fderiv ℝ (x b) z‖ ^ 2 ≤ G b z ∧ ‖z‖ ^ 2 * ‖fderiv ℝ (y b) z‖ ^ 2 ≤ G b z) ∧
      (∀ b z, E b z = ‖fderiv ℝ (fun b => x b z) b‖ ^ 2 + ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 +
        ‖fderiv ℝ (y b) z‖ ^ 2 + w (b, z) * ‖y b z‖ ^ 2) ∧
      ∀ b z, G b z = ‖z‖ ^ 2 * (w (b, z) * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) +
        ‖fderiv ℝ (x b) z‖ ^ 2 + ‖fderiv ℝ (y b) z‖ ^ 2) := by
  have hz : Continuous fun p : ℂ × ℂ => ‖p.2‖ ^ 2 := continuous_snd.norm.pow 2
  obtain ⟨-, i1, -⟩ := integrable_mul_parts hx hxc (continuous_const (y := (1 : ℝ)))
  obtain ⟨-, i2, i3⟩ := integrable_mul_parts hy hyc (continuous_const (y := (1 : ℝ)))
  obtain ⟨i4, -⟩ := integrable_mul_parts hy hyc hw
  obtain ⟨i5, -⟩ := integrable_mul_parts hx hxc (hz.mul hw)
  obtain ⟨i6, -⟩ := integrable_mul_parts hy hyc (hz.mul hw)
  obtain ⟨-, -, i7⟩ := integrable_mul_parts hx hxc hz
  obtain ⟨-, -, i8⟩ := integrable_mul_parts hy hyc hz
  refine ⟨_, _, (((i1.add i2).add i3).add i4).congr (.of_forall fun p => ?_),
    (((i5.add i6).add i7).add i8).congr (.of_forall fun p => ?_), fun b z => ?_, fun b z => ?_,
    fun b z => rfl, fun b z => rfl⟩
  · simp only [Pi.add_apply, one_mul]
  · simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · have k1 := mul_nonneg (hw0 (b, z)) (sq_nonneg ‖y b z‖)
    have k2 := sq_nonneg ‖fderiv ℝ (fun b => x b z) b‖
    have k3 := sq_nonneg ‖fderiv ℝ (fun b => y b z) b‖
    have k4 := sq_nonneg ‖fderiv ℝ (y b) z‖
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · have k1 := mul_nonneg (sq_nonneg ‖z‖) (mul_nonneg (hw0 (b, z))
      (add_nonneg (sq_nonneg ‖x b z‖) (sq_nonneg ‖y b z‖)))
    have k2 := mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖fderiv ℝ (x b) z‖)
    have k3 := mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖fderiv ℝ (y b) z‖)
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The derivative of a variation in the coordinates, for pairs. -/
private theorem norm_fderiv_symm_le
    (i j : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℝ] SpinorPair)
    {X : ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
    {q F G : ℂ → SpinorPair} {b : ℂ} {a r : ℝ} (hX : DifferentiableAt ℝ X b)
    (hq : DifferentiableAt ℝ q b) (hF : F =ᶠ[nhds b] fun b => i (X b)) (hG : q =ᶠ[nhds b] G)
    (ha : 0 ≤ a) (h : ‖fderiv ℝ G b‖ ≤ a * (‖fderiv ℝ F b‖ + r)) :
    ‖fderiv ℝ (fun b => (j.symm (q b)).snd) b‖ ≤
      a * (‖fderiv ℝ (fun b => (X b).fst) b‖ + ‖fderiv ℝ (fun b => (X b).snd) b‖ + r) := by
  let pr := WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
  let pr' := WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
  have l1 : fderiv ℝ (fun b => i (X b)) b =
      (i.toContinuousLinearEquiv : _ →L[ℝ] SpinorPair).comp (fderiv ℝ X b) :=
    (i.toContinuousLinearEquiv.hasFDerivAt.comp b hX.hasFDerivAt).fderiv
  have l2 : fderiv ℝ (fun b => (X b).fst) b = pr.comp (fderiv ℝ X b) :=
    (pr.hasFDerivAt.comp b hX.hasFDerivAt).fderiv
  have l3 : fderiv ℝ (fun b => (X b).snd) b = pr'.comp (fderiv ℝ X b) :=
    (pr'.hasFDerivAt.comp b hX.hasFDerivAt).fderiv
  have l4 : fderiv ℝ (fun b => (j.symm (q b)).snd) b =
      pr'.comp ((j.symm.toContinuousLinearEquiv : SpinorPair →L[ℝ] _).comp (fderiv ℝ q b)) :=
    (pr'.hasFDerivAt.comp b (j.symm.toContinuousLinearEquiv.hasFDerivAt.comp b
      hq.hasFDerivAt)).fderiv
  rw [← hG.fderiv_eq, hF.fderiv_eq, l1] at h
  rw [l2, l3, l4]
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_).trans
    (h.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ r) ha))
  · exact ((WithLp.norm_snd_le _ _).trans (j.symm.norm_map _).le).trans ((fderiv ℝ q b).le_opNorm v)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (i.norm_map _).trans_le ((norm_pair_le _).trans ?_)
    rw [add_mul]
    exact add_le_add ((pr.comp (fderiv ℝ X b)).le_opNorm v) ((pr'.comp (fderiv ℝ X b)).le_opNorm v)

/-- The quadratic part of the equations in the coordinates of a flat region, for pairs. -/
private theorem norm_symm_le {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} (h : IsFlatFrame v n 1 (imQ m) w)
    (hvm : v ⬝ᵥ m = 0) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {X : ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
    {q F G : ℂ → SpinorPair} {b : ℂ} {a r : ℝ} (hX : DifferentiableAt ℝ X b)
    (hq : DifferentiableAt ℝ q b) (hF : ∀ᶠ b in nhds b, F b = h.halfIsometry s (X b))
    (hG : ∀ᶠ b in nhds b, q b = G b) (ha : 0 ≤ a)
    (h1 : ‖slowHalf (-s) v (-v) n (G b)‖ ≤ a * ‖F b - slowHalf s v (-v) n (F b)‖)
    (h2 : ‖G b‖ ≤ a * ‖F b‖) (h3 : ‖fderiv ℝ G b‖ ≤ a * (‖fderiv ℝ F b‖ + r)) :
    ‖((h.halfIsometry (-s)).symm (q b)).fst‖ ≤ a * ‖(X b).snd‖ ∧
      ‖((h.halfIsometry (-s)).symm (q b)).snd‖ ≤ a * (‖(X b).fst‖ + ‖(X b).snd‖) ∧
      ‖fderiv ℝ (fun b => ((h.halfIsometry (-s)).symm (q b)).snd) b‖ ≤
        a * (‖fderiv ℝ (fun b => (X b).fst) b‖ + ‖fderiv ℝ (fun b => (X b).snd) b‖ + r) := by
  have hs' : -s = 1 ∨ -s = -1 := by
    rcases hs with rfl | rfl
    · exact .inr rfl
    · exact .inl (neg_neg 1)
  have l1 := norm_slowHalf_halfIsometry h hvm hs' ((h.halfIsometry (-s)).symm (q b))
  rw [LinearIsometryEquiv.apply_symm_apply] at l1
  rw [← hG.self_of_nhds, l1.1, hF.self_of_nhds, (norm_slowHalf_halfIsometry h hvm hs _).2] at h1
  rw [← hG.self_of_nhds, hF.self_of_nhds, LinearIsometryEquiv.norm_map] at h2
  refine ⟨h1, ?_, norm_fderiv_symm_le _ _ hX hq hF hG ha h3⟩
  exact ((WithLp.norm_snd_le _ _).trans (LinearIsometryEquiv.norm_map _ _).le).trans
    (h2.trans (mul_le_mul_of_nonneg_left (norm_pair_le _) ha))

/-- Sums of square means. -/
private theorem integral_norm_sq_add_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {T : ℂ × ℂ → E} {p : Fin 4 → ℂ × ℂ → F} {R : ℝ} (hT : Integrable fun q => ‖T q‖ ^ 2)
    (hp : ∀ i, Integrable fun q => ‖p i q‖ ^ 2) (h1 : ∫ b, ∫ z, ‖T (b, z)‖ ^ 2 ≤ R ^ 2)
    (h2 : ∀ i, ∫ b, ∫ z, ‖p i (b, z)‖ ^ 2 ≤ R ^ 2) :
    ∫ b, ∫ z, (‖T (b, z)‖ ^ 2 + (∑ i, ‖p i (b, z)‖) ^ 2) ≤ (5 * R) ^ 2 := by
  have l3 : Integrable fun q : ℂ × ℂ => 4 * ∑ i, ‖p i q‖ ^ 2 :=
    (integrable_finsetSum _ fun i _ => hp i).const_mul 4
  refine (integral_integral_mono (g := fun b z => ‖T (b, z)‖ ^ 2 + 4 * ∑ i, ‖p i (b, z)‖ ^ 2)
    (hT.add l3) (fun b z => by positivity) fun b z => add_le_add_right ?_ _).trans ?_
  · have l4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖p i (b, z)‖)
    rwa [Finset.card_univ, Fintype.card_fin] at l4
  · refine (integral_prod _ (hT.add l3)).symm.trans_le ((integral_add hT l3).trans_le ?_)
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hp i]
    have l6 : ∫ q, ‖T q‖ ^ 2 ≤ R ^ 2 := (integral_prod _ hT).trans_le h1
    have l7 (i : Fin 4) : ∫ q, ‖p i q‖ ^ 2 ≤ R ^ 2 := (integral_prod _ (hp i)).trans_le (h2 i)
    have l8 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => l7 i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at l8
    push_cast at l8
    linarith [sq_nonneg R]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- Square means in the coordinates of a flat region. -/
theorem integral_norm_sq_eq {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v m : Fin 3 → ℝ}
    {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} (hf : IsFlatRegion e v m D f) (hi : InjOn f D) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {V : ℝ → Y → E} (hV : IsCompactPath V) (hV0 : ∀ t, ∀ y ∉ f '' D, V t y = 0) {G : ℂ × ℂ → F}
    (hG0 : ∀ b z : ℂ, (b.im, z) ∉ D → G (b, z) = 0)
    (hG : ∀ b z : ℂ, (b.im, z) ∈ D → ‖V (s * b.re) (f (b.im, z))‖ = ‖G (b, z)‖) :
    ∫ b, ∫ z, ‖G (b, z)‖ ^ 2 = pathMean e V ^ 2 := by
  rw [hf.pathMean_sq_eq he hi hV.1 hV.2 hV0 hs]
  refine integral_congr_ae (.of_forall fun b => integral_congr_ae (.of_forall fun z => ?_))
  by_cases hb : (b.im, z) ∈ D
  · simp only [indicator_of_mem hb, hG b z hb]
  · simp only [indicator_of_notMem hb, hG0 b z hb, norm_zero, zero_pow two_ne_zero]

/-- **Test fields near the ray of vortices**, in terms of slow and fast parts. -/
theorem IsNearSlices.exists_pair_le_of_ray {κ : ℝ} (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
      {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]},
      IsNearSlices he u v m n w D f κ ε μ c g A φ →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ∀ {s l R : ℝ} {W Q : ℝ → Y → SpinorPair} {P : Fin 4 → ℝ → Y → SpinorPair},
      s = 1 ∨ s = -1 → 0 < l → 1 ≤ ‖μ‖ * l ^ 3 → IsRayField v n D f μ c ε K s l W Q P →
      pathMean e W ≤ l * R → pathMean e (fun t y => pathHessian he u s A φ W t y + Q t y) ≤ R →
      (∀ i, pathMean e (P i) ≤ R) →
      ∃ (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (E G : ℂ → ℂ → ℝ),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) ∧ ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) ∧
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) ∧
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) ∧
        (∀ b z : ℂ, (b.im, z) ∉ D → x b z = 0 ∧ y b z = 0) ∧ (∀ b z : ℂ, (b.im, z) ∈ D →
          ‖slowHalf s v (-v) n (W (s * b.re) (f (b.im, z)))‖ = ‖x b z‖ ∧
          ‖W (s * b.re) (f (b.im, z)) - slowHalf s v (-v) n (W (s * b.re) (f (b.im, z)))‖ =
            ‖y b z‖) ∧
        Integrable (fun p : ℂ × ℂ => E p.1 p.2) ∧ Integrable (fun p : ℂ × ℂ => G p.1 p.2) ∧
        (∀ b z, ‖fderiv ℝ (fun b => x b z) b‖ ^ 2 ≤ E b z ∧
          ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 ≤ E b z ∧ ‖fderiv ℝ (y b) z‖ ^ 2 ≤ E b z ∧
          fieldSize (c b.im) μ z * ‖y b z‖ ^ 2 ≤ E b z) ∧
        (∀ b z, ‖z‖ ^ 2 * (fieldSize (c b.im) μ z * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) ≤ G b z ∧
          ‖z‖ ^ 2 * ‖fderiv ℝ (x b) z‖ ^ 2 ≤ G b z ∧ ‖z‖ ^ 2 * ‖fderiv ℝ (y b) z‖ ^ 2 ≤ G b z) ∧
        ∫ b, ∫ z, E b z ≤ C * R ^ 2 ∧ ∫ b, ∫ z, G b z ≤ C * (l * R) ^ 2 ∧
        ∫ b, ∫ z, ‖fderiv ℝ (x b) z‖ ^ 2 ≤ C * (‖μ‖ * l ^ 3) * R ^ 2 := by
  obtain ⟨ε, hε, h1⟩ := exists_integral_nearlyFast_le hκ
  refine ⟨ε / 6, by positivity, fun K => ?_⟩
  obtain ⟨C, h2⟩ := h1 K
  refine ⟨100 * (|C| + 1) * (2 * |K| + 2), by positivity, fun {e he u v m n w D f μ c g A φ} hN hn
    hA hφ s l R W Q P hs hl hμl hWP hR1 hR2 hR3 => ?_⟩
  obtain ⟨hW, hQ, hP, hWD, hQW, hQd⟩ := hWP
  have hf := hN.isFlatRegion
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs' : -s = 1 ∨ -s = -1 := by
    rcases hs with rfl | rfl
    · exact .inr rfl
    · exact .inl (neg_neg 1)
  obtain ⟨X, S, hX, hXc, hS, hSb, h0, hD⟩ := hN.exists_pair_eq hn hs hA hφ hW
  obtain ⟨q, hq, hqc, hq1, hq0⟩ := hf.exists_pull he hN.injOn hss hQ
  choose p hp hpc hp1 hp0 using fun i => hf.exists_pull he hN.injOn hss (hP i)
  have hcb : ContDiff ℝ ∞ fun b : ℂ => c b.im := hN.contDiff.comp imCLM.contDiff
  have hg (b : ℂ) : IsPotential κ (c b.im) μ (g b.im) := hN.isPotential b.im
  have hcd (b : ℂ) : ‖fderiv ℝ (fun b : ℂ => c b.im) b‖ ≤ ε * ‖μ‖ := by
    have k1 := ((hN.contDiff.differentiable (by simp) b.im).hasDerivAt.comp_hasFDerivAt b
      imCLM.hasFDerivAt).fderiv
    refine (congrArg norm k1).trans_le ((norm_smul _ _).trans_le ?_)
    rw [imCLM_norm, mul_one]
    exact (hN.abs_deriv_le b.im).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hvm := hf.dotProduct_eq_zero
  have hsl (b z : ℂ) (hb : (b.im, z) ∈ D) :=
    norm_slowHalf_halfIsometry hN.isFlatFrame hvm hs (X (b, z))
  obtain ⟨i, hi⟩ : ∃ i, i = hN.isFlatFrame.halfIsometry s := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = hN.isFlatFrame.halfIsometry (-s) := ⟨_, rfl⟩
  rw [← hi, ← hj] at hD
  rw [← hi] at hsl
  let pr := WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
  let pr' := WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
  have hR : 0 ≤ R := (pathMean_nonneg _).trans hR2
  have hXx : ContDiff ℝ ∞ fun p : ℂ × ℂ => (X (p.1, p.2)).fst := pr.contDiff.comp hX
  have hXy : ContDiff ℝ ∞ fun p : ℂ × ℂ => (X (p.1, p.2)).snd := pr'.contDiff.comp hX
  have hXxc : HasCompactSupport fun p : ℂ × ℂ => (X (p.1, p.2)).fst := hXc.comp_left (map_zero pr)
  have hXyc : HasCompactSupport fun p : ℂ × ℂ => (X (p.1, p.2)).snd := hXc.comp_left (map_zero pr')
  have hq' : ContDiff ℝ ∞ fun p : ℂ × ℂ => j.symm (q (p.1, p.2)) := j.symm.contDiff.comp hq
  have hXD (b z : ℂ) (h : (X (b, z)).fst ≠ 0 ∨ (X (b, z)).snd ≠ 0) : ‖z‖ ≤ K * l ∧
      |c b.im| ≤ K * (‖μ‖ * l) ∧ ‖μ‖ * l ≤ K * (c b.im + ‖μ‖ ^ (2 / 3 : ℝ)) := by
    have hb : (b.im, z) ∈ D := by_contra fun hb => by
      rw [(h0 b z hb).1] at h
      simp at h
    refine hWD (s * b.re) (b.im, z) hb fun l3 => ?_
    rw [(hD b z hb).1, LinearIsometryEquiv.map_eq_zero_iff] at l3
    rw [l3] at h
    simp at h
  have k := h2 (m := μ) (c := fun b => c b.im) (g := fun b => g b.im) (l := l)
    (R := 5 * R) hN.rate_ne_zero hcb hcd hg hl (fun b z => (X (b, z)).fst)
    (fun b z => (X (b, z)).snd) (fun b z => S (b, z)) (fun b z => j.symm (q (b, z)))
    (fun b z => ∑ i, ‖p i (b, z)‖) hXx hXy hXxc hXyc hS hq'
    (continuous_finsetSum _ fun i _ => (hp i).continuous.norm) ?_ (fun b z => ?_) (fun b z h => ?_)
    (fun b z => ?_) ?_ ?_
  · obtain ⟨k1, k2, k3⟩ := k
    have hC : C * 25 * (2 * |K| + 2) ≤ 100 * (|C| + 1) * (2 * |K| + 2) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C, abs_nonneg C]) (by positivity)
    have hC' : C * 25 ≤ 100 * (|C| + 1) * (2 * |K| + 2) := by
      have l1 : |C| * 1 ≤ |C| * (2 * |K| + 2) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg K]) (abs_nonneg C)
      have l2 : 0 ≤ 2 * |K| + 2 := by positivity
      have l3 : 0 ≤ |C| * (2 * |K| + 2) := by positivity
      linarith [le_abs_self C]
    have hfs : Continuous fun p : ℂ × ℂ => fieldSize (c p.1.im) μ p.2 :=
      ((hcb.continuous.comp continuous_fst).abs.add (continuous_const.mul continuous_snd.norm)).add
        continuous_const
    obtain ⟨E, G, hE, hG, hE1, hG1, hE2, hG2⟩ := exists_integrands (x := fun b z => (X (b, z)).fst)
      (y := fun b z => (X (b, z)).snd) hfs (fun p => by unfold fieldSize; positivity) hXx hXy hXxc
        hXyc
    refine ⟨fun b z => (X (b, z)).fst, fun b z => (X (b, z)).snd, E, G, hXx, hXy, hXxc, hXyc,
      fun b z hb => ?_, fun b z hb => ?_, hE, hG, hE1, hG1, ?_, ?_, ?_⟩
    · exact ⟨congrArg (·.fst) (h0 b z hb).1, congrArg (·.snd) (h0 b z hb).1⟩
    · have l1 := hsl b z hb
      rwa [← (hD b z hb).1] at l1
    · simp only [hE2]
      refine k1.trans ?_
      rw [mul_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)
      linarith
    · simp only [hG2]
      refine k2.trans ?_
      rw [mul_left_comm, mul_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith
    · obtain ⟨N, hN'⟩ : ∃ N, N = ‖μ‖ * l ^ 3 := ⟨_, rfl⟩
      rw [← hN'] at hμl ⊢
      refine (k3 ((2 * |K| + 1) * N) (by positivity) fun b z h => ?_).trans ?_
      · obtain ⟨l1, l2, -⟩ := hXD b z h
        have l3 := rpow_le_norm_mul hl.le (hN' ▸ hμl)
        have l4 : ‖μ‖ * ‖z‖ ≤ ‖μ‖ * (|K| * l) := mul_le_mul_of_nonneg_left
          (l1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hl.le)) (norm_nonneg μ)
        have l5 : |c b.im| ≤ |K| * (‖μ‖ * l) :=
          l2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
        rw [hN', show (2 * |K| + 1) * (‖μ‖ * l ^ 3) = (2 * |K| + 1) * (‖μ‖ * l) * l ^ 2 by ring]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg l)
        rw [fieldSize]
        linarith
      · have l1 : 1 + (2 * |K| + 1) * N ≤ (2 * |K| + 2) * N := by linarith
        have l2 := mul_le_mul (le_abs_self C) l1 (by positivity) (abs_nonneg C)
        have l3 := mul_le_mul_of_nonneg_right l2 (sq_nonneg R)
        have l4 : 0 ≤ (2 * |K| + 2) * N * R ^ 2 := by positivity
        have l5 : 0 ≤ |C| * ((2 * |K| + 2) * N * R ^ 2) := by positivity
        linarith
  · exact hasCompactSupport_sum fun i => hpc i
  · have l1 := hSb b z
    rw [mul_div_cancel₀ ε (by norm_num : (6 : ℝ) ≠ 0)] at l1
    exact l1.trans (mul_le_mul_of_nonneg_left (norm_pair_le _) (by positivity))
  · exact ⟨(hXD b z h).1, (hXD b z h).2.2⟩
  · by_cases hb : (b.im, z) ∈ D
    · have l6 : ∀ᶠ b' in nhds b, (b'.im, z) ∈ D :=
        (hf.isOpen.preimage (continuous_im.prodMk continuous_const)).mem_nhds hb
      have l7 : ε / 6 * √(fieldSize (c b.im) μ z) ≤ ε * √(fieldSize (c b.im) μ z) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      rw [hj]
      have l8 := norm_symm_le (X := fun b => X (b, z)) (q := fun b => q (b, z))
        (F := fun b => W (s * b.re) (f (b.im, z))) (G := fun b => Q (s * b.re) (f (b.im, z)))
        hN.isFlatFrame hvm hs
        ((hX.differentiable (by simp) (b, z)).comp b (f := fun b => (b, z))
          (differentiableAt_id.prodMk (differentiableAt_const z)))
        ((hq.differentiable (by simp) (b, z)).comp b (f := fun b => (b, z))
          (differentiableAt_id.prodMk (differentiableAt_const z)))
        (l6.mono fun b' hb' => hi ▸ (hD b' z hb').1) (l6.mono fun b' hb' => hq1 b' z hb')
        (by positivity) (hQW (s * b.re) (b.im, z) hb).1 (hQW (s * b.re) (b.im, z) hb).2 (hQd b z hb)
      refine ⟨l8.1.trans (mul_le_mul_of_nonneg_right l7 (norm_nonneg _)),
        l8.2.1.trans (mul_le_mul_of_nonneg_right l7 (by positivity)),
        l8.2.2.trans (mul_le_mul l7 (add_le_add le_rfl ?_) (by positivity) (by positivity))⟩
      exact Finset.sum_le_sum fun k _ => (congrArg norm (hp1 k b z hb)).ge
    · have l1 : (fun b => (j.symm (q (b, z))).snd) =ᶠ[nhds b] fun _ => 0 := by
        filter_upwards [(Continuous.prodMk_left z).continuousAt.eventually (hq0 b z hb)] with b' hb'
        rw [hb', Pi.zero_apply, map_zero]
        rfl
      have l2 : 0 ≤ ε * √(fieldSize (c b.im) μ z) := by positivity
      rw [l1.fderiv_eq, (hq0 b z hb).self_of_nhds, Pi.zero_apply, map_zero, fderiv_const_apply]
      refine ⟨?_, ?_, ?_⟩
      · rw [WithLp.zero_fst, norm_zero]
        positivity
      · rw [WithLp.zero_snd, norm_zero]
        positivity
      · rw [norm_zero]
        exact mul_nonneg l2 (by positivity)
  · have l1 (b z : ℂ) : ‖(X (b, z)).fst‖ ^ 2 + ‖(X (b, z)).snd‖ ^ 2 = ‖X (b, z)‖ ^ 2 :=
      (WithLp.prod_norm_sq_eq_of_L2 _).symm
    simp only [l1]
    rw [integral_norm_sq_eq he hf hN.injOn hs hW.isCompactPath (fun t y hy => hW.apply_eq_zero hy)
      (fun b z hb => (h0 b z hb).1) fun b z hb => by rw [(hD b z hb).1, i.norm_map]]
    exact pow_le_pow_left₀ (pathMean_nonneg _) (hR1.trans (mul_le_mul_of_nonneg_left (by linarith)
      hl.le)) 2
  · have hL := hf.isTestField_pathHessian hn hN.direction_eq hA hφ s hW
    obtain ⟨r, -, hrc, hr1, hr0⟩ := hf.exists_pull he hN.injOn hss hL
    have hSr : S = fun p => j.symm (r p) := by
      funext ⟨b, z⟩
      by_cases hb : (b.im, z) ∈ D
      · rw [hr1 b z hb, (hD b z hb).2, j.symm_apply_apply]
      · rw [(h0 b z hb).2, (hr0 b z hb).self_of_nhds, Pi.zero_apply, map_zero]
    have hSc : HasCompactSupport S := hSr ▸ hrc.comp_left (map_zero j.symm)
    refine integral_norm_sq_add_le (T := fun p => S p + j.symm (q p)) (integrable_norm_sq
      (hS.add (j.symm.continuous.comp hq.continuous))
        (hSc.add (hqc.comp_left (map_zero j.symm))))
      (fun i => integrable_norm_sq (hp i).continuous (hpc i))
      ((integral_norm_sq_eq he hf hN.injOn hs (hL.isCompactPath.add hQ.isCompactPath)
        (fun t y hy => by rw [hL.apply_eq_zero hy, hQ.apply_eq_zero hy, add_zero])
        (G := fun p => S p + j.symm (q p)) (fun b z hb => by
          rw [(h0 b z hb).2, (hq0 b z hb).self_of_nhds, Pi.zero_apply, map_zero, add_zero])
        fun b z hb => by
          rw [(hD b z hb).2, ← hq1 b z hb, ← j.norm_map (_ + _), map_add,
            j.apply_symm_apply]).trans_le (pow_le_pow_left₀ (pathMean_nonneg _) hR2 2)) fun i => ?_
    exact (integral_norm_sq_eq he hf hN.injOn hs (hP i).isCompactPath
      (fun t y hy => (hP i).apply_eq_zero hy) (G := p i)
      (fun b z hb => (hp0 i b z hb).self_of_nhds) fun b z hb =>
        (congrArg norm (hp1 i b z hb)).symm).trans_le
          (pow_le_pow_left₀ (pathMean_nonneg _) (hR3 i) 2)

end SeibergWitten.ZeroLine
