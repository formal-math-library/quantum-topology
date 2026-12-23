/-
Small variations near a zero of the perturbation, near the ray of vortices.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSum
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinMeans
import Canon.Lemmas.SeibergWitten.ZeroLine.PieceCutoff
import Canon.Lemmas.SeibergWitten.ZeroLine.RayNorms

/-!
# Small variations near the ray of vortices

Near a zero of the perturbation a solution with large spinor has a ray of vortices. On a piece of
size `l` near this ray the linearised Seiberg-Witten equations bound small variations. Only the norm
with exponent four of the slow part grows with the piece.

## Main result

* `SeibergWitten.ZeroLine.IsNearSlices.exists_hasLocalSquares`: small variations.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The slow part for directions near those of the ray of vortices. -/
private theorem norm_slowPart_sub_le {v v' m' n : Fin 3 → ℝ} {K r : ℝ} (hv : v ⬝ᵥ v = 1)
    (hn : n ⬝ᵥ n = 1) (hK : 1 ≤ K) (hr : 0 ≤ r) (hrK : r ≤ K) (h1 : ‖v' - v‖ ≤ K * r)
    (h2 : ‖m' + v‖ ≤ K * r) (V : SpinorPair) :
    ‖slowPart v' m' n V - slowPart v (-v) n V‖ ≤ 7 * K ^ 3 * r * ‖V‖ := by
  have h3 : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    exact (Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i))
      (Finset.mem_univ k)).trans_eq hv
  refine (norm_slowPart_sub_slowPart_le hn v' m' V).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg V))
  rw [sub_neg_eq_add, norm_neg]
  have h4 : ‖v'‖ ≤ 2 * K ^ 2 := by
    have h5 := norm_le_norm_add_norm_sub' v' v
    have h6 : K * r ≤ K * K := mul_le_mul_of_nonneg_left hrK (by linarith)
    nlinarith
  have h5 := mul_le_mul h2 h4 (norm_nonneg _) (by positivity)
  have h6 := mul_le_mul h3 h1 (norm_nonneg _) zero_le_one
  have h7 : K * r ≤ K ^ 3 * r := mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by norm_num)) hr
  linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [T2Space Y] in
/-- The product of the quadratic part of the equations with a test field. -/
private theorem abs_integral_pathQuadratic_le {v n : Fin 3 → ℝ} {D : Set (ℝ × ℂ)}
    {f : ℝ × ℂ → Y} (hv : v ⬝ᵥ v = 1) (hnD : ∀ p ∈ D, direction he u (f p) = n)
    (hn1 : n ⬝ᵥ n = 1) {ξ : ℝ → Y → ℝ} {b : ℝ → ℝ} {V U : ℝ → Y → SpinorPair}
    (hV : Continuous fun p : ℝ × Y => V p.1 p.2)
    (hξ : ∀ t, ∀ y ∉ f '' D, ξ t y = 0) (hM : IsCompactPath fun t y => (ξ t y * b t) • V t y)
    (hZ : IsCompactPath fun t y => ξ t y • U t y) :
    |∫ p : ℝ × Y, ξ p.1 p.2 ^ 2 * b p.1 *
      ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2), U p.1 p.2⟫
        ∂(volume.prod (frameVolume e))| ≤
      4 * (pathMean e (fun t y => ‖V t y‖ •
          ((ξ t y * b t) • V t y - slowPart v (-v) n ((ξ t y * b t) • V t y))) *
        pathMean e fun t y => ξ t y • U t y) +
      2 * (pathMean e (fun t y => (ξ t y * b t) • V t y) *
        pathMean e fun t y => ‖V t y‖ • (ξ t y • U t y - slowValue v (-v) n (ξ t y • U t y))) := by
  have hM' := (hM.slowPart (v := fun _ _ => v) (m := fun _ _ => -v) (n := fun _ => n)
    continuous_const continuous_const continuous_const).1
  have hZ' := (hZ.slowPart (v := fun _ _ => v) (m := fun _ _ => -v) (n := fun _ => n)
    continuous_const continuous_const continuous_const).2
  have h1 {F : ℝ → Y → SpinorPair} (hF : IsCompactPath F) :
      IsCompactPath fun t y => ‖V t y‖ • F t y :=
    hF.of_eq_zero (hV.norm.smul hF.1) fun t y h => by rw [h, smul_zero]
  have h2 := h1 (hM.sub hM')
  have h3 := h1 (hZ.sub hZ')
  have i1 := (h2.integrable_norm_mul_norm he hZ).const_mul 4
  have i2 := (hM.integrable_norm_mul_norm he h3).const_mul 2
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (i1.add i2) (.of_forall fun p => ?_))).trans
      ((integral_add i1 i2).trans_le ?_)
  · obtain ⟨t, y⟩ := p
    simp only [Pi.add_apply]
    by_cases hy : y ∈ f '' D
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hnD p hp]
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = pathQuadratic n (V t (f p)) (V t (f p)) := ⟨_, rfl⟩
      have k1 := norm_smul_slowValue_pathQuadratic_le hv (m := -v) (by simp [hv]) hn1 (V t (f p))
        (V t (f p)) (c := 1) ⟨zero_le_one, le_rfl⟩
      have k2 := norm_pathQuadratic_le_mul hn1 (V t (f p)) (V t (f p))
      rw [one_smul, one_smul, ← hQ] at k1
      rw [← hQ] at k2 ⊢
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = ξ t (f p) • U t (f p) := ⟨_, rfl⟩
      have k3 : ξ t (f p) ^ 2 * b t * ⟪Q, U t (f p)⟫ = (ξ t (f p) * b t) *
          (⟪slowValue v (-v) n Q, Z⟫ + ⟪Q, Z - slowValue v (-v) n Z⟫) := by
        rw [inner_slowValue, inner_sub_right, add_sub_cancel, hZ, real_inner_smul_right]
        ring
      have k4 := (abs_real_inner_le_norm (slowValue v (-v) n Q) Z).trans
        (mul_le_mul_of_nonneg_right k1 (norm_nonneg Z))
      have k5 := (abs_real_inner_le_norm Q (Z - slowValue v (-v) n Z)).trans
        (mul_le_mul_of_nonneg_right k2 (norm_nonneg _))
      have k6 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add k4 k5))
        (abs_nonneg (ξ t (f p) * b t))
      rw [← hZ, k3, abs_mul, (isLinearMap_slowPart _ _ _).map_smul, ← smul_sub]
      simp only [norm_smul, norm_norm, Real.norm_eq_abs (_ * _)] at k6 ⊢
      linarith
    · simp [hξ t y hy]
  · rw [integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h2.integral_norm_mul_norm_le he hZ) (by norm_num))
      (mul_le_mul_of_nonneg_left (hM.integral_norm_mul_norm_le he h3) zero_le_two)

/-- **Small variations on a piece near the ray of vortices.** -/
theorem IsNearSlices.exists_hasLocalSquares {κ : ℝ} (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y},
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → (∀ x, u x ≠ 0) →
    ∀ K : ℝ, ∃ C : ℝ, ∀ {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {μ : ℂ}
      {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {v' m' : ℝ → Y → Fin 3 → ℝ}
      {ξ Λ : ℝ → Y → ℝ} {l : ℝ}, IsNearSlices he u v m n w D f κ ε μ c g A φ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      Continuous (fun p : ℝ × Y => v' p.1 p.2) → Continuous (fun p : ℝ × Y => m' p.1 p.2) →
      0 < l → l ≤ 1 → 1 ≤ ‖μ‖ * l ^ 3 → IsZeroPiece e D f μ c K l ξ Λ →
      (∀ t, ∀ p ∈ D, (t, f p) ∈ tsupport (fun p : ℝ × Y => ξ p.1 p.2) →
        ‖μ‖ * l ≤ K * (c p.1 + ‖μ‖ ^ (2 / 3 : ℝ)) ∧ ‖v' t (f p) - v‖ ≤ K * ‖p.2‖ ∧
          ‖m' t (f p) + v‖ ≤ K * ‖p.2‖) →
        HasLocalSquares he u v' m' C (C * (‖μ‖ * l ^ 3) ^ (1 / 4 : ℝ)) C l (fun _ _ => 1) ξ Λ A φ ∧
          HasLocalMeans he u C l ξ Λ A φ := by
  obtain ⟨ε, hε, h0⟩ := IsNearSlices.exists_norms_le_of_ray (Y := Y) hκ
  refine ⟨ε, hε, fun {e he u} hu hu0 K₀ => ?_⟩
  obtain ⟨C₀, hC₀, h1⟩ := h0 K₀
  obtain ⟨K, hK⟩ : ∃ K, K = |K₀| + 1 := ⟨_, rfl⟩
  have hKK : K₀ ≤ K := (le_abs_self K₀).trans (by linarith)
  have hK1 : 1 ≤ K := by linarith [abs_nonneg K₀]
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C, hC⟩ : ∃ C, C = 1000 * (4 / ε + 1) * (C₀ + 1) * K ^ 6 := ⟨_, rfl⟩
  refine ⟨C, fun {v m n w D f μ c g A φ v' m' ξ Λ l} hN hA hφ hv' hm' hl hl1 hμl hp hT => ?_⟩
  have hf := hN.isFlatRegion
  have hξ0 (t : ℝ) (y : Y) (h : (t, y) ∉ tsupport fun p : ℝ × Y => ξ p.1 p.2) : ξ t y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => ξ p.1 p.2) h
  have hVK {V : ℝ → Y → SpinorPair} {δ : ℝ} (hδ : 0 ≤ δ) (hVδ : ∀ t y, ‖V t y‖ ≤ δ * Λ t y)
      (t : ℝ) (p : ℝ × ℂ) (hpD : p ∈ D) (h : (t, f p) ∈ tsupport fun p : ℝ × Y => ξ p.1 p.2) :
      ‖V t (f p)‖ ≤ δ * K * √(fieldSize (c p.1) μ p.2) := by
    obtain ⟨s, hs⟩ := hp.exists_near
    refine (hVδ t (f p)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hs t p hpD h).2.2.2.1.trans
      (mul_le_mul_of_nonneg_right hKK (Real.sqrt_nonneg _))) hδ
  have hTD (t : ℝ) (p : ℝ × ℂ) (hpD : p ∈ D) (h : (t, f p) ∈ tsupport fun p : ℝ × Y => ξ p.1 p.2) :
      ‖p.2‖ ≤ K₀ * l ∧ |c p.1| ≤ K₀ * (‖μ‖ * l) ∧ ‖μ‖ * l ≤ K₀ * (c p.1 + ‖μ‖ ^ (2 / 3 : ℝ)) := by
    obtain ⟨s, hs⟩ := hp.exists_near
    exact ⟨(hs t p hpD h).2.1, (hs t p hpD h).2.2.1, (hT t p hpD h).1⟩
  have hKδ {δ : ℝ} (hδ : 0 ≤ δ) (hCδ : C * δ ≤ 1) : 4 * K * δ ≤ ε := by
    have k1 : 4 / ε * K ≤ C := by
      have k2 : K ≤ K ^ 6 := le_self_pow₀ hK1 (by norm_num)
      have k3 : 4 / ε ≤ 1000 * (4 / ε + 1) * (C₀ + 1) := by
        have k4 : 0 < 4 / ε := by positivity
        nlinarith [mul_pos k4 hC₀]
      rw [hC]
      exact mul_le_mul k3 k2 (by linarith) (by positivity)
    have k2 := (mul_le_mul_of_nonneg_right k1 hδ).trans hCδ
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hε] at k2
    exact k2
  have key {b : ℝ → ℝ} {V : ℝ → Y → SpinorPair} {δ R : ℝ} (hb : ContDiff ℝ ∞ b)
      (hb0 : HasCompactSupport b)
      (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
      (hδ : 0 ≤ δ) (hCδ : C * δ ≤ 1) (hVδ : ∀ t y, ‖V t y‖ ≤ δ * Λ t y)
      (hR1 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => b t • V t y) ≤ l * R)
      (hR2 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => deriv b t • V t y) ≤ R)
      (hR3 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => b t •
        (pathHessian he u 1 A φ V t y +
          pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R) := by
    have hR : 0 ≤ R := (meanOn_nonneg _).trans hR2
    obtain ⟨i1, i2, i3, i4⟩ := hp.pathMean_cutoff_le (he := he) hu hu0 hKK hK1 hl hl1 hA hφ hb hb0
      hV hR1 hR2 hR3
    have hT0 (t : ℝ) (y : Y) (h : (t, y) ∈ tsupport fun p : ℝ × Y => ξ p.1 p.2 * b p.1) :
        (t, y) ∈ tsupport fun p : ℝ × Y => ξ p.1 p.2 :=
      closure_mono (fun p hp => left_ne_zero_of_mul hp) h
    have j0 := hf.isRayField_smul (c := c) (μ := μ) (ε := ε) (K := K₀) (l := l) hn hN.direction_eq
      hN.isFlatFrame.spinorDirection i1 hV hε.le fun t p hpD h => ⟨hTD t p hpD (hT0 t _ h), by
        have k1 := hVK hδ hVδ t p hpD (hT0 t _ h)
        have k2 := mul_le_mul_of_nonneg_right (hKδ hδ hCδ)
          (Real.sqrt_nonneg (fieldSize (c p.1) μ p.2))
        linarith⟩
    have hKR : R ≤ 11 * (K * R) := by
      have k1 : R ≤ K * R := le_mul_of_one_le_left hR hK1
      linarith
    have j1 := h1 hN hn hA hφ (.inl rfl) hl hl1 hμl j0
      (i2.trans (mul_le_mul_of_nonneg_left hKR hl.le)) i4 i3
    exact And.intro j0.isTestField (And.intro i2 j1)
  have hCK (i : ℕ) (hi : i ≤ 6) : 1000 * C₀ * K ^ i ≤ C := by
    have k1 : 0 < 4 / ε := by positivity
    rw [hC]
    refine mul_le_mul ?_ (pow_le_pow_right₀ hK1 hi) (by positivity) (by positivity)
    nlinarith [mul_pos k1 hC₀]
  refine ⟨fun b V δ R hb hb0 hV hδ hCδ hVδ hR1 hR2 hR3 => ?_,
    fun b V δ R s hb hb0 hV hδ hCδ hs hVδ hR1 hR2 hR3 => ?_⟩
  · obtain ⟨i0, i1, j1, -, j3⟩ := key hb hb0 hV hδ hCδ hVδ hR1 hR2 hR3
    obtain ⟨j3, j4, j5⟩ := j3 rfl
    simp only [slowHalf, if_pos one_pos] at j1
    have hR : 0 ≤ R := (meanOn_nonneg _).trans hR2
    refine ⟨j3.trans ?_, ?_, fun U hU => ?_⟩
    · have k1 := mul_le_mul_of_nonneg_right (hCK 1 (by norm_num))
        (by positivity : 0 ≤ (‖μ‖ * l ^ 3) ^ (1 / 4 : ℝ) * R)
      have k2 : 0 ≤ C₀ * K * ((‖μ‖ * l ^ 3) ^ (1 / 4 : ℝ) * R) := by positivity
      linarith
    · have k1 : IsCompactPath fun t y =>
          (ξ t y * b t) • fastVariation he u v' m' (fun _ _ => 1) V t y := by
        refine i0.isCompactPath.of_eq_zero ((hp.contMDiff.continuous.mul
          (hb.continuous.comp continuous_fst)).smul (continuous_fastVariation hn.continuous hv' hm'
            continuous_const hV.continuous)) fun t y h => ?_
        rw [fastVariation, one_smul, smul_sub, ← (isLinearMap_slowPart _ _ _).map_smul, h,
          (isLinearMap_slowPart _ _ _).map_zero, sub_zero]
      have k2 := i0.isCompactPath.sub (i0.isCompactPath.slowPart (v := fun _ _ => v)
        (m := fun _ _ => -v) (n := fun _ => n) continuous_const continuous_const continuous_const).1
      have k3 := j5 (a := 7 * K ^ 3) (k1.sub k2) (by positivity) (fun t y hy => ?_)
        fun t p hpD => ?_
      · have k4 := (k2.norm_le_add he (k1.sub k2) zero_le_one zero_le_one
          (h := fun t y => (ξ t y * b t) • fastVariation he u v' m' (fun _ _ => 1) V t y)
            fun t y => by
              rw [one_mul, one_mul]
              exact norm_le_norm_add_norm_sub' _ _).2
        rw [one_mul, one_mul] at k4
        refine k4.trans ((add_le_add j4 k3).trans ?_)
        have k5 := mul_le_mul_of_nonneg_right (hCK 4 (by norm_num)) hR
        have k6 := mul_le_mul_of_nonneg_left (le_self_pow₀ hK1 four_ne_zero)
          (by positivity : 0 ≤ C₀ * R)
        have k7 : 0 ≤ C₀ * R * K ^ 4 := by positivity
        have k8 : 1 * (C₀ * R * K ^ 3) ≤ K * (C₀ * R * K ^ 3) :=
          mul_le_mul_of_nonneg_right hK1 (by positivity)
        linarith
      · rw [hξ0 t y fun h => hy (hp.subset h), zero_mul, zero_smul, zero_smul,
          (isLinearMap_slowPart _ _ _).map_zero, sub_zero, sub_zero]
      · by_cases h : (t, f p) ∈ tsupport fun p : ℝ × Y => ξ p.1 p.2
        · obtain ⟨-, l1, l2⟩ := hT t p hpD h
          have l3 := norm_slowPart_sub_le hN.isFlatFrame.direction hN.isFlatFrame.spinorDirection
            hK1 (norm_nonneg p.2) ((hTD t p hpD h).1.trans ((mul_le_mul_of_nonneg_right hKK
              hl.le).trans (mul_le_of_le_one_right (by linarith) hl1)))
            (l1.trans (mul_le_mul_of_nonneg_right hKK (norm_nonneg _)))
            (l2.trans (mul_le_mul_of_nonneg_right hKK (norm_nonneg _))) (V t (f p))
          have l4 : (ξ t (f p) * b t) • fastVariation he u v' m' (fun _ _ => 1) V t (f p) -
              ((ξ t (f p) * b t) • V t (f p) -
                slowPart v (-v) n ((ξ t (f p) * b t) • V t (f p))) =
              -((ξ t (f p) * b t) • (slowPart (v' t (f p)) (m' t (f p)) n (V t (f p)) -
                slowPart v (-v) n (V t (f p)))) := by
            rw [fastVariation, one_smul, hN.direction_eq p hpD,
              (isLinearMap_slowPart _ _ _).map_smul]
            module
          rw [l4, norm_neg, norm_smul, norm_smul, mul_left_comm]
          exact mul_le_mul_of_nonneg_left l3 (norm_nonneg _)
        · rw [hξ0 t _ h, zero_mul, zero_smul, zero_smul, (isLinearMap_slowPart _ _ _).map_zero,
            sub_zero, sub_zero, norm_zero, mul_zero]
    · obtain ⟨l1, l2, l3⟩ := hp.pathMean_pathHessian_cutoff_le (he := he) hu hu0 hKK hK1 hl hl1 hA
        hφ hU
      obtain ⟨a, ha⟩ : ∃ a, a = meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) U + l *
          meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (pathHessian he u (-1) A φ U) := ⟨_, rfl⟩
      have l4 := mul_nonneg hl.le (meanOn_nonneg (e := e)
        (T := tsupport fun p : ℝ × Y => ξ p.1 p.2) (pathHessian he u (-1) A φ U))
      have l5 := meanOn_nonneg (e := e) (T := tsupport fun p : ℝ × Y => ξ p.1 p.2) U
      have ha0 : 0 ≤ a := ha ▸ add_nonneg l5 l4
      have l6 : pathMean e (fun t y => ξ t y • U t y) ≤ a :=
        l2.trans (ha ▸ le_add_of_nonneg_right l4)
      rw [← ha] at l3 ⊢
      have hc {F : ℝ → Y → SpinorPair} (hF : IsCompactPath F) :
          IsCompactPath fun t y => ‖V t y‖ • F t y :=
        hF.of_eq_zero (hV.continuous.norm.smul hF.1) fun t y h => by rw [h, smul_zero]
      have m1 := j1 (a := δ * K) (hc (i0.isCompactPath.sub (i0.isCompactPath.slowPart
        (v := fun _ _ => v) (m := fun _ _ => -v) (n := fun _ => n) continuous_const
          continuous_const continuous_const).1)) (by positivity) (fun t y hy => by
          rw [i0.apply_eq_zero hy, (isLinearMap_slowPart _ _ _).map_zero, sub_zero, smul_zero])
        fun t p hpD => by
          rw [norm_smul, norm_norm]
          by_cases h : (t, f p) ∈ tsupport fun p : ℝ × Y => ξ p.1 p.2
          · exact mul_le_mul_of_nonneg_right (hVK hδ hVδ t p hpD h) (norm_nonneg _)
          · rw [hξ0 t _ h, zero_mul, zero_smul, (isLinearMap_slowPart _ _ _).map_zero, sub_zero,
              norm_zero, mul_zero, mul_zero]
      have m2 := h1 hN hn hA hφ (.inr rfl) hl hl1 hμl (isRayField_zero (s := -1) l1 hε.le
        fun t p hpD h => hTD t p hpD (by_contra fun h' => h (by rw [hξ0 t _ h', zero_smul])))
        (R := 7 * K * a / l) ?_ ?_ ?_
      · obtain ⟨m2, -⟩ := m2
        have m2 := m2 (a := δ * K) (hc (l1.isCompactPath.sub
          (l1.isCompactPath.slowPart (v := fun _ _ => v) (m := fun _ _ => -v) (n := fun _ => n)
            continuous_const continuous_const continuous_const).2)) (by positivity)
          (fun t y hy => by
            rw [l1.apply_eq_zero hy, (isLinearMap_slowValue _ _ _).map_zero, sub_zero, smul_zero])
          fun t p hpD => by
            rw [norm_smul, norm_norm, slowHalf, if_neg (by norm_num)]
            by_cases h : (t, f p) ∈ tsupport fun p : ℝ × Y => ξ p.1 p.2
            · exact mul_le_mul_of_nonneg_right (hVK hδ hVδ t p hpD h) (norm_nonneg _)
            · rw [hξ0 t _ h, zero_smul, (isLinearMap_slowValue _ _ _).map_zero, sub_zero, norm_zero,
                mul_zero, mul_zero]
        refine (abs_integral_pathQuadratic_le (v := v) hN.isFlatFrame.direction hN.direction_eq
          hN.isFlatFrame.spinorDirection hV.continuous
          (fun t y hy => hξ0 t y fun h => hy (hp.subset h)) i0.isCompactPath
          l1.isCompactPath).trans ?_
        have m3 := mul_le_mul m1 l6 (pathMean_nonneg _) (by positivity)
        have m4 := mul_le_mul i1 m2 (pathMean_nonneg _) (by positivity)
        have m5 : l * R * (C₀ * (δ * K * (7 * K * a / l))) = 7 * C₀ * K ^ 2 * (δ * R * a) := by
          field_simp
        have m6 := mul_le_mul_of_nonneg_right (hCK 2 (by norm_num)) (by positivity : 0 ≤ δ * R * a)
        have m7 : 0 ≤ C₀ * K ^ 2 * (δ * R * a) := by positivity
        rw [m5] at m4
        linarith
      · rw [mul_div_cancel₀ _ hl.ne']
        have m3 : 1 * a ≤ K * a := mul_le_mul_of_nonneg_right hK1 ha0
        linarith
      · simp only [add_zero]
        rw [le_div_iff₀' hl]
        have m3 : 0 ≤ K * a := by positivity
        linarith
      · refine fun i => le_trans (b := 0) ?_ (by positivity)
        simp [pathMean]
  · obtain ⟨i0, i1, -, j2, -⟩ := key hb hb0 hV hδ hCδ hVδ hR1 hR2 hR3
    have hR : 0 ≤ R := (meanOn_nonneg _).trans hR2
    obtain ⟨r, hr⟩ : ∃ r : Y → ℝ, r = fun y => ‖(Function.invFunOn f D y).2‖ := ⟨_, rfl⟩
    have hrc (y : Y) (hy : y ∈ f '' D) : ContinuousAt r y := by
      obtain ⟨p, hpD, rfl⟩ := hy
      rw [hr]
      exact (hf.contMDiffAt_invFunOn he hN.injOn hpD).continuousAt.snd.norm
    have hrD (p : ℝ × ℂ) (hpD : p ∈ D) : r (f p) = ‖p.2‖ := by
      rw [hr]
      exact congrArg (fun p : ℝ × ℂ => ‖p.2‖) (hN.injOn.leftInvOn_invFunOn hpD)
    obtain ⟨T, hT'⟩ : ∃ T, T = tsupport fun p : ℝ × Y => ξ p.1 p.2 := ⟨_, rfl⟩
    have hTc : IsClosed T := hT' ▸ isClosed_tsupport _
    rw [← hT'] at hξ0 hTD hVK
    have hTf (p : ℝ × Y) (h : p ∈ T) : p.2 ∈ f '' D := hp.subset (hT' ▸ h)
    have hμ : 0 < ‖μ‖ := norm_pos_iff.2 hN.rate_ne_zero
    obtain ⟨L, hL⟩ : ∃ L, L = √(‖μ‖ * l) := ⟨_, rfl⟩
    have hL0 : 0 < L := hL ▸ Real.sqrt_pos.2 (by positivity)
    have hL2 : L ^ 2 = ‖μ‖ * l := hL ▸ Real.sq_sqrt (by positivity)
    have hs0 : 0 < s := by linarith
    have hLf (t : ℝ) (p : ℝ × ℂ) (hpD : p ∈ D) (h : (t, f p) ∈ T) :
        L ≤ K * √(fieldSize (c p.1) μ p.2) := by
      obtain ⟨n1, -, n2⟩ := hTD t p hpD h
      have n3 : 0 ≤ fieldSize (c p.1) μ p.2 := by
        unfold fieldSize
        positivity
      have n4 : c p.1 + ‖μ‖ ^ (2 / 3 : ℝ) ≤ fieldSize (c p.1) μ p.2 := by
        have n5 : 0 ≤ ‖μ‖ * ‖p.2‖ := by positivity
        rw [fieldSize]
        linarith [le_abs_self (c p.1)]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [hL2, mul_pow, Real.sq_sqrt n3]
      exact n2.trans ((mul_le_mul_of_nonneg_left n4 (nonneg_of_mul_nonneg_left
        ((norm_nonneg _).trans n1) hl)).trans (mul_le_mul_of_nonneg_right (hKK.trans
          (le_self_pow₀ hK1 two_ne_zero)) n3))
    have hfL (t : ℝ) (p : ℝ × ℂ) (hpD : p ∈ D) (h : (t, f p) ∈ T) :
        √(fieldSize (c p.1) μ p.2) ≤ 2 * K * L := by
      obtain ⟨n1, n2, -⟩ := hTD t p hpD h
      have n3 := rpow_le_norm_mul hl.le hμl
      have n4 := mul_le_mul_of_nonneg_left n1 (norm_nonneg μ)
      have n5 := mul_le_mul_of_nonneg_right hKK (by positivity : 0 ≤ ‖μ‖ * l)
      have n6 := mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ ‖μ‖ * l)
      have n7 := mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ K * (‖μ‖ * l))
      have n8 : 0 ≤ K * (‖μ‖ * l) := by positivity
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [fieldSize, mul_pow, hL2]
      linarith
    have hLr (p : ℝ × Y) (h : p.2 ∈ f '' D) : ContinuousAt (fun p : ℝ × Y => L * r p.2) p :=
      continuousAt_const.mul ((hrc p.2 h).comp continuousAt_snd)
    have hS : IsClosed {p : ℝ × Y | p ∈ T ∧ L * r p.2 ≤ s} :=
      (continuousOn_of_forall_continuousAt fun p h => hLr p (hTf p h)).preimage_isClosed_of_isClosed
        (t := Iic s) hTc isClosed_Iic
    have hg : IsCompactPath fun t y => (L * r y) • (ξ t y * b t) • V t y := by
      refine i0.isCompactPath.of_eq_zero (continuous_of_tsupport fun p h => ?_) fun t y h => by
        rw [h, smul_zero]
      exact (hLr p (i0.2.2 (tsupport_smul_subset_right _ _ h))).smul i0.1.continuous.continuousAt
    have := isFiniteMeasure_frameVolume he
    have k1 := pathMean_le_of_thin he (f := fun t y => (ξ t y * b t) • V t y) (a := 1 / s)
      (c := 2 * K ^ 2 * δ * L) (S := {p | p ∈ T ∧ L * r p.2 ≤ s})
      (k := 2 * Real.pi * (K * l * (s / L) ^ 2)) hg hb hb0 hS (by positivity) (by positivity)
      (measureReal_inter_Icc_le hS.measurableSet fun t => ?_) (fun t y hq => ?_) (fun t y hq => ?_)
    · refine k1.trans ?_
      obtain ⟨X, hX⟩ : ∃ X, X = ∫ t, (b t ^ 2 + deriv b t ^ 2) := ⟨_, rfl⟩
      have hX0 : 0 ≤ X := hX ▸ integral_nonneg fun _ => by positivity
      rw [← hX]
      have l1 : √(2 * Real.pi * (K * l * (s / L) ^ 2) * X) ≤ 3 * K * (s / L) * √(l * X) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * K * (s / L)), ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have l2 : 2 * Real.pi * K ≤ 9 * K ^ 2 :=
          mul_le_mul (by linarith [Real.pi_lt_four]) (le_self_pow₀ hK1 two_ne_zero)
            (by positivity) (by norm_num)
        have l3 := mul_le_mul_of_nonneg_right l2 (by positivity : 0 ≤ (s / L) ^ 2 * (l * X))
        linarith
      have l2 := mul_le_mul_of_nonneg_left l1 (by positivity : 0 ≤ 2 * (2 * K ^ 2 * δ * L))
      have l3 : 2 * (2 * K ^ 2 * δ * L) * (3 * K * (s / L) * √(l * X)) =
          12 * K ^ 3 * (s * δ * √(l * X)) := by
        rw [show 2 * (2 * K ^ 2 * δ * L) * (3 * K * (s / L) * √(l * X)) =
          12 * K ^ 3 * (s * δ * √(l * X)) * (L / L) by ring, div_self hL0.ne', mul_one]
      have l4 := j2 (a := K) hg (by linarith) (fun t y hy => by
        rw [hξ0 t y fun h => hy (hTf _ h), zero_mul, zero_smul, smul_zero]) fun t p hpD => by
          by_cases h : (t, f p) ∈ T
          · rw [norm_smul (L * r (f p)), hrD p hpD, Real.norm_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have n1 := mul_le_mul_of_nonneg_right (hLf t p hpD h) (norm_nonneg p.2)
            linarith
          · rw [hξ0 t _ h, zero_mul, zero_smul, smul_zero, norm_zero, mul_zero]
      have l5 := mul_le_mul_of_nonneg_left l4 (by positivity : 0 ≤ 1 / s)
      have l6 : 1 / s * (C₀ * (K * (l * (11 * (K * R))))) = 11 * C₀ * K ^ 2 * (l * R / s) := by ring
      have l7 : 12 * K ^ 3 ≤ C := by
        have n1 : 0 < 4 / ε := by positivity
        rw [hC]
        exact mul_le_mul (by nlinarith [mul_pos n1 hC₀]) (pow_le_pow_right₀ hK1 (by norm_num))
          (by positivity) (by positivity)
      have l8 : 11 * C₀ * K ^ 2 ≤ C := by
        have n1 : 0 ≤ C₀ * K ^ 2 := by positivity
        linarith [hCK 2 (by norm_num)]
      rw [mul_add]
      exact add_le_add (l2.trans (l3.trans_le (mul_le_mul_of_nonneg_right l7 (by positivity))))
        (l5.trans (l6.trans_le (mul_le_mul_of_nonneg_right l8 (by positivity))))
    · obtain ⟨s₀, hs₀⟩ := hp.exists_near
      refine hf.measureReal_le he hN.injOn (hS.preimage (Continuous.prodMk_right t)).measurableSet
        (by positivity) (by positivity) (s := s₀) fun y hy => ?_
      obtain ⟨p, hpD, rfl⟩ := hTf _ hy.1
      refine ⟨p, hpD, rfl,
        (hs₀ t p hpD (hT' ▸ hy.1)).1.trans (mul_le_mul_of_nonneg_right hKK hl.le), ?_⟩
      rw [le_div_iff₀' hL0, ← hrD p hpD]
      exact hy.2
    · by_cases l1 : (t, y) ∈ T
      · have l2 : s < L * r y := lt_of_not_ge fun l2 => hq ⟨l1, l2⟩
        rw [norm_smul (L * r y), Real.norm_of_nonneg (hs0.le.trans l2.le), ← mul_assoc,
          div_mul_eq_mul_div, one_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hs0).2 l2.le)
      · rw [hξ0 t y l1, zero_mul, zero_smul, norm_zero]
        positivity
    · obtain ⟨p, hpD, rfl⟩ := hTf _ hq.1
      have l1 := hVK hδ hVδ t p hpD hq.1
      have l2 := mul_le_mul_of_nonneg_left (hfL t p hpD hq.1) (by positivity : 0 ≤ δ * K)
      have l3 := mul_le_mul_of_nonneg_right (hp.abs_le t (f p) 0).1 (abs_nonneg (b t))
      have l4 := mul_le_mul l3 (l1.trans l2) (norm_nonneg _) (by positivity)
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      linarith

end SeibergWitten.ZeroLine
