/-
The mass of a solution from the flux of its curvature.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.InteriorExcess
import Canon.Lemmas.SeibergWitten.MovingPath.TimeMean

/-!
# The mass from a flux

Let `X` be a one-form that is positive on the direction of the field wherever a solution is not near
the vacuum. If the flux of the curvature through `X` is bounded, then the mass of the solution is
bounded where `X` is not small. The flux is zero if `X` is the differential of a function.

## Main results

* `SeibergWitten.MovingPath.exists_integral_defect_le`: the mass from a flux.
* `SeibergWitten.MovingPath.integral_frameDeriv_dotProduct_starCurvature`: the flux through a
  differential.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- The mass `d` at a point, from the flux `Q` of the part that the equations determine. Here `b`
and `t` are the sizes of the part across the vacuum and of the mixed terms. -/
theorem sq_mul_abs_le_of_parts {D κ K d b t w h Q : ℝ} (hD : 1 ≤ D) (hκ : 0 ≤ κ) (hd : -κ ≤ d)
    (hb : 0 ≤ b) (hbK : b ≤ K) (ht0 : 0 ≤ t) (ht : t ^ 2 ≤ K * (d + κ)) (hh : 0 ≤ h) (hhD : h ≤ D)
    (hw : |w| ≤ 3 * h) (hQ : (d + b) * w - 3 * h * (4 * t + b) ≤ Q) (h1 : h ^ 2 ≤ D * w ∨ d ≤ D) :
    h ^ 2 * |d| ≤ 2 * D * Q + D ^ 2 * (8 * D + 8 * κ + 156 * K) := by
  have hK : 0 ≤ K := hb.trans hbK
  have hS : 0 ≤ d + κ := by linarith
  have h2 : 24 * D * h * t ≤ h ^ 2 * (d + κ) + 144 * D ^ 2 * K := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    have h3 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (24 * D * h) ^ 2)
    linarith [sq_nonneg (h ^ 2 * (d + κ) - 144 * D ^ 2 * K)]
  have h4 := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 2 * D)
  have h5 : D * (h * b) ≤ D * (D * K) := by gcongr
  have h6 : h ^ 2 ≤ D ^ 2 := by gcongr
  have h7 : 0 ≤ D ^ 2 * D := by positivity
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  rcases h1 with h1 | h1
  · have h8 : h ^ 2 * |d| ≤ h ^ 2 * (d + 2 * κ) :=
      mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (sq_nonneg h)
    have h9 := mul_le_mul_of_nonneg_left h1 hS
    have h10 : D * (κ * w) ≤ D * (κ * (3 * D)) := by gcongr; linarith
    have h11 : 0 ≤ b * (D * w) := mul_nonneg hb ((sq_nonneg h).trans h1)
    have h12 := mul_le_mul_of_nonneg_right h6 hκ
    have h13 : 0 ≤ D ^ 2 * K := by positivity
    have h14 : 0 ≤ D ^ 2 * κ := by positivity
    linarith
  · have h8 : h ^ 2 * |d| ≤ D ^ 2 * (D + κ) :=
      mul_le_mul h6 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
    have h9 : |(d + b) * w| ≤ (D + κ + K) * (3 * D) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (hw.trans (by linarith))
        (abs_nonneg _) (by positivity)
    have h10 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h9) (by positivity : 0 ≤ 2 * D)
    have h11 := mul_le_mul h6 (by linarith : d + κ ≤ D + κ) hS (by positivity)
    linarith

/-- The component along `h` of the right side of the equations. -/
theorem mul_dotProduct_sub_spinorVector_le {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (φ : ℍ[ℝ]) (l : ℝ) (h : Fin 3 → ℝ) :
    (l - ‖φ‖ ^ 2 + ‖betaPart v n φ‖ ^ 2) * (h ⬝ᵥ v) -
        3 * ‖h‖ * (4 * (‖alphaPart v n φ‖ * ‖betaPart v n φ‖) + ‖betaPart v n φ‖ ^ 2) ≤
      ∑ k, h k * (l * v k - spinorVector n φ k) := by
  have h1 : ∑ k, h k * (spinorVector n φ k - ‖alphaPart v n φ‖ ^ 2 * v k) ≤
      3 * (‖h‖ * (4 * (‖alphaPart v n φ‖ * ‖betaPart v n φ‖) + ‖betaPart v n φ‖ ^ 2)) := by
    have h2 (k : Fin 3) := mul_le_mul (norm_le_pi_norm h k)
      (abs_spinorVector_sub_alphaPart_le hv hn φ k) (abs_nonneg _) (norm_nonneg _)
    refine (Finset.sum_le_sum fun k _ => (le_abs_self _).trans ((abs_mul _ _).trans_le
      (h2 k))).trans_eq (by simp)
  have h2 := norm_sq_eq (φ := φ) hv hn
  have h3 : ∑ k, h k * (l * v k - spinorVector n φ k) = (l - ‖alphaPart v n φ‖ ^ 2) * (h ⬝ᵥ v) -
      ∑ k, h k * (spinorVector n φ k - ‖alphaPart v n φ‖ ^ 2 * v k) := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h3, h2]
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A B : Set (ℝ × Y)}

/-- A path of functions with compact support has bounded derivatives. -/
theorem exists_derivSize_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hA : IsCompact A) (k : ℕ)
    {f : ℝ → Y → V} (hf : IsSmoothFunctionFamily f) (h0 : ∀ p ∉ A, f p.1 p.2 = 0) :
    ∃ C, ∀ t y, derivSize e k f t y ≤ C := by
  have h1 {f : ℝ → Y → V} (hf : IsSmoothFunctionFamily f) (h0 : ∀ p ∉ A, f p.1 p.2 = 0) :
      ∃ C, ∀ t y, ‖f t y‖ ≤ C := by
    obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨|C|, fun t y => ?_⟩
    by_cases h : (t, y) ∈ A
    · exact (hC _ h).trans (le_abs_self C)
    · simp [h0 _ h]
  obtain ⟨C, hC⟩ := h1 hf h0
  induction k generalizing f C with
  | zero => exact ⟨C, hC⟩
  | succ k ih =>
    have h2 (i : Option (Fin 3)) := fun p (hp : p ∉ A) =>
      pathDeriv_eq_zero (e := e) hA.isClosed h0 i hp
    choose C₁ hC₁ using fun i => h1 (hf.pathDeriv he i) (h2 i)
    choose C₂ hC₂ using fun i => ih (hf.pathDeriv he i) (h2 i) (C₁ i) (hC₁ i)
    exact ⟨C + ∑ i, C₂ i, fun t y => add_le_add (hC t y)
      (Finset.sum_le_sum fun i _ => hC₂ i t y)⟩

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

include hdir hn

/-- **The flux through a differential** is zero. -/
theorem integral_frameDeriv_dotProduct_starCurvature {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
    ∫ y, (fun k => frameDeriv e k f y) ⬝ᵥ MonopoleFloer.starCurvature he u a y ∂frameVolume e =
      0 := by
  have h1 := (integral_sum_frameDeriv_mul_eq_neg he
    (c := MonopoleFloer.starCurvature he u a) (fun i => ((isSmoothFunctionFamily_starCurvature hdir
      (LargeField.isSmoothFunctionFamily_const ha) i).contMDiff (0 : ℝ)).of_le (by simp)) hf
        (.of_compactSpace _)).2
  simp only [sum_frameDeriv_starCurvature hdir hn ha, mul_zero, integral_zero, neg_zero] at h1
  exact h1

/-- **The mass from a flux**, where the one-form `X` is positive on the direction of the field or
the solution is near the vacuum. -/
theorem exists_integral_defect_le (D E : ℝ) (hB : IsCompact B) (hA : IsCompact A)
    (hAB : A ⊆ interior B) {X : ℝ → Y → Fin 3 → ℝ} (hX : IsSmoothFunctionFamily X)
    (h0 : ∀ p ∉ A, X p.1 p.2 = 0) : ∃ C, 1 ≤ C ∧ ∀ l v r z, C ≤ r →
      (∀ p ∈ B, IsFieldAt e D l v p.1 p.2 ∧ IsPathAt he u l v r z p.1 p.2 ∧
        (‖X p.1 p.2‖ ^ 2 ≤ D * (X p.1 p.2 ⬝ᵥ v p.1 p.2) ∨ r * defect l z p.1 p.2 ≤ D)) →
      ∫ p in B, (∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
        r * ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2) ∂(volume.prod (frameVolume e)) ≤ E * r →
      |∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2
        ∂(volume.prod (frameVolume e))| ≤ E →
      ∫ p : ℝ × Y, ‖X p.1 p.2‖ ^ 2 * (r * |defect l z p.1 p.2|)
        ∂(volume.prod (frameVolume e)) ≤ C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨1, le_rfl, fun l v r z _ _ _ _ => by simp [h0 _ (notMem_empty _)]⟩
  by_cases hD : 1 ≤ D
  swap
  · exact ⟨1, le_rfl, fun l v r z _ h _ _ =>
      absurd (h p₀ (interior_subset (hAB hp₀))).1.length_bounds.1 hD⟩
  have := isFiniteMeasure_frameVolume he
  obtain ⟨D₁, hD₁⟩ := exists_derivSize_le he hA 2 hX h0
  set D₂ := max D D₁
  have hD₂ : 1 ≤ D₂ := hD.trans (le_max_left D D₁)
  obtain ⟨κ, hκ, hsize⟩ := exists_sizes_inside (he := he) hdir hn D₂ hB hA hAB
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_integral_deriv_le (he := he) hdir hn D₂ E hB hA hAB
  set K := D₂ ^ 2 * (8 * D₂ + 8 * κ + 156 * (κ * (D₂ + 1))) *
    (volume.prod (frameVolume e)).real A
  refine ⟨κ + C₂ + (2 * (1 + 2 * D₂ * |E| + K) + (2 * D₂ * C₂) ^ 2), ?_,
    fun l v r z hr h hE hF => ?_⟩
  · have h1 : 0 ≤ 2 * (1 + 2 * D₂ * |E| + K) + (2 * D₂ * C₂) ^ 2 := by positivity
    linarith
  have hr1 : κ ≤ r ∧ C₂ ≤ r ∧ 1 ≤ r := by
    have h1 : 0 ≤ 2 * (1 + 2 * D₂ * |E| + K) + (2 * D₂ * C₂) ^ 2 := by positivity
    exact ⟨by linarith, by linarith, by linarith⟩
  have hr0 : 0 < r := by linarith
  have hB' (p : ℝ × Y) (hp : p ∈ B) := (h p hp).1.mono (le_max_left D D₁)
  have hA' (p : ℝ × Y) (hp : p ∈ A) := h p (interior_subset (hAB hp))
  have hz := (hA' p₀ hp₀).2.1.smooth
  have hl := (hA' p₀ hp₀).1.smooth_length
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have h1 := h₂ l v r z _ hr1.2.1 (fun p hp => ⟨hB' p hp, (h p hp).2.1⟩) hE hX
    (fun t y => (hD₁ t y).trans (le_max_right D D₁)) h0
  set M := ∫ p : ℝ × Y, ‖X p.1 p.2‖ ^ 2 * (r * |defect l z p.1 p.2|) ∂(volume.prod (frameVolume e))
  have hM : 0 ≤ M := integral_nonneg fun p => by positivity
  obtain ⟨a₁, a₂, -, -, hI⟩ := exists_integral_eq (he := he) hA
  have hXk (k : Fin 3) := isSmoothFunctionFamily_apply hX k
  have hi₁ := (hI (fun p => ‖X p.1 p.2‖ ^ 2 * (r * |defect l z p.1 p.2|))
    ((hX.continuous.norm.pow 2).mul (continuous_const.mul
      (hl.continuous.sub (isSmoothFunctionFamily_norm_sq hφ).continuous).abs))
    fun p hp => by simp [h0 p hp]).1
  have hi₂ := (hI (fun p => ∑ k, X p.1 p.2 k * deriv (fun s => (z s).1 p.2 k) p.1)
    (continuous_finsetSum _ fun k _ => (hXk k).continuous.mul
      (isSmoothFunctionFamily_apply ha k).deriv.continuous) fun p hp => by simp [h0 p hp]).1
  have hi₃ := (hI (fun p => X p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2)
    (continuous_finsetSum _ fun k _ => (hXk k).continuous.mul
      (isSmoothFunctionFamily_starCurvature (he := he) hdir ha k).continuous)
    fun p hp => by simp [h0 p hp]).1
  have h2 : M ≤ 2 * D₂ * (|E| + C₂ * √(1 + M)) + K := by
    set K₀ := D₂ ^ 2 * (8 * D₂ + 8 * κ + 156 * (κ * (D₂ + 1)))
    let Q (p : ℝ × Y) : ℝ := ∑ k, X p.1 p.2 k * deriv (fun s => (z s).1 p.2 k) p.1 +
      X p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2
    have hQ : Integrable (fun p => -(2 * D₂) * Q p) (volume.prod (frameVolume e)) :=
      (hi₂.add hi₃).const_mul _
    have h4 : M ≤ ∫ p in A, (-(2 * D₂) * Q p + K₀) ∂(volume.prod (frameVolume e)) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun p hp => by
        simp [h0 p hp]).symm.trans_le (setIntegral_mono_on hi₁.integrableOn
          (hQ.integrableOn.add (integrableOn_const hA.measure_lt_top.ne)) hA.measurableSet
            fun p hp => ?_)
      obtain ⟨-, hpath, hor⟩ := hA' p hp
      have hfield := hB' p (interior_subset (hAB hp))
      obtain ⟨-, -, hlD⟩ := hfield.length_bounds
      have hv := hfield.eventually_dotProduct_self.self_of_nhds
      obtain ⟨h5, h6⟩ := hsize l v r z hr1.1 (fun p hp => ⟨hB' p hp, (h p hp).2.1⟩) p hp
      have h7 : κ / r ≤ 1 := (div_le_one hr0).2 hr1.1
      have h8 : defect l z p.1 p.2 = l p.1 p.2 - ‖(z p.1).2 p.2‖ ^ 2 := rfl
      have h9 : r * (defect l z p.1 p.2 + κ / r) = r * defect l z p.1 p.2 + κ := by field_simp
      have h10 := norm_sq_eq (φ := (z p.1).2 p.2) hv (hn p.2)
      set α := alphaPart (v p.1 p.2) (direction he u p.2) ((z p.1).2 p.2)
      set β := betaPart (v p.1 p.2) (direction he u p.2) ((z p.1).2 p.2)
      change r * ‖β‖ ^ 2 ≤ _ at h6
      have h11 : r * ‖β‖ ^ 2 ≤ κ * (D₂ + 1) := h6.trans
        (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖(z p.1).2 p.2‖]) (by linarith))
      have h12 : (r * (‖α‖ * ‖β‖)) ^ 2 ≤ κ * (D₂ + 1) * (r * defect l z p.1 p.2 + κ) := by
        have h13 := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [sq_nonneg ‖β‖] :
          ‖α‖ ^ 2 ≤ D₂ + 1) h6 (by positivity) (by positivity)) hr0.le
        rw [← h9]
        exact (Eq.trans_le (by ring) h13).trans_eq (by ring)
      have h13 : |X p.1 p.2 ⬝ᵥ v p.1 p.2| ≤ 3 * ‖X p.1 p.2‖ := by
        have h14 (k : Fin 3) := mul_le_mul (norm_le_pi_norm (X p.1 p.2) k) (abs_apply_le_one hv k)
          (abs_nonneg _) (norm_nonneg _)
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
          (abs_mul _ _).trans_le (h14 k)).trans_eq (by simp))
      have h14 := mul_le_mul_of_nonneg_left (mul_dotProduct_sub_spinorVector_le hv (hn p.2)
        ((z p.1).2 p.2) (l p.1 p.2) (X p.1 p.2)) hr0.le
      have h15 := sq_mul_abs_le_of_parts (h := ‖X p.1 p.2‖) hD₂ (by linarith : 0 ≤ κ)
        (by linarith [mul_nonneg hr0.le h5] : -κ ≤ r * defect l z p.1 p.2)
        (by positivity : 0 ≤ r * ‖β‖ ^ 2) h11 (by positivity : 0 ≤ r * (‖α‖ * ‖β‖)) h12
        (norm_nonneg _) ((norm_le_derivSize (e := e) 2 X _ _).trans ((hD₁ _ _).trans
          (le_max_right D D₁))) h13 (Eq.trans_le (by rw [h8]; ring) h14) (hor.imp (fun h => h.trans
            (mul_le_mul_of_nonneg_right (le_max_left D D₁) ((mul_nonneg_iff_of_pos_left
              (by linarith)).1 ((sq_nonneg _).trans h)))) fun h => h.trans (le_max_left D D₁))
      have h16 : Q p = -(r * ∑ k, X p.1 p.2 k * (l p.1 p.2 * v p.1 p.2 k -
          spinorVector (direction he u p.2) ((z p.1).2 p.2) k)) := by
        simp only [Q]
        rw [dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hpath.deriv_form.self_of_nhds k]
        ring
      rw [abs_mul, abs_of_pos hr0] at h15
      rw [h16]
      linarith
    rw [integral_add hQ.integrableOn (integrableOn_const hA.measure_lt_top.ne), setIntegral_const,
      smul_eq_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
        simp [Q, h0 p hp], integral_const_mul, integral_add hi₂ hi₃] at h4
    have h5 := mul_le_mul_of_nonneg_left (add_le_add (neg_le_of_abs_le h1)
      (neg_le_of_abs_le (hF.trans (le_abs_self E)))) (by positivity : 0 ≤ 2 * D₂)
    linarith
  have h3 : √(1 + M) ^ 2 = 1 + M := Real.sq_sqrt (by linarith)
  linarith [sq_nonneg (2 * D₂ * C₂ - √(1 + M))]

end SeibergWitten.MovingPath
