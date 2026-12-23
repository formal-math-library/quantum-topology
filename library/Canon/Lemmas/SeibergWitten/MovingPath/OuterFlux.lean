/-
The flux of the curvature of a solution, from its mass.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.FluxMass

/-!
# The flux off the zeros of the field

Off the zeros of the perturbation the equations give the curvature of a solution: it is the
derivative in the time and a term that is bounded by the mass. So the flux of the curvature through
a one-form is bounded if the mass is.

## Main result

* `SeibergWitten.MovingPath.exists_abs_integral_dotProduct_starCurvature_le`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

/-- The flux `Q` at a point, from the mass `d`. Here `b` and `t` are the sizes of the part across
the vacuum and of the mixed terms. -/
theorem abs_le_of_parts {D κ K d b t w h Q : ℝ} (hd : -κ ≤ d) (hb : 0 ≤ b) (hbK : b ≤ K)
    (ht : t ^ 2 ≤ K * (d + κ)) (hh : 0 ≤ h) (hhD : h ≤ D) (hw : |w| ≤ 3 * h)
    (hQ : |Q - (d + b) * w| ≤ 3 * h * (4 * t + b)) : |Q| ≤ D * (15 * |d| + 18 * K + 12 * κ) := by
  have hd1 := le_abs_self d
  have hd2 := neg_le_abs d
  have h1 : t ≤ K + |d| + κ := by
    have h3 := mul_nonneg (hb.trans hbK) (by linarith : 0 ≤ d + κ)
    refine (abs_le_of_sq_le_sq' (a := t) (b := K + (d + κ)) ?_ (by linarith)).2.trans (by linarith)
    linarith [sq_nonneg K, sq_nonneg (d + κ)]
  have h2 : |(d + b) * w| ≤ (|d| + K) * (3 * h) := by
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by rw [abs_of_nonneg hb]; linarith)) hw (abs_nonneg _)
      (by linarith [abs_nonneg d])
  have h3 : 3 * h * (4 * t + b) ≤ 3 * h * (4 * (K + |d| + κ) + K) := by gcongr
  have h4 : h * (15 * |d| + 18 * K + 12 * κ) ≤ D * (15 * |d| + 18 * K + 12 * κ) :=
    mul_le_mul_of_nonneg_right hhD (by linarith)
  have h5 := abs_add_le (Q - (d + b) * w) ((d + b) * w)
  rw [sub_add_cancel] at h5
  linarith

/-- The component along `h` of the right side of the equations. -/
theorem abs_dotProduct_sub_spinorVector_sub_le {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) (l : ℝ) (h : Fin 3 → ℝ) :
    |∑ k, h k * (l * v k - spinorVector n φ k) -
      (l - ‖φ‖ ^ 2 + ‖betaPart v n φ‖ ^ 2) * (h ⬝ᵥ v)| ≤
        3 * ‖h‖ * (4 * (‖alphaPart v n φ‖ * ‖betaPart v n φ‖) + ‖betaPart v n φ‖ ^ 2) := by
  have h1 := mul_dotProduct_sub_spinorVector_le hv hn φ l h
  have h2 := mul_dotProduct_sub_spinorVector_le hv hn φ l (-h)
  simp only [neg_dotProduct, norm_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

include hdir hn

/-- **The flux off the zeros of the field**, from the mass. -/
theorem exists_abs_integral_dotProduct_starCurvature_le {A B : Set (ℝ × Y)} (D E : ℝ)
    (hB : IsCompact B) (hA : IsCompact A) (hAB : A ⊆ interior B) : ∃ C, 1 ≤ C ∧
      ∀ l v r z, ∀ X : ℝ → Y → Fin 3 → ℝ, C ≤ r →
      (∀ p ∈ B, IsFieldAt e D l v p.1 p.2 ∧ IsPathAt he u l v r z p.1 p.2) →
      ∫ p in B, (∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
        r * ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2) ∂(volume.prod (frameVolume e)) ≤ E * r →
      ∫ p in A, r * |defect l z p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ E →
      IsSmoothFunctionFamily X → (∀ t y, derivSize e 2 X t y ≤ D) → (∀ p ∉ A, X p.1 p.2 = 0) →
      |∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2
        ∂(volume.prod (frameVolume e))| ≤ C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨1, le_rfl, fun l v r z X _ _ _ _ _ _ h0 => by simp [h0 _ (notMem_empty _)]⟩
  by_cases hD : 1 ≤ D
  swap
  · exact ⟨1, le_rfl, fun l v r z X _ h _ _ _ _ _ =>
      absurd (h p₀ (interior_subset (hAB hp₀))).1.length_bounds.1 hD⟩
  have := isFiniteMeasure_frameVolume he
  obtain ⟨κ, hκ, hsize⟩ := exists_sizes_inside (he := he) hdir hn D hB hA hAB
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_integral_deriv_le (he := he) hdir hn D E hB hA hAB
  set K := κ * (D + 1)
  set V := (volume.prod (frameVolume e)).real A
  refine ⟨κ + C₂ * √(1 + D ^ 2 * |E|) + C₂ + D * (15 * |E| + (18 * K + 12 * κ) * V), ?_,
    fun l v r z X hr h hE hF hX hX2 h0 => ?_⟩
  · have h1 : 0 ≤ C₂ * √(1 + D ^ 2 * |E|) + C₂ + D * (15 * |E| + (18 * K + 12 * κ) * V) := by
      positivity
    linarith
  have hr1 : κ ≤ r ∧ C₂ ≤ r := by
    have h1 : 0 ≤ C₂ * √(1 + D ^ 2 * |E|) := by positivity
    have h2 : 0 ≤ D * (15 * |E| + (18 * K + 12 * κ) * V) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hr0 : 0 < r := by linarith
  have hA' (p : ℝ × Y) (hp : p ∈ A) := h p (interior_subset (hAB hp))
  have hz := (hA' p₀ hp₀).2.smooth
  have hl := (hA' p₀ hp₀).1.smooth_length
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have hXD (t : ℝ) (y : Y) : ‖X t y‖ ≤ D := (norm_le_derivSize (e := e) 2 X t y).trans (hX2 t y)
  have hd : IntegrableOn (fun p => r * |defect l z p.1 p.2|) A (volume.prod (frameVolume e)) :=
    (continuous_const.mul (hl.continuous.sub
      (isSmoothFunctionFamily_norm_sq hφ).continuous).abs).continuousOn.integrableOn_compact hA
  have hF' := hF.trans (le_abs_self E)
  have h1 : ∫ p : ℝ × Y, ‖X p.1 p.2‖ ^ 2 * (r * |defect l z p.1 p.2|)
      ∂(volume.prod (frameVolume e)) ≤ D ^ 2 * |E| := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun p hp => by simp [h0 p hp]]
    refine (integral_mono_of_nonneg (.of_forall fun p => by positivity) (hd.const_mul (D ^ 2))
      (.of_forall fun p => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (hXD _ _) 2) (by positivity))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hF' (sq_nonneg D)
  have h2 := (h₂ l v r z X hr1.2 h hE hX hX2 h0).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith : _ ≤ 1 + D ^ 2 * |E|)) (by linarith : 0 ≤ C₂))
  have h3 (p : ℝ × Y) (hp : p ∈ A) : |∑ k, X p.1 p.2 k * deriv (fun s => (z s).1 p.2 k) p.1 +
      X p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2| ≤
        D * (15 * (r * |defect l z p.1 p.2|) + 18 * K + 12 * κ) := by
    obtain ⟨hfield, hpath⟩ := hA' p hp
    obtain ⟨-, -, hlD⟩ := hfield.length_bounds
    have hv := hfield.eventually_dotProduct_self.self_of_nhds
    obtain ⟨h5, h6⟩ := hsize l v r z hr1.1 h p hp
    have h7 : κ / r ≤ 1 := (div_le_one hr0).2 hr1.1
    have h8 : defect l z p.1 p.2 = l p.1 p.2 - ‖(z p.1).2 p.2‖ ^ 2 := rfl
    have h9 : r * (defect l z p.1 p.2 + κ / r) = r * defect l z p.1 p.2 + κ := by field_simp
    have h10 := norm_sq_eq (φ := (z p.1).2 p.2) hv (hn p.2)
    have h4 := abs_dotProduct_sub_spinorVector_sub_le hv (hn p.2) ((z p.1).2 p.2) (l p.1 p.2)
      (X p.1 p.2)
    set α := alphaPart (v p.1 p.2) (direction he u p.2) ((z p.1).2 p.2)
    set β := betaPart (v p.1 p.2) (direction he u p.2) ((z p.1).2 p.2)
    change r * ‖β‖ ^ 2 ≤ _ at h6
    have h11 : r * ‖β‖ ^ 2 ≤ K := h6.trans
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖(z p.1).2 p.2‖]) (by linarith))
    have h12 : (r * (‖α‖ * ‖β‖)) ^ 2 ≤ K * (r * defect l z p.1 p.2 + κ) := by
      have h13 := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [sq_nonneg ‖β‖] :
        ‖α‖ ^ 2 ≤ D + 1) h6 (by positivity) (by positivity)) hr0.le
      rw [← h9]
      exact (Eq.trans_le (by ring) h13).trans_eq (by ring)
    have h13 : |X p.1 p.2 ⬝ᵥ v p.1 p.2| ≤ 3 * ‖X p.1 p.2‖ := by
      have h14 (k : Fin 3) := mul_le_mul (norm_le_pi_norm (X p.1 p.2) k) (abs_apply_le_one hv k)
        (abs_nonneg _) (norm_nonneg _)
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
        (abs_mul _ _).trans_le (h14 k)).trans_eq (by simp))
    have h14 : ∑ k, X p.1 p.2 k * deriv (fun s => (z s).1 p.2 k) p.1 +
        X p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2 =
          -(r * ∑ k, X p.1 p.2 k * (l p.1 p.2 * v p.1 p.2 k -
            spinorVector (direction he u p.2) ((z p.1).2 p.2) k)) := by
      rw [dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hpath.deriv_form.self_of_nhds k]
      ring
    have h15 := mul_le_mul_of_nonneg_left h4 hr0.le
    rw [← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0] at h15
    have h16 : r * |defect l z p.1 p.2| = |r * defect l z p.1 p.2| := by
      rw [abs_mul, abs_of_pos hr0]
    rw [h14, abs_neg, h16]
    refine abs_le_of_parts (b := r * ‖β‖ ^ 2) (t := r * (‖α‖ * ‖β‖)) (h := ‖X p.1 p.2‖)
      (by linarith [mul_nonneg hr0.le h5]) (by positivity) h11 h12 (norm_nonneg _) (hXD _ _) h13
        ((congrArg _ ?_).trans_le (h15.trans_eq (by ring)))
    rw [h8]
    ring
  obtain ⟨a₁, a₂, -, -, hI⟩ := exists_integral_eq (he := he) hA
  have hXk (k : Fin 3) := isSmoothFunctionFamily_apply hX k
  have hi₁ := (hI (fun p => ∑ k, X p.1 p.2 k * deriv (fun s => (z s).1 p.2 k) p.1)
    (continuous_finsetSum _ fun k _ => (hXk k).continuous.mul
      (isSmoothFunctionFamily_apply ha k).deriv.continuous) fun p hp => by simp [h0 p hp]).1
  have hi₂ := (hI (fun p => X p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2)
    (continuous_finsetSum _ fun k _ => (hXk k).continuous.mul
      (isSmoothFunctionFamily_starCurvature (he := he) hdir ha k).continuous)
    fun p hp => by simp [h0 p hp]).1
  have hc : IntegrableOn (fun p => 15 * (r * |defect l z p.1 p.2|) + (18 * K + 12 * κ)) A
      (volume.prod (frameVolume e)) :=
    (hd.const_mul 15).add (integrableOn_const hA.measure_lt_top.ne)
  have h4 : |∫ p : ℝ × Y, (∑ k, X p.1 p.2 k * deriv (fun s => (z s).1 p.2 k) p.1 +
      X p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2) ∂(volume.prod (frameVolume e))| ≤
        D * (15 * |E| + (18 * K + 12 * κ) * V) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun p hp => by simp [h0 p hp],
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hc.const_mul D) ((ae_restrict_iff' hA.measurableSet).2
      (.of_forall fun p hp => (h3 p hp).trans_eq (by ring)))).trans ?_
    rw [integral_const_mul, integral_add (hd.const_mul 15) (integrableOn_const
      hA.measure_lt_top.ne), setIntegral_const, smul_eq_mul, integral_const_mul, mul_comm V]
    gcongr
  rw [integral_add hi₁ hi₂] at h4
  obtain ⟨h5, h6⟩ := abs_le.1 h4
  obtain ⟨h7, h8⟩ := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end SeibergWitten.MovingPath
