/-
Exponential decay of the velocity in a gauge of the time zero.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.DecayLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeJets

/-!
# Decay in the gauge of the time zero

Let the velocity of a path of connections decay exponentially and all its derivatives be bounded
near each time in some gauge.  Then in a gauge which bounds all derivatives at the time zero all
derivatives of the velocities decay at one rate, with constants that do not depend on the path.
Paths converging to a path with such decay converge in weighted norms, also after one gauge
transformation.

## Main results

* `FarTopology.InstantonClosed.exists_gauge_decay_of_windows`: decay in one gauge.
* `FarTopology.InstantonClosed.exists_weighted_close_gaugeTransform`: weighted closeness.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Decay in the gauge of the time zero.**  Paths whose velocity decays at the rate `r` and
whose derivatives are bounded near each time in some gauge have, in a gauge bounding all
derivatives at the time zero, all derivatives of their velocities decaying at the rate `r / 12`. -/
theorem exists_gauge_decay_of_windows (e : OrientedFrame o) (B : ℕ → List (Fin 3) → ℝ) {V r : ℝ}
    (hV : 0 ≤ V) (hr : 0 < r) :
    ∃ C : ℕ → List (Fin 3) → ℝ, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      (∀ t i x, ‖formVelocity A t i x‖ ≤ V * Real.exp (-r * |t|)) →
      (∀ t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ j w i x, ‖e.iteratedDeriv w
        (formVelocity^[j] (fun q => gaugeTransform e h (A q)) s i) x‖ ≤ B j w) →
      ∃ g ∈ gaugeGroup M,
        (∀ w i x, ‖e.iteratedDeriv w (gaugeTransform e g (A 0) i) x‖ ≤ B 0 w) ∧
        ∀ j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun q => gaugeTransform e g (A q)) t i) x‖ ≤
            C j w * Real.exp (-(r / 12) * |t|) := by
  set δ : ℝ := r / 12 with hδdef
  have hδ : 0 < δ := by positivity
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  set Q : ℝ := V * Real.exp r with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set H := 3 * Q * Q * (Manifold.frameVolume e.toFun).real univ
  have hexp1 : ∀ s : ℝ, Real.exp (-r * |s|) ≤ Real.exp (-δ * |s|) := fun s =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg s))
  have hstep : ∀ (n : ℕ) (R : ℝ) (j : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ → Form M, IsSmoothPath A →
      (∀ t, IsConnection (A t)) → (∀ t i x, ‖formVelocity A t i x‖ ≤ V * Real.exp (-r * |t|)) →
      ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M, ∀ t,
        (∀ v : List (Fin 3), v.length ≤ n → ∀ i x,
          ‖e.iteratedDeriv v (gaugeTransform e g (A t) i) x‖ ≤ R) →
        (∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
          (formVelocity^[k] (fun q => gaugeTransform e h (A q)) s i) x‖ ≤ B k u) →
        ∀ w : List (Fin 3), w.length ≤ n + 1 → ∀ i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun q => gaugeTransform e g (A q)) t i) x‖ ≤
            C * Real.exp (-δ * |t|) := by
    intro n R j
    obtain ⟨C, hC, hC'⟩ := exists_norm_iteratedDeriv_velocity_gauge_le e B n R (H := H) (K := 1)
      (by positivity) zero_le_one j
    refine ⟨C, hC, fun A hA hA' hv g hg h hh t hR hb => hC' A hA hA' g hg h hh t _ (Real.exp_pos _)
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg t)))
      hR hb fun s hs => ?_⟩
    have hs' : ∀ i x, ‖formVelocity A s i x‖ ≤ Q * Real.exp (-r * |t|) := fun i x => by
      rw [hQ, mul_assoc, ← Real.exp_add]
      refine (hv s i x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hV)
      have h1 : |t| - |s| ≤ 1 := (abs_sub_abs_le_abs_sub t s).trans
        (abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      nlinarith
    refine ((le_abs_self _).trans (abs_l2Inner_le (by positivity) hs' hs')).trans_eq ?_
    have he : Real.exp (-δ * |t|) ^ 24 = Real.exp (-r * |t|) * Real.exp (-r * |t|) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, hδdef]
      congr 1
      ring
    rw [he]
    ring
  -- the connections are bounded in the gauge of the time zero
  have hbound : ∀ n : ℕ, ∃ R : ℝ, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      (∀ t i x, ‖formVelocity A t i x‖ ≤ V * Real.exp (-r * |t|)) →
      (∀ t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ j w i x, ‖e.iteratedDeriv w
        (formVelocity^[j] (fun q => gaugeTransform e h (A q)) s i) x‖ ≤ B j w) →
      ∀ g ∈ gaugeGroup M, (∀ v i x, ‖e.iteratedDeriv v (gaugeTransform e g (A 0) i) x‖ ≤ B 0 v) →
        ∀ t, ∀ v : List (Fin 3), v.length ≤ n → ∀ i x,
          ‖e.iteratedDeriv v (gaugeTransform e g (A t) i) x‖ ≤ R := by
    -- a bound of the velocity bounds the connection
    have hmove : ∀ A : ℝ → Form M, IsSmoothPath A → ∀ g ∈ gaugeGroup M, ∀ C : ℝ, 0 ≤ C →
        ∀ v i x, (∀ s i x, ‖e.iteratedDeriv v
          (formVelocity (fun q => gaugeTransform e g (A q)) s i) x‖ ≤
            C * Real.exp (-δ * |s|)) →
        ‖e.iteratedDeriv v (gaugeTransform e g (A 0) i) x‖ ≤ B 0 v → ∀ t,
          ‖e.iteratedDeriv v (gaugeTransform e g (A t) i) x‖ ≤ C / δ + |B 0 v| := by
      intro A hA g hg C hC v i x hd h0 t
      have hs := (isSmoothPath_gaugeTransform (e := e) hA hg).1
      have hvar := norm_iteratedDeriv_sub_le_of_velocity (j := 0) hs hδ hC ordConnected_univ
        (fun s _ => hd s) i x le_rfl
      refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ (h0.trans (le_abs_self _)))
      rcases le_total 0 t with ht | ht
      · simpa using hvar.1 trivial t trivial ht
      · simpa using hvar.2 trivial t trivial (by simpa using ht)
    intro n
    induction n with
    | zero =>
      refine ⟨V / δ + |B 0 []|, fun A hA _ hv _ g hg h0 t v hvn i x => ?_⟩
      obtain rfl : v = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hvn)
      refine hmove A hA g hg V hV [] i x (fun s i x => ?_) (h0 [] i x) t
      show ‖formVelocity (fun q => gaugeTransform e g (A q)) s i x‖ ≤ _
      rw [(isSmoothPath_gaugeTransform hA hg).2, norm_star_mul_mul hg]
      exact (hv s i x).trans (mul_le_mul_of_nonneg_left (hexp1 s) hV)
    | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      obtain ⟨C, hC, hC'⟩ := hstep n R 0
      refine ⟨C / δ + ∑ v ∈ (List.finite_length_le (Fin 3) (n + 1)).toFinset, |B 0 v|,
        fun A hA hA' hv hwin g hg h0 t v hvn i x => (hmove A hA g hg C hC v i x (fun s i x => ?_)
          (h0 v i x) t).trans (add_le_add le_rfl (Finset.single_le_sum (f := fun v => |B 0 v|)
            (fun v _ => abs_nonneg _)
            ((List.finite_length_le (Fin 3) (n + 1)).mem_toFinset.2 hvn)))⟩
      obtain ⟨h, hh, hb⟩ := hwin s
      exact hC' A hA hA' hv g hg h hh s (hR A hA hA' hv hwin g hg h0 s) hb v hvn i x
  choose R hR using hbound
  choose C hC hC' using hstep
  refine ⟨fun j w => C w.length (R w.length) j, fun A hA hA' hv hwin => ?_⟩
  obtain ⟨g, hg, hb⟩ := hwin 0
  have h0 := hb 0 ⟨le_rfl, zero_le_one.trans_eq (zero_add 1).symm⟩ 0
  refine ⟨g, hg, h0, fun j w t => ?_⟩
  obtain ⟨h, hh, hb'⟩ := hwin t
  exact hC' w.length _ j A hA hA' hv g hg h hh t
    (hR w.length A hA hA' hv hwin g hg h0 t) hb' w (Nat.le_succ _)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- **Weighted closeness after a gauge transformation.**  Paths converging with all derivatives
uniformly, with differences of the velocities decaying at the rate `δ`, are after a fixed gauge
transformation eventually close with all derivatives up to any order, those of the velocities with
the weight of rate `δ / 2`. -/
theorem exists_weighted_close_gaugeTransform {e : OrientedFrame o} {A : ℕ → ℝ → Form M}
    {L : ℝ → Form M} {h : M → ℍ[ℝ]} (hh : h ∈ gaugeGroup M) (hA : ∀ n, IsSmoothPath (A n))
    (hA' : ∀ n t, IsConnection (A n t)) (hL : IsSmoothPath L) (hL' : ∀ t, IsConnection (L t))
    {δ : ℝ} {C : ℕ → List (Fin 3) → ℝ}
    (hunif : ∀ j w, ∀ η > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w
      (formVelocity^[j] (A n) t i) x - e.iteratedDeriv w (formVelocity^[j] L t i) x‖ ≤ η)
    (hdec : ∀ j w n t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x -
      e.iteratedDeriv w (formVelocity^[j + 1] L t i) x‖ ≤ C j w * Real.exp (-δ * |t|))
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t a x, ∀ w : List (Fin 3), w.length ≤ m →
      (∀ j ≤ m, Real.exp (δ / 2 * |t|) * ‖e.iteratedDeriv w
        (formVelocity^[j + 1] (fun r => gaugeTransform e h (A n r)) t a) x -
          e.iteratedDeriv w (formVelocity^[j + 1] (fun r => gaugeTransform e h (L r)) t a) x‖ ≤
            ε) ∧
      ‖e.iteratedDeriv w (gaugeTransform e h (A n t) a) x -
        e.iteratedDeriv w (gaugeTransform e h (L t) a) x‖ ≤ ε := by
  obtain ⟨U, hU, hconj⟩ := exists_norm_iteratedDeriv_mul_le e m _ h (star_mem_gaugeGroup hh).1 hh.1
  set W := (List.finite_length_le (Fin 3) m).toFinset
  set S := ∑ p ∈ Finset.range (m + 1) ×ˢ W, |C p.1 p.2|
  set ε' := ε / (U + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  set η := min ε' (ε' ^ 2 / (S + 1))
  have hη0 : 0 < η := lt_min hε'0 (by positivity)
  filter_upwards [(Finset.range (m + 2) ×ˢ W).eventually_all.2
    fun p _ => hunif p.1 p.2 η hη0] with n hn t a x w hw
  have hs : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (formVelocity^[j] (A n) t a) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (formVelocity^[j] L t a) := fun j =>
    ⟨contMDiff_slice (isSmoothPath_formVelocity_iterate (hA n) j a) t,
      contMDiff_slice (isSmoothPath_formVelocity_iterate hL j a) t⟩
  have hmain : ∀ (j : ℕ) (F G : M → ℍ[ℝ]) (R : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ F →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G → 0 ≤ R →
      (F - G = fun y => star (h y) * (formVelocity^[j] (A n) t a - formVelocity^[j] L t a) y *
        h y) →
      (∀ w : List (Fin 3), w.length ≤ m → ∀ x, ‖e.iteratedDeriv w (formVelocity^[j] (A n) t a) x -
        e.iteratedDeriv w (formVelocity^[j] L t a) x‖ ≤ R) →
      ‖e.iteratedDeriv w F x - e.iteratedDeriv w G x‖ ≤ U * R := fun j F G R hF hG hR he hb => by
    rw [← iteratedDeriv_sub_apply e w hF hG, he]
    exact hconj _ R ((hs j).1.sub (hs j).2) hR (fun v hv y => (congrArg (‖·‖)
      (iteratedDeriv_sub_apply e v (hs j).1 (hs j).2 y)).trans_le (hb v hv y)) w hw x
  have hd : ∀ j ≤ m + 1, ∀ w : List (Fin 3), w.length ≤ m → ∀ x, ‖e.iteratedDeriv w
      (formVelocity^[j] (A n) t a) x - e.iteratedDeriv w (formVelocity^[j] L t a) x‖ ≤ η :=
    fun j hj w hw x => hn (j, w) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      (List.finite_length_le (Fin 3) m).mem_toFinset.2 hw⟩) t a x
  have hU1 : U * ε' ≤ ε := by
    rw [hε', mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
  refine ⟨fun j hj => ?_, ?_⟩
  · have hexp : 0 < Real.exp (δ / 2 * |t|) := Real.exp_pos _
    rw [mul_comm, ← le_div_iff₀ hexp, formVelocity_iterate_gaugeTransform (hA n) hh,
      formVelocity_iterate_gaugeTransform hL hh]
    have hsl := fun {f : M → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) =>
      contMDiff_mul_quaternion (contMDiff_mul_quaternion (star_mem_gaugeGroup hh).1 hf) hh.1
    refine (hmain (j + 1) _ _ (ε' / Real.exp (δ / 2 * |t|)) (hsl (hs _).1) (hsl (hs _).2)
      (by positivity) (funext fun y => by simp [mul_sub, sub_mul])
      fun w hw x => ?_).trans ?_
    · rw [le_div_iff₀ hexp]
      set d := ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t a) x -
        e.iteratedDeriv w (formVelocity^[j + 1] L t a) x‖
      have hS : C j w ≤ S := (le_abs_self _).trans (Finset.single_le_sum
        (f := fun p : ℕ × List (Fin 3) => |C p.1 p.2|) (fun p _ => abs_nonneg _)
        (Finset.mem_product.2 (show (j, w).1 ∈ Finset.range (m + 1) ∧ (j, w).2 ∈ W from
          ⟨Finset.mem_range.2 (by omega),
            (List.finite_length_le (Fin 3) m).mem_toFinset.2 hw⟩)))
      have h2 : d * Real.exp (δ / 2 * |t|) ^ 2 ≤ S + 1 := by
        refine (mul_le_mul_of_nonneg_right (hdec j w n t a x) (sq_nonneg _)).trans ?_
        rw [mul_assoc, sq, ← Real.exp_add, ← Real.exp_add,
          show -δ * |t| + (δ / 2 * |t| + δ / 2 * |t|) = 0 by ring, Real.exp_zero, mul_one]
        linarith
      refine (pow_le_pow_iff_left₀ (mul_nonneg (norm_nonneg _) hexp.le) hε'0.le two_ne_zero).1 ?_
      calc (d * Real.exp (δ / 2 * |t|)) ^ 2 = d * (d * Real.exp (δ / 2 * |t|) ^ 2) := by ring
        _ ≤ ε' ^ 2 / (S + 1) * (S + 1) := mul_le_mul
          ((hd (j + 1) (by omega) w hw x).trans (min_le_right _ _)) h2
          (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (by positivity)
        _ = ε' ^ 2 := div_mul_cancel₀ _ (by positivity)
    · rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hU1 hexp.le
  · refine (hmain 0 _ _ η (isConnection_gaugeTransform e hh (hA' n t) a).1
      (isConnection_gaugeTransform e hh (hL' t) a).1 hη0.le
      (funext fun y => by simp [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hh, mul_sub, sub_mul])
      fun w hw x => hd 0 (Nat.zero_le _) w hw x).trans
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) hU).trans hU1)

end FarTopology.InstantonClosed

end
