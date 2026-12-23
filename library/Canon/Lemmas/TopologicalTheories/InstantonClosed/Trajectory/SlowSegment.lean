/-
The velocity decays into segments on which it is small.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.Breaking
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformEndDecay
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VanishingField

/-!
# Decay into slow segments

Let the critical points be finitely many up to gauge and each have a gap.  A solution of the flow
equation with bounds in local gauges whose velocity is small enough on a segment is near one
critical point there, up to a gauge transformation constant in time, so the supremum of the
velocity decays exponentially into the segment from both ends.  Nothing here depends on the
segment, on the solution or on the class of the critical point.

## Main results

* `FarTopology.InstantonClosed.exists_velocity_decay_of_slow`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

/-- **The velocity decays into slow segments.** -/
theorem exists_velocity_decay_of_slow [Finite (CriticalClass P π)]
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ * ∫ x,
        pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    (B : ℕ → List (Fin 3) → ℝ) :
    ∃ δ > 0, ∃ ε > 0, ∃ K : ℝ, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ u v, (∀ t ∈ Icc u v, formVelocity A t = vectorField P π (A t)) →
        (∀ t ∈ Icc u v, ∃ h ∈ gaugeGroup M, ∀ k w i x, ‖e.iteratedDeriv w
          (formVelocity^[k] (fun r => gaugeTransform e h (A r)) t i) x‖ ≤ B k w) →
        (∀ t ∈ Icc u v, ∀ i x, ‖formVelocity A t i x‖ ≤ ε) →
        ∀ t ∈ Icc u v, ∀ i x,
          ‖formVelocity A t i x‖ ≤ K * Real.exp (-δ * min (t - u) (v - t)) := by
  have := (finite_criticalPoints (P := P) (π := π)).to_subtype
  -- one representative and one gap for each point
  have hrep : ∀ g : criticalPoints P π, ∃ γ, ∃ hγ : γ ∈ criticalSet P π,
      GaugeSpace.point (e := e) γ hγ.1 = g := fun g => by
    obtain ⟨⟨γ, hγ⟩, h⟩ := g.2
    exact ⟨γ, hγ, h⟩
  choose γ hγ hγg using hrep
  choose C₀ hC₀ hgap using fun g => hgap (γ g) (hγ g)
  choose R hR r hr hdec using fun g => exists_decay_near (P := P) (hγ g).1 (hC₀ g) (hgap g)
  obtain ⟨L, hL⟩ := exists_velocity_le_of_gauge (e := e) B
  obtain ⟨K₁, hK₁, hK₁'⟩ := exists_norm_pow_twelve_le e L
  choose ε₁ hε₁ hstay using fun g =>
    exists_radius_stays_near (P := P) (hγ g).1 (hC₀ g) (hgap g) K₁ (hR g)
  -- a slow connection is near one of them
  obtain ⟨ε₂, hε₂, hnear⟩ : ∃ ε > 0, ∀ X : Form M, IsConnection X → (∃ h ∈ gaugeGroup M,
      ∀ w i x, ‖e.iteratedDeriv w (gaugeTransform e h X i) x‖ ≤ B 0 w) →
      (∀ i x, ‖vectorField P π X i x‖ ≤ ε) →
        ∃ g, ∃ k ∈ gaugeGroup M, ∀ i x, ‖gaugeTransform e k X i x - γ g i x‖ ≤ ε₁ g := by
    by_contra! hne
    choose X hX hjet hv hfar using fun n : ℕ => hne _ (Nat.one_div_pos_of_nat (n := n))
    obtain ⟨g, hg, γ', hγ', hclose⟩ := exists_gauge_near_critical (P := P) (π := π) hX hjet
      fun ε hε => ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (eventually_le_nhds hε)).mono fun n hn i x => (hv n i x).trans hn
    set c : criticalPoints P π := ⟨GaugeSpace.point γ' hγ'.1, ⟨γ', hγ'⟩, rfl⟩
    obtain ⟨h, hh, hhγ⟩ := exists_gauge_of_point_eq hγ'.1 (hγ c).1 (hγg c).symm
    obtain ⟨n, hn⟩ := (hclose (ε₁ c) (hε₁ c)).exists
    obtain ⟨i, x, hix⟩ := hfar n c _ (mul_mem_gaugeGroup (hg n) hh)
    refine (lt_self_iff_false (ε₁ c)).1 (hix.trans_le ?_)
    rw [gaugeTransform_mul e (hg n) hh, ← hhγ]
    refine le_of_eq_of_le ?_ (hn i x)
    rw [← norm_star_mul_mul hh x (gaugeTransform e (g n) (X n) i x - γ' i x)]
    simp [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hh, mul_sub, sub_mul]
  obtain ⟨δ, hδr, hδ : 0 < δ⟩ := (((eventually_all (ι := criticalPoints P π)).2 fun g =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (show 0 < r g / 12 by
      linarith [hr g]))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨ε, ⟨hεg, hε2⟩, hε : 0 < ε⟩ := ((((eventually_all (ι := criticalPoints P π)).2 fun g =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hε₁ g))).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hε₂))).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨V, hV, hV'⟩ := exists_l2Inner_le_sq (M := M) e
  set K := max 1 (K₁ * (2 * (V * ε ^ 2)))
  refine ⟨δ, hδ, ε, hε, K, fun A hA hA' u v hflow hwin hslow t ht i x => ?_⟩
  have hsup : ∀ s ∈ Icc u v, ∀ i x, ‖formVelocity A s i x‖ ^ 12 ≤
      K₁ * l2Inner e (formVelocity A s) (formVelocity A s) := fun s hs => by
    obtain ⟨h, hh, hb⟩ := hwin s hs
    obtain ⟨h1, -, h3⟩ := hL A hA h hh s hb
    exact hK₁' (A s) _ (hA' s) (isConnection_formVelocity hA hA' s) h1 h3
  obtain ⟨h, hh, hb⟩ := hwin t ht
  obtain ⟨g, k, hk, hkX⟩ := hnear (A t) (hA' t) ⟨h, hh, hb 0⟩
    (fun i x => (hflow t ht) ▸ (hslow t ht i x).trans hε2)
  -- the path in the gauge in which it is near
  set A₁ := fun s => gaugeTransform e k (A s)
  have hA₁ := isSmoothPath_gaugeTransform (e := e) hA hk
  have hnorm : ∀ s i x, ‖formVelocity A₁ s i x‖ = ‖formVelocity A s i x‖ := fun s i x => by
    rw [hA₁.2, norm_star_mul_mul hk]
  have hflow₁ := fun s hs => formVelocity_gaugeTransform (P := P) (π := π) hA hA' hk (hflow s hs)
  -- it is slow with a small square mean, and small at the chosen time
  have hall := hstay g A₁ hA₁.1 (fun s => isConnection_gaugeTransform e hk (hA' s)) u v
    (fun s hs => (hflow₁ s hs).1) (fun s hs i x => by
      rw [hnorm, (hflow₁ s hs).2]
      exact hsup s hs i x)
    (fun s hs i x => by
      rw [hnorm]
      exact (hslow s hs i x).trans (hεg g))
    t ht hkX
  have h2 := hdec g A₁ hA₁.1 (fun s => isConnection_gaugeTransform e hk (hA' s)) u v
    (fun s hs => (hflow₁ s (Ioo_subset_Icc_self hs)).1) hall t ht
  have huv : u ≤ v := ht.1.trans ht.2
  rw [(hflow₁ t ht).2, (hflow₁ u (left_mem_Icc.2 huv)).2, (hflow₁ v (right_mem_Icc.2 huv)).2] at h2
  have hexp : ∀ m, min (t - u) (v - t) ≤ m → Real.exp (-r g * m) ≤
      Real.exp (-δ * min (t - u) (v - t)) ^ 12 := fun m hm => by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h0 : 0 ≤ min (t - u) (v - t) := le_min (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)
    push_cast
    nlinarith [hδr g, mul_le_mul_of_nonneg_left hm (hr g).le]
  have hlt : ∀ s ∈ Icc u v, l2Inner e (formVelocity A s) (formVelocity A s) ≤ V * ε ^ 2 :=
    fun s hs => hV' _ ε hε.le (hslow s hs)
  refine le_of_pow_le_pow_left₀ (n := 12) (by norm_num) (by positivity) ((hsup t ht i x).trans ?_)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (h2.trans (add_le_add
    (mul_le_mul (hlt u (left_mem_Icc.2 huv)) (hexp _ (min_le_left _ _)) (Real.exp_pos _).le
      (by positivity))
    (mul_le_mul (hlt v (right_mem_Icc.2 huv)) (hexp _ (min_le_right _ _)) (Real.exp_pos _).le
      (by positivity)))) hK₁).trans ?_
  calc _ = K₁ * (2 * (V * ε ^ 2)) * Real.exp (-δ * min (t - u) (v - t)) ^ 12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by norm_num))) (by positivity)

end FarTopology.InstantonClosed

end
