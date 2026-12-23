/-
Half-lines in temporal gauge have far out the gauge classes of their pieces.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPoints

/-!
# Near a path in temporal gauge

A time component which is at most `ρ` in the weighted supremum, with its derivatives along the
frame, gives a gauge to the temporal gauge which moves a path by at most a multiple of
`ρ (1 + |B|)`.  So half-lines of transforms to the temporal gauge of paths near spliced ones, with
`ρ` tending to zero, have the gauge classes of the pieces, at fixed times and uniformly on moving
half-lines of times.

* `FarTopology.InstantonClosed.exists_norm_temporal_sub_le`: the transforms are near the paths.
* `FarTopology.InstantonClosed.eventually_dist_point_temporal_le`: the classes on moving
  half-lines.
* `FarTopology.InstantonClosed.tendsto_point_temporal`: the classes at a time.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e f : OrientedFrame o}
  {δ Λ : ℝ}

/-- **The transform to the temporal gauge is near the path.**  In any frame with bounded
transition it differs by a multiple of the weighted supremum `ρ` of the time component times one
plus the path. -/
theorem exists_norm_temporal_sub_le (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (γ u : ℝ → M → ℍ[ℝ]) (ρ : ℝ), IsSmoothFamily γ → IsSmoothFamily u →
      (∀ t x, (γ t x).re = 0) → (∀ t, u t ∈ gaugeGroup M) →
      (∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) →
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) →
      (∀ a x, Tendsto (fun t => e.deriv a (u t) x) atBot (𝓝 0)) →
      (∀ t x, ‖γ t x‖ ≤ ρ * Real.exp (-δ * |t|)) →
      (∀ a t x, ‖e.deriv a (γ t) x‖ ≤ ρ * Real.exp (-δ * |t|)) →
      ∀ (F : OrientedFrame o) (B : Form M) t a x, (∀ c, |e.transition F x a c| ≤ Λ) →
        ‖gaugeTransform F (u t) B a x - B a x‖ ≤ C * ρ * (1 + ‖B a x‖) := by
  refine ⟨4 / δ * (2 + 3 * |Λ|), by positivity,
    fun γ u ρ hγ hu hre hg hud h1 hd hρ hρd F B t a x hΛ => ?_⟩
  have hρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hρ 0 x)) (Real.exp_pos _)
  have hle := fun c => norm_temporalGauge_le hδ hγ hu hre hg hud c x (h1 x) (hd c x) (hρ · x)
    (hρd c · x) t
  set p := u t x
  have hp : ‖p‖ = 1 := (hg t).2 x
  have hder : ‖F.deriv a (u t) x‖ ≤ 3 * |Λ| * (4 * (ρ / δ)) := by
    rw [deriv_eq_sum_transition e F]
    refine (norm_sum_le_of_le _ fun c _ => ?_).trans_eq
      (show ∑ _c : Fin 3, |Λ| * (4 * (ρ / δ)) = _ by simp; ring)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((hΛ c).trans (le_abs_self Λ)) (hle c).2 (norm_nonneg _) (abs_nonneg _)
  simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup (hg t)]
  have hsplit : star p * B a x * p + star p * F.deriv a (u t) x - B a x =
      star (p - 1) * B a x * p + B a x * (p - 1) + star p * F.deriv a (u t) x := by
    simp only [star_sub, star_one]
    noncomm_ring
  rw [hsplit]
  refine norm_add₃_le.trans ?_
  simp only [norm_mul, norm_star, hp, one_mul, mul_one]
  have h1' := (hle a).1
  have hB := norm_nonneg (B a x)
  calc ‖p - 1‖ * ‖B a x‖ + ‖B a x‖ * ‖p - 1‖ + ‖F.deriv a (u t) x‖
      ≤ 4 * (ρ / δ) * ‖B a x‖ + ‖B a x‖ * (4 * (ρ / δ)) + 3 * |Λ| * (4 * (ρ / δ)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1' hB)
          (mul_le_mul_of_nonneg_left h1' hB)) hder
    _ = 4 / δ * ρ * (2 * ‖B a x‖ + 3 * |Λ|) := by ring
    _ ≤ 4 / δ * ρ * ((2 + 3 * |Λ|) * (1 + ‖B a x‖)) := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg (abs_nonneg Λ) hB]) (by positivity)
    _ = _ := by ring

variable [CompactSpace M] {X : Set C(ℝ × M, Fin 3 → ℍ[ℝ])}
  {E : ℝ → X} {F : ℝ → ℝ → OrientedFrame o} {B P : ℝ → ℝ → Form M} {γ u : ℝ → ℝ → M → ℍ[ℝ]}
  {ρ τ : ℝ → ℝ} {L : ℝ → Form M} {S : Set ℝ}

/-- **The classes on moving times.**  Let the points be the transforms of paths `B T` to the
temporal gauge, with time components at most `ρ T` in the weighted supremum, let the paths be
uniformly near spliced paths `P T` and these, moved by `τ T`, near a piece `L` uniformly on a set
`S` of times where it is bounded.  Then the points have far out the classes of the piece,
uniformly on `S`. -/
theorem eventually_dist_point_temporal_le (hX : ∀ G ∈ X, ∀ t, IsConnection (pathForm G t))
    (hδ : 0 < δ) (hΛ : ∀ T t a c x, |e.transition (F T t) x a c| ≤ Λ)
    (hE : ∀ᶠ T in atTop, ∀ t x i,
      (E T).1 (t, x) i = gaugeTransform (F T t) (u T t) (B T t) i x)
    (hu : ∀ᶠ T in atTop, IsSmoothFamily (γ T) ∧ (∀ t x, (γ T t x).re = 0) ∧ IsSmoothFamily (u T) ∧
      (∀ t, u T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun r => u T r x) (-γ T t x * u T t x) t) ∧
      (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
      ∀ a x, Tendsto (fun t => e.deriv a (u T t) x) atBot (𝓝 0))
    (hγ : ∀ᶠ T in atTop, ∀ t x, ‖γ T t x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
      ∀ a, ‖e.deriv a (γ T t) x‖ ≤ ρ T * Real.exp (-δ * |t|))
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hBP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t a x, ‖B T t a x - P T t a x‖ ≤ ε)
    (hPL : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ S, ∀ a x, ‖P T (t + τ T) a x - L t a x‖ ≤ ε)
    (hLb : ∃ R, ∀ t ∈ S, ∀ a x, ‖L t a x‖ ≤ R) (hL : ∀ t, IsConnection (L t)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ t ∈ S, dist
      (GaugeSpace.point (e := f) (pathForm (E T).1 (t + τ T)) (hX _ (E T).2 _))
      (GaugeSpace.point (L t) (hL t)) ≤ ε := by
  obtain ⟨C, hC, hnear⟩ := exists_norm_temporal_sub_le (M := M) (o := o) (e := e) (Λ := Λ) hδ
  obtain ⟨R, hR⟩ := hLb
  have h0 : Tendsto (fun T => C * |ρ T| * (1 + (|R| + 2))) atTop (𝓝 0) := by
    simpa using ((hρ.abs.const_mul C).mul_const (1 + (|R| + 2)))
  filter_upwards [hE, hu, hγ, hBP (min (ε / 3) 1) (lt_min (by positivity) one_pos),
    hPL (min (ε / 3) 1) (lt_min (by positivity) one_pos),
    h0.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 3 by positivity))]
    with T hET ⟨hγs, hre, hus, hg, hud, h1, hd⟩ hγT hB hP hsmall t ht
  refine GaugeSpace.dist_point_le _ _ hε.le fun a x => ?_
  show ‖(E T).1 (t + τ T, x) a - L t a x‖ ≤ ε
  rw [hET]
  have e1 := hnear (γ T) (u T) (ρ T) hγs hus hre hg hud h1 hd (fun s y => (hγT s y).1)
    (fun c s y => (hγT s y).2 c) (F T (t + τ T)) (B T (t + τ T)) (t + τ T) a x
    fun c => hΛ T _ a c x
  have e2 := hB (t + τ T) a x
  have e3 := hP t ht a x
  have e4 : ‖B T (t + τ T) a x‖ ≤ |R| + 2 := by
    linarith [norm_le_insert' (B T (t + τ T) a x) (P T (t + τ T) a x),
      norm_le_insert' (P T (t + τ T) a x) (L t a x), hR t ht a x, le_abs_self R,
      min_le_right (ε / 3) 1]
  have e5 := e1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self (ρ T)) hC)
    (add_le_add le_rfl e4) (by positivity) (by positivity))
  calc _ ≤ ‖gaugeTransform (F T (t + τ T)) (u T (t + τ T)) (B T (t + τ T)) a x -
          B T (t + τ T) a x‖ + ‖B T (t + τ T) a x - P T (t + τ T) a x‖ +
          ‖P T (t + τ T) a x - L t a x‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ (B T (t + τ T) a x) _).trans
          ((add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)).trans_eq
            (add_assoc _ _ _).symm)
    _ ≤ ε := by linarith [min_le_left (ε / 3) 1]

/-- **The classes at a time.**  At a fixed time the points tend to the class of the piece. -/
theorem tendsto_point_temporal (hX : ∀ G ∈ X, ∀ t, IsConnection (pathForm G t))
    (hδ : 0 < δ) (hΛ : ∀ T t a c x, |e.transition (F T t) x a c| ≤ Λ)
    (hE : ∀ᶠ T in atTop, ∀ t x i,
      (E T).1 (t, x) i = gaugeTransform (F T t) (u T t) (B T t) i x)
    (hu : ∀ᶠ T in atTop, IsSmoothFamily (γ T) ∧ (∀ t x, (γ T t x).re = 0) ∧ IsSmoothFamily (u T) ∧
      (∀ t, u T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun r => u T r x) (-γ T t x * u T t x) t) ∧
      (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
      ∀ a x, Tendsto (fun t => e.deriv a (u T t) x) atBot (𝓝 0))
    (hγ : ∀ᶠ T in atTop, ∀ t x, ‖γ T t x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
      ∀ a, ‖e.deriv a (γ T t) x‖ ≤ ρ T * Real.exp (-δ * |t|))
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hBP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t a x, ‖B T t a x - P T t a x‖ ≤ ε)
    {t : ℝ} (hPL : ∀ ε > 0, ∀ᶠ T in atTop, ∀ a x, ‖P T t a x - L t a x‖ ≤ ε)
    (hL : ∀ t, IsConnection (L t)) :
    Tendsto (fun T => GaugeSpace.point (e := f) (pathForm (E T).1 t) (hX _ (E T).2 t)) atTop
      (𝓝 (GaugeSpace.point (L t) (hL t))) := by
  obtain ⟨R, -, hR⟩ := (hL t).exists_norm_le
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_dist_point_temporal_le (f := f) (S := {t}) (τ := fun _ => 0) hX hδ hΛ
    hE hu hγ hρ hBP
    (fun η hη => (hPL η hη).mono fun T h s hs => by simpa [mem_singleton_iff.1 hs] using h)
    ⟨R, fun s hs => by simpa [mem_singleton_iff.1 hs] using hR⟩ hL (half_pos hε)] with T h
  have h' := h t rfl
  simp only [add_zero] at h'
  exact h'.trans_lt (half_lt_self hε)

end FarTopology.InstantonClosed

end
