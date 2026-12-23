/-
Corrected spliced paths as a half-line in the moduli space.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPoints
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PointMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalNear

/-!
# The half-line of points

Let paths with fixed outer ends, one for each length, carry decaying sections which solve the
equation with one line of kernel, and let their forms move at a bounded speed, and their time
components and derivatives in the weighted supremum, near each length.  Their transforms to the
temporal gauge are a continuous half-line in the moduli space.  Transforms of two nearby sums
differ from the sums by a multiple of the difference of the time components, and of their size
times the difference of the sums.

* `FarTopology.InstantonClosed.exists_temporalHalfLine`: the half-line.
* `FarTopology.InstantonClosed.exists_norm_temporal_correction_sub_le`: the corrections move
  slowly.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **The corrections by the temporal gauge move slowly.**  For time components at most `ρ` in the
weighted supremum which differ there by `E`, the transforms of two paths less the paths differ by
a multiple of `E` and of `ρ` times the difference of the paths. -/
theorem exists_norm_temporal_correction_sub_le {δ Λ : ℝ} (hδ : 0 < δ) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : OrientedFrame o) (γ γ' u u' : ℝ → M → ℍ[ℝ]) (ρ E : ℝ) (B B' : Form M),
      IsSmoothFamily γ → IsSmoothFamily γ' → IsSmoothFamily u → IsSmoothFamily u' →
      (∀ t x, (γ t x).re = 0) → (∀ t x, (γ' t x).re = 0) →
      (∀ t, u t ∈ gaugeGroup M) → (∀ t, u' t ∈ gaugeGroup M) →
      (∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) →
      (∀ t x, HasDerivAt (fun s => u' s x) (-γ' t x * u' t x) t) →
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) → (∀ x, Tendsto (fun t => u' t x) atBot (𝓝 1)) →
      (∀ a x, Tendsto (fun t => e.deriv a (u t) x) atBot (𝓝 0)) →
      (∀ a x, Tendsto (fun t => e.deriv a (u' t) x) atBot (𝓝 0)) → ρ ≤ ρ₀ →
      (∀ t x, ‖γ t x‖ ≤ ρ * Real.exp (-δ * |t|) ∧
        ∀ a, ‖e.deriv a (γ t) x‖ ≤ ρ * Real.exp (-δ * |t|) ∧
          ‖e.deriv a (γ' t) x‖ ≤ ρ * Real.exp (-δ * |t|)) →
      (∀ t x, ‖γ t x - γ' t x‖ ≤ E * Real.exp (-δ * |t|) ∧
        ∀ a, ‖e.deriv a (γ t) x - e.deriv a (γ' t) x‖ ≤ E * Real.exp (-δ * |t|)) →
      ∀ t a x, (∀ c k, |e.transition F x c k| ≤ Λ) →
        ‖gaugeTransform F (u t) B a x - B a x - (gaugeTransform F (u' t) B' a x - B' a x)‖ ≤
          C * (E * (1 + ‖B' a x‖) + ρ * ‖B a x - B' a x‖) := by
  obtain ⟨C₁, hC₁, hstab⟩ :=
    exists_norm_temporalGauge_sub_le (M := M) (o := o) (e := e) hδ hρ₀
  refine ⟨8 / δ + C₁ * (3 + 3 * |Λ|), by positivity, fun F γ γ' u u' ρ E B B' hγ hγ' hu hu' hre
    hre' hg hg' hud hud' h1 h1' hd hd' hρ hb hE t a x hΛ => ?_⟩
  have hexp : ∀ s, ρ * Real.exp (-δ * |s|) ≤ ρ₀ * Real.exp (-δ * |s|) := fun s =>
    mul_le_mul_of_nonneg_right hρ (Real.exp_pos _).le
  have hE0 : 0 ≤ E :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hE 0 x).1) (Real.exp_pos _)
  have hρ0 : 0 ≤ ρ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 0 x).1) (Real.exp_pos _)
  have hp := norm_temporalGauge_le hδ hγ hu hre hg hud a x (h1 x) (hd a x) (fun s => (hb s x).1)
    (fun s => ((hb s x).2 a).1) t
  have hst := fun (C : Form M) c => hstab γ γ' u u' (fun _ => C) (fun _ => C) E hγ hγ' hu hu' hre
    hre' hg hg' hud hud' h1 h1' hd hd' (fun k s y => ((hb s y).2 k).1.trans (hexp s))
    (fun k s y => ((hb s y).2 k).2.trans (hexp s)) (fun s y => (hE s y).1)
    (fun k s y => (hE s y).2 k) t c x
  have h2 : ∀ c, ‖gaugeTransform e (u t) B' c x - gaugeTransform e (u' t) B' c x‖ ≤
      C₁ * E * (1 + 2 * ‖B' c x‖) := fun c =>
    (hst B' c).trans_eq (by rw [sub_self, norm_zero, zero_add]; ring)
  have h0 : ∀ c, ‖gaugeTransform e (u t) 0 c x - gaugeTransform e (u' t) 0 c x‖ ≤ C₁ * E :=
    fun c => (hst 0 c).trans_eq (by simp)
  clear hst
  have hsplit : gaugeTransform F (u t) B a x - B a x -
      (gaugeTransform F (u' t) B' a x - B' a x) =
      (star (u t x - 1) * (B a x - B' a x) * u t x + (B a x - B' a x) * (u t x - 1)) +
        (gaugeTransform F (u t) B' a x - gaugeTransform F (u' t) B' a x) := by
    simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup (hg t), star_sub, star_one]
    noncomm_ring
  rw [hsplit]
  -- the difference of two transforms in the frame `F`
  have h3 : ‖gaugeTransform F (u t) B' a x - gaugeTransform F (u' t) B' a x‖ ≤
      C₁ * E * (1 + 2 * ‖B' a x‖) + (1 + 3 * |Λ|) * (C₁ * E) := by
    have key : ∀ q : M → ℍ[ℝ], gaugeTransform F q B' a x =
        gaugeTransform e q B' a x - gaugeTransform e q 0 a x +
          ∑ c, e.transition F x a c • gaugeTransform e q 0 c x := fun q => by
      simp [gaugeTransform, deriv_eq_sum_transition e F, Finset.mul_sum]
    rw [key, key, add_sub_add_comm, sub_sub_sub_comm, ← Finset.sum_sub_distrib]
    have hsum : ‖∑ c, (e.transition F x a c • gaugeTransform e (u t) 0 c x -
        e.transition F x a c • gaugeTransform e (u' t) 0 c x)‖ ≤ 3 * |Λ| * (C₁ * E) := by
      refine (norm_sum_le_of_le _ fun c _ => ?_).trans_eq
        (show ∑ _c : Fin 3, |Λ| * (C₁ * E) = _ by simp; ring)
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hΛ a c).trans (le_abs_self Λ)) (h0 c) (norm_nonneg _) (abs_nonneg Λ)
    linarith [norm_add_le (gaugeTransform e (u t) B' a x - gaugeTransform e (u' t) B' a x -
        (gaugeTransform e (u t) 0 a x - gaugeTransform e (u' t) 0 a x))
        (∑ c, (e.transition F x a c • gaugeTransform e (u t) 0 c x -
          e.transition F x a c • gaugeTransform e (u' t) 0 c x)),
      norm_sub_le (gaugeTransform e (u t) B' a x - gaugeTransform e (u' t) B' a x)
        (gaugeTransform e (u t) 0 a x - gaugeTransform e (u' t) 0 a x), h2 a, h0 a]
  have h4 : ‖star (u t x - 1) * (B a x - B' a x) * u t x +
      (B a x - B' a x) * (u t x - 1)‖ ≤ 2 * (4 * (ρ / δ)) * ‖B a x - B' a x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_star, (hg t).2 x, mul_one]
    linarith [mul_le_mul_of_nonneg_right hp.1 (norm_nonneg (B a x - B' a x))]
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ 2 * (4 * (ρ / δ)) * ‖B a x - B' a x‖ +
        (C₁ * E * (1 + 2 * ‖B' a x‖) + (1 + 3 * |Λ|) * (C₁ * E)) := add_le_add h4 h3
    _ ≤ _ := by
      have hCE := mul_nonneg hC₁ hE0
      have h5 : 0 ≤ C₁ * (ρ * ‖B a x - B' a x‖) * (3 + 3 * |Λ|) := by positivity
      have h6 : 0 ≤ 8 / δ * (E * (1 + ‖B' a x‖)) := by positivity
      have h7 : 2 * (4 * (ρ / δ)) = 8 / δ * ρ := by ring
      rw [h7]
      nlinarith [mul_nonneg (mul_nonneg hCE (norm_nonneg (B' a x))) (abs_nonneg Λ),
        mul_nonneg hCE (norm_nonneg (B' a x)), hCE, mul_nonneg hCE (abs_nonneg Λ)]

variable {e' : OrientedFrame o} [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The half-line of points.**  Paths between representatives with decaying sections that solve
the equation with one line of kernel, moving at a bounded speed near each length, give a
continuous half-line in the moduli space. -/
theorem exists_temporalHalfLine [T2Space M] (H : Homotopy P π P' π') {d : OrientationData P π}
    {d' : OrientationData P' π'} {a : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'} (ha : IsConnection (d.rep a))
    (hc : IsConnection (d'.rep c)) {δ T₁ : ℝ} (hδ : 0 < δ) (A : ℝ → ℝ → Form M)
    (v : ℝ → PairPath M) (g₀ : ℝ → M → ℍ[ℝ])
    (hA : ∀ T, T₁ ≤ T → g₀ T ∈ gaugeGroup M ∧
      IsEndPath e (d.rep a) (gaugeTransform e' (g₀ T) (d'.rep c)) (A T))
    (hv : ∀ T, T₁ ≤ T → v T ∈ sections e ∧
      ∀ t i x, deriv (fun s => A T s i x) t -
        pathField e H.frame H.baseGradient t (A T t) i x +
        (H.linearizedOperator (A T) (v T) t).2 i x -
          (pathRemainder e H.frame H.baseGradient t (A T t) (v T t)).2 i x = 0)
    (hker : ∀ T, T₁ ≤ T → ∃ k ∈ sections e, k ≠ 0 ∧
      H.linearizedOperator (fun t => A T t + (v T t).2) k +
        timeBracket (fun t => (v T t).1) k = 0 ∧
      ∀ w ∈ sections e, H.linearizedOperator (fun t => A T t + (v T t).2) w +
        timeBracket (fun t => (v T t).1) w = 0 → ∃ r : ℝ, w = r • k)
    (hloc : ∀ T₂, T₁ ≤ T₂ → ∃ L, 0 ≤ L ∧ ∀ᶠ T in 𝓝[Ici T₁] T₂, ∀ t x,
      ‖(v T t).1 x - (v T₂ t).1 x‖ ≤ L * |T - T₂| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ L * Real.exp (-δ * |t|) ∧
        ‖e.deriv i (v T t).1 x - e.deriv i (v T₂ t).1 x‖ ≤
          L * |T - T₂| * Real.exp (-δ * |t|) ∧
        ‖(A T₂ t + (v T₂ t).2) i x‖ ≤ L ∧
        ‖(A T t + (v T t).2) i x - (A T₂ t + (v T₂ t).2) i x‖ ≤ L * |T - T₂|) :
    ∃ (E : ℝ → moduliSpace H d d' a c) (u : ℝ → ℝ → M → ℍ[ℝ]), ContinuousOn E (Ici T₁) ∧
      ∀ T, T₁ ≤ T → IsSmoothFamily (fun t => (v T t).1) ∧ (∀ t x, ((v T t).1 x).re = 0) ∧
        IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
        (∀ t x, HasDerivAt (fun s => u T s x) (-(v T t).1 x * u T t x) t) ∧
        (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
        (∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0)) ∧
        ∀ t x i, (E T).1 (t, x) i =
          gaugeTransform (H.frame t) (u T t) (A T t + (v T t).2) i x := by
  choose u F hF hu hug hud hlim hform using fun (T : ℝ) (hT : T₁ ≤ T) =>
    exists_mem_moduliSpace_of_section H ha hc (hA T hT).1 (hA T hT).2.1 (hA T hT).2.2.1
      (hA T hT).2.2.2.1 (hA T hT).2.2.2.2 (hv T hT).1 (hv T hT).2 (hker T hT)
  set m : ℝ → ℝ := fun T => max T T₁
  have hm : ∀ T, T₁ ≤ m T := fun T => le_max_right T T₁
  have hmT : ∀ T, T₁ ≤ T → m T = T := fun T hT => max_eq_left hT
  set E : ℝ → moduliSpace H d d' a c := fun T => ⟨F (m T) (hm T), hF _ _⟩
  set U : ℝ → ℝ → M → ℍ[ℝ] := fun T => u (m T) (hm T)
  have hU : ∀ T, T₁ ≤ T → IsSmoothFamily (fun t => (v T t).1) ∧
      (∀ t x, ((v T t).1 x).re = 0) ∧
      IsSmoothFamily (U T) ∧ (∀ t, U T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun s => U T s x) (-(v T t).1 x * U T t x) t) ∧
      (∀ x, Tendsto (fun t => U T t x) atBot (𝓝 1)) ∧
      (∀ i x, Tendsto (fun t => e.deriv i (U T t) x) atBot (𝓝 0)) ∧
      ∀ t x i, (E T).1 (t, x) i =
        gaugeTransform (H.frame t) (U T t) (A T t + (v T t).2) i x := fun T hT => by
    obtain ⟨hsec, -⟩ := hv T hT
    have hs : IsSmoothFamily fun t => (v T t).1 := hsec.1
    have hr : ∀ t x, ((v T t).1 x).re = 0 := fun t x => (hsec.2.2.1 t x).1
    have hsame : ∀ R (hR : T₁ ≤ R), R = T → u R hR = u T hT ∧ F R hR = F T hT := by
      rintro R hR rfl
      exact ⟨rfl, rfl⟩
    obtain ⟨hUT, hET⟩ : U T = u T hT ∧ (E T).1 = F T hT := hsame _ (hm T) (hmT T hT)
    obtain ⟨δ', hδ', hvb⟩ := (isExpSmall_iff_isFamilyBounded hs hsec.2.1).1 hsec.2.2.2
    rw [hUT, hET]
    exact ⟨hs, hr, hu _ hT, hug _ hT, hud _ hT, hlim _ hT, fun i x =>
      tendsto_deriv_of_temporalGauge hs hr hδ' (fun n => (hvb n).1) (hud _ hT) (hlim _ hT) i x,
      hform _ hT⟩
  obtain ⟨Λ, -, hΛ⟩ := exists_abs_transition_le (e := e) H.smooth_frame (a₀ := 0) (b₀ := 1)
    (fun t ht => by rw [H.frame_left t ht, H.frame_left 0 le_rfl])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl])
  exact ⟨E, U, continuousOn_temporalPoints hδ H.frame hΛ E (fun T t => A T t + (v T t).2)
    (fun T t => (v T t).1) U (fun T hT => (hU T hT).2.2.2.2.2.2.2)
    (fun T hT => ⟨(hU T hT).1, (hU T hT).2.1⟩)
    (fun T hT => ⟨(hU T hT).2.2.1, (hU T hT).2.2.2.1, (hU T hT).2.2.2.2.1,
      (hU T hT).2.2.2.2.2.1, (hU T hT).2.2.2.2.2.2.1⟩) hloc, hU⟩

end FarTopology.InstantonClosed

end
