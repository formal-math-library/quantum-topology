/-
Reducible trajectories that are regular inside the boundary of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Dimension

/-!
# Regular reducible trajectories

Along a reducible trajectory the equation for the normal component of a variation can be solved for
every right hand side with compact support in time, if the trajectory leaves from a boundary
unstable class or ends in a boundary stable one.  So such a trajectory is regular if it is regular
inside the boundary of the blow-up.

## Main results

* `MonopoleFloer.exists_radial_eq`: solutions of the normal equation.
* `MonopoleFloer.isRegularAt_of_isRegularWithin`: regular reducible trajectories.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace MonopoleFloer

/-- **Decaying solutions of the radial equation** for right hand sides with compact support. -/
theorem exists_radial_eq {Λ ρ : ℝ → ℝ} (hΛ : ContDiff ℝ ∞ Λ) (hρ : ContDiff ℝ ∞ ρ) {R : ℝ}
    (hR : ∀ t, R ≤ |t| → ρ t = 0) (hl : (∃ L, L < 0 ∧ Tendsto Λ atBot (𝓝 L)) ∨
      ∃ L, 0 < L ∧ Tendsto Λ atTop (𝓝 L)) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ t, deriv r t + Λ t * r t = ρ t) ∧
      Tendsto r atBot (𝓝 0) ∧ Tendsto r atTop (𝓝 0) := by
  set E := radialSolution Λ with hE
  have hE0 (t : ℝ) : E t ≠ 0 := (Real.exp_pos _).ne'
  have hEs : ContDiff ℝ ∞ E := contDiff_radialSolution hΛ
  set f : ℝ → ℝ := fun t => ρ t / E t with hf
  have hfs : ContDiff ℝ ∞ f := hρ.div hEs hE0
  have hd (c t : ℝ) : HasDerivAt (fun t => ∫ s in c..t, f s) (f t) t :=
    (hfs.continuous.integral_hasStrictDerivAt c t).hasDerivAt
  have hX (c : ℝ) : ContDiff ℝ ∞ fun t => ∫ s in c..t, f s :=
    contDiff_infty_iff_deriv.2 ⟨fun t => (hd c t).differentiableAt, by
      rwa [funext fun t => (hd c t).deriv]⟩
  have h0 {c t : ℝ} (h : ∀ s ∈ uIcc c t, R ≤ |s|) : ∫ s in c..t, f s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => by simp [hf, hR s (h s hs)],
      intervalIntegral.integral_zero]
  have hlim {l : Filter ℝ} {c d : ℝ} (h1 : ∀ᶠ t in l, ∀ s ∈ uIcc d t, R ≤ |s|)
      (h2 : ∫ s in c..d, f s = 0 ∨ Tendsto E l (𝓝 0)) :
      Tendsto (fun t => E t * ∫ s in c..t, f s) l (𝓝 0) := by
    have h3 : Tendsto (fun t => E t * ∫ s in c..d, f s) l (𝓝 0) := by
      rcases h2 with h2 | h2
      · simp only [h2, mul_zero, tendsto_const_nhds]
      · simpa using h2.mul_const (∫ s in c..d, f s)
    refine h3.congr' ?_
    filter_upwards [h1] with t ht
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfs.continuous.intervalIntegrable c d) (hfs.continuous.intervalIntegrable d t), h0 ht,
      add_zero]
  have key {c : ℝ} (h1 : ∫ s in c..(-|R|), f s = 0 ∨ Tendsto E atBot (𝓝 0))
      (h2 : ∫ s in c..|R|, f s = 0 ∨ Tendsto E atTop (𝓝 0)) :
      ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ t, deriv r t + Λ t * r t = ρ t) ∧
        Tendsto r atBot (𝓝 0) ∧ Tendsto r atTop (𝓝 0) := by
    refine ⟨fun t => E t * ∫ s in c..t, f s, hEs.mul (hX c), fun t => ?_, hlim ?_ h1, hlim ?_ h2⟩
    · refine (congrArg (· + _) ((hasDerivAt_radialSolution hΛ.continuous t).mul
        (hd c t)).deriv).trans ?_
      simp only [← hE, hf, mul_div_cancel₀ _ (hE0 t)]
      ring
    · filter_upwards [eventually_le_atBot (-|R|)] with t ht s hs
      rw [uIcc_of_ge ht] at hs
      exact (le_abs_self R).trans ((le_neg_of_le_neg hs.2).trans (neg_le_abs s))
    · filter_upwards [eventually_ge_atTop |R|] with t ht s hs
      rw [uIcc_of_le ht] at hs
      exact (le_abs_self R).trans (hs.1.trans (le_abs_self s))
  rcases hl with ⟨L, hL, hl⟩ | ⟨L, hL, hl⟩
  · exact key (c := |R|) (.inr (tendsto_radialSolution_atBot hΛ.continuous hl hL))
      (.inl intervalIntegral.integral_same)
  · exact key (c := -|R|) (.inl intervalIntegral.integral_same)
      (.inr (tendsto_radialSolution_atTop hΛ.continuous hl hL))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {γ : ℝ → BlownUp Y}

/-- **Regularity inside the boundary** gives regularity, if the rates allow it. -/
theorem IsSplitAlong.isRegularWithin_univ (h : IsSplitAlong he u q γ)
    (hb : IsRegularWithin he u q boundaryVariations γ)
    (hl : (∃ L, L < 0 ∧ Tendsto (fun t => rate he u q (γ t)) atBot (𝓝 L)) ∨
      ∃ L, 0 < L ∧ Tendsto (fun t => rate he u q (γ t)) atTop (𝓝 L)) :
    IsRegularWithin he u q univ γ := by
  rintro w - hw ⟨R, hR⟩
  obtain ⟨v, hv0, hv, hvw⟩ := hb (boundaryPart w) (fun _ => rfl) ⟨⟨hw.1.1, contDiff_const⟩, hw.2⟩
    ⟨R, fun t ht => by simp [boundaryPart, hR t ht]⟩
  obtain ⟨r, hr, hr', h0, h1⟩ := exists_radial_eq h.contDiff_rate hw.1.2 (R := R)
    (fun t ht => by simp [hR t ht]) hl
  have h2 : boundaryPart (fun t => ((v t).1, r t, (v t).2.2)) = v := funext fun t =>
    Prod.ext rfl (Prod.ext (hv0 t).symm rfl)
  refine ⟨fun t => ((v t).1, r t, (v t).2.2), mem_univ _, isDecaying_iff.2
    ⟨h2.symm ▸ hv, hr, h0, h1⟩, funext fun t => ?_⟩
  refine (h.linearisedFlow_eq (v := fun t => ((v t).1, r t, (v t).2.2)) hv.1.2 t).trans ?_
  rw [h2, hvw, hr']
  exact Prod.ext (add_zero _) (Prod.ext (zero_add _) (add_zero _))

/-- **Reducible trajectories that are regular inside the boundary** are regular. -/
theorem isRegularAt_of_isRegularWithin [T2Space Y] [CompactSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {a b : CriticalClass he u q} (hγ : IsTrajectory he u q a b γ) (h0 : ∀ t, (γ t).radius = 0)
    (ha : a ∈ stableClasses he u q ∨ a ∈ unstableClasses he u q)
    (hb : b ∈ stableClasses he u q ∨ b ∈ unstableClasses he u q)
    (h : IsRegularWithin he u q boundaryVariations γ) : IsRegularAt he u q a b γ := by
  refine ⟨fun _ => h, fun hab =>
    (isSplitAlong_of_isTame hu hu0 hq hγ.1 h0).isRegularWithin_univ h ?_⟩
  rcases ha with ha | ha
  · exact .inr ((exists_tendsto_rate hu hu0 hq hγ.2.1 hγ.2.2.2.2).1
      (hb.resolve_right fun hb => hab ⟨ha, hb⟩))
  · exact .inl ((exists_tendsto_rate hu hu0 hq hγ.2.1 hγ.2.2.2.1).2 ha)

end MonopoleFloer
