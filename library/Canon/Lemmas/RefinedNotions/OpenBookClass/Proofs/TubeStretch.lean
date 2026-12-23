/-
Compact sets off the binding, moved off a tube.
-/
import Canon.Lemmas.Manifold.BallStretch
import Canon.Lemmas.Manifold.PlaneOrientation
import Canon.Lemmas.Manifold3.SlamDunk.Move
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook

/-!
# Moving compact sets off a tube

A compact set off the binding of an open book is moved off the closed tube about the binding by a
diffeomorphism that keeps the pages.

## Main results

* `RefinedNotions.OpenBookClass.exists_tubeStretch`: the diffeomorphism.
-/

open Set Function Filter Topology FurtherProofs.ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
  {T : Knot.Tube K} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A thin tube misses a closed set off the binding. -/
theorem exists_tube_notMem {Γ : Set M} (hΓ : IsClosed Γ) (hK : Disjoint Γ K.carrier) :
    ∃ ε > 0, ∀ t (w : ℂ), ‖w‖ ≤ ε → T 0 (t, w) ∉ Γ := by
  have hsub : Icc (0 : ℝ) (2 * Real.pi) ×ˢ ({0} : Set ℂ) ⊆ T 0 ⁻¹' Γᶜ := by
    rintro ⟨s, w⟩ ⟨-, rfl : w = 0⟩ h
    refine Set.disjoint_left.1 hK h (mem_iUnion.2 ⟨0, s, ?_⟩)
    exact (T.core 0 s).symm
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (hΓ.isOpen_compl.preimage (T.continuous 0)) hsub
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨ε / 2, half_pos hε, fun t w hw => ?_⟩
  obtain ⟨s, hs, he⟩ := (show Periodic (fun t => T 0 (t, w)) (2 * Real.pi) from
    fun t => T.periodic 0 t w).exists_mem_Ico₀ Real.two_pi_pos t
  rw [show T 0 (t, w) = T 0 (s, w) from he]
  exact huv (a := (s, w)) ⟨hu ⟨hs.1, hs.2.le⟩, hεv (mem_ball_zero_iff.2 (by linarith))⟩

/-- **Moving a compact set off the tube.** -/
theorem exists_tubeStretch (h : IsTurnedBook o T ρ H) {Γ : Set M} (hΓ : IsClosed Γ)
    (hK : Disjoint Γ K.carrier) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ x ∈ K.carrier, Φ x = x) ∧ (∀ x ∉ K.carrier, ρ (Φ x) = ρ x) ∧
      ∀ x ∈ Γ, ∀ t (w : ℂ), ‖w‖ ≤ 1 → Φ x ≠ T 0 (t, w) := by
  obtain ⟨ε, hε, hεΓ⟩ := exists_tube_notMem (T := T) hΓ hK
  obtain ⟨R, hR, -, hR1, -, hR2⟩ := Manifold.exists_radialStretch (E := ℂ) (ε := min ε 1) (a := 2)
    (b := 3) (lt_min hε one_pos) ((min_le_right _ _).trans (by norm_num)) (by norm_num)
  have h4 : R =ᶠ[𝓝 4] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (3 : ℝ) < ‖(4 : ℂ)‖ by norm_num)] with z hz using hR1 z (le_of_lt hz)
  obtain ⟨Φ, hΦ, hΦ', -⟩ := T.exists_diffeomorph_disc 0 R (R := 3) (fun z hz => hR1 z hz.le)
    (Manifold.det_fderiv_pos (F := id) R.isLocalDiffeomorph (hasDerivAt_id _) (hasDerivAt_id 4)
      one_ne_zero h4) h.preservesOrientation
  have hoff : ∀ x ∉ range (T 0), Φ x = x := fun x hx => hΦ' x fun t z _ he => hx ⟨_, he⟩
  refine ⟨Φ, fun x hx => ?_, fun x hx => ?_, fun x hx t w hw he => ?_⟩
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    obtain ⟨c, -, hc⟩ := hR 0
    rw [← T.core 0 t, hΦ, hc, smul_zero]
  · by_cases hxT : x ∈ range (T 0)
    · obtain ⟨⟨t, z⟩, rfl⟩ := hxT
      have hz : z ≠ 0 := by
        rintro rfl
        exact hx (mem_iUnion.2 ⟨0, t, (T.core 0 t).symm⟩)
      obtain ⟨c, hc0, hc⟩ := hR z
      rw [hΦ, hc, h.angle_tube 0 t z hz, h.angle_tube 0 t _ (smul_ne_zero hc0.ne' hz), norm_smul,
        Real.norm_of_nonneg hc0.le, Complex.real_smul, Complex.ofReal_mul,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc0.ne')]
    · rw [hoff x hxT]
  · by_cases hxT : x ∈ range (T 0)
    · obtain ⟨⟨s, z⟩, rfl⟩ := hxT
      have h1 : min ε 1 ≤ ‖z‖ := (min_le_left _ _).trans (not_le.1 fun h2 => hεΓ s z h2 hx).le
      have h2 := hR2 z h1
      rw [hΦ] at he
      rw [(T.injective he).2.1] at h2
      linarith
    · rw [hoff x hxT] at he
      exact hxT ⟨_, he.symm⟩

end RefinedNotions.OpenBookClass
