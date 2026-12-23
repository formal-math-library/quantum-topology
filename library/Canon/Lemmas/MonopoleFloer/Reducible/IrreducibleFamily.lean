/-
Tame perturbations that vanish at the reducible pairs and move all others.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.WaveDetection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveOrbits

/-!
# Perturbations away from the reducible pairs

The waves of a pair `(a, Φ)` differ from those of `(a, 0)` unless `Φ = 0`.  The integral of the
squares of the differences is a gauge invariant integral of cosines that vanishes at the reducible
pairs only.  Its products with waves give a family of tame perturbations that vanishes to second
order at the reducible pairs and fills all directions at the others.

## Main results

* `MonopoleFloer.exists_reducibleFunction`: a function that vanishes at the reducible pairs only.
* `MonopoleFloer.exists_irreducible_tameFamily`: the family.
-/

open scoped Manifold ContDiff Real
open MeasureTheory Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- The values of a phase function at the reducible pairs. -/
theorem exists_isPhaseFunction_reducible {c : L → Field Y → ℝ} {G : L → Field Y → Field Y}
    (hc : IsPhaseFunction e c G) : ∃ G', IsPhaseFunction e (fun s x => c s (x.1, 0)) G' := by
  induction hc with
  | const hr => exact ⟨_, .const hr⟩
  | form hν => exact ⟨_, .form hν⟩
  | affine hA hB hAB hφ hU hβ =>
    refine ⟨_, (IsPhaseFunction.affine (U := fun _ _ => 0) hA hB hAB hφ contMDiff_const hβ).congr
      fun s x _ => ⟨?_, rfl⟩⟩
    simp
  | add _ _ ih ih' =>
    obtain ⟨G, hG⟩ := ih
    obtain ⟨G', hG'⟩ := ih'
    exact ⟨_, hG.add hG'⟩
  | congr _ h ih =>
    obtain ⟨G, hG⟩ := ih
    exact ⟨G, hG.congr fun s x hx => ⟨(h s (x.1, 0) ⟨hx.1, contMDiff_const⟩).1, rfl⟩⟩

/-- The values of an integral of cosines at the reducible pairs. -/
theorem isCosineFamily_reducible {f : L → Field Y → ℝ} (hf : IsCosineFamily e f) :
    IsCosineFamily e fun p x => f p (x.1, 0) := by
  obtain ⟨n, m, K, c, G, hm, hK, hc, hf⟩ := hf
  obtain ⟨G', hG'⟩ := exists_isPhaseFunction_reducible hc
  exact ⟨n, m, K, _, G', hm, hK, hG', fun p x hx => hf p (x.1, 0) ⟨hx.1, contMDiff_const⟩⟩

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0)
include hu

/-- **A function that vanishes at the reducible pairs only.** -/
theorem exists_reducibleFunction : ∃ H : Field Y → ℝ, IsCosineFamily e (fun _ : ℝ × ℝ => H) ∧
    (∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → H (gaugeField he u g x) = H x) ∧
    ∀ x, IsSmoothField x → 0 ≤ H x ∧ (H x = 0 ↔ x.2 = 0) := by
  obtain ⟨P⟩ := nonempty_phaseAtlas he
  obtain ⟨V⟩ := nonempty_denseCurve Y P.Test
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → Field Y → ℝ, f = P.wave he u V := ⟨_, rfl⟩
  have h1 : IsCosineFamily e f := hf ▸ P.isCosineFamily_wave he hu V
  have h2 : IsCosineFamily e fun q x => f q x + -1 * f q (x.1, 0) :=
    h1.add he ((IsCosineFamily.const (-1)).mul he (isCosineFamily_reducible h1))
  have h0 {x : Field Y} (hx : IsSmoothField x) : IsSmoothField (x.1, 0) := ⟨hx.1, contMDiff_const⟩
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (2 * π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h3 : K ⊆ closure (interior K) := by
    rw [interior_prod_eq, closure_prod_eq, interior_Icc, interior_Icc, closure_Ioo zero_ne_one,
      closure_Ioo Real.two_pi_pos.ne]
  refine ⟨fun x => ∫ q in K, (f q x + -1 * f q (x.1, 0)) * (f q x + -1 * f q (x.1, 0)),
    (((h2.mul he h2).comp_left contDiff_snd).setIntegral he volume hK), fun g hg x hx => ?_,
    fun x hx => ⟨integral_nonneg fun q => mul_self_nonneg _, fun h => ?_, fun h => ?_⟩⟩
  · have h4 : ((gaugeField he u g x).1, 0) = gaugeField he u g (x.1, 0) :=
      Prod.ext rfl (funext fun y => by simp [gaugeField, SeibergWitten.spinorSMul])
    simp only [hf, h4, P.wave_gaugeField he hu V hg _ hx, P.wave_gaugeField he hu V hg _ (h0 hx)]
  · have h4 : ContDiff ℝ ∞ fun q => (f q x + -1 * f q (x.1, 0)) * (f q x + -1 * f q (x.1, 0)) :=
      (h2.mul he h2).contDiff he contDiff_id (isSmoothFamily_const hx)
    have h5 := Measure.eqOn_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun q => mul_self_nonneg _) (h4.continuous.continuousOn.integrableOn_compact
        hK)).1 h) h4.continuous.continuousOn continuousOn_const h3
    obtain ⟨g, hg, h6⟩ := P.exists_eq_gaugeField_of_wave_eq he hu V (h0 hx) hx fun s hs t => by
      have h6 (x : Field Y) :
          Function.Periodic (fun t => P.wave he u V (s, t) x) (2 * π) := fun t => by
        simp only [PhaseAtlas.wave, ← add_assoc, Real.cos_add_two_pi]
      have h7 : Function.Periodic (fun t => P.wave he u V (s, t) x -
        P.wave he u V (s, t) (x.1, 0)) (2 * π) := (h6 x).sub (h6 _)
      obtain ⟨t', ht', h8⟩ := h7.exists_mem_Ico₀ Real.two_pi_pos t
      have h9 := mul_self_eq_zero.1 (h5 (show (s, t') ∈ K from ⟨hs, Ico_subset_Icc_self ht'⟩))
      rw [hf, neg_one_mul, ← sub_eq_add_neg] at h9
      exact sub_eq_zero.1 (h8.trans h9)
    rw [h6]
    exact funext fun y => by simp [gaugeField, SeibergWitten.spinorSMul]
  · have h4 : ((x.1, 0) : Field Y) = x := Prod.ext rfl h.symm
    simp [h4]

/-- **Tame perturbations away from the reducible pairs.**  There are tame perturbations with a
parameter in `ℓ¹` which vanish to second order at the reducible pairs and whose values at every
other pair are orthogonal to the directions of the gauge orbit only. -/
theorem exists_irreducible_tameFamily : ∃ Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1),
    Q.VanishesOn {x | IsSmoothField x ∧ x.2 = 0} ∧
      ∀ x k : Field Y, IsSmoothField x → IsSmoothField k → x.2 ≠ 0 →
        (∀ ε, fieldInner e (Q.map ε x) k = 0) →
          ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ k = orbitDirection he u x f := by
  obtain ⟨P⟩ := nonempty_phaseAtlas he
  obtain ⟨V⟩ := nonempty_denseCurve Y P.Test
  obtain ⟨H, hH, hHg, hH0⟩ := exists_reducibleFunction he hu
  obtain ⟨Q, p, hp, hQ, hQ0⟩ := hH.exists_flat_tameFamily he hu (P.isCosineFamily_wave he hu V) hHg
    (fun p g hg x hx => P.wave_gaugeField he hu V hg p hx) (fun x hx => (hH0 x hx).1)
    (K := Icc 0 1 ×ˢ Icc (-π) π) (isCompact_Icc.prod isCompact_Icc)
    ⟨(0, 0), by simp, by simp [Real.pi_nonneg]⟩
  refine ⟨Q, fun x hx ε => ?_, fun x k hx hk hx0 h => ?_⟩
  · have h := hQ0 ε x hx.1 ((hH0 x hx.1).2.2 hx.2)
    exact ⟨h 0 (by simp) ![] (by simp), fun h' hh => h 1 (by simp) ![h'] (by simpa)⟩
  · have hχ : IsCosineFamily e fun (_ : ℝ × ℝ) x => H x * H x := hH.mul he hH
    exact exists_eq_orbitDirection_of_mul_wave he hu P V hχ hx hk hp hx0
      (mul_self_ne_zero.2 fun h => hx0 ((hH0 x hx).2.1 h)) fun j =>
        (hQ j x k hx hk).deriv.trans (h _)

end MonopoleFloer
