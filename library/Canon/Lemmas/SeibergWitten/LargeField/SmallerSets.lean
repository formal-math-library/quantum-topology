/-
Solutions over smaller sets.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ConnectionDeriv
import Canon.Lemmas.SeibergWitten.LargeField.PathOn
import Canon.Lemmas.SeibergWitten.LargeField.SlabIntegral

/-!
# Solutions over smaller sets

A solution over a set is one over each subset, and for shorter times.  The mass grows with the set
and the time.  The sets do not have to be measurable.

## Main results

* `SeibergWitten.LargeField.IsPathOn.mono`: solutions over smaller sets.
* `SeibergWitten.LargeField.IsPathOn.union`: solutions over unions.
* `SeibergWitten.LargeField.mass_mono`: the mass.
-/

open scoped ContDiff Manifold
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  {r D D' S S' : ℝ} {U K : Set Y}

include he in
/-- The integral of a function that is not negative over a smaller piece of the cylinder. -/
theorem integral_le_integral_of_subset {F : ℝ × Y → ℝ} (hF : Continuous F) (h0 : ∀ p, 0 ≤ F p)
    (hK : K ⊆ U) (hS : S' ≤ S) (hS0 : 0 ≤ S) :
    ∫ t in (-S')..S', ∫ y in K, F (t, y) ∂frameVolume e ≤
      ∫ t in (-S)..S, ∫ y in U, F (t, y) ∂frameVolume e := by
  have h1 (K : Set Y) := continuous_setIntegral_frameVolume he K ⟨F, hF⟩
  have h2 (K : Set Y) (t : ℝ) : 0 ≤ ∫ y in K, F (t, y) ∂frameVolume e :=
    integral_nonneg fun _ => h0 _
  have h3 (t : ℝ) : ∫ y in K, F (t, y) ∂frameVolume e ≤ ∫ y in U, F (t, y) ∂frameVolume e :=
    setIntegral_mono_set (integrable_frameVolume he (hF.comp (.prodMk_right t))).integrableOn
      (ae_of_all _ fun _ => h0 _) hK.eventuallyLE
  obtain hS' | hS' := le_total 0 S'
  · exact (intervalIntegral.integral_mono_interval (neg_le_neg hS) (neg_le_self hS') hS
      (ae_of_all _ (h2 K)) ((h1 K).intervalIntegrable _ _)).trans
        (intervalIntegral.integral_mono (neg_le_self hS0) ((h1 K).intervalIntegrable _ _)
          ((h1 U).intervalIntegrable _ _) h3)
  · rw [intervalIntegral.integral_symm]
    have h4 := intervalIntegral.integral_nonneg (μ := volume) (show S' ≤ -S' by linarith)
      fun t _ => h2 K t
    have h5 := intervalIntegral.integral_nonneg (μ := volume) (neg_le_self hS0) fun t _ => h2 U t
    linarith

include he in
/-- The integral over the union of two pieces of the cylinder. -/
theorem integral_union_le {F : ℝ × Y → ℝ} (hF : Continuous F) (h0 : ∀ p, 0 ≤ F p) (hS : 0 ≤ S) :
    ∫ t in (-S)..S, ∫ y in U ∪ K, F (t, y) ∂frameVolume e ≤
      (∫ t in (-S)..S, ∫ y in U, F (t, y) ∂frameVolume e) +
        ∫ t in (-S)..S, ∫ y in K, F (t, y) ∂frameVolume e := by
  have h1 (K : Set Y) := continuous_setIntegral_frameVolume he K ⟨F, hF⟩
  have h2 (K : Set Y) (t : ℝ) : IntegrableOn (fun y => F (t, y)) K (frameVolume e) :=
    (integrable_frameVolume he (hF.comp (.prodMk_right t))).integrableOn
  refine (intervalIntegral.integral_mono (neg_le_self hS) ((h1 _).intervalIntegrable _ _)
    (((h1 U).add (h1 K)).intervalIntegrable _ _) fun t => ?_).trans_eq
      (intervalIntegral.integral_add ((h1 U).intervalIntegrable _ _)
        ((h1 K).intervalIntegrable _ _))
  exact (integral_mono_measure (Measure.restrict_union_le U K) (ae_of_all _ fun _ => h0 _)
    (Integrable.add_measure (h2 U t) (h2 K t))).trans_eq (integral_add_measure (h2 U t) (h2 K t))

/-- **The mass** grows with the set and the time. -/
theorem mass_mono (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hz : IsSmoothFamily z) (hr : 0 ≤ r) (hK : K ⊆ U)
    (hS : S' ≤ S) (hS0 : 0 ≤ S) : mass he u v r z S' K ≤ mass he u v r z S U :=
  integral_le_integral_of_subset (he := he) (continuous_const.mul (continuous_const.sub
    ((isSmoothFunctionFamily_alphaPath hdir hv hz).continuous.norm.pow 2)).abs)
      (fun _ => mul_nonneg hr (abs_nonneg _)) hK hS hS0

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The density of the energy is continuous. -/
theorem continuous_energyDensity (hz : IsSmoothFamily z) : Continuous fun p : ℝ × Y =>
    ‖imQ fun k => deriv (fun s => (z s).1 p.2 k) p.1‖ ^ 2 +
      r * ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2 := by
  have h1 : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have h2 : Continuous fun p : ℝ × Y => imQ fun k => deriv (fun s => (z s).1 p.2 k) p.1 :=
    imQCLM.continuous.comp (isSmoothFunctionFamily_connectionDeriv hz).continuous
  exact (h2.norm.pow 2).add (continuous_const.mul (h1.deriv.continuous.norm.pow 2))

omit [CompactSpace Y] in
/-- The energy of a solution is not negative. -/
theorem IsPathOn.energy_nonneg (h : IsPathOn he u v b r D S U z) (hr : 0 ≤ r) (hS : 0 ≤ S) :
    0 ≤ D * r :=
  (intervalIntegral.integral_nonneg (neg_le_self hS) fun _ _ => integral_nonneg fun _ =>
    add_nonneg (sq_nonneg _) (mul_nonneg hr (sq_nonneg _))).trans h.integral_le

/-- **Solutions over smaller sets** and for shorter times. -/
theorem IsPathOn.mono (h : IsPathOn he u v b r D S U z) (hr : 0 ≤ r) (hD : D ≤ D') (hK : K ⊆ U)
    (hS : S' ≤ S) (hS0 : 0 < S) : IsPathOn he u v b r D' S' K z where
  isPathAt t ht y hy := h.isPathAt t (ht.trans_le hS) y (hK hy)
  norm_le t ht y hy := h.norm_le t (ht.trans_le hS) y (hK hy)
  integral_le := by
    have h1 := mul_le_mul_of_nonneg_right hD hr
    obtain rfl | ⟨y, hy⟩ := K.eq_empty_or_nonempty
    · simpa using (h.energy_nonneg hr hS0.le).trans h1
    · exact (integral_le_integral_of_subset (he := he)
        (continuous_energyDensity (h.isPathAt 0 (by simpa) y (hK hy)).smooth)
          (fun _ => add_nonneg (sq_nonneg _) (mul_nonneg hr (sq_nonneg _))) hK hS hS0.le).trans
            (h.integral_le.trans h1)

/-- **Solutions over the union** of two sets. -/
theorem IsPathOn.union (h : IsPathOn he u v b r D S U z) (h' : IsPathOn he u v b r D' S K z)
    (hr : 0 ≤ r) (hS : 0 < S) : IsPathOn he u v b r (D + D') S (U ∪ K) z where
  isPathAt t ht y hy := hy.elim (h.isPathAt t ht y) (h'.isPathAt t ht y)
  norm_le t ht y hy := hy.elim (h.norm_le t ht y) (h'.norm_le t ht y)
  integral_le := by
    rw [add_mul]
    obtain h0 | ⟨y, hy⟩ := (U ∪ K).eq_empty_or_nonempty
    · simpa [h0] using add_nonneg (h.energy_nonneg hr hS.le) (h'.energy_nonneg hr hS.le)
    · have hz : IsSmoothFamily z := hy.elim (fun hy => (h.isPathAt 0 (by simpa) y hy).smooth)
        fun hy => (h'.isPathAt 0 (by simpa) y hy).smooth
      exact (integral_union_le (he := he) (continuous_energyDensity hz)
        (fun _ => add_nonneg (sq_nonneg _) (mul_nonneg hr (sq_nonneg _))) hS.le).trans
          (add_le_add h.integral_le h'.integral_le)

end SeibergWitten.LargeField
