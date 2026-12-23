import Canon.Other.Proofs.Lemmas.Manifold.IntegralParameter
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# The time of an orbit between two regions

Let a smooth function be equal to one on the far past and to zero on the far future of the orbits of
an open invariant set, uniformly on compact sets. Then the limit of `T - ∫ g` over the segments of
times in `[-T, T]` is a smooth function on the set growing at unit speed along the orbits.

## Main results

* `intervalIntegral_eq_of_step`: the integral of a step;
* `IsFlowOf.exists_time_of_step`: the time.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon

/-- The integral of a function equal to one before `-R` and zero after `R`. -/
theorem intervalIntegral_eq_of_step {G : ℝ → ℝ} {R a b : ℝ} (hG : Continuous G) (ha : a ≤ -R)
    (hb : R ≤ b) (h1 : ∀ u ≤ -R, G u = 1) (h0 : ∀ u, R ≤ u → G u = 0) :
    ∫ u in a..b, G u = (-R - a) + ∫ u in (-R)..R, G u := by
  have hi : ∀ c d, IntervalIntegrable G volume c d := fun c d => hG.intervalIntegrable c d
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a (-R)) (hi (-R) b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-R) R) (hi R b)]
  have e1 : ∫ u in a..(-R), G u = -R - a := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun u hu =>
      h1 u (by rw [uIcc_of_le ha] at hu; exact hu.2)]
    simp
  have e2 : ∫ u in R..b, G u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu =>
      h0 u (by rw [uIcc_of_le hb] at hu; exact hu.1)]
    simp
  rw [e1, e2, add_zero]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin n)}

/-- A function with steps from one down to zero along the orbits of an open set gives a smooth
time on it. -/
theorem IsFlowOf.exists_time_of_step [LocallyCompactSpace M] (hφ : IsFlowOf φ X) {g : M → ℝ}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) {D : Set M} (hD : IsOpen D)
    (hstep : ∀ C, IsCompact C → C ⊆ D → ∃ R, ∀ x ∈ C, ∀ u, R ≤ u →
      g (φ u x) = 0 ∧ g (φ (-u) x) = 1) :
    ∃ τ : M → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ τ D ∧ ∀ x ∈ D, ∀ s, τ (φ s x) = τ x + s := by
  let window : ℝ → M → ℝ := fun T x => T - ∫ u in (-T)..T, g (φ u x)
  have hgc : ∀ x, Continuous fun u => g (φ u x) := fun x =>
    hg.continuous.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  let τ : M → ℝ := fun x => limUnder atTop fun T => window T x
  have hval : ∀ {C : Set M} {R : ℝ}, (∀ x ∈ C, ∀ u, R ≤ u →
      g (φ u x) = 0 ∧ g (φ (-u) x) = 1) → ∀ x ∈ C, ∀ s, τ (φ s x) = window R x + s := by
    intro C R hR x hx s
    refine (tendsto_const_nhds.congr' ?_).limUnder_eq
    filter_upwards [eventually_ge_atTop (R + |s|)] with T hT
    have e : ∫ u in (-T)..T, g (φ u (φ s x)) = ∫ u in (-T + s)..(T + s), g (φ u x) := by
      rw [← intervalIntegral.integral_comp_add_right (fun u => g (φ u x)) s]
      simp only [hφ.map_add]
    change window R x + s = T - _
    rw [e, intervalIntegral_eq_of_step (hgc x) (R := R)
      (by linarith [le_abs_self s]) (by linarith [neg_abs_le s])
      (fun u hu => by simpa using (hR x hx (-u) (by linarith)).2)
      (fun u hu => (hR x hx u hu).1)]
    simp only [window]
    ring
  have hval0 : ∀ {C : Set M} {R : ℝ}, (∀ x ∈ C, ∀ u, R ≤ u →
      g (φ u x) = 0 ∧ g (φ (-u) x) = 1) → ∀ x ∈ C, τ x = window R x := by
    intro C R hR x hx
    simpa [hφ.map_zero] using hval hR x hx 0
  refine ⟨τ, fun x hx => ?_, fun x hx t => ?_⟩
  · obtain ⟨C, hC, hCD, hCc⟩ := local_compact_nhds (hD.mem_nhds hx)
    obtain ⟨R, hR⟩ := hstep C hCc hCD
    have hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (window R) := contMDiff_const.sub
      (contMDiff_intervalIntegral (F := fun q => g (φ q.1 q.2)) (hg.comp hφ.contMDiff) (-R) R)
    exact (hs.contMDiffAt.congr_of_eventuallyEq
      (mem_of_superset hC fun y hy => hval0 hR y hy)).contMDiffWithinAt
  · obtain ⟨R, hR⟩ := hstep {x} isCompact_singleton (singleton_subset_iff.2 hx)
    rw [hval hR x rfl t, hval0 hR x rfl]

end Canon
