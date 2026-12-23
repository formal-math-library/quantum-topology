/-
The energy of solutions for moving fields along which a function grows.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.EnergyOfMass
import Canon.Lemmas.SeibergWitten.MovingPath.FlowMass

/-!
# The energy of solutions along a function

Large multiples of a moving field are perturbations of the Seiberg-Witten equations on the product
of the line with a closed three-manifold. Near its zeros the field does not move, and is nearly a
gradient. Off a compact set a function grows along it. So the energy of the solutions in unit
intervals of time is at most a multiple of the factor, if their masses on the compact set are
bounded.

## Main result

* `SeibergWitten.MovingPath.exists_integral_energyDensity_le_of_growing`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y]
  [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- **The energy of the solutions for a moving field** in unit intervals of time, from their masses
on a compact set `L`. Off the interior of this set the function `f` grows along the field, and it
is constant near the zeros. There the field is equal to `F₀`, which is nearly the gradient of
`f₀`. -/
theorem exists_integral_energyDensity_le_of_growing {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {F₀ : Y → Fin 3 → ℝ}
    (hF₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F₀) {f₀ : Y → ℝ} (hf₀ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f₀)
    {D : ℝ} (h : ∀ y k, |F₀ y k - frameDeriv e k f₀ y| ≤ D * (F₀ y ⬝ᵥ F₀ y)) {c : ℝ} (hc : 0 < c) :
    ∃ c' > 0, ∀ {f : Y → ℝ} {K L : Set Y} {k : ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
      (∀ y, F₀ y = 0 → ∀ᶠ x in 𝓝 y, f x = f y) → IsCompact K → IsCompact L → K ⊆ interior L →
      (∀ y ∈ L, F₀ y ≠ 0) → 0 < k → ∀ E, ∃ C, ∀ F r z, C ≤ r → IsSmoothFunctionFamily F →
        (∀ t y, derivSize e 3 F t y ≤ D ∧ (F₀ y ⬝ᵥ F₀ y < c → F t y = F₀ y) ∧
          (c ≤ F₀ y ⬝ᵥ F₀ y → 1 ≤ D * (F t y ⬝ᵥ F t y))) →
        (∀ t, ∀ y ∉ K, let η k := frameDeriv e k f y
          k * (η ⬝ᵥ η) ≤ η ⬝ᵥ F t y ∧ (c' ≤ F₀ y ⬝ᵥ F₀ y → k ≤ η ⬝ᵥ F t y)) →
        IsFlowOn he u (fun t _ => (r • F t, 0)) univ z →
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E * r) →
        (∀ s, ∫ p in Icc s (s + 1) ×ˢ L, |r * √(F p.1 p.2 ⬝ᵥ F p.1 p.2) - ‖(z p.1).2 p.2‖ ^ 2|
          ∂(volume.prod (frameVolume e)) ≤ E) → ∀ s,
        ∫ p in Icc s (s + 1) ×ˢ univ, energyDensity he u (fun t => r • F t) z p.1 p.2
          ∂(volume.prod (frameVolume e)) ≤ C * r := by
  obtain ⟨c', hc', h₁⟩ :=
    exists_integral_energyDensity_le_of_mass (he := he) hdir hn hF₀ hf₀ D h hc
  refine ⟨c', hc', fun {f K L k} hf hfz hK hL hKL hL0 hk E => ?_⟩
  have hN : Continuous fun y => F₀ y ⬝ᵥ F₀ y := hF₀.continuous.dotProduct hF₀.continuous
  have h0 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hA : IsCompact (closure {y | ∃ k, frameDeriv e k f y ≠ 0}) := isClosed_closure.isCompact
  obtain ⟨m, hm, hAm⟩ := (hA.union hL).exists_forall_le' hN.continuousOn (a := 0) fun y hy => by
    refine (h0 _).lt_of_ne fun h1 => ?_
    have h2 : F₀ y = 0 := dotProduct_self_eq_zero.1 h1.symm
    refine hy.elim (fun hy => mem_closure_iff_frequently.1 hy ?_) fun hy => hL0 y hy h2
    filter_upwards [(hfz y h2).eventually_nhds] with x (hx : f =ᶠ[𝓝 x] fun _ => f y)
    simp only [not_exists, not_not]
    intro k
    rw [frameDeriv, hx.mfderiv_eq, mfderiv_const]
    rfl
  have hO (y : Y) (hy : y ∈ closure {y | ∃ k, frameDeriv e k f y ≠ 0} ∪ L) :
      m / 2 < F₀ y ⬝ᵥ F₀ y := (half_lt_self hm).trans_le (hAm y hy)
  obtain ⟨C₁, hC₁, h₂⟩ := exists_mass_le_of_growing (he := he) hdir hn D E
    (c := √(min (m / 2) (|D| + 1)⁻¹)) (by positivity) hk (Z := {y | c' ≤ F₀ y ⬝ᵥ F₀ y})
    (isOpen_lt continuous_const hN) hA (fun y hy => hO y (.inl hy)) hK hL hKL
    (fun y hy => hO y (.inr hy)) hf fun y hy k => not_not.1 fun h1 => hy (subset_closure ⟨k, h1⟩)
  obtain ⟨C₂, h₃⟩ := h₁ (max E C₁)
  refine ⟨C₁ + |C₂|, fun F r z hr hF hFt hFk hz hE hm s => ?_⟩
  have hr1 : C₁ ≤ r := by linarith [abs_nonneg C₂]
  have hr0 : 0 < r := by linarith
  refine (h₃ F r z s (by linarith [le_abs_self C₂]) hF (fun t _ => hFt t) hz ?_ ?_).trans
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₂]) hr0.le)
  · refine (setIntegral_velocity he hz.1 (by linarith)).trans_le ?_
    exact (hE _ _ (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le)
  · refine (h₂ F r z hr1 hF (fun t y hy => ⟨(hFt t y).1, Real.sqrt_le_sqrt ?_⟩) hFk hz hE hm
      s).trans (le_max_right _ _)
    rcases lt_or_ge (F₀ y ⬝ᵥ F₀ y) c with h4 | h4
    · rw [(hFt t y).2.1 h4]
      exact (min_le_left _ _).trans (le_of_lt hy)
    · refine (min_le_right _ _).trans ((inv_le_iff_one_le_mul₀ (by positivity)).2 ?_)
      linarith [(hFt t y).2.2 h4, h0 (F t y),
        mul_le_mul_of_nonneg_right (le_abs_self D) (h0 (F t y))]

end SeibergWitten.MovingPath
