/-
Sets covered by hyperplanes in the charts of a product.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.FibreSpanning
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas

/-!
# Hyperplanes in products of charts

When two closed sets are covered by hyperplanes in the charts of two atlases, the pairs with one
of their points in these sets are covered by hyperplanes in the products of the charts.

## Main results

* `StableMappingClass.Recon.IsHyperplaneCovered.prod`.
-/

open Set Metric Topology StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {d d' : ℕ} {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
  {wA : A → ℕ} {cA : A → OrbifoldChart d A} {cB : B → OrbifoldChart d' B} {ZA : Set A}
  {ZB : Set B}

/-- Near each centre a covered closed set lies in hyperplanes, possibly none. -/
private theorem exists_hyperplanes_near (hA : IsOrbifoldAtlas wA cA)
    (hcov : IsHyperplaneCovered cA ZA)
    (hZ : IsClosed ZA) (x : A) :
    ∃ (ε : ℝ) (m : ℕ) (ℓ : Fin m → Module.Dual ℂ (Fin d → ℂ)), 0 < ε ∧ (∀ k, ℓ k ≠ 0) ∧
      ∀ v ∈ (cA x).source, ‖v‖ < ε → (cA x).toFun v ∈ ZA → ∃ k, ℓ k v = 0 := by
  by_cases hx : x ∈ ZA
  · obtain ⟨r, m, ℓ, hr, hℓ, hl⟩ := hcov x hx
    have h0 : (fun v => chartSize (cA x) v) ⁻¹' Iio r ∈ 𝓝 (0 : Fin d → ℂ) :=
      ((isOpen_Iio).preimage (continuous_chartSize (cA x))).mem_nhds (by simp [chartSize, hr])
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
    exact ⟨ε, m, ℓ, hε, hℓ, fun v hv hvε =>
      hl v hv (le_of_lt (a := chartSize (cA x) v) (hball (mem_ball_zero_iff.2 hvε)))⟩
  · have h0 : (cA x).toFun ⁻¹' ZAᶜ ∩ (cA x).source ∈ 𝓝 (0 : Fin d → ℂ) := by
      refine IsOpen.mem_nhds ?_ ⟨by rwa [mem_preimage, hA.apply_zero], (cA x).zero_mem⟩
      rw [inter_comm]
      exact (cA x).continuousOn.isOpen_inter_preimage (cA x).isOpen_source hZ.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
    exact ⟨ε, 0, Fin.elim0, hε, fun k => k.elim0,
      fun v _ hvε hvZ => absurd hvZ (hball (mem_ball_zero_iff.2 hvε)).1⟩

/-- **Covered sets in a product.** -/
theorem IsHyperplaneCovered.prod {wB : B → ℕ} (hA : IsOrbifoldAtlas wA cA)
    (hB : IsOrbifoldAtlas wB cB) (hcovA : IsHyperplaneCovered cA ZA)
    (hcovB : IsHyperplaneCovered cB ZB) (hZA : IsClosed ZA) (hZB : IsClosed ZB) :
    IsHyperplaneCovered (fun z : A × B => (cA z.1).prod (cB z.2))
      {z | z.1 ∈ ZA ∨ z.2 ∈ ZB} := by
  rintro ⟨x, y⟩ -
  obtain ⟨ε, m, ℓ, hε, hℓ, hl⟩ := exists_hyperplanes_near hA hcovA hZA x
  obtain ⟨ε', m', ℓ', hε', hℓ', hl'⟩ := exists_hyperplanes_near hB hcovB hZB y
  have hnear : (fun v => ((splitCoord d d' v).1, (splitCoord d d' v).2)) ⁻¹'
      (ball 0 ε ×ˢ ball 0 ε') ∈ 𝓝 (0 : Fin (d + d') → ℂ) :=
    ((isOpen_ball.prod isOpen_ball).preimage (by fun_prop)).mem_nhds (by simp [hε, hε'])
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnear
  let P : (Fin (d + d') → ℂ) →ₗ[ℂ] (Fin d → ℂ) × (Fin d' → ℂ) :=
    (splitCoord d d').toLinearEquiv.toLinearMap
  have hP : Function.Surjective P := (splitCoord d d').surjective
  refine ⟨δ / 2, m + m', Fin.append (fun k => (ℓ k).comp ((LinearMap.fst ℂ _ _).comp P))
    (fun k => (ℓ' k).comp ((LinearMap.snd ℂ _ _).comp P)), half_pos hδ, fun k => ?_,
    fun v hv hle hvZ => ?_⟩
  · induction k using Fin.addCases with
    | left k =>
      rw [Fin.append_left]
      refine fun h0 => hℓ k (LinearMap.ext fun u => ?_)
      obtain ⟨v, hv⟩ := hP (u, 0)
      simpa [hv] using LinearMap.congr_fun h0 v
    | right k =>
      rw [Fin.append_right]
      refine fun h0 => hℓ' k (LinearMap.ext fun u => ?_)
      obtain ⟨v, hv⟩ := hP (0, u)
      simpa [hv] using LinearMap.congr_fun h0 v
  · obtain ⟨h₁, h₂⟩ := hball (mem_ball_zero_iff.2
      ((norm_le_chartSize _ v).trans_lt (lt_of_le_of_lt hle (half_lt_self hδ))))
    rcases hvZ with hvA | hvB
    · obtain ⟨k, hk⟩ := hl _ hv.1 (mem_ball_zero_iff.1 h₁) hvA
      exact ⟨Fin.castAdd m' k, by rw [Fin.append_left]; exact hk⟩
    · obtain ⟨k, hk⟩ := hl' _ hv.2 (mem_ball_zero_iff.1 h₂) hvB
      exact ⟨Fin.natAdd m k, by rw [Fin.append_right]; exact hk⟩

end StableMappingClass.Recon
