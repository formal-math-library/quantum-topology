import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Chains of steps along an interval of times

A transitive relation that joins the good times near every time of an interval, where all other
nearby times are good, joins its two ends.
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- If near every time of `[a, b]` all other times are good and any two good times there are
related, then `a` is related to `b`, both being good and the relation transitive. -/
theorem rel_of_locally_rel {P : ℝ → Prop} {R : ℝ → ℝ → Prop} {a b : ℝ} (hab : a < b)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hloc : ∀ τ ∈ Icc a b, ∃ U ∈ 𝓝 τ, (∀ σ ∈ U, σ ∈ Icc a b → σ ≠ τ → P σ) ∧
      ∀ σ ∈ U, ∀ σ' ∈ U, σ ∈ Icc a b → σ' ∈ Icc a b → P σ → P σ' → R σ σ')
    (ha : P a) (hb : P b) : R a b := by
  let Q : ℝ → Prop := fun τ => ∀ᶠ σ in 𝓝 τ, σ ∈ Icc a b → P σ → R a σ
  have hQa : Q a := by
    obtain ⟨U, hU, -, heq⟩ := hloc a (left_mem_Icc.2 hab.le)
    exact eventually_of_mem hU fun σ hσU hσ hPσ =>
      heq a (mem_of_mem_nhds hU) σ hσU (left_mem_Icc.2 hab.le) hσ ha hPσ
  have hstep : ∀ τ ∈ Icc a b, ∀ᶠ σ in 𝓝[Icc a b] τ, Q τ ↔ Q σ := by
    intro τ hτ
    obtain ⟨U, hU, hgen, heq⟩ := hloc τ hτ
    have key : ∀ σ ∈ interior U, σ ∈ Icc a b →
        (Q σ ↔ ∀ ρ ∈ U, ρ ∈ Icc a b → P ρ → R a ρ) := by
      intro σ hσU hσ
      refine ⟨fun hQσ ρ hρU hρ hPρ => ?_, fun h => eventually_of_mem
        (isOpen_interior.mem_nhds hσU) fun ρ hρ => h ρ (interior_subset hρ)⟩
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (hQσ.and (isOpen_interior.mem_nhds hσU))
      have hlt : max a (σ - ε / 2) < min b (σ + ε / 2) := by
        simp only [max_lt_iff, lt_min_iff]
        refine ⟨⟨hab, ?_⟩, ?_, ?_⟩ <;> linarith [hσ.1, hσ.2]
      have hsub : Icc (max a (σ - ε / 2)) (min b (σ + ε / 2)) ⊆
          Metric.ball σ ε ∩ Icc a b := fun x hx => by
        simp only [mem_Icc, max_le_iff, le_min_iff] at hx
        rw [Real.ball_eq_Ioo]
        exact ⟨⟨by linarith, by linarith⟩, hx.1.1, hx.2.1⟩
      obtain ⟨ρ', ⟨hρ'σ, hρ'⟩, hne⟩ : ∃ x ∈ Metric.ball σ ε ∩ Icc a b, x ≠ τ := by
        by_cases h : max a (σ - ε / 2) = τ
        · exact ⟨_, hsub (right_mem_Icc.2 hlt.le), h ▸ hlt.ne'⟩
        · exact ⟨_, hsub (left_mem_Icc.2 hlt.le), h⟩
      obtain ⟨hQρ', hρ'U⟩ := hball ρ' hρ'σ
      replace hρ'U : ρ' ∈ U := interior_subset hρ'U
      have hPρ' := hgen ρ' hρ'U hρ' hne
      exact htrans _ _ _ (hQρ' hρ' hPρ') (heq ρ' hρ'U ρ hρU hρ' hρ hPρ' hPρ)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hU), self_mem_nhdsWithin]
      with σ hσU hσ
    exact (key τ (mem_interior_iff_mem_nhds.2 hU) hτ).trans (key σ hσU hσ).symm
  exact ((isPreconnected_Icc.induction₂ (fun σ τ => Q σ ↔ Q τ) hstep
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)).1 hQa).self_of_nhds
      (right_mem_Icc.2 hab.le) hb

end Canon
