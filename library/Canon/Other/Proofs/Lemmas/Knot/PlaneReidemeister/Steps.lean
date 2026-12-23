import Canon.Other.Proofs.Lemmas.Knot.GenericPlane
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family
import Mathlib.Logic.Relation
import Mathlib.Topology.Order.IntermediateValue

/-!
# Plane diagrams of a moving link

If near every time the plane diagrams of a moving link are joined by steps of some kind, then so
are the diagrams at its two ends.
-/

noncomputable section

open Set Filter Topology

namespace Canon.CurveFamily

/-- Near `τ₀` the links at all other times are in general position, and all their plane diagrams
are joined by steps in `R`. -/
def IsPlaneStepAt (F : CurveFamily) (R : PlaneDiagram → PlaneDiagram → Prop) (τ₀ : ℝ) : Prop :=
  ∃ U ∈ 𝓝 τ₀, (∀ τ ∈ U, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, τ ≠ τ₀ → (F.link hτ).IsGeneric) ∧
    ∀ τ ∈ U, ∀ τ' ∈ U, ∀ (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1)
      (D D' : PlaneDiagram), D.IsProjectionOf (F.link hτ) → D'.IsProjectionOf (F.link hτ') →
        Relation.ReflTransGen R D D'

variable {F : CurveFamily} {R : PlaneDiagram → PlaneDiagram → Prop}

/-- More kinds of steps serve as well. -/
lemma IsPlaneStepAt.mono {R' : PlaneDiagram → PlaneDiagram → Prop} {τ₀ : ℝ}
    (h : F.IsPlaneStepAt R τ₀) (hR : ∀ D D', R D D' → Relation.ReflTransGen R' D D') :
    F.IsPlaneStepAt R' τ₀ := by
  obtain ⟨U, hU, hgen, heq⟩ := h
  refine ⟨U, hU, hgen, fun τ hτU τ' hτU' hτ hτ' D D' hD hD' => ?_⟩
  exact Relation.ReflTransGen.lift' id hR _ _ (heq τ hτU τ' hτU' hτ hτ' D D' hD hD')

/-- If every time admits steps in `R`, the diagrams at the two ends are joined by such steps. -/
theorem reflTransGen_of_isPlaneStepAt
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hF : ∀ τ ∈ Icc a b, F.IsPlaneStepAt R τ) {D D' : PlaneDiagram}
    {h₀ : a ∈ Icc (0 : ℝ) 1} {h₁ : b ∈ Icc (0 : ℝ) 1}
    (hD : D.IsProjectionOf (F.link h₀)) (hD' : D'.IsProjectionOf (F.link h₁)) :
    Relation.ReflTransGen R D D' := by
  rcases hab.eq_or_lt with rfl | hab
  · obtain ⟨U, hU, -, heq⟩ := hF a ⟨le_rfl, le_rfl⟩
    exact heq a (mem_of_mem_nhds hU) a (mem_of_mem_nhds hU) h₀ h₁ D D' hD hD'
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  -- `P τ`: `D` is joined to the diagrams at the times near `τ`
  let P : ℝ → Prop := fun τ => ∀ᶠ σ in 𝓝 τ, σ ∈ Icc a b → ∀ (hσ : σ ∈ Icc (0 : ℝ) 1) E,
    PlaneDiagram.IsProjectionOf E (F.link hσ) → Relation.ReflTransGen R D E
  have hP₀ : P a := by
    obtain ⟨U, hU, -, heq⟩ := hF a ⟨le_rfl, hab.le⟩
    exact eventually_of_mem hU fun σ hσ _ hσ' E hE =>
      heq a (mem_of_mem_nhds hU) σ hσ h₀ hσ' D E hD hE
  have hloc : ∀ τ ∈ Icc a b, ∀ᶠ σ in 𝓝[Icc a b] τ, P τ ↔ P σ := by
    intro τ hτ
    obtain ⟨U, hU, hgen, heq⟩ := hF τ hτ
    -- near a time in `U` some other time has a diagram, so one such time decides for all of `U`
    have key : ∀ σ ∈ interior U, σ ∈ Icc a b → (P σ ↔ ∀ ρ ∈ U, ρ ∈ Icc a b →
        ∀ (hρ : ρ ∈ Icc (0 : ℝ) 1) (E : PlaneDiagram),
          E.IsProjectionOf (F.link hρ) → Relation.ReflTransGen R D E) := by
      intro σ hσU hσ
      refine ⟨fun hPσ ρ hρU _ hρ E hE => ?_, fun h => eventually_of_mem
        (isOpen_interior.mem_nhds hσU) fun ρ hρ => h ρ (interior_subset hρ)⟩
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (hPσ.and (isOpen_interior.mem_nhds hσU))
      have hlt : max a (σ - ε / 2) < min b (σ + ε / 2) := by
        simp only [max_lt_iff, lt_min_iff]
        refine ⟨⟨hab, ?_⟩, ?_, ?_⟩ <;> linarith [hσ.1, hσ.2]
      have hsub' : Icc (max a (σ - ε / 2)) (min b (σ + ε / 2)) ⊆
          Metric.ball σ ε ∩ Icc a b := fun x hx => by
        simp only [mem_Icc, max_le_iff, le_min_iff] at hx
        rw [Real.ball_eq_Ioo]
        exact ⟨⟨by linarith, by linarith⟩, hx.1.1, hx.2.1⟩
      obtain ⟨ρ', ⟨hρ'σ, hρ'⟩, hne⟩ : ∃ x ∈ Metric.ball σ ε ∩ Icc a b, x ≠ τ := by
        by_cases h : max a (σ - ε / 2) = τ
        · exact ⟨_, hsub' (right_mem_Icc.2 hlt.le), h ▸ hlt.ne'⟩
        · exact ⟨_, hsub' (left_mem_Icc.2 hlt.le), h⟩
      obtain ⟨hPρ', hρ'U⟩ := hball ρ' hρ'σ
      replace hρ'U : ρ' ∈ U := interior_subset hρ'U
      obtain ⟨E', hE'⟩ := (hgen ρ' hρ'U (hsub hρ') hne).exists_planeDiagram
      exact (hPρ' hρ' (hsub hρ') E' hE').trans
        (heq ρ' hρ'U ρ hρU (hsub hρ') hρ E' E hE' hE)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hU), self_mem_nhdsWithin]
      with σ hσU hσ
    exact (key τ (mem_interior_iff_mem_nhds.2 hU) hτ).trans (key σ hσU hσ).symm
  exact ((isPreconnected_Icc.induction₂ (fun σ τ => P σ ↔ P τ) hloc
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
    ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩).1 hP₀).self_of_nhds ⟨hab.le, le_rfl⟩ h₁ D' hD'

end Canon.CurveFamily
