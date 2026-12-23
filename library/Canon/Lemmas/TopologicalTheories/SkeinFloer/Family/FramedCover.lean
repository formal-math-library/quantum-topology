/-
Charts cover the intersection of the framed Lagrangians of a rigid splitting.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.FramedFamily
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.CleanIntersection

/-!
# Charts cover the intersection

When the first-order deformations of every representation of the group of the space are
conjugations, the framed pair is clean along the intersection, so single charts cover it and one
family of charts has an open set of critical points with connected fibres over it.

## Main results

* `FarTopology.SkeinFloer.SplittingMarking.exists_charts_of_rigid`
-/

open Matrix CharacterVariety Set Manifold3 TrivSqZeroExt TopologicalSpace

open scoped MatrixGroups DualNumber

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}

/-- **Charts cover the intersection of a rigid splitting**, singly and as one family with
connected fibres. -/
theorem SplittingMarking.exists_charts_of_rigid (h : IsHeegaardSplitting g U₀ U₁)
    (μ : SplittingMarking g U₀ U₁)
    (hrig : ∀ (ρ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ))
      (σ : FundamentalGroup Y μ.base.1 →* SL(2, DualNumber ℂ)),
      (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A) :
    (∀ x : μ.framedPair.intersection, ∃ c : ChartFamily μ.framedPair,
      c.paramDim = 0 ∧ x ∈ range c.toIntersection) ∧
    ∃ (c : ChartFamily μ.framedPair) (S : Opens c.crit),
      (∀ x : μ.framedPair.intersection, ∃ z ∈ S, c.toIntersection z = x) ∧
      IsOpenMap (fun z : S => c.toIntersection z.1) ∧
      ∀ x, IsPreconnected ((fun z : S => c.toIntersection z.1) ⁻¹' {x}) := by
  obtain ⟨-, e, he⟩ := exists_homeomorph_intersection μ h
  have hclean : ∀ x ∈ μ.framedPair.fst ∩ μ.framedPair.snd, ∃ k,
      IsCleanAt μ.framedPair k x := fun x hx => by
    let _ := repTopology (FundamentalGroup Y μ.base.1)
    have hx' : ∀ s, matrixAt x s = (e.symm ⟨x, hx⟩ (μ.spaceGenerator s)).1 := fun s =>
      (congrArg (fun y : μ.framedPair.intersection => matrixAt y.1 s)
        (e.apply_symm_apply ⟨x, hx⟩).symm).trans (he _ s)
    exact ⟨_, isCleanAt_framedPair h μ _
      (fun σ hσ => (hrig _ σ hσ).imp fun _ hA => hA.2) hx'⟩
  exact ⟨μ.exists_chart_of_mem_intersection hclean, μ.exists_family_connected_fibres hclean⟩

end FarTopology.SkeinFloer

end
