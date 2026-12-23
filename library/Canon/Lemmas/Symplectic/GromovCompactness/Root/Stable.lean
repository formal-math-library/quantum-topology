/-
A stable or collapsed root.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Recentre

/-!
# The root of the limit

At most two recentrings make the root non-constant, or stable by its points, or a constant disc
with at most one point, an interior one.  A constant root without points is only met before
recentring, so that its transformations do not depend on the index.

## Main result

* `IsCurveSetting.exists_stableRoot`: the root.
-/

open Set Filter Matrix
open scoped Manifold ContDiff

noncomputable section

namespace Symplectic.GromovCompactness

/-- A set is heavy, or has at most one point and none on the edge, or a point on the edge. -/
theorem nodeWeight_trichotomy (B : Finset (ℝ × ℝ)) :
    3 ≤ nodeWeight B ∨ (B.card ≤ 1 ∧ ∀ z ∈ B, z.1 ≠ 0) ∨ ∃ z ∈ B, z.1 = 0 := by
  by_cases hedge : ∃ z ∈ B, z.1 = 0
  · exact Or.inr (Or.inr hedge)
  push_neg at hedge
  rcases le_or_gt B.card 1 with hc | hc
  · exact Or.inr (Or.inl ⟨hc, hedge⟩)
  · left
    rw [nodeWeight, Finset.sum_congr rfl fun z hz => if_neg (hedge z hz), Finset.sum_const,
      smul_eq_mul]
    omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **The root of the limit.** -/
theorem IsCurveSetting.exists_stableRoot (h : IsCurveSetting L e Ω J) :
    ∃ ħ₀ > 0, ∀ ħ ∈ Ioc 0 ħ₀, ∀ (κ : ℕ → ℕ) (F : ℕ → OnePoint ℂ → X) (E₀ : ℕ → ℝ) (C : ℝ),
      IsDiscSequence L e Ω J κ F E₀ C →
      ∃ (ψ : ℕ → ℕ) (A : ℕ → GL (Fin 2) ℂ) (w w' : ℝ × ℝ → X) (B : Finset (ℝ × ℝ))
        (mass : ℝ × ℝ → ℝ), StrictMono ψ ∧ (∀ n, PreservesHalfSphere (A n)) ∧
        IsRootLimit L e Ω (J none) ħ (fun n x => F (ψ n) (A n • x)) (E₀ ∘ ψ) w w' B mass ∧
        (energyOn Ω e halfPlane w univ ≠ 0 ∨ 3 ≤ nodeWeight B ∨
          (B.card ≤ 1 ∧ ∀ z ∈ B, z.1 ≠ 0)) ∧
        (B = ∅ → energyOn Ω e halfPlane w univ = 0 → ∃ A₀, ∀ n, A n = A₀) := by
  obtain ⟨ħ₁, hħ₁, hfirst⟩ := h.exists_isRootLimit
  obtain ⟨ħ₂, hħ₂, hrec⟩ := h.exists_recentre
  refine ⟨min ħ₁ ħ₂, lt_min hħ₁ hħ₂, fun ħ hħ κ F E₀ C hF => ?_⟩
  have hħ' : ħ ∈ Ioc 0 ħ₂ := ⟨hħ.1, hħ.2.trans (min_le_right _ _)⟩
  obtain ⟨ψ, A, w, w', B, mass, hψ, hA, hroot⟩ := hfirst ħ (hħ.2.trans (min_le_left _ _)) κ F E₀ C hF
  by_cases hdone : energyOn Ω e halfPlane w univ ≠ 0 ∨ 3 ≤ nodeWeight B ∨
      (B.card ≤ 1 ∧ ∀ z ∈ B, z.1 ≠ 0)
  · exact ⟨ψ, fun _ => A, w, w', B, mass, hψ, fun _ => hA, hroot, hdone, fun _ _ => ⟨A, fun _ => rfl⟩⟩
  simp only [not_or] at hdone
  obtain ⟨z, hz, hz0⟩ := ((nodeWeight_trichotomy B).resolve_left hdone.2.1).resolve_left hdone.2.2
  -- first recentring
  have hF₁ := (hF.comp hψ.tendsto_atTop).comp_smul fun _ => hA
  obtain ⟨ψ₁, A₁, w₁, w₁', B₁, mass₁, hψ₁, hA₁, hroot₁, hcase₁⟩ :=
    hrec ħ hħ' _ _ _ C w w' B mass hF₁ hroot z hz hz0
  simp only [Function.comp_apply, ← mul_smul] at hroot₁
  by_cases hdone₁ : energyOn Ω e halfPlane w₁ univ ≠ 0 ∨ 3 ≤ nodeWeight B₁ ∨
      (B₁.card ≤ 1 ∧ ∀ z ∈ B₁, z.1 ≠ 0)
  · refine ⟨ψ ∘ ψ₁, fun n => A * A₁ n, w₁, w₁', B₁, mass₁, hψ.comp hψ₁, fun n => hA.mul (hA₁ n),
      hroot₁, hdone₁, fun hB hE => ?_⟩
    have := (hcase₁.resolve_left (not_not.2 hE)).1
    simp [hB, nodeWeight] at this
  simp only [not_or] at hdone₁
  have hweight := (hcase₁.resolve_left hdone₁.1).1
  obtain ⟨z₁, hz₁, hz₁0⟩ :=
    ((nodeWeight_trichotomy B₁).resolve_left hdone₁.2.1).resolve_left hdone₁.2.2
  have hcard : 2 ≤ B₁.card := by
    by_contra hlt
    obtain rfl : B₁ = {z₁} := (Finset.eq_singleton_iff_unique_mem.2
      ⟨hz₁, fun y hy => Finset.card_le_one.1 (by omega) y hy z₁ hz₁⟩)
    simp [nodeWeight, hz₁0] at hweight
  -- second recentring
  have hF₂ := (hF.comp (hψ.comp hψ₁).tendsto_atTop).comp_smul fun n => hA.mul (hA₁ n)
  obtain ⟨ψ₂, A₂, w₂, w₂', B₂, mass₂, hψ₂, hA₂, hroot₂, hcase₂⟩ :=
    hrec ħ hħ' _ _ _ C w₁ w₁' B₁ mass₁ hF₂ hroot₁ z₁ hz₁ hz₁0
  simp only [Function.comp_apply, ← mul_smul] at hroot₂
  refine ⟨ψ ∘ ψ₁ ∘ ψ₂, fun n => A * A₁ (ψ₂ n) * A₂ n, w₂, w₂', B₂, mass₂,
    hψ.comp (hψ₁.comp hψ₂), fun n => (hA.mul (hA₁ _)).mul (hA₂ n), hroot₂,
    hcase₂.imp_right fun h2 => Or.inl (h2.2 hcard), fun hB hE => ?_⟩
  have := (hcase₂.resolve_left (not_not.2 hE)).1
  simp [hB, nodeWeight] at this

end Symplectic.GromovCompactness
