/-
Facts on the closures of stable pure braids and their γ_n-equivalence that the tests of the
Goussarov groups of string links use: the strand with two kinks is a closure and is
γ_n-equivalent to the straight strand, two strands linked once are a closure, framed closures
that are related are γ_n-equivalent, the relation is symmetric, all closures are γ_1-equivalent,
and the relations become finer as `n` grows.
-/
import Canon.Tangle.GammaEquivalence
import Canon.Lemmas.Tangle.ShortCircuitScalar
import Canon.Lemmas.Tangle.ColouredBraidKink

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- One component. The strand with two kinks, the inverse of the twist taken twice, is the
closure of a stable pure braid: of the full twist `σ₀²` of the first two of three strands. -/
theorem twist_inv_app_sq_mem_range_framedStableShortCircuitClosure :
    FT.twist.inv.app (of [true]) ≫ FT.twist.inv.app (of [true]) ∈
      Set.range (framedStableShortCircuitClosure 1) := by
  have hb : Braid.BraidGroup.σ (n := (2 * 1 + 1) * 1) ⟨0, by norm_num⟩ ^ 2 ∈
      Braid.PureBraidGroup ((2 * 1 + 1) * 1) := Braid.PureBraidGroup.σ_sq_mem _
  exact ⟨Braid.StablePureBraidGroup.of 1 1 ⟨_, hb⟩, zigzag_colouredBraid_σ_zero_sq _ _ rfl hb⟩

/-- Two components. Two strands linked once, the braiding of two strands directed downwards
taken twice, are the closure of a stable pure braid: of the full twist `σ₀²` of two strands. -/
theorem braiding_sq_mem_range_framedStableShortCircuitClosure :
    (β_ (of [true]) (of [true])).hom ≫ (β_ (of [true]) (of [true])).hom ∈
      Set.range (framedStableShortCircuitClosure 2) := by
  have hb : Braid.BraidGroup.σ (n := (2 * 0 + 1) * 2) ⟨0, by norm_num⟩ ^ 2 ∈
      Braid.PureBraidGroup ((2 * 0 + 1) * 2) := Braid.PureBraidGroup.σ_sq_mem _
  refine ⟨Braid.StablePureBraidGroup.of 2 0 ⟨_, hb⟩, ?_⟩
  refine ((Category.id_comp _).trans (Category.comp_id _)).trans ?_
  refine (colouredBraid_σ_zero_sq true true [] _ _ rfl hb).trans ?_
  exact (whiskerRight_id _).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- Framed closures that are related are γ_n-equivalent string links: no turn of the framings
is needed. -/
theorem IsGammaEquivalent.of_framed {m n : ℕ}
    {L₁ L₂ : of (List.replicate m true) ⟶ of (List.replicate m true)}
    (h : IsGammaEquivalent.Framed m n L₁ L₂) : IsGammaEquivalent m n L₁ L₂ := by
  refine ⟨0, 0, ?_⟩
  rw [strandTwists_zero]
  exact (Category.comp_id L₁).symm ▸ (Category.comp_id L₂).symm ▸ h

/-- γ_n-equivalence is symmetric. -/
theorem IsGammaEquivalent.symm {m n : ℕ}
    {L₁ L₂ : of (List.replicate m true) ⟶ of (List.replicate m true)}
    (h : IsGammaEquivalent m n L₁ L₂) : IsGammaEquivalent m n L₂ L₁ := by
  obtain ⟨a₁, a₂, x₁, x₂, h₁, h₂, hx⟩ := h
  refine ⟨a₂, a₁, x₂, x₁, h₂, h₁, ?_⟩
  have h := Subgroup.inv_mem _ hx
  rwa [mul_inv_rev, inv_inv] at h

/-- One component. The strand with two kinks is γ_n-equivalent to the straight strand for every
`n`: two full turns of the framing undo the kinks. -/
theorem isGammaEquivalent_twist_inv_app_sq_id (n : ℕ) :
    IsGammaEquivalent 1 n (FT.twist.inv.app (of [true]) ≫ FT.twist.inv.app (of [true]))
      (𝟙 (of [true])) := by
  have h1 : (FT.twist.inv.app (of [true]) ≫ FT.twist.inv.app (of [true])) ≫
      strandTwists 1 (fun _ => 2) = framedStableShortCircuitClosure 1 1 := by
    rw [strandTwists_one, strandTwistAut_zpow_two_hom, Category.assoc,
      Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    exact (framedStableShortCircuitClosure_one 1).symm
  have h2 : 𝟙 (of [true]) ≫ strandTwists 1 0 = framedStableShortCircuitClosure 1 1 := by
    rw [strandTwists_zero]
    exact (Category.comp_id _).trans (framedStableShortCircuitClosure_one 1).symm
  refine ⟨fun _ => 2, 0, 1, 1, h1.symm, h2.symm, ?_⟩
  rw [mul_inv_cancel]
  exact Subgroup.one_mem _

/-- Any two closures of stable pure braids are γ_1-equivalent. -/
theorem isGammaEquivalent_one_of_mem_range {m : ℕ}
    {L₁ L₂ : of (List.replicate m true) ⟶ of (List.replicate m true)}
    (h₁ : L₁ ∈ Set.range (framedStableShortCircuitClosure m))
    (h₂ : L₂ ∈ Set.range (framedStableShortCircuitClosure m)) : IsGammaEquivalent m 1 L₁ L₂ := by
  obtain ⟨x₁, h₁⟩ := h₁
  obtain ⟨x₂, h₂⟩ := h₂
  exact IsGammaEquivalent.of_framed ⟨x₁, x₂, h₁, h₂, Subgroup.mem_top _⟩

/-- The relations become finer as the index grows. -/
theorem isGammaEquivalent_of_le {m n n' : ℕ} (h : n' ≤ n)
    {L₁ L₂ : of (List.replicate m true) ⟶ of (List.replicate m true)}
    (h12 : IsGammaEquivalent m n L₁ L₂) : IsGammaEquivalent m n' L₁ L₂ := by
  obtain ⟨a₁, a₂, x₁, x₂, h₁, h₂, hx⟩ := h12
  exact ⟨a₁, a₂, x₁, x₂, h₁, h₂, Subgroup.lowerCentralSeries_antitone _ (by omega) hx⟩

end FT

end TangleB
