import Canon.Geometry.Manifold.SmoothSingularChains.IntegralCohomology
import Canon.Lemmas.Manifold.CornerSimplices.FlatteningHomotopy
import Canon.Lemmas.Manifold.CornerSimplices.NullIntegrals

/-!
# Cochains with a given curvature on manifolds with boundary

An integral cocycle `c` on the smooth simplices of a manifold and a real cochain `h` whose
coboundary is the integral of a form minus `c` extend to the simplices that are smooth on the closed
simplex, with the same equation.

## Main results

* `Manifold.DeRhamPeriods.exists_cochains_closedSmoothChains`: the extension.
-/

open Finsupp Set SingularSubdivision
open scoped ContDiff Manifold

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

open Classical in
variable (I M k) in
/-- The smooth part of a chain: its terms at smooth simplices. -/
def smoothPart : SChain M k →ₗ[ℤ] SmoothSimplex I M k →₀ ℤ :=
  linearCombination ℤ fun σ => if h : IsSmoothOnSimplex I M k σ then single ⟨σ, h⟩ 1 else 0

/-- The smooth part of a smooth chain is the chain. -/
theorem smoothPart_toSChain (d : SmoothSimplex I M k →₀ ℤ) :
    smoothPart I M k (toSChain k d) = d := by
  suffices h : smoothPart I M k ∘ₗ toSChain k = LinearMap.id from LinearMap.congr_fun h d
  refine Finsupp.lhom_ext fun σ a => ?_
  rw [LinearMap.comp_apply, show toSChain (I := I) k (single σ a) = single ⟨σ.1, σ.continuous⟩ a
    from Finsupp.mapDomain_single, smoothPart, linearCombination_single, LinearMap.id_apply]
  exact (congrArg (a • ·) (dif_pos σ.2)).trans (Finsupp.smul_single_one _ a)

/-- A smooth chain is its smooth part. -/
theorem toSChain_smoothPart {c : SChain M k} (hc : c ∈ smoothChains I M k) :
    toSChain k (smoothPart I M k c) = c := by
  obtain ⟨d, rfl⟩ := exists_toSChain_eq hc
  rw [smoothPart_toSChain]

/-- **Extension of cochains to the simplices that are smooth on the closed simplex.** Let `c` be an
integral cocycle and `h` a real cochain with `δh = Ω - c` on smooth chains. Both extend to the
chains of simplices that are smooth on the closed simplex, so that the extension of `c` is a cocycle
and the same equation holds. -/
theorem exists_cochains_closedSmoothChains [IsManifold I ∞ M] (c : smoothCocycles I M (k + 1))
    (h : (SmoothSimplex I M (k + 1) →₀ ℤ) →+ ℝ)
    {Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 2)]→L[ℝ] ℝ}
    (hc : ∀ C, h (chainBoundary (k + 1) C) = chainIntegral I Ω C - (c.1 C : ℝ)) :
    ∃ (c' : SChain M (k + 2) →ₗ[ℤ] ℤ) (h' : SChain M (k + 1) →ₗ[ℤ] ℝ),
      (∀ C ∈ closedSmoothChains I M (k + 3), c' (sbdry M (k + 2) C) = 0) ∧
      (∀ C ∈ closedSmoothChains I M (k + 2),
        h' (sbdry M (k + 1) C) = formIntegral I Ω C - (c' C : ℝ)) ∧
      (∀ C, c' (toSChain (k + 2) C) = c.1 C) ∧ ∀ C, h' (toSChain (k + 1) C) = h C := by
  -- the cochains on smooth simplices, extended by zero
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : SChain M (k + 2) →ₗ[ℤ] ℤ, ∀ C, c₀ (toSChain (k + 2) C) = c.1 C :=
    ⟨c.1 ∘ₗ smoothPart I M (k + 2), fun C => congrArg c.1 (smoothPart_toSChain C)⟩
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : SChain M (k + 1) →ₗ[ℤ] ℝ, ∀ C, h₀ (toSChain (k + 1) C) = h C :=
    ⟨h.toIntLinearMap ∘ₗ smoothPart I M (k + 1), fun C => congrArg h (smoothPart_toSChain C)⟩
  obtain ⟨u, hu⟩ : ∃ u : SChain M (k + 1) →ₗ[ℤ] ℤ, ∀ C ∈ smoothChains I M (k + 1),
      u C = c₀ (flattenHomotopy M (k + 1) C) :=
    ⟨c₀ ∘ₗ flattenHomotopy M (k + 1) ∘ₗ toSChain (k + 1) ∘ₗ smoothPart I M (k + 1), fun C hC =>
      congrArg (fun D => c₀ (flattenHomotopy M (k + 1) D)) (toSChain_smoothPart hC)⟩
  obtain ⟨v, hv⟩ : ∃ v : SChain M k →ₗ[ℤ] ℝ, ∀ C ∈ smoothChains I M k,
      v C = h₀ (flattenHomotopy M k C) :=
    ⟨h₀ ∘ₗ flattenHomotopy M k ∘ₗ toSChain k ∘ₗ smoothPart I M k, fun C hC =>
      congrArg (fun D => h₀ (flattenHomotopy M k D)) (toSChain_smoothPart hC)⟩
  have hcδ : ∀ C ∈ smoothChains I M (k + 3), c₀ (sbdry M (k + 2) C) = 0 := fun C hC => by
    obtain ⟨D, rfl⟩ := exists_toSChain_eq hC
    rw [sbdry_toSChain, hc₀]
    exact LinearMap.congr_fun c.2 D
  have hhδ : ∀ C ∈ smoothChains I M (k + 2),
      h₀ (sbdry M (k + 1) C) = formIntegral I Ω C - (c₀ C : ℝ) := fun C hC => by
    obtain ⟨D, rfl⟩ := exists_toSChain_eq hC
    rw [formIntegral_eq_schainIntegral Ω hC, schainIntegral_toSChain, sbdry_toSChain, hh₀, hc₀, hc]
  refine ⟨c₀ ∘ₗ flattenChain M (k + 2) - u ∘ₗ sbdry M (k + 1),
    h₀ ∘ₗ flattenChain M (k + 1) + (Int.castAddHom ℝ).toIntLinearMap ∘ₗ u - v ∘ₗ sbdry M k,
    fun C hC => ?_, fun C hC => ?_, fun C => ?_, fun C => ?_⟩
  · show c₀ (flattenChain M (k + 2) (sbdry M (k + 2) C)) - u (sbdry M (k + 1) (sbdry M (k + 2) C)) =
      0
    rw [← sbdry_flattenChain, hcδ _ (flattenChain_mem_smoothChains hC), sbdry_sbdry, map_zero,
      sub_zero]
  · show h₀ (flattenChain M (k + 1) (sbdry M (k + 1) C)) + (u (sbdry M (k + 1) C) : ℝ) -
      v (sbdry M k (sbdry M (k + 1) C)) = formIntegral I Ω C -
        ((c₀ (flattenChain M (k + 2) C) - u (sbdry M (k + 1) C) : ℤ) : ℝ)
    rw [← sbdry_flattenChain, hhδ _ (flattenChain_mem_smoothChains hC),
      formIntegral_flattenChain hC, sbdry_sbdry, map_zero, Int.cast_sub]
    ring
  · have hS : toSChain (k + 2) C ∈ smoothChains I M (k + 2) := toSChain_mem C
    show c₀ (flattenChain M (k + 2) (toSChain (k + 2) C)) - u (sbdry M (k + 1) (toSChain _ C)) = _
    rw [← sub_add_cancel (flattenChain M (k + 2) (toSChain (k + 2) C)) (toSChain (k + 2) C),
      ← sbdry_flattenHomotopy, map_add, map_add, hcδ _ (flattenHomotopy_mem_smoothChains hS), hc₀,
      hu _ (sbdry_mem_smoothChains hS)]
    ring
  · have hS : toSChain (k + 1) C ∈ smoothChains I M (k + 1) := toSChain_mem C
    show h₀ (flattenChain M (k + 1) (toSChain (k + 1) C)) + (u (toSChain (k + 1) C) : ℝ) -
      v (sbdry M k (toSChain _ C)) = _
    rw [← sub_add_cancel (flattenChain M (k + 1) (toSChain (k + 1) C)) (toSChain (k + 1) C),
      ← sbdry_flattenHomotopy, map_add, map_add, hhδ _ (flattenHomotopy_mem_smoothChains hS), hh₀,
      hu _ hS, hv _ (sbdry_mem_smoothChains hS),
      formIntegral_flattenHomotopy (smoothChains_le_closedSmoothChains hS)]
    ring

end Manifold.DeRhamPeriods
