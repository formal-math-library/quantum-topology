/-
Moving a collared parametrisation of a tangle by an ambient diffeotopy.
-/
import Canon.Lemmas.QuantumTrace.Unique.Diagram
import Canon.Lemmas.Skein.Wall.Ambient

/-!
# Moving a collared parametrisation

* `Skein.IsCollared.exists_isotopicB_comp`: the end `Φ 1` of an interior diffeotopy of the
  thickened surface which fixes the rectangles of a collared parametrisation near their ends
  carries it to a collared parametrisation, with shorter collars, of a stated tangle that is
  isotopic to the given one, for every state.
-/

open scoped Manifold ContDiff
open Set

universe u v t

noncomputable section

namespace Skein

open KRel

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F : Type v} {E : Type t} {lam : Surface.IdealTriangulation S F E} {n m : ℕ}

/-- **Moving a collared parametrisation.**  The end of an interior diffeotopy of the thickened
surface which fixes the rectangles near their ends carries a collared parametrisation of a
tangle to a collared parametrisation, of an isotopic stated tangle for every state.

The collars of the new parametrisation have the length `min δ ε`, where `δ` is the length of
the given collars and the diffeotopy fixes the rectangles up to the distance `ε` from their
ends; the isotopy is the family of the images under the maps of the diffeotopy. -/
theorem IsCollared.exists_isotopicB_comp
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {f : Fin m → F}
    {Φ : ℝ → S × ℝ → S × ℝ} (hΦ : IsInteriorDiffeotopy ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ)
    (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (hcol : IsCollared lam f a)
    {ε : ℝ} (hε : 0 < ε)
    (hfix : ∀ (j : Fin m) (b : Bool), ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ ε →
      ∀ s ∈ Icc (-1 : ℝ) 1, Φ 1 (a j (τ, s)) = a j (τ, s)) :
    ∃ hca' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => Φ 1 ∘ c i)
        (fun j => Φ 1 ∘ a j),
      IsCollared lam f (fun j => Φ 1 ∘ a j) ∧
        ∀ σ : Fin m → Bool → ℤˣ,
          (StatedTangle.ofParam hca σ).IsotopicB (StatedTangle.ofParam hca' σ) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨hca.comp_diffeotopy hΦ h11, ?_, fun σ => ?_⟩
  · obtain ⟨k, t, c₀, h₀, δ, ρ, hδ, hρ, hc, hdist, hform⟩ := hcol
    refine ⟨k, t, c₀, h₀, min δ ε, ρ, lt_min hδ hε, hρ,
      fun j b => ⟨(hc j b).1, ?_, (hc j b).2.2⟩, hdist, fun j b τ hτ hτδ s hs => ?_⟩
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (hc j b).1.le)
        (hc j b).2.1
    · show Φ 1 (a j (τ, s)) = _
      rw [hfix j b τ hτ (hτδ.trans (min_le_right _ _)) s hs]
      exact hform j b τ hτ (hτδ.trans (min_le_left _ _)) s hs
  · refine ⟨n, m, fun u i => Φ u ∘ c i, fun u j => Φ u ∘ a j, σ,
      hΦ.isSmoothBandDeformation_comp hca.1, fun u hu => hca.comp_diffeotopy hΦ hu, ?_, rfl⟩
    refine Prod.ext ?_ ?_
    · show bandSystemSet c a = bandSystemSet (fun i => Φ 0 ∘ c i) (fun j => Φ 0 ∘ a j)
      rw [TangleStack.bandSystemSet_comp, hΦ.zero, image_id]
    · show bandEnds a σ = bandEnds (fun j => Φ 0 ∘ a j) σ
      rw [hca.bandEnds_comp_diffeotopy hΦ h01]

end Skein
