/-
Sections without zeros of a vector bundle and the cohomology of the total space relative to the
deleted space.
-/
import Canon.Lemmas.RelativeCohomology.BundleSection
import Canon.Lemmas.RelativeCohomology.TripleExact

/-!
# Sections without zeros

A continuous section `σ` of a real vector bundle is homotopic to the zero section, through the
sections `t • σ`; if `σ` takes no zero value, it factors through the deleted space, where the
classes of the total space relative to the deleted space restrict to zero.

* `Bundle.map_zeroSectionMap_eq_map_section`: `s^* = σ^*` in cohomology, for the zero section `s`.
* `Bundle.map_section_map_id_eq_zero`: `σ^* (u|E) = 0` for a class `u` of `(E, E₀)` and a section
  `σ` without zeros.
-/

universe u v w

open AlgebraicTopology

namespace Bundle

variable {B : Type u} (F : Type v) (E : B → Type u) [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] (R : Type w) [CommRing R]

/-- **A section is homotopic to the zero section**: a continuous section `σ` of a real vector
bundle and the zero section `s` induce the same homomorphism in cohomology, by the homotopy
`t • σ`. -/
theorem map_zeroSectionMap_eq_map_section (n : ℕ) (σ : C(B, TotalSpace F E))
    (hσ : ∀ b, (σ b).proj = b) :
    relativeCohomology.map R R n (zeroSectionMap F E)
      (Set.mapsTo_empty _ _ : Set.MapsTo _ (∅ : Set B) (∅ : Set (TotalSpace F E))) =
      relativeCohomology.map R R n σ (Set.mapsTo_empty _ _) := by
  have h0 : ∀ b, (fiberScaling F E).comp
      (⟨fun p : unitInterval × B => (p.1, σ p.2), continuous_fst.prodMk
        (σ.continuous.comp continuous_snd)⟩ : C(unitInterval × B, unitInterval × TotalSpace F E))
      (0, b) = zeroSectionMap F E b := by
    intro b
    change (⟨(σ b).proj, ((0 : unitInterval) : ℝ) • (σ b).2⟩ : TotalSpace F E) = ⟨b, 0⟩
    rw [Set.Icc.coe_zero, zero_smul]
    have hb := hσ b
    generalize σ b = p at hb
    obtain ⟨b', x⟩ := p
    cases hb
    rfl
  have h1 : ∀ b, (fiberScaling F E).comp
      (⟨fun p : unitInterval × B => (p.1, σ p.2), continuous_fst.prodMk
        (σ.continuous.comp continuous_snd)⟩ : C(unitInterval × B, unitInterval × TotalSpace F E))
      (1, b) = σ b := by
    intro b
    change (⟨(σ b).proj, ((1 : unitInterval) : ℝ) • (σ b).2⟩ : TotalSpace F E) = σ b
    rw [Set.Icc.coe_one, one_smul]
  exact relativeCohomology.map_eq_of_homotopy R R n (Set.mapsTo_empty _ _)
    (Set.mapsTo_empty _ _) _ h0 h1 fun _ _ hx => absurd hx (Set.notMem_empty _)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] in
/-- **A class relative to the deleted space vanishes on a section without zeros**: for a class
`u` of the total space relative to the deleted space and a continuous map `σ` from the base into
the deleted space, the pull-back along `σ` of `u`, read as a class of the total space, is
zero. -/
theorem map_section_map_id_eq_zero (n : ℕ) (σ : C(B, TotalSpace F E))
    (hσ0 : ∀ b, σ b ∈ deletedSpace F E)
    (u : relativeCohomology R (TotalSpace F E) R (deletedSpace F E) n) :
    relativeCohomology.map R R n σ (Set.mapsTo_empty _ _)
      (relativeCohomology.map R R n (ContinuousMap.id _) (Set.mapsTo_empty _ _) u) = 0 := by
  have h := relativeCohomology.map_map R R n
    ((ContinuousMap.id (TotalSpace F E)).restrict (deletedSpace F E))
    (⟨fun b => ⟨σ b, hσ0 b⟩, σ.continuous.subtype_mk hσ0⟩ : C(B, ↥(deletedSpace F E)))
    (Set.mapsTo_preimage _ (∅ : Set (TotalSpace F E)))
    (Set.mapsTo_empty _ _ : Set.MapsTo _ (∅ : Set B) _)
    (relativeCohomology.map R R n (ContinuousMap.id _) (Set.mapsTo_empty _ _) u)
    (Set.mapsTo_empty _ _)
  rw [relativeCohomology.map_restrict_map_id, map_zero] at h
  exact h.symm

end Bundle
