/-
Representations of the classes fixing a point and of the group of the closed surface.
-/
import Canon.QuantumRep.SUn.MappingClassRep

/-!
# Quantum representations of the closed surface

Forgetting the point `p` maps the mapping classes fixing `p` onto those of the closed surface.
Composed with it, the quantum representation of the closed surface is that of the classes fixing
`p`.

## Main results

* `FurtherNotions.ClosedSurface.isQuantumRepresentation_singleton_iff`: the action of the classes
  fixing `p`.
* `FurtherNotions.ClosedSurface.isQuantumRepresentation_empty_iff`: the representations of the closed
  surface.
-/

noncomputable section

namespace FurtherNotions.ClosedSurface

open SharedLemmasB.ForgottenPoint AdditionalLemmas FlatConnection QuantumRep.SUn StableMappingClass
open scoped Manifold ContDiff MatrixGroups

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} {Sg : Surface.ClosedOriented S g} {p : S}
  {n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
  {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g} {hg : 2 ≤ g} {hn : 1 ≤ n}
  {hμ : MarkingPreservesOrientation Sg.orientation μ} {hu : Q.IsProjectiveHitchinConnection k u}

/-- The quantum representation of the classes fixing `p`: each acts as the translation by any
automorphism that it induces with any lift. -/
theorem isQuantumRepresentation_singleton_iff
    {ρ : Surface.Mod Sg.orientation ({p} : Set S) →* Equiv.Perm (Q.FlatProjectiveSection k u hu)} :
    Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu ρ ↔
      Q.HasFlatSections k u hu.toIsHitchinOperator ∧
        (∀ φ, ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α ∧
          Nonempty (Q.BundleLift fun m m' => m' = α • m)) ∧
        (∀ φ α, Surface.Mod.InducesExtensionAut Sg μ φ α →
          ∀ Ψ : Q.BundleLift fun m m' => m' = α • m,
            Descends (Q.proportional k u hu.toIsHitchinOperator) (Q.translate α Ψ) (ρ φ)) ∧
        ∀ φ h hh, IsProjectivelyLinear (Q.verlindeFibre k h hh) (Q.IsValueAt k u hu h) (ρ φ) := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ⟨?_, ?_⟩
  · intro h φ α hα Ψ
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact h f f.2 α hα Ψ
  · exact fun h f hf α hα Ψ => h _ α hα Ψ

/-- A homomorphism of the mapping class group of the closed surface is its quantum representation
exactly when it gives that of the classes fixing `p`. -/
theorem isQuantumRepresentation_empty_iff [Fact (MarksPuncture p (∅ : Set S) d)]
    {ρ : Surface.Mod Sg.orientation (∅ : Set S) →* Equiv.Perm (Q.FlatProjectiveSection k u hu)} :
    Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu ρ (Set.empty_subset _) ↔
      Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu
        (ρ.comp (forgetMarked Sg.orientation {p})) := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr
    ⟨fun h f _ α hα Ψ => h f (diffeoGroup_le_empty _ _ f.2) α hα Ψ,
      fun h f _ α hα Ψ => h f f.2 α hα Ψ⟩
    ⟨fun h φ => h _, fun h φ₀ => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_forgetsTo Sg p φ₀
  rw [← (forgetsTo_iff _ _).1 hφ]
  exact h φ

end FurtherNotions.ClosedSurface

end
