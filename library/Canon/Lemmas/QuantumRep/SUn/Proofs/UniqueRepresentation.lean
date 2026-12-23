/-
The quantum SU(n) representation of a mapping class group is unique.
-/
import Canon.QuantumRep.SUn.Representation.Proofs.ClosedRepresentation
import Canon.QuantumRep.SUn.Representation.Proofs.FlatBundles

/-!
# The quantum `SU(n)` representation of level `k`

Andersen (*Asymptotic faithfulness*, Ann. of Math. 163 (2006), p. 1) gets the quantum representation
from the action of the mapping classes on the covariantly constant sections of the projectivised
Verlinde bundle. The library says what it means for a homomorphism to be this representation.
Exactly one homomorphism is.

## Main result

* `QuantumRep.SUn.QuantumModuli.existsUnique_isQuantumRepresentation`: existence and uniqueness.
-/

open AdditionalLemmas FurtherTheory.Faithful FlatConnection FurtherNotions.ClosedSurface
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
  {hμ : MarkingPreservesOrientation Sg.orientation μ} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- **Exactly one homomorphism is the quantum `SU(n)` representation of level `k`**, for each of
Hitchin's connections: for the mapping classes that fix the puncture, and in degree zero also for
the mapping class group of the closed surface. -/
theorem existsUnique_isQuantumRepresentation (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0))
    (hu : Q.IsProjectiveHitchinConnection k u) {P : Set S} [hP : Fact (MarksPuncture p P d)]
    (hPp : P ⊆ {p}) :
    ∃! ρ : Surface.Mod Sg.orientation P →* Equiv.Perm (Q.FlatProjectiveSection k u hu),
      Q.IsQuantumRepresentation k u Sg μ hg (one_le_two.trans hn) hμ hu ρ hPp := by
  refine existsUnique_of_exists_of_unique ?_ fun ρ ρ' h h' =>
    MonoidHom.ext fun φ => Equiv.ext fun x => ?_
  · obtain ⟨ρ, hρ⟩ := (hasFlatVerlindeBundles hd Q).exists_isQuantumRepresentation hu hg
      (one_le_two.trans hn) hμ
    obtain rfl | rfl := Set.subset_singleton_iff_eq.1 hPp
    · obtain rfl : d = 0 := not_not.1 fun h => hP.out h
      exact (exists_isQuantumRepresentation_closed hn hρ).imp fun _ h => h.1
    · exact ⟨ρ, hρ⟩
  · obtain ⟨f, hf, rfl⟩ : ∃ (f : Surface.diffeoGroup Sg.orientation {p})
        (hf : f.1 ∈ Surface.diffeoGroup Sg.orientation P), QuotientGroup.mk ⟨f.1, hf⟩ = φ := by
      obtain rfl | rfl := Set.subset_singleton_iff_eq.1 hPp
      · obtain ⟨_, f, f₀, e, -, rfl⟩ := exists_forgetsTo Sg p φ
        exact ⟨f, e ▸ f₀.2, congrArg _ (Subtype.ext e.symm)⟩
      · exact (QuotientGroup.mk_surjective φ).imp fun f hf => ⟨f.2, hf⟩
    obtain ⟨T, rfl⟩ := Quotient.exists_rep x
    obtain ⟨α, hα, ⟨Ψ⟩⟩ := h.2.1 (QuotientGroup.mk f)
    exact (h.2.2.1 f hf α hα Ψ T).2.trans (h'.2.2.1 f hf α hα Ψ T).2.symm

end QuantumRep.SUn.QuantumModuli

end
