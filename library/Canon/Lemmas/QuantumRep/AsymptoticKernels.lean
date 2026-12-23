/-
Asymptotic faithfulness through the kernels of the quantum representations.
-/
import Canon.QuantumRep.SUn.MappingClassRep

/-!
# Asymptotic faithfulness and kernels

The quantum `SU(n)` representations of all levels are asymptotically faithful exactly when a
mapping class of the closed surface that is the image of an element of the kernel at every level
is the identity.  Where they represent the mapping class group of the closed surface itself, their
kernels meet in the identity.

## Main results

* `QuantumRep.SUn.QuantumModuli.isAsymptoticallyFaithful_iff_iInf_map_ker`
* `QuantumRep.SUn.QuantumModuli.isAsymptoticallyFaithful_iff_iInf_ker`
-/

open FlatConnection StableMappingClass
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

open AdditionalLemmas

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g} {hg : 2 ≤ g} {hn : 1 ≤ n}
  {hμ : MarkingPreservesOrientation Sg.orientation μ}
  {v : ℕ+ → (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({x : Q.Total // Q.proj x ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
      ({x : Q.Total // Q.proj x ∈ irreducibleModuli g n d} → ℂ)}
  {hv : ∀ k, Q.IsProjectiveHitchinConnection k (v k)}

/-- The representations of all levels are **asymptotically faithful** exactly when the images of
their kernels in the mapping class group of the closed surface have only the identity in common. -/
theorem isAsymptoticallyFaithful_iff_iInf_map_ker {P : Set S} {hP : P ⊆ {p}}
    [Fact (MarksPuncture p P d)]
    {ρ : ∀ k, Surface.Mod Sg.orientation P →* Equiv.Perm (Q.FlatProjectiveSection k (v k) (hv k))}
    (hρ : ∀ k, Q.IsQuantumRepresentation k (v k) Sg μ hg hn hμ (hv k) (ρ k) hP) :
    Q.IsAsymptoticallyFaithful Sg μ hρ ↔
      ⨅ k, (ρ k).ker.map (forgetMarked Sg.orientation P) = ⊥ := by
  have himage (φ : Surface.Mod Sg.orientation P) (φ₀ : Surface.Mod Sg.orientation ∅) :
      (∃ (f : Surface.diffeoGroup Sg.orientation P) (f₀ : Surface.diffeoGroup Sg.orientation ∅),
        (f₀ : S ≃ₜ S) = f ∧ QuotientGroup.mk f = φ ∧ QuotientGroup.mk f₀ = φ₀) ↔
        forgetMarked Sg.orientation P φ = φ₀ := by
    induction φ using QuotientGroup.induction_on with | H f =>
    refine ⟨?_, fun h => ⟨f, _, rfl, rfl, h⟩⟩
    rintro ⟨f', f₀, h, hf, rfl⟩
    rw [← hf]
    exact congrArg QuotientGroup.mk (Subtype.ext h.symm)
  simp only [Subgroup.eq_bot_iff_forall, Subgroup.mem_iInf, Subgroup.mem_map, MonoidHom.mem_ker]
  refine forall_congr' fun φ₀ => ?_
  simp only [himage]
  rw [not_imp_comm]
  simp only [not_exists, not_forall, not_not, exists_prop]
  exact imp_congr_left (forall_congr' fun k => exists_congr fun φ => and_comm)

/-- Representations of the mapping class group of the closed surface itself are **asymptotically
faithful** exactly when their kernels have only the identity in common. -/
theorem isAsymptoticallyFaithful_iff_iInf_ker [Fact (MarksPuncture p (∅ : Set S) d)]
    {ρ : ∀ k, Surface.Mod Sg.orientation (∅ : Set S) →*
      Equiv.Perm (Q.FlatProjectiveSection k (v k) (hv k))}
    (hρ : ∀ k, Q.IsQuantumRepresentation k (v k) Sg μ hg hn hμ (hv k) (ρ k)
      (Set.empty_subset {p})) :
    Q.IsAsymptoticallyFaithful Sg μ hρ ↔ ⨅ k, (ρ k).ker = ⊥ := by
  have hid : forgetMarked Sg.orientation (∅ : Set S) = MonoidHom.id _ :=
    MonoidHom.ext fun φ => by
      induction φ using QuotientGroup.induction_on with | H f => rfl
  simp only [isAsymptoticallyFaithful_iff_iInf_map_ker hρ, hid, Subgroup.map_id]

end QuantumRep.SUn.QuantumModuli

end
