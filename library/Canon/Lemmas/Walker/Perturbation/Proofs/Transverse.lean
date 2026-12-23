/-
General position on the irreducible locus by an isotopy of the representations.
-/
import Canon.Lemmas.Walker.Perturbation.GeneralPosition
import Canon.Lemmas.Walker.Perturbation.Near
import Canon.Lemmas.Walker.Perturbation.Proofs.Lift

/-!
# General position on the irreducible locus

If the irreducible classes that come from a group meet those that come from finitely many others in
compact sets, a stratified isotopy that fixes all representations near the reducible ones makes the
first transverse to all the others.

## Main results

* `ComparisonTheorems.Walker.exists_isStratifiedIsotopy_transverse`
-/

open Function Matrix Set
open scoped ContDiff Manifold

namespace ComparisonTheorems.Walker

open SU2Rep (IsStandardGenerators irreducibleLocus)

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

/-- A moved restriction, moved further. -/
theorem IsMovedRestriction.mul {G : Type*} [Group G] {j : Γ →* G}
    {Φ Ψ : Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    {r : irreducibleLocus G → irreducibleLocus Γ} (hr : IsMovedRestriction j Φ r)
    {ψ : irreducibleLocus Γ → irreducibleLocus Γ}
    (hψ : ∀ ρ (hρ : SU2Rep.RepSpace.mk ρ ∈ irreducibleLocus Γ),
      SU2Rep.RepSpace.mk (Ψ ρ) = ψ ⟨SU2Rep.RepSpace.mk ρ, hρ⟩) :
    IsMovedRestriction j (Ψ * Φ) (ψ ∘ r) := by
  intro σ hσ
  have h := hr σ hσ
  have hm : SU2Rep.RepSpace.mk (Φ (σ.comp j)) ∈ irreducibleLocus Γ := h ▸ (r _).2
  exact (congrArg (fun x => (ψ x).1) (Subtype.ext h)).trans (hψ _ hm).symm

/-- **General position on the irreducible locus.**  Let the classes in the image of `f` meet those
in the image of each `k i` in a compact set.  A stratified isotopy that fixes the representations
near the reducible ones makes `f` transverse to all the `k i`. -/
theorem exists_isStratifiedIsotopy_transverse (hab : IsStandardGenerators a b)
    [SU2Rep.HasTraceCharts Γ (6 * g - 6)] {ι : Type*} [Finite ι] {m : ℕ} {n : ι → ℕ}
    {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin m)) A]
    [IsManifold (𝓡 m) ∞ A] {B : ι → Type*} [∀ i, TopologicalSpace (B i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (n i))) (B i)] [∀ i, IsManifold (𝓡 (n i)) ∞ (B i)]
    {f : A → irreducibleLocus Γ} {k : ∀ i, B i → irreducibleLocus Γ}
    (hf : ContMDiff (𝓡 m) (𝓡 (6 * g - 6)) ∞ f)
    (hk : ∀ i, ContMDiff (𝓡 (n i)) (𝓡 (6 * g - 6)) ∞ (k i)) (hfp : IsProperMap f)
    (hkp : ∀ i, IsProperMap (k i)) (hc : ∀ i, IsCompact {p : A × B i | f p.1 = k i p.2}) :
    ∃ (Ψ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ))
      (ψ : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ),
      IsStratifiedIsotopy Ψ ∧ Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ ∧
      (∀ ρ (hρ : SU2Rep.RepSpace.mk ρ ∈ irreducibleLocus Γ),
        SU2Rep.RepSpace.mk (Ψ 1 ρ) = ψ 1 ⟨SU2Rep.RepSpace.mk ρ, hρ⟩) ∧
      FixesNearReducible Ψ ∧
      ∀ i, Manifold.Transverse (𝓡 m) (𝓡 (n i)) (𝓡 (6 * g - 6)) (ψ 1 ∘ f) (k i) := by
  have : T2Space (SU2Rep.RepSpace Γ) := SU2Rep.t2Space_repSpace
  obtain ⟨ψ, hψ, ht⟩ := exists_isotopy_forall_transverse hf hk hfp hkp hc
  obtain ⟨Ψ, hΨ, hΨψ, hU⟩ := exists_isStratifiedIsotopy_lift hab hψ
  exact ⟨Ψ, ψ, hΨ, hψ, hΨψ, hU, ht⟩

end ComparisonTheorems.Walker
