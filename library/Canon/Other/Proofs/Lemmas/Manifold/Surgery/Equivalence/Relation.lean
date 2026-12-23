import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Displacement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Exchange

/-!
# Surgery equivalence is an equivalence relation

The empty surgery gives a manifold back, the exchange of circles reads a surgery backwards, and
two successive surgeries are one after the cores of the second have been moved off the new cores
of the first.

## Main results

* `Canon.IsSurgeryEquivalent.refl`, `symm`, `trans`
* `Canon.IsSurgeryGood.of_isSurgeryEquivalent`
* `Canon.IsSurgeryEquivalent.exists_tubes_avoiding`: a surgery can be made along tubes missing
  finitely many points.
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon

/-- An exchange along no tubes. -/
theorem isSurgeryExchange_elim0 {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N} {f : M → N}
    (hb : Bijective f) (hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (ho : ∀ x, PreservesOrientationAt o o' f x) :
    IsSurgeryExchange o o' (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) f where
  source_tubes := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  target_tubes := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  isLocalDiffeomorphAt x _ := hl x
  injOn := hb.injective.injOn
  image_compl := by simp [tubeCores, hb.surjective.range_eq]
  preservesOrientation x _ := ho x
  exchange i := i.elim0

/-- Surgery on the empty manifold gives the empty manifold. -/
theorem IsSurgeryExchange.isEmpty {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}
    {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
    {τ : Fin n → ℝ × ℂ → M} {σ : Fin n → ℝ × ℂ → N} {ψ : M → N}
    (h : IsSurgeryExchange o o' τ σ ψ) [IsEmpty M] : IsEmpty N := by
  refine ⟨fun y => ?_⟩
  by_cases hy : y ∈ tubeCores σ
  · obtain ⟨i, -⟩ := mem_iUnion.1 hy
    exact isEmptyElim (τ i (0, 0))
  · obtain ⟨x, -, -⟩ := h.image_compl.ge hy
    exact isEmptyElim x

variable {M N P : ClosedOrientedManifold 3}

/-- Two empty manifolds are surgery equivalent. -/
theorem isSurgeryEquivalent_of_isEmpty [IsEmpty M.carrier] [IsEmpty N.carrier] :
    IsSurgeryEquivalent M N :=
  ⟨0, _, _, _, isSurgeryExchange_elim0 (f := (isEmptyElim : M.carrier → N.carrier))
    ⟨fun x => isEmptyElim x, fun y => isEmptyElim y⟩ (fun x => isEmptyElim x)
    fun x => isEmptyElim x⟩

namespace IsSurgeryEquivalent

/-- Surgery equivalence is reflexive. -/
theorem refl (M : ClosedOrientedManifold 3) : IsSurgeryEquivalent M M :=
  ⟨0, _, _, _, isSurgeryExchange_elim0 bijective_id
    (Diffeomorph.refl (𝓡 3) M.carrier ∞).isLocalDiffeomorph fun _ => preservesOrientationAt_id _⟩

/-- Surgery equivalence is symmetric. -/
theorem symm (h : IsSurgeryEquivalent M N) : IsSurgeryEquivalent N M := by
  obtain ⟨n, τ, σ, ψ, g⟩ := h
  rcases isEmpty_or_nonempty M.carrier with hM | hM
  · have := g.isEmpty
    exact isSurgeryEquivalent_of_isEmpty
  · exact ⟨n, σ, τ, _, g.symm⟩

/-- Surgery equivalence is transitive. -/
theorem trans (h : IsSurgeryEquivalent M N) (h' : IsSurgeryEquivalent N P) :
    IsSurgeryEquivalent M P := by
  obtain ⟨n, τ, σ, ψ, g⟩ := h
  obtain ⟨m, τ', σ', ψ', g'⟩ := h'
  rcases isEmpty_or_nonempty M.carrier with hM | hM
  · have := g.isEmpty
    have := g'.isEmpty
    exact isSurgeryEquivalent_of_isEmpty
  have : Nonempty N.carrier := by
    obtain ⟨x⟩ := hM
    exact ⟨ψ x⟩
  have : Nonempty P.carrier := ⟨ψ' (Classical.arbitrary _)⟩
  obtain ⟨f, hfb, hfl, hfo, hfd⟩ :=
    g'.source_tubes.exists_displacement N.orientation g.target_tubes
  have g'' := (g'.symm.comp_diffeomorphism hfb hfl hfo).symm (M := P.carrier)
  obtain ⟨δ, δ', hδ, hδ', hne⟩ := g.target_tubes.exists_shrink_disjoint g''.source_tubes
    (tubeCores_comp f τ' ▸ hfd.symm)
  exact ⟨n + m, _, _, _, (g.shrink hδ).trans_of_disjoint (g''.shrink hδ') hne⟩

/-- A surgery can be made along tubes missing any finite set. -/
theorem exists_tubes_avoiding (h : IsSurgeryEquivalent M N) [Nonempty M.carrier]
    {X : Set M.carrier} (hX : X.Finite) :
    ∃ (n : ℕ) (τ : Fin n → ℝ × ℂ → M.carrier) (σ : Fin n → ℝ × ℂ → N.carrier)
      (ψ : M.carrier → N.carrier),
      IsSurgeryExchange M.orientation N.orientation τ σ ψ ∧ ∀ i p, τ i p ∉ X := by
  obtain ⟨n, τ, σ, ψ, g⟩ := h
  have : Nonempty N.carrier := ⟨ψ (Classical.arbitrary _)⟩
  obtain ⟨f, hfb, hfl, hfo, hfd⟩ := g.source_tubes.exists_displacement_of_avoiding
    M.orientation (g.source_tubes.exists_disc_avoiding_finite hX)
  have g' := (g.symm.comp_diffeomorphism hfb hfl hfo).symm (M := N.carrier)
  obtain ⟨δ, hδ, hin⟩ := g'.source_tubes.exists_shrink_subset hX.isClosed.isOpen_compl
    (tubeCores_comp f τ ▸ disjoint_left.1 hfd)
  exact ⟨n, _, _, _, g'.shrink hδ, hin⟩

end IsSurgeryEquivalent

/-- Goodness passes along surgery equivalence. -/
theorem IsSurgeryGood.of_isSurgeryEquivalent (hM : IsSurgeryGood M)
    (h : IsSurgeryEquivalent M N) : IsSurgeryGood N := fun _ hP => hM _ (h.trans hP)

end Canon
