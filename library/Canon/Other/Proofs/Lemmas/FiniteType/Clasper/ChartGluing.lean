import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Charts
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DiscGluing

/-!
# Surgeries in disjoint charts which give space back

A surgery in space which gives space back by a map with compact support in an open set is carried
by an embedding of the set to such a surgery in a manifold, and the surgeries in finitely many
such charts with disjoint supports combine to one.

## Main results

* `Canon.Clasper.IsPositiveEmbeddingOn.exists_gluing_on`
* `Canon.Clasper.IsPositiveEmbeddingOn.exists_gluing_family_on`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Canon

open UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : ManifoldOrientation (𝓡 3) M} {κ : Type*} {τ σ : κ → Circle × ℂ → V} {φ : V → V} {B : Set V}

variable {g : V → M}

namespace Clasper.IsPositiveEmbeddingOn

omit [T2Space M] in
/-- An embedding of space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt (hg : IsPositiveEmbeddingOn o univ g) (p : V) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g p :=
  isLocalDiffeomorphAt_of_injOn isOpen_univ hg.2.1 hg.injOn
    (fun _ hy => (hg.preservesOrientationAt hy).bijective) (mem_univ p)

omit [T2Space M] in
/-- An embedding of space is an oriented disc. -/
theorem isOrientedDisc (hg : IsPositiveEmbeddingOn o univ g) : IsOrientedDisc o g :=
  .of_isOrientationPreserving (hg.1.comp (Homeomorph.Set.univ V).symm.isOpenEmbedding)
    hg.isLocalDiffeomorphAt fun p => hg.preservesOrientationAt (mem_univ p)

/-- A chart carries a surgery in space which gives space back, by a map which is the identity off
a compact set, to such a surgery in the manifold. -/
theorem exists_gluing (hg : IsPositiveEmbeddingOn o univ g)
    (h : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ)
    (hB : IsCompact B) (hτ : ∀ k, range (τ k) ⊆ B) (hfix : ∀ p ∉ B, φ p = p) :
    ∃ ψ : M → M, IsFramedSurgeryGluing o o (fun k => g ∘ τ k) (fun k => g ∘ σ k) ψ ∧
      (∀ p, ψ (g p) = g (φ p)) ∧ ∀ x ∉ g '' B, ψ x = x :=
  hg.isOrientedDisc.exists_gluing h hB hτ hfix

variable {U : Set V}

/-- An embedding of an open set carries a surgery in space which gives space back, by a map which
is the identity off a compact part of the set, to such a surgery in the manifold. -/
theorem exists_gluing_on (hg : IsPositiveEmbeddingOn o U g) (hU : IsOpen U) (hBU : B ⊆ U)
    (h : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ)
    (hB : IsCompact B) (hτ : ∀ k, range (τ k) ⊆ B) (hfix : ∀ p ∉ B, φ p = p) :
    ∃ ψ : M → M, IsFramedSurgeryGluing o o (fun k => g ∘ τ k) (fun k => g ∘ σ k) ψ ∧
      (∀ p ∈ U, ψ (g p) = g (φ p)) ∧ ∀ x ∉ g '' B, ψ x = x :=
  exists_gluing_of_injOn hU (fun _ _ => BoundarylessManifold.isInteriorPoint) hBU hg.injOn
    (fun _ hp => isLocalDiffeomorphAt_of_injOn hU hg.2.1 hg.injOn
      (fun _ hy => (hg.preservesOrientationAt hy).bijective) hp)
    (fun _ hp => hg.preservesOrientationAt hp) h hB hτ hfix

/-- The surgeries in embedded open sets with disjoint supports combine to one, which acts in each
set as the map of space wherever the other supports are missed. -/
theorem exists_gluing_family_on {ι : Type*} [Finite ι] {g : ι → V → M}
    (hg : ∀ i, IsPositiveEmbeddingOn o U (g i)) (hU : IsOpen U) (hBU : B ⊆ U)
    (hd : Pairwise fun i j => Disjoint (g i '' B) (g j '' B))
    (h : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ)
    (hB : IsCompact B) (hτ : ∀ k, range (τ k) ⊆ B) (hfix : ∀ p ∉ B, φ p = p) :
    ∃ σ' ψ, IsFramedSurgeryGluing o o (fun x : ι × κ => g x.1 ∘ τ x.2) σ' ψ ∧
      (∀ i, ∀ p ∈ U, (∀ k, p ∉ coreCircle (τ k)) → (∀ j, j ≠ i → g i p ∉ g j '' B) →
        ψ (g i p) = g i (φ p)) ∧
      ∀ x, (∀ i, x ∉ g i '' B) → ψ x = x := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι,
      ∃ σ' ψ, IsFramedSurgeryGluing o o (fun x : s × κ => g x.1 ∘ τ x.2) σ' ψ ∧
        (∀ i ∈ s, ∀ p ∈ U, (∀ k, p ∉ coreCircle (τ k)) → (∀ j ∈ s, j ≠ i → g i p ∉ g j '' B) →
          ψ (g i p) = g i (φ p)) ∧
        ∀ x, (∀ i ∈ s, x ∉ g i '' B) → ψ x = x by
    obtain ⟨σ', ψ, h1, h2, h3⟩ := key Finset.univ
    refine ⟨_, ψ, h1.reindex (κ := ι × κ)
      ⟨fun x => (⟨x.1, Finset.mem_univ _⟩, x.2), fun x => (x.1, x.2), fun _ => rfl, fun _ => rfl⟩,
      fun i p hpU hp ho => h2 i (Finset.mem_univ i) p hpU hp fun j _ => ho j,
      fun x hx => h3 x fun i _ => hx i⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty (↥(∅ : Finset ι) × κ) := ⟨fun x => Finset.notMem_empty _ x.1.2⟩
    refine ⟨isEmptyElim, id, ⟨⟨isEmptyElim, fun x => isEmptyElim x, inferInstance⟩, isEmptyElim,
      isEmptyElim, fun x => isEmptyElim x, contMDiffOn_id, injOn_id _, by simp,
      fun p _ => isOrientationPreserving_id o p, isEmptyElim, fun _ _ _ => Filter.map_id.ge⟩,
      fun i hi => absurd hi (Finset.notMem_empty i), fun _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨σ', ψ, h1, h2, h3⟩ := ih
    obtain ⟨χ, hχ, hχg, hχout⟩ := (hg a).exists_gluing_on hU hBU h hB hτ hfix
    have hne : ∀ i ∈ s, i ≠ a := fun i hi e => ha (e ▸ hi)
    have hrange : ∀ i k, range (g i ∘ τ k) ⊆ g i '' B := fun i k =>
      (range_comp (g i) (τ k)).trans_subset (image_mono (hτ k))
    obtain ⟨σ'', hc⟩ := hχ.combine_of_fixed h1
      (fun k x => (hd (hne x.1 x.1.2).symm).mono (hrange a k) (hrange x.1 x.2))
      fun x q => hχout _ (disjoint_left.1 (hd (hne x.1 x.1.2))
        (hrange x.1 x.2 (mem_range_self q)))
    let F : κ ⊕ ↥s × κ → ↥(insert a s) × κ :=
      Sum.elim (fun k => (⟨a, Finset.mem_insert_self a s⟩, k))
        fun x => (⟨x.1, Finset.mem_insert_of_mem x.1.2⟩, x.2)
    have hF : Bijective F := by
      refine ⟨?_, fun ⟨⟨i, hi⟩, k⟩ => ?_⟩
      · rintro (k | ⟨⟨i, hi⟩, k⟩) (k' | ⟨⟨i', hi'⟩, k'⟩) e <;>
          simp only [F, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Subtype.mk.injEq] at e
        · rw [e.2]
        · exact absurd (e.1 ▸ hi') ha
        · exact absurd (e.1 ▸ hi) ha
        · obtain ⟨rfl, rfl⟩ := e; rfl
      · rcases Finset.mem_insert.1 hi with rfl | hi'
        · exact ⟨.inl k, rfl⟩
        · exact ⟨.inr (⟨i, hi'⟩, k), rfl⟩
    refine ⟨σ'' ∘ (Equiv.ofBijective F hF).symm, ψ ∘ χ, ?_, fun i hi p hpU hp ho => ?_,
        fun x hx => ?_⟩
    · convert hc.reindex (Equiv.ofBijective F hF).symm using 1
      funext x
      obtain ⟨y, rfl⟩ := hF.2 x
      rw [comp_apply, show (Equiv.ofBijective F hF).symm (F y) = y from
        (Equiv.ofBijective F hF).symm_apply_apply y]
      cases y <;> rfl
    · show ψ (χ (g i p)) = _
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · rw [hχg p hpU]
        refine h3 _ fun j hj => ?_
        by_cases hpB : p ∈ B
        · exact disjoint_left.1 (hd (hne j hj).symm)
            (mem_image_of_mem _ (h.mem_support hτ hfix hpB hp))
        · rw [hfix p hpB]
          exact ho j (Finset.mem_insert_of_mem hj) (hne j hj)
      · rw [hχout _ (ho a (Finset.mem_insert_self a s) (hne i hi').symm)]
        exact h2 i hi' p hpU hp fun j hj hji => ho j (Finset.mem_insert_of_mem hj) hji
    · show ψ (χ x) = _
      rw [hχout x (hx a (Finset.mem_insert_self a s))]
      exact h3 x fun i hi => hx i (Finset.mem_insert_of_mem hi)

/-- The surgeries in charts with disjoint supports combine to one, which acts in each chart as
the map of space wherever the other supports are missed. -/
theorem exists_gluing_family {ι : Type*} [Finite ι] {g : ι → V → M}
    (hg : ∀ i, IsPositiveEmbeddingOn o univ (g i))
    (hd : Pairwise fun i j => Disjoint (g i '' B) (g j '' B))
    (h : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ)
    (hB : IsCompact B) (hτ : ∀ k, range (τ k) ⊆ B) (hfix : ∀ p ∉ B, φ p = p) :
    ∃ σ' ψ, IsFramedSurgeryGluing o o (fun x : ι × κ => g x.1 ∘ τ x.2) σ' ψ ∧
      (∀ i p, (∀ k, p ∉ coreCircle (τ k)) → (∀ j, j ≠ i → g i p ∉ g j '' B) →
        ψ (g i p) = g i (φ p)) ∧
      ∀ x, (∀ i, x ∉ g i '' B) → ψ x = x := by
  obtain ⟨σ', ψ, h', h2, h3⟩ :=
    exists_gluing_family_on hg isOpen_univ (subset_univ _) hd h hB hτ hfix
  exact ⟨σ', ψ, h', fun i p => h2 i p (mem_univ p), h3⟩

end Clasper.IsPositiveEmbeddingOn

end Canon
