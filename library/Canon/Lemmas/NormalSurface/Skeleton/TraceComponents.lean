/-
The curves in which pieces meet the boundary of the tetrahedron, as the components of their union.
-/
import Canon.Lemmas.NormalSurface.OctagonCut
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The traces of pieces as components

A piece meets the boundary of its tetrahedron in a circle.  A map that carries the union of a
finite disjoint family of continua injectively onto that of another carries each member onto a
member.

## Main results

* `NormalSurface.isConnected_inter_simplexBoundary`: the trace of a piece is connected.
* `NormalSurface.exists_equiv_image_eq`: the matching of the members.
-/

open Set Metric

namespace NormalSurface

/-- **The trace of a piece on the boundary of the tetrahedron is connected.** -/
theorem isConnected_inter_simplexBoundary {P : Set (stdSimplex ℝ (Fin 4))}
    (h : IsNormalDisc P ∨ IsOctagon P) : IsConnected (P ∩ simplexBoundary) := by
  obtain ⟨A, B, hcut, -, -⟩ := h.elim IsNormalDisc.isGoodCut IsOctagon.isGoodCut
  obtain ⟨e, he⟩ := hcut.disc
  have hsph : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two) 0
      zero_le_one
  have : ConnectedSpace (sphere (0 : ℂ) 1) := isConnected_iff_connectedSpace.1 hsph
  let r : sphere (0 : ℂ) 1 → stdSimplex ℝ (Fin 4) := fun z =>
    e.symm ⟨z, sphere_subset_closedBall z.2⟩
  have hr : Continuous r :=
    continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hrange : range r = P ∩ simplexBoundary := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(e.symm _).2, (he _).2 (by
        rw [e.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 z.2)⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨⟨e ⟨x, hx⟩, mem_sphere_zero_iff_norm.2 ((he ⟨x, hx⟩).1 hxS)⟩, by simp [r]⟩
  rw [← hrange]
  exact isConnected_range hr

/-- A connected set in a finite disjoint union of compact sets lies in one of them. -/
theorem exists_subset_of_isConnected {Y κ : Type*} [TopologicalSpace Y] [T2Space Y] [Finite κ]
    {C : κ → Set Y} (hC : ∀ j, IsCompact (C j))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) {A : Set Y} (hA : IsConnected A)
    (hsub : A ⊆ ⋃ j, C j) : ∃ j, A ⊆ C j := by
  obtain ⟨y, hy⟩ := hA.nonempty
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
  refine ⟨j, fun z hz => ?_⟩
  have hcl : IsClosed (⋃ i ∈ ({j}ᶜ : Set κ), C i) :=
    (toFinite _).isClosed_biUnion fun i _ => (hC i).isClosed
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hA.isPreconnected _ _ (hC j).isClosed hcl
      (fun w hw => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hw)
        rcases eq_or_ne i j with rfl | hij
        · exact Or.inl hi
        · exact Or.inr (mem_biUnion hij hi))
      (by
        refine eq_empty_of_forall_notMem fun w hw => ?_
        obtain ⟨i, hij, hi⟩ := mem_iUnion₂.1 hw.2.2
        exact Set.disjoint_left.1 (hd (Ne.symm hij)) hw.2.1 hi) with h | h
  · exact h hz
  · obtain ⟨i, hij, hi⟩ := mem_iUnion₂.1 (h hy)
    exact absurd hi (Set.disjoint_left.1 (hd (Ne.symm hij)) hj)

/-- **An injective map of a finite disjoint union of continua onto another matches the members.** -/
theorem exists_equiv_image_eq {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Finite ι] [Finite κ] {C : ι → Set X} {C' : κ → Set Y}
    (hC : ∀ i, IsCompact (C i)) (hCc : ∀ i, IsConnected (C i))
    (hC' : ∀ j, IsCompact (C' j)) (hC'c : ∀ j, IsConnected (C' j))
    (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (hd' : Pairwise fun i j => Disjoint (C' i) (C' j)) {f : X → Y}
    (hf : ContinuousOn f (⋃ i, C i)) (hinj : InjOn f (⋃ i, C i))
    (himg : f '' (⋃ i, C i) = ⋃ j, C' j) :
    ∃ σ : ι ≃ κ, ∀ i, f '' C i = C' (σ i) := by
  have hfi : ∀ i, ContinuousOn f (C i) := fun i => hf.mono (subset_iUnion C i)
  have hdimg : Pairwise fun i j => Disjoint (f '' C i) (f '' C j) := fun i j hij =>
    Set.disjoint_left.2 fun _ ⟨a, ha, hay⟩ ⟨b, hb, hby⟩ => Set.disjoint_left.1 (hd hij) ha
      (hinj (mem_iUnion_of_mem i ha) (mem_iUnion_of_mem j hb) (hay.trans hby.symm) ▸ hb)
  have hsub : ∀ i, ∃ j, f '' C i ⊆ C' j := fun i =>
    exists_subset_of_isConnected hC' hd' ((hCc i).image f (hfi i))
      (himg ▸ image_mono (subset_iUnion C i))
  have hsub' : ∀ j, ∃ i, C' j ⊆ f '' C i := fun j =>
    exists_subset_of_isConnected (fun i => (hC i).image_of_continuousOn (hfi i)) hdimg (hC'c j)
      (by rw [← image_iUnion, himg]; exact subset_iUnion C' j)
  choose σ hσ using hsub
  choose ρ hρ using hsub'
  have hρσ : ∀ i, ρ (σ i) = i := fun i => by
    by_contra hne
    obtain ⟨x, hx⟩ := (hCc i).nonempty
    have hfx := mem_image_of_mem f hx
    exact Set.disjoint_left.1 (hdimg hne) (hρ _ (hσ i hfx)) hfx
  have hσρ : ∀ j, σ (ρ j) = j := fun j => by
    by_contra hne
    obtain ⟨y, hy⟩ := (hC'c j).nonempty
    exact Set.disjoint_left.1 (hd' hne) (hσ _ (hρ j hy)) hy
  refine ⟨⟨σ, ρ, hρσ, hσρ⟩, fun i => (hσ i).antisymm ?_⟩
  have h := hρ (σ i)
  rwa [hρσ i] at h

end NormalSurface
