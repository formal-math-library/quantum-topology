/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Components
import Canon.Lemmas.Surface.EdgeGluingComponents
import Canon.Lemmas.Surface.PuncturedBorderedClopen
import Canon.Lemmas.Surface.PuncturedBorderedComponents

/-!
# Müller's basis theorem is reduced to connected surfaces

A punctured bordered surface has finitely many components, each open and closed, and those with
boundary are punctured bordered surfaces.  As Müller's basis theorem passes to disjoint unions,
it holds for all punctured bordered surfaces and all surfaces without boundary as soon as it
holds for the connected punctured bordered surfaces with boundary and for the surfaces without
boundary.

## Main statements

* `Skein.ReducedStatedSkein.mullerBasis_basis_of_connected`: the reduction.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

universe u v

noncomputable section

namespace Skein.ReducedStatedSkein

/-- The components of an open and closed subset that misses a point are fewer than those of the
space. -/
theorem natCard_connectedComponents_lt {S : Type*} [TopologicalSpace S]
    [Finite (ConnectedComponents S)] {X : Set S} (hX : IsClopen X) {x : S} (hx : x ∉ X) :
    Finite (ConnectedComponents X) ∧
      Nat.card (ConnectedComponents X) < Nat.card (ConnectedComponents S) := by
  let f : ConnectedComponents X → ConnectedComponents S :=
    continuous_subtype_val.connectedComponentsMap
  have hmem : ∀ y : X, connectedComponent (y : S) ⊆ X := fun y =>
    hX.connectedComponent_subset y.2
  have hf : Injective f := by
    intro a b hab
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    have h1 : ((a : S) : ConnectedComponents S) = ((b : S) : ConnectedComponents S) := hab
    rw [ConnectedComponents.coe_eq_coe'] at h1 ⊢
    have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponent (b : S) : Set X) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
        image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hmem b)]
      exact isPreconnected_connectedComponent
    exact hpre.subset_connectedComponent (show b ∈ _ from mem_connectedComponent) h1
  have hnot : (x : ConnectedComponents S) ∉ range f := by
    rintro ⟨a, ha⟩
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    have h1 : ((a : S) : ConnectedComponents S) = (x : ConnectedComponents S) := ha
    rw [eq_comm, ConnectedComponents.coe_eq_coe'] at h1
    exact hx (hmem a h1)
  have := Finite.of_injective f hf
  refine ⟨this, ?_⟩
  have := Fintype.ofFinite (ConnectedComponents X)
  have := Fintype.ofFinite (ConnectedComponents S)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem f hf hnot

variable {R : Type v} [CommRing R] (r : Rˣ)

/-- **Müller's basis theorem reduces to connected surfaces.**  It holds for every punctured
bordered surface and every surface without boundary if it holds for the connected punctured
bordered surfaces with boundary and for the surfaces without boundary. -/
theorem mullerBasis_basis_of_connected
    (h0 : ∀ (T : Type u) [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
      [IsManifold (𝓡∂ 2) ∞ T] [T2Space T] (o : Manifold.Orientation (𝓡∂ 2) T),
      (𝓡∂ 2).boundary T = ∅ →
      LinearIndependent R
          (fun x : mullerBasis o R r => (x : ReducedStatedSkein o R r)) ∧
        Submodule.span R (mullerBasis o R r) = ⊤)
    (h1 : ∀ (T : Type u) [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
      [IsManifold (𝓡∂ 2) ∞ T] [ConnectedSpace T] (o : Manifold.Orientation (𝓡∂ 2) T),
      Surface.IsPuncturedBordered o → ((𝓡∂ 2).boundary T).Nonempty →
      LinearIndependent R
          (fun x : mullerBasis o R r => (x : ReducedStatedSkein o R r)) ∧
        Submodule.span R (mullerBasis o R r) = ⊤)
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsPuncturedBordered o ∨ (T2Space S ∧ (𝓡∂ 2).boundary S = ∅)) :
    LinearIndependent R
        (fun x : mullerBasis o R r => (x : ReducedStatedSkein o R r)) ∧
      Submodule.span R (mullerBasis o R r) = ⊤ := by
  rcases hS with hS | ⟨_, hS⟩
  case inr => exact h0 S o hS
  suffices H : ∀ (n : ℕ) (S : Type u) [TopologicalSpace S]
      [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
      (o : Manifold.Orientation (𝓡∂ 2) S), Surface.IsPuncturedBordered o →
      Nat.card (ConnectedComponents S) ≤ n →
      LinearIndependent R
          (fun x : mullerBasis o R r => (x : ReducedStatedSkein o R r)) ∧
        Submodule.span R (mullerBasis o R r) = ⊤ from H _ S o hS le_rfl
  intro n
  induction n with
  | zero =>
    intro S _ _ _ o hS hn
    have := hS.t2Space
    have := hS.finite_connectedComponents
    have hempty : IsEmpty (ConnectedComponents S) :=
      (Nat.card_eq_zero.1 (Nat.le_zero.1 hn)).resolve_right (not_infinite_iff_finite.2 this)
    exact h0 S o (eq_empty_of_forall_notMem fun x _ => hempty.false (x : ConnectedComponents S))
  | succ n ih =>
    intro S _ _ _ o hS hn
    have := hS.t2Space
    have := hS.finite_connectedComponents
    by_cases hbd : ((𝓡∂ 2).boundary S).Nonempty
    case neg => exact h0 S o (not_nonempty_iff_eq_empty.1 hbd)
    obtain ⟨x, hx⟩ := hbd
    let C : Opens S :=
      ⟨connectedComponent x, (Surface.isClopen_connectedComponent x).isOpen⟩
    have hC : IsClosed (C : Set S) := (Surface.isClopen_connectedComponent x).isClosed
    by_cases hall : connectedComponent x = univ
    · have : ConnectedSpace S := connectedSpace_iff_univ.2 (hall ▸ isConnected_connectedComponent)
      exact h1 S o hS ⟨x, hx⟩
    let D : Opens S := ⟨(connectedComponent x)ᶜ, hC.isOpen_compl⟩
    have hD : IsClosed (D : Set S) := (Surface.isClopen_connectedComponent x).isOpen.isClosed_compl
    obtain ⟨rC, hjC⟩ := exists_isSummand_subtypeVal o C hC ⟨x, mem_connectedComponent⟩
    obtain ⟨rD, hjD⟩ := exists_isSummand_subtypeVal o D hD (nonempty_compl.2 hall)
    have hc : IsCompl (range (Subtype.val : C → S)) (range (Subtype.val : D → S)) := by
      rw [Subtype.range_coe, Subtype.range_coe]
      exact isCompl_compl
    have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    refine mullerBasis_basis_of_isCompl hjC hjD hc ?_ ?_
    · refine h1 C _ (hS.restrictOpens_of_isClosed C hC ⟨x, mem_connectedComponent, hx⟩)
        ⟨⟨x, mem_connectedComponent⟩, ?_⟩
      rw [ModelWithCorners.boundary_open]
      exact hx
    · by_cases hDb : ((D : Set S) ∩ (𝓡∂ 2).boundary S).Nonempty
      · obtain ⟨-, hlt⟩ := natCard_connectedComponents_lt (X := (connectedComponent x)ᶜ)
          (Surface.isClopen_connectedComponent x).compl (x := x)
          (not_not.2 mem_connectedComponent)
        exact ih D _ (hS.restrictOpens_of_isClosed D hD hDb)
          (Nat.lt_succ_iff.1 (hlt.trans_le hn))
      · refine h0 D _ (eq_empty_of_forall_notMem fun y hy => hDb ⟨y, y.2, ?_⟩)
        rw [ModelWithCorners.boundary_open] at hy
        exact hy

end Skein.ReducedStatedSkein
