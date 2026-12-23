import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Induction over the components of a closed oriented manifold

A closed oriented manifold which is not empty is the disjoint union of one component and the rest,
which has fewer components. So a property of closed oriented manifolds holds of all of them as
soon as it holds of the empty ones and passes from the rest to the union with a connected piece.
-/

noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

/-- Removing a component leaves fewer components. -/
theorem natCard_connectedComponents_compl_lt {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] [Finite (ConnectedComponents X)] (x : X) :
    Nat.card (ConnectedComponents ((connectedComponent x)ᶜ : Set X)) <
      Nat.card (ConnectedComponents X) := by
  let V : Opens X := ⟨(connectedComponent x)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hV : IsClosed (V : Set X) := isOpen_connectedComponent.isClosed_compl
  show Nat.card (ConnectedComponents V) < _
  let ι : ConnectedComponents V → ConnectedComponents X :=
    continuous_subtype_val.connectedComponentsMap
  have hι : Function.Injective ι := by
    rintro ⟨a⟩ ⟨b⟩ h
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    have hb : (a : X) ∈ connectedComponent (b : X) :=
      ConnectedComponents.coe_eq_coe'.1 h
    have hsub : connectedComponent (b : X) ⊆ (V : Set X) :=
      IsClopen.connectedComponent_subset ⟨hV, V.isOpen⟩ b.2
    have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponent (b : X) : Set V) := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      erw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hsub]
      exact isPreconnected_connectedComponent
    exact hpre.subset_connectedComponent mem_connectedComponent hb
  refine (Nat.card_le_card_of_injective ι hι).lt_of_ne fun h => ?_
  obtain ⟨⟨b⟩, hb⟩ := ((Nat.bijective_iff_injective_and_card ι).2 ⟨hι, h⟩).2
    (x : ConnectedComponents X)
  exact b.2 (ConnectedComponents.coe_eq_coe'.1 hb)

end Canon

namespace Canon.ClosedOrientedManifold

variable {d : ℕ}

/-- A clopen part of a closed oriented manifold, with the orientation of the whole. -/
@[reducible]
def part (X : ClosedOrientedManifold d) (U : Opens X.carrier) (hU : IsClosed (U : Set X.carrier)) :
    ClosedOrientedManifold d :=
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  { carrier := U, orientation := X.orientation.restrict U }

/-- A closed oriented manifold is diffeomorphic to the disjoint union of two complementary clopen
parts. -/
theorem exists_diffeomorph_parts (X : ClosedOrientedManifold d) {U V : Opens X.carrier}
    (hU : IsClosed (U : Set X.carrier)) (hV : IsClosed (V : Set X.carrier))
    (hUV : IsCompl (U : Set X.carrier) (V : Set X.carrier)) :
    ∃ e : ((X.part U hU).disjointUnion (X.part V hV)).carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier,
      ⇑e = Sum.elim Subtype.val Subtype.val ∧
        IsOrientationPreserving ((X.part U hU).disjointUnion (X.part V hV)).orientation
          X.orientation e := by
  let f : U ⊕ V → X.carrier := Sum.elim Subtype.val Subtype.val
  have hl : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ f := by
    rintro (x | x)
    · exact (isLocalDiffeomorph_inl x).of_comp_right (h := f) (U.isLocalDiffeomorph_val x)
    · exact (isLocalDiffeomorph_inr x).of_comp_right (h := f) (V.isLocalDiffeomorph_val x)
  have hb : Function.Bijective f := by
    refine ⟨Subtype.val_injective.sumElim Subtype.val_injective fun a b h =>
      Set.disjoint_left.1 hUV.disjoint a.2 (h ▸ b.2), fun x => ?_⟩
    rcases hUV.codisjoint.eq_top.ge (mem_univ x) with h | h
    exacts [⟨.inl ⟨x, h⟩, rfl⟩, ⟨.inr ⟨x, h⟩, rfl⟩]
  refine ⟨hl.diffeomorphOfBijective hb, rfl, ?_⟩
  show IsOrientationPreserving _ _ f
  have hd := hl.mdifferentiable (by simp)
  rintro (x | x)
  · exact PreservesOrientationAt.of_comp_right (g := f)
      ((X.orientation.restrict U).isOrientationPreserving_inl (X.orientation.restrict V) x)
      (X.orientation.isOrientationPreserving_restrict U x) (hd _)
      (isLocalDiffeomorph_inl.mdifferentiable (n := ∞) (by simp) _)
  · exact PreservesOrientationAt.of_comp_right (g := f)
      ((X.orientation.restrict U).isOrientationPreserving_inr (X.orientation.restrict V) x)
      (X.orientation.isOrientationPreserving_restrict V x) (hd _)
      (isLocalDiffeomorph_inr.mdifferentiable (n := ∞) (by simp) _)

/-- A property of closed oriented manifolds holds of all of them if it holds of the empty ones and
passes to every manifold made of a connected piece and a piece that has the property. -/
theorem induction_components {P : ClosedOrientedManifold d → Prop}
    (hempty : ∀ X : ClosedOrientedManifold d, IsEmpty X.carrier → P X)
    (hunion : ∀ X Y Z : ClosedOrientedManifold d, ConnectedSpace Y.carrier → P Z →
      ∀ e : (Y.disjointUnion Z).carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier,
        IsOrientationPreserving (Y.disjointUnion Z).orientation X.orientation e → P X)
    (X : ClosedOrientedManifold d) : P X := by
  induction hn : Nat.card (ConnectedComponents X.carrier) using Nat.strong_induction_on
    generalizing X with
  | _ n ih =>
  rcases isEmpty_or_nonempty X.carrier with hX | ⟨⟨x⟩⟩
  · exact hempty X hX
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) X.carrier
  let U : Opens X.carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let V : Opens X.carrier := ⟨(connectedComponent x)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hU : IsClosed (U : Set X.carrier) := isClosed_connectedComponent
  have hV : IsClosed (V : Set X.carrier) := isOpen_connectedComponent.isClosed_compl
  obtain ⟨e, -, he⟩ := X.exists_diffeomorph_parts hU hV isCompl_compl
  refine hunion X _ _ ?_ (ih _ ?_ (X.part V hV) rfl) e he
  · exact isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  rw [← hn]
  exact natCard_connectedComponents_compl_lt x

end Canon.ClosedOrientedManifold

end
