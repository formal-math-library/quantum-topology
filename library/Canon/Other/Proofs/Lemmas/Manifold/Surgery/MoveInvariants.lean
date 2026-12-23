import Canon.Other.Proofs.Lemmas.Knot.FramedSphereLink
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Invariants of manifolds as invariants of framed links

Let a relation of framed links have the property that two links present orientation-preservingly
homeomorphic manifolds exactly when it and isotopy join them, and let every connected closed
oriented manifold be presented by some link. Then evaluation on presentations matches invariants
of manifolds with invariants of links in space, and with invariants of links in the sphere.

## Main results

* `Canon.SpatialFramedLink.exists_equiv_invariants`
* `Canon.SpatialFramedLink.exists_equiv_sphereInvariants`
-/

noncomputable section

open scoped Manifold ContDiff
open Relation

namespace Canon.SpatialFramedLink

/-- Invariants of connected closed oriented manifolds correspond to invariants of framed links
under a relation which generates, with isotopy, equality of the presented manifolds. -/
theorem exists_equiv_invariants (k : Type*) {Move : SpatialFramedLink → SpatialFramedLink → Prop}
    (hMove : ∀ (L L' : SpatialFramedLink) (M M' : ClosedOrientedManifold 3),
      L.IsSurgeryPresentation M.orientation → L'.IsSurgeryPresentation M'.orientation →
      (AreOrientedHomeomorphic M.orientation M'.orientation ↔
        EqvGen (fun A B => A.IsIsotopicUnoriented B ∨ Move A B) L L'))
    (hsurj : ∀ M : ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      ∃ (L : SpatialFramedLink) (N : ClosedOrientedManifold 3),
        L.IsSurgeryPresentation N.orientation ∧
          AreOrientedHomeomorphic N.orientation M.orientation) :
    let Invariant := {τ : {M : ClosedOrientedManifold 3 // ConnectedSpace M.carrier} → k //
      ∀ M N, AreOrientedHomeomorphic M.1.orientation N.1.orientation → τ M = τ N}
    ∃ Φ : Invariant ≃ {τ : SpatialFramedLink → k //
        ∀ L L', L.IsIsotopicUnoriented L' ∨ Move L L' → τ L = τ L'},
      (∀ τ (L : SpatialFramedLink) M, L.IsSurgeryPresentation M.1.orientation →
        (Φ τ).1 L = τ.1 M) ∧
      ∀ τ M (L : SpatialFramedLink) (N : ClosedOrientedManifold 3),
        L.IsSurgeryPresentation N.orientation →
        AreOrientedHomeomorphic N.orientation M.1.orientation → (Φ.symm τ).1 M = τ.1 L := by
  intro Invariant
  choose X hX using exists_isSurgeryPresentation
  choose P N hPN hNM using fun M : {M : ClosedOrientedManifold 3 // ConnectedSpace M.carrier} =>
    hsurj M.1 M.2
  have htr : ∀ {L L' : SpatialFramedLink} {M M' : ClosedOrientedManifold 3}
      (_ : L.IsSurgeryPresentation M.orientation) (_ : L'.IsSurgeryPresentation M'.orientation)
      (_ : AreOrientedHomeomorphic M.orientation M'.orientation)
      (τ : {τ : SpatialFramedLink → k //
        ∀ L L', L.IsIsotopicUnoriented L' ∨ Move L L' → τ L = τ L'}), τ.1 L = τ.1 L' :=
    fun hL hL' h τ => congrArg (Quot.lift τ.1 τ.2)
      (Quot.eqvGen_sound ((hMove _ _ _ _ hL hL').1 h))
  let Φ : Invariant ≃ {τ : SpatialFramedLink → k //
      ∀ L L', L.IsIsotopicUnoriented L' ∨ Move L L' → τ L = τ L'} :=
    { toFun := fun τ => ⟨fun L => τ.1 ⟨X L, (hX L).connectedSpace⟩, fun L L' h =>
        τ.2 _ _ ((hMove L L' _ _ (hX L) (hX L')).2 (.rel _ _ h))⟩
      invFun := fun τ => ⟨fun M => τ.1 (P M), fun M M' h =>
        htr (hPN M) (hPN M') (((hNM M).trans h).trans (hNM M').symm) τ⟩
      left_inv := fun τ => Subtype.ext <| funext fun M =>
        τ.2 ⟨X (P M), (hX (P M)).connectedSpace⟩ M
          (((hX (P M)).areOrientedHomeomorphic (hPN M)).trans (hNM M))
      right_inv := fun τ => Subtype.ext <| funext fun L =>
        htr (hPN _) (hX L) (hNM ⟨X L, (hX L).connectedSpace⟩) τ }
  exact ⟨Φ, fun τ L M hL => τ.2 _ M ((hX L).areOrientedHomeomorphic hL),
    fun τ M L N' hL hM => htr (hPN M) hL ((hNM M).trans hM.symm) τ⟩

/-- The same correspondence for framed links in the three-sphere, where a move is one between
links of space. -/
theorem exists_equiv_sphereInvariants (k : Type*)
    {Move : SpatialFramedLink → SpatialFramedLink → Prop}
    (hMove : ∀ (L L' : SpatialFramedLink) (M M' : ClosedOrientedManifold 3),
      L.IsSurgeryPresentation M.orientation → L'.IsSurgeryPresentation M'.orientation →
      (AreOrientedHomeomorphic M.orientation M'.orientation ↔
        EqvGen (fun A B => A.IsIsotopicUnoriented B ∨ Move A B) L L'))
    (hsurj : ∀ M : ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      ∃ (L : SpatialFramedLink) (N : ClosedOrientedManifold 3),
        L.IsSurgeryPresentation N.orientation ∧
          AreOrientedHomeomorphic N.orientation M.orientation) :
    let Invariant := {τ : {M : ClosedOrientedManifold 3 // ConnectedSpace M.carrier} → k //
      ∀ M N, AreOrientedHomeomorphic M.1.orientation N.1.orientation → τ M = τ N}
    ∃ Φ : Invariant ≃ {τ : FramedLink (𝓡 3) SphereThree → k //
        (∀ L L', L.IsIsotopic L' → τ L = τ L') ∧
          ∀ L L' : SpatialFramedLink, Move L L' → τ L.toSphereLink = τ L'.toSphereLink},
      (∀ τ (L : SpatialFramedLink) M, L.IsSurgeryPresentation M.1.orientation →
        (Φ τ).1 L.toSphereLink = τ.1 M) ∧
      ∀ τ M (L : SpatialFramedLink) (N : ClosedOrientedManifold 3),
        L.IsSurgeryPresentation N.orientation →
        AreOrientedHomeomorphic N.orientation M.1.orientation →
          (Φ.symm τ).1 M = τ.1 L.toSphereLink := by
  intro Invariant
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_equiv_invariants k hMove hsurj
  choose F hF using exists_isIsotopic_toSphereLink
  have hback : ∀ {τ : SpatialFramedLink → k},
      (∀ L L', L.IsIsotopicUnoriented L' ∨ Move L L' → τ L = τ L') →
      ∀ L : SpatialFramedLink, τ (F L.toSphereLink) = τ L := fun hτ L =>
    hτ _ _ (.inl (isIsotopic_toSphereLink_iff.1 (.symm _ _ (hF L.toSphereLink))))
  let Ψ : {τ : SpatialFramedLink → k //
      ∀ L L', L.IsIsotopicUnoriented L' ∨ Move L L' → τ L = τ L'} ≃
      {τ : FramedLink (𝓡 3) SphereThree → k // (∀ L L', L.IsIsotopic L' → τ L = τ L') ∧
        ∀ L L' : SpatialFramedLink, Move L L' → τ L.toSphereLink = τ L'.toSphereLink} :=
    { toFun := fun τ => ⟨fun L => τ.1 (F L),
        fun L L' h => τ.2 _ _ (.inl (isIsotopic_toSphereLink_iff.1
          (.trans _ _ _ (.symm _ _ (hF L)) (.trans _ _ _ h (hF L'))))),
        fun L L' h => ((hback τ.2 L).trans (τ.2 _ _ (.inr h))).trans (hback τ.2 L').symm⟩
      invFun := fun τ => ⟨fun L => τ.1 L.toSphereLink, fun L L' h => h.elim
        (fun h => τ.2.1 _ _ (isIsotopic_toSphereLink h)) (τ.2.2 L L')⟩
      left_inv := fun τ => Subtype.ext <| funext fun L => hback τ.2 L
      right_inv := fun τ => Subtype.ext <| funext fun L => (τ.2.1 _ _ (hF L)).symm }
  exact ⟨Φ.trans Ψ, fun τ L M hL => (hback (Φ τ).2 L).trans (hΦ τ L M hL),
    fun τ M L N hL hM => hΦ' (Ψ.symm τ) M L N hL hM⟩

end Canon.SpatialFramedLink
