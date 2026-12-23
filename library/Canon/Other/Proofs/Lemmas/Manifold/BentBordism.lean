import Canon.Other.Proofs.Lemmas.Manifold.SumCollar
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Bent bordisms

A bordism from `X` to `Y` is also one from the empty manifold to the disjoint union of `Y` and
`X` with the opposite orientation, its whole boundary being read as outgoing.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- The two collars on the boundary read as the disjoint union of `X` reversed and `Y`. -/
def bentCollar (W : Bordism X Y) : (X.reverse.disjointUnion Y).Collar → W.carrier :=
  fun p ↦ Sum.elim (fun x ↦ W.inCollar (x, p.2)) (fun y ↦ W.outCollar (y, p.2)) p.1

theorem isOpenEmbedding_bentCollar (W : Bordism X Y) : IsOpenEmbedding W.bentCollar := by
  have h : W.bentCollar = Sum.elim W.inCollar W.outCollar ∘ Homeomorph.sumProdDistrib := by
    funext ⟨x, t⟩
    cases x <;> rfl
  rw [h]
  exact (W.isOpenEmbedding_inCollar.sumElim W.isOpenEmbedding_outCollar
    (W.isOpenEmbedding_inCollar.injective.sumElim W.isOpenEmbedding_outCollar.injective
      fun a b h ↦ disjoint_left.1 W.disjoint_collars ⟨a, rfl⟩ ⟨b, h.symm⟩)).comp
    Homeomorph.sumProdDistrib.isOpenEmbedding

theorem isLocalDiffeomorph_bentCollar (W : Bordism X Y) :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ W.bentCollar := by
  have hid : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (id : EuclideanHalfSpace 1 → _) :=
    (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph
  rintro ⟨x | x, t⟩
  · have hj : IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞
        (Prod.map (@Sum.inl X.carrier Y.carrier) (id : EuclideanHalfSpace 1 → _)) (x, t) :=
      (isLocalDiffeomorph_inl x).prodMap (hid t)
    have h' := IsLocalDiffeomorphAt.comp (K := collarModel d) (P := W.carrier)
      hj.localInverse_isLocalDiffeomorphAt
      (by rw [hj.localInverse_left_inv hj.localInverse_mem_target]
          exact W.isLocalDiffeomorph_inCollar (x, t))
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [hj.localInverse.open_source.mem_nhds hj.localInverse_mem_source] with p hp
    conv_lhs => rw [← hj.localInverse_right_inv hp]
    rfl
  · have hj : IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞
        (Prod.map (@Sum.inr X.carrier Y.carrier) (id : EuclideanHalfSpace 1 → _)) (x, t) :=
      (isLocalDiffeomorph_inr x).prodMap (hid t)
    have h' := IsLocalDiffeomorphAt.comp (K := collarModel d) (P := W.carrier)
      hj.localInverse_isLocalDiffeomorphAt
      (by rw [hj.localInverse_left_inv hj.localInverse_mem_target]
          exact W.isLocalDiffeomorph_outCollar (x, t))
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [hj.localInverse.open_source.mem_nhds hj.localInverse_mem_source] with p hp
    conv_lhs => rw [← hj.localInverse_right_inv hp]
    rfl

theorem isOrientationReversing_bentCollar (W : Bordism X Y) :
    IsOrientationReversing (X.reverse.disjointUnion Y).collarOrientation W.orientation
      W.bentCollar := by
  have hs : MDifferentiable (collarModel d) (collarModel d) W.bentCollar :=
    W.isLocalDiffeomorph_bentCollar.mdifferentiable (by simp)
  rintro ⟨x | x, t⟩
  · refine PreservesOrientationAt.of_comp_right (f := Prod.map Sum.inl id) (x := (x, t))
      (((-X.orientation).isOrientationPreserving_inl Y.orientation).prodMap
        (isOrientationPreserving_id (ManifoldOrientation.halfSpace 1))
        mdifferentiableAt_inl mdifferentiable_id (x, t)) ?_
      (hs _) ((mdifferentiableAt_inl x).prodMap mdifferentiableAt_id)
    have h : IsOrientationPreserving (-X.collarOrientation) (-W.orientation) W.inCollar :=
      isOrientationPreserving_neg_neg_iff.2 W.isOrientationPreserving_inCollar
    have e : -X.collarOrientation = (-X.orientation).prod (ManifoldOrientation.halfSpace 1) :=
      ManifoldOrientation.ext (funext fun p ↦ (prodOrientation_neg_left _ _).symm)
    rw [e] at h
    exact h (x, t)
  · exact PreservesOrientationAt.of_comp_right (f := Prod.map Sum.inr id) (x := (x, t))
      (((-X.orientation).isOrientationPreserving_inr Y.orientation).prodMap
        (isOrientationPreserving_id (ManifoldOrientation.halfSpace 1))
        mdifferentiableAt_inr mdifferentiable_id (x, t))
      (W.isOrientationReversing_outCollar (x, t))
      (hs _) ((mdifferentiableAt_inr x).prodMap mdifferentiableAt_id)

/-- The bordism read from the empty manifold to its whole boundary. -/
def bend (W : Bordism X Y) :
    Bordism (ClosedOrientedManifold.empty d) (X.reverse.disjointUnion Y) where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := isEmptyElim
  outCollar := W.bentCollar
  isOpenEmbedding_inCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isOpenEmbedding_outCollar := W.isOpenEmbedding_bentCollar
  isLocalDiffeomorph_inCollar := isEmptyElim
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_bentCollar
  isOrientationPreserving_inCollar := isEmptyElim
  isOrientationReversing_outCollar := W.isOrientationReversing_bentCollar
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by
    refine W.boundary_eq.trans (Eq.trans ?_ (empty_union _).symm |>.trans
      (congrArg (· ∪ _) (Eq.symm (Set.eq_empty_of_forall_notMem
        fun q ⟨p, _, _⟩ ↦ isEmptyElim p))))
    ext q
    constructor
    · rintro (⟨⟨x, t⟩, ht, h⟩ | ⟨⟨x, t⟩, ht, h⟩)
      · exact ⟨(Sum.inl x, t), ht, h⟩
      · exact ⟨(Sum.inr x, t), ht, h⟩
    · rintro ⟨⟨x | x, t⟩, ht, h⟩
      · exact Or.inl ⟨(x, t), ht, h⟩
      · exact Or.inr ⟨(x, t), ht, h⟩

end Canon.Bordism

end
