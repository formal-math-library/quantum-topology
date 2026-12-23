import Canon.Bridge.Proofs.CGP.State.Cobordism.ToOtherReading
import Canon.Bridge.Proofs.CGP.State.Reflect.Cobordism
import Canon.Lemmas.Links5.Proofs.DecoratedReflection.Coupons
import Canon.Lemmas.Links5.Proofs.DecoratedReflection.Strands
import Canon.Lemmas.Links5.Proofs.DecoratedReflection.Surface
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelIn

/-!
# Reflections of decorated cobordisms in the proofs

The proofs reflect the decorated cobordisms of the other part of the library: the orientation and the weight
change, the class and the collars stay, and the ribbon graph is turned around.  This reflection is
between the opposite surfaces, and a reflection `Published5.DecoratedCobordism.IsReflection` that is
read between them goes to it, with one difference.  There the new colour of a coupon is the inverse
isomorphism.  In the proofs the coupon that joins two lines of one-dimensional modules becomes the
coupon that joins the two lines read from the right, and every other coupon gets the zero colour.

## Main definitions

* `Links5.reflection W`: the reflection of the proofs, between the images of the opposite surfaces.

## Main results

* `Links5.isDiffeomorphic_reflection`: with the new colours of the proofs, the decorated cobordism
  with the opposite orientation and all edges run backwards goes to the reflection of the proofs, up
  to diffeomorphism.
* `Links5.exists_isDiffeomorphic_reflection`: **a reflection, read between the opposite surfaces,
  goes to the reflection of the proofs**, up to diffeomorphism and the colours of the coupons.
-/

open scoped Manifold ContDiff
open QuantumGroup.UnrolledSl2 Set Function Checks.CGPState
open CGP

noncomputable section

namespace Links5

section Relabel

open Canon Canon.DecoratedCobordism Canon.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {R S T U : Canon.DecoratedSurface r}

/-- The class of a cobordism with both ends relabelled. -/
theorem exists_complementMap_relabel (M : Canon.DecoratedCobordism S T) (L : Relabelling R S)
    (L' : Relabelling T U) :
    ∃ (i : C(((M.relabel L').relabelIn L).Complement, M.Complement))
      (hi : MapsTo i (Subtype.val ⁻¹' ((M.relabel L').relabelIn L).basePoints)
        (Subtype.val ⁻¹' M.basePoints)),
      (∀ p, (i p).1 = p.1) ∧
        ((M.relabel L').relabelIn L).omega = RelativeCohomologyOne.map i hi M.omega :=
  ⟨ContinuousMap.id _, fun _ hp => (postcomp_basePoints M.bordism L').subset
      ((precomp_basePoints (M.relabel L').bordism L).subset hp), fun _ => rfl,
    RelativeCohomologyOne.map_map _ _ _ _ _⟩

end Relabel

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' : CGP.DecoratedSurface r}
  {M : CGP.DecoratedCobordism S S'} {W : Canon.DecoratedCobordism S.toOther S'.toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier}
  {M' : CGP.DecoratedCobordism (opposite S) (opposite S')}
  {W' : Canon.DecoratedCobordism (opposite S).toOther (opposite S').toOther}
  {J' : M'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W'.Carrier}
  {g : (RibbonGraphB.unitSquare → M.toBordismB.carrier) → CategoryTheory.Arrow (WeightModuleB r)}

/-- The reflection of the proofs, between the images of the opposite surfaces. -/
def reflection (W : Canon.DecoratedCobordism S.toOther S'.toOther) :
    Canon.DecoratedCobordism (opposite S).toOther (opposite S').toOther :=
  (W.reflect.relabel (oppositeRelabelling S').symm).relabelIn (oppositeRelabelling S)

omit [NeZero r] in
/-- The class of the reflection is that of the cobordism. -/
theorem exists_complementMap_reflection (W : Canon.DecoratedCobordism S.toOther S'.toOther) :
    ∃ (i : C((reflection W).Complement, W.Complement))
      (hi : MapsTo i (Subtype.val ⁻¹' (reflection W).basePoints) (Subtype.val ⁻¹' W.basePoints)),
      (∀ p, (i p).1 = p.1) ∧
        (reflection W).omega = Canon.RelativeCohomologyOne.map i hi W.omega := by
  obtain ⟨i, hi, hiv, hω⟩ := exists_complementMap_relabel W.reflect (oppositeRelabelling S)
    (oppositeRelabelling S').symm
  exact ⟨W.reflectComplement.comp i, fun p hp => W.mapsTo_reflectComplement (hi hp), hiv,
    hω.trans (Canon.RelativeCohomologyOne.map_map _ _ _ _ _)⟩

/-- A map over an orientation-reversing map of read bordisms reverses the orientations. -/
theorem isOrientationPreserving_neg_of_comp_eq (h : M.IsPlainReading W J)
    (h' : M'.IsPlainReading W' J') {f : M.toBordismB.carrier → M'.toBordismB.carrier}
    (hf : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f)
    (ho : (-M.toBordismB.orientation).Preserves M'.toBordismB.orientation f)
    {φ : W.Carrier → W'.Carrier} (hφ : ∀ x, φ (J x) = J' (f x)) :
    Canon.IsOrientationPreserving (-W.bordism.orientation) W'.bordism.orientation φ := by
  let JM := M.toBordismB.toOtherDiffeomorph.symm.trans J
  let KN := M'.toBordismB.toOtherDiffeomorph.symm.trans J'
  have hn : M.toBordismB.reversed.toOther.orientation = -M.toBordismB.toOther.orientation :=
    congrArg Manifold.Orientation.toOther (Manifold.ModelChange.orientation_neg _ _ _)
  have hh : Canon.IsOrientationPreserving (-M.toBordismB.toOther.orientation)
      M'.toBordismB.toOther.orientation
      (M'.toBordismB.toOtherPoint ∘ f ∘ M.toBordismB.toOtherPoint.symm) := hn ▸ fun x => by
    obtain ⟨w, rfl⟩ := M.toBordismB.toOtherPoint.surjective x
    exact BordismB.IsGluing.preservesOrientationAt_toOtherPoint (W := M.toBordismB.reversed) (hf w)
      (ho w)
  have hhd : MDifferentiable (Canon.collarModel 2) (Canon.collarModel 2)
      (M'.toBordismB.toOtherDiffeomorph ∘ f ∘ M.toBordismB.toOtherDiffeomorph.symm) :=
    (M'.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp)).comp
      (hf.comp (M.toBordismB.toOtherDiffeomorph.symm.mdifferentiable (by simp)))
  have e : φ = KN ∘ (M'.toBordismB.toOtherDiffeomorph ∘ f ∘
      M.toBordismB.toOtherDiffeomorph.symm) ∘ JM.symm := funext fun y => by
    obtain ⟨x, rfl⟩ := J.surjective y
    simp [JM, KN, hφ]
  rw [e]
  exact h'.preserves.comp (hh.comp (Canon.isOrientationPreserving_neg_neg_iff.2
    h.preserves.symm_diffeomorph) hhd (JM.symm.mdifferentiable (by simp)))
    (KN.mdifferentiable (by simp)) (hhd.comp (JM.symm.mdifferentiable (by simp)))

/-- With the new colours of the proofs, the decorated cobordism with the opposite orientation and
all edges run backwards goes to the reflection of the proofs, up to diffeomorphism. -/
theorem isDiffeomorphic_reflection (h : M.IsReading W J) (h' : M'.IsReading W' J')
    (e : IsOppositeReflection M g M') (hg : HasTurnedColours M.graph W.graph J g) :
    (reflection W).IsDiffeomorphic W' := by
  obtain ⟨ψ, hψ, hfig, hc, hw⟩ := e
  let φ : W.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ W'.Carrier :=
    (J.symm.trans ψ).trans J'
  have hφ : ∀ x, φ (J x) = J' (ψ x) := fun x =>
    congrArg (fun y => J' (ψ y)) (J.symm_apply_apply x)
  have hin : ∀ x, φ ((reflection W).bordism.inFace x) = W'.bordism.inFace x := fun x =>
    (congrArg φ (h.inFace x)).symm.trans <| (hφ _).trans <|
      (congrArg J' ((congrArg ψ (toOtherDiffeomorph_symm_inFace _ _)).trans
        ((hψ.apply_inEnd x).trans (toOtherDiffeomorph_symm_inFace _ x).symm))).trans (h'.inFace x)
  have hout : ∀ y, φ ((reflection W).bordism.outFace y) = W'.bordism.outFace y := fun y =>
    (congrArg φ (h.outFace y)).symm.trans <| (hφ _).trans <|
      (congrArg J' ((congrArg ψ (toOtherDiffeomorph_symm_outFace _ _)).trans
        ((hψ.apply_outEnd y).trans (toOtherDiffeomorph_symm_outFace _ y).symm))).trans
          (h'.outFace y)
  have himm : ∀ p, Injective (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) φ p) := fun p =>
    (φ.mfderivToContinuousLinearEquiv (by simp) p).injective
  obtain ⟨hf, hf'⟩ := freeEndsLie_map (reflection W) W' φ hin hout himm
  have hstr := isStrandFollowedBy_turnAround (T' := M'.graph) (J' := J')
    h.toIsFollowedBy.toIsStrandFollowedBy hψ.1 hfig.1 φ hφ himm
  obtain ⟨eC, σ, hσ, hσe, hlab⟩ :=
    exists_couponEquiv h.toIsFollowedBy h'.toIsFollowedBy hfig φ.injective hφ hg
  have hcarried : Canon.EmbeddedRibbonGraph.IsCarriedBy φ W.graph.turnAround W'.graph :=
    Canon.EmbeddedRibbonGraph.IsCarriedBy.trans (g := id) φ.contMDiff contMDiff_id
      (fun y => by rw [Canon.differential, mfderiv_id]; exact injective_id)
      (.of_tangentMap_eq (T' := W.graph.turnAround.map φ.contMDiff φ.injective himm)
        (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl)
      (hstr.isCarriedBy_of_coupons h'.toIsFollowedBy.toIsStrandFollowedBy hf hf' eC σ hσ hσe hlab)
  let k : C((reflection W).Complement, W'.Complement) :=
    ⟨fun p => ⟨φ p.1, fun hp => p.2 (φ.injective.mem_set_image.1
      (hcarried.image_eq.superset hp))⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k (Subtype.val ⁻¹' (reflection W).basePoints)
      (Subtype.val ⁻¹' W'.basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨x, hx, (hin x).symm.trans (congrArg φ e)⟩
    · exact Or.inr ⟨y, hy, (hout y).symm.trans (congrArg φ e)⟩
  obtain ⟨j, hj, hjv, hω⟩ := h.toIsPlainReading.exists_complementMap
  obtain ⟨j', hj', hjv', hω'⟩ := h'.toIsPlainReading.exists_complementMap
  obtain ⟨i, hi, hiv, hV⟩ := exists_complementMap_reflection W
  refine ⟨(congrArg Neg.neg h.weight).trans (hw.symm.trans h'.weight.symm), φ,
    isOrientationPreserving_neg_of_comp_eq h.toIsPlainReading h'.toIsPlainReading
      (ψ.mdifferentiable (by simp)) hψ.1 hφ, hin, hout, hcarried, k, hk, fun _ => rfl, ?_⟩
  rw [hV, hω, hω']
  refine (AlgebraicTopology.relativeCohomology.map_neg_equivOther_of_isPullbackOn hc (j.comp i)
    (hj.comp hi) j' hj' k hk fun p => J'.injective ((hjv' _).trans ?_)).trans ?_
  · exact (congrArg φ ((hjv (i p)).trans (hiv p))).symm.trans (hφ _)
  · exact ((map_neg _ _).trans
      (congrArg Neg.neg (Canon.RelativeCohomologyOne.map_map _ _ _ _ _))).symm

/-- **A reflection, read between the opposite surfaces, goes to the reflection of the proofs**, up
to diffeomorphism.  The coupons seen from behind have the new colours `g'` of the proofs. -/
theorem exists_isDiffeomorphic_reflection {M₀ : CGP.DecoratedCobordism S' S}
    (h : Published5.DecoratedCobordism.IsReflection M M₀) :
    ∃ g' : (RibbonGraphB.unitSquare → M₀.toBordismB.carrier) →
        CategoryTheory.Arrow (WeightModuleB r),
      ∀ N : CGP.DecoratedCobordism (opposite S) (opposite S'), IsReadBetweenOpposites M₀ g' N →
        (reflection M.toOther).IsDiffeomorphic N.toOther := by
  obtain ⟨g, hg⟩ := exists_hasTurnedColours M.graph M.toOther.graph M.toBordismB.toOtherDiffeomorph
  obtain ⟨g', hg'⟩ := exists_isOppositeReflection h g
  exact ⟨g', fun N hN =>
    isDiffeomorphic_reflection M.isReading_toOther N.isReading_toOther (hg' N hN) hg⟩

end Links5

end
