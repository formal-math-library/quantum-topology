import Canon.Lemmas.LanglandsStatement.DetLine.Existence
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.ParabolicClass
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.SquareClass

/-!
# The determinant bundle of a group on the bundles of a parabolic subgroup

Let `P` be a subgroup of `G` with a retraction onto a subgroup `M`.  If every representation of `P`
is a successive extension of representations of `M`, and the Lie algebra of `G` as a representation
of `M` is the sum of that of `M` and of two dual representations `N` and `N^∨`, then the determinant
bundle of `G` on `Bun_P` is the inverse image of that of `M` times the square of the determinant
bundle of `N` twisted by a square root of the canonical bundle.

## Main results

* `MainEquivalence.LeviTwist.inducedPullback_class_normalisedDet`: determinant bundles and changes
  of the group.
* `MainEquivalence.LeviTwist.inducedPullback_class_detAdjoint`: the determinant bundle of `G`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands AlgebraicGeometry.DetCohomology
open scoped TensorProduct

namespace MainEquivalence.LeviTwist

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H A B : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom] {L : C.left.Modules}
  (hL : L.IsVectorBundle)

omit [CharZero k] in
/-- The determinant class of the trivial representation does not depend on the group. -/
theorem inducedPullback_repClass_trivialRep (π : H →ₐc[k] A) :
    inducedPullback π C (Bun.repClass C hL (FDComod.trivialRep (k := k) H k)) =
      Bun.repClass C hL (FDComod.trivialRep (k := k) A k) := by
  refine (inducedPullback_repClass π _ hL).trans (Bun.repClass_congr hL (FDComod.isoOfBijective
    (FDComod.ofHom (M := (FDComod.trivialRep (k := k) H k).restrict π.toCoalgHom)
      (N := FDComod.trivialRep (k := k) A k) LinearMap.id
        (LinearMap.ext fun c => congrArg (c ⊗ₜ[k] ·) (map_one π).symm)) Function.bijective_id))

/-- The constant parts of the normalised determinant bundles of representations of equal dimension
agree. -/
theorem inducedPullback_constClass (π : H →ₐc[k] A) (V : FDComod.{u, u} k H)
    (W : FDComod.{u, u} k A) (hVW : Module.finrank k V = Module.finrank k W) :
    inducedPullback π C (StackModule.constClass _ (Bun.isLocallyFreeOfRank_trivialDet V hL)) =
      StackModule.constClass _ (Bun.isLocallyFreeOfRank_trivialDet W hL) := by
  refine (congrArg (inducedPullback π C) (constClass_trivialDet hL V)).trans ?_
  rw [map_pow, inducedPullback_repClass_trivialRep, constClass_trivialDet hL W, hVW]

/-- The normalised determinant bundle of a representation pulls back to that of its restriction. -/
theorem inducedPullback_class_normalisedDet (π : H →ₐc[k] A) (V : FDComod.{u, u} k H) :
    inducedPullback π C (Bun.isLineBundle_normalisedDet V hL).class =
      (Bun.isLineBundle_normalisedDet (V.restrict π.toCoalgHom) hL).class := by
  refine (congrArg (inducedPullback π C) (Bun.class_normalisedDet V hL)).trans
    (Eq.trans ?_ (Bun.class_normalisedDet (V.restrict π.toCoalgHom) hL).symm)
  rw [map_mul, map_inv, inducedPullback_repClass,
    inducedPullback_constClass hL π V (V.restrict π.toCoalgHom) rfl]

variable [Algebra.FiniteType k B] (j : H →ₐc[k] A) (ι : A →ₐc[k] B) (r : B →ₐc[k] A)
  (h : ∀ V : FDComod.{u, u} k A, Nontrivial V →
    ∃ (U : FDComod.{u, u} k A) (i : U ⟶ V), Function.Injective (FDComod.Hom.toLinearMap i) ∧
      Nontrivial U ∧
      ∀ u : U, (r.comp ι).toCoalgHom.toLinearMap.lTensor U (U.coact u) = U.coact u)

include h in
/-- Normalised determinant bundles of representations of `P` are inverse images from `M`. -/
theorem class_normalisedDet_eq_inducedPullback (V : FDComod.{u, u} k A) :
    (Bun.isLineBundle_normalisedDet V hL).class = inducedPullback r C
      (Bun.isLineBundle_normalisedDet (V.restrict ι.toCoalgHom) hL).class := by
  refine (Bun.class_normalisedDet V hL).trans (Eq.trans ?_ (congrArg (inducedPullback r C)
    (Bun.class_normalisedDet (V.restrict ι.toCoalgHom) hL)).symm)
  rw [map_mul, map_inv, ← repClass_eq_inducedPullback ι r h hL V,
    inducedPullback_constClass hL r (V.restrict ι.toCoalgHom) V rfl]

include h in
/-- The determinant bundle of `G` on `Bun_P` is the inverse image of that of `M` times a square. -/
theorem inducedPullback_class_detAdjoint {N N' : FDComod.{u, u} k B}
    (e : (HopfAlgebra.adjointComodule k H).restrict (ι.comp j).toCoalgHom ≅
      FDComod.prod (HopfAlgebra.adjointComodule k B) (FDComod.prod N N'))
    (e' : N' ≅ FDComod.dual N) {θ : C.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) :
    inducedPullback j C (Bun.isLineBundle_detAdjoint H C).class =
      inducedPullback r C ((Bun.isLineBundle_detAdjoint B C).class *
        ((Bun.isLineBundle_normalisedDet N hθ.isVectorBundle).class *
          (Bun.isLineBundle_normalisedDet N hθ.isVectorBundle).class)) := by
  have hO : (Scheme.Modules.structureModule C.left).IsVectorBundle :=
    Scheme.Modules.isVectorBundle_of_frames fun _ =>
      ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule (X := C.left) ⊤⟩
  refine (inducedPullback_class_normalisedDet hO j _).trans
    ((class_normalisedDet_eq_inducedPullback hO ι r h _).trans
      (congrArg (inducedPullback r C) ?_))
  have e₁ : ((HopfAlgebra.adjointComodule k H).restrict j.toCoalgHom).restrict ι.toCoalgHom ≅
      FDComod.prod (HopfAlgebra.adjointComodule k B) (FDComod.prod N N') := by
    rw [FDComod.restrict_restrict]
    exact e
  exact class_normalisedDet_eq_mul e₁ e' hO hθ hθω

end MainEquivalence.LeviTwist
