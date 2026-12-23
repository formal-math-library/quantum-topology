import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TrivialRepresentation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPoints
import Canon.Lemmas.MainEquivalence.LeviTwist.LineIsos
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.DetClass
import Canon.Lemmas.MainEquivalence.LeviTwist.SectionsPullback
import Canon.Lemmas.FurtherNotions.DetCohomology.BunMultiplicative

/-!
# A square root of the determinant line on the bundles for a Borel subgroup

Let `B` be a Borel subgroup of a reductive group `G`, with torus `T` and unipotent radical `N`.
Under `T` the Lie algebra of `G` is the sum of a trivial representation, of `Lie N` and of its dual.
So if the canonical bundle of the curve has a square root, then the determinant line of `G` is on
the stack of `B`-bundles the square of a line that comes from the `T`-bundles.

## Main results

* `MainEquivalence.exists_borelRoot`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard
open HopfAlgebra
open scoped TensorProduct

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

namespace LeviTwist

/-- A representation of a Borel subgroup on which the unipotent radical acts trivially comes from
the torus. -/
theorem lTensor_coact_of_radical {P : BorelTorus k H Λ} (hinj : Function.Injective P.productHom)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {U : FDComod.{u, u} k (H ⧸ P.borel)}
    (hU : ∀ u, P.radicalRestriction.toCoalgHom.toLinearMap.lTensor U (U.coact u) = u ⊗ₜ[k] 1)
    (u : U) :
    (r.comp P.torusRestriction).toCoalgHom.toLinearMap.lTensor U (U.coact u) = U.coact u := by
  refine Module.Flat.lTensor_preserves_injective_linearMap (M := U) P.productHom.toLinearMap hinj ?_
  refine Eq.trans ?_ (P.lTensor_torusRadical_coact U hU u).symm
  rw [← LinearMap.lTensor_comp_apply]
  refine Eq.trans ?_ (LinearMap.lTensor_comp_apply _ _ _ _)
  exact congrArg (fun f => LinearMap.lTensor U f (U.coact u)) (LinearMap.ext fun a => hr _)

section Roots

attribute [local instance] HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable [Algebra.FiniteType k H] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] [Algebra.FiniteType k B] (j : H →ₐc[k] A) (r : B →ₐc[k] A) {M : StackModule
    (Bun.toBase (C := C) (G := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k))))}

/-- A square root of the class of the determinant bundle gives one of the determinant line. -/
theorem exists_root_of_inducedPullback_eq (hM : M.IsLineBundle)
    (h : inducedPullback j C (Bun.isLineBundle_detAdjoint H C).class =
      inducedPullback r C (hM.class * hM.class))
    {L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    (hL : IsDetLine L) :
    ∃ R : StackLine (bunStack C ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)))),
      Nonempty (StackLine.Iso (R.tensor R)
        (L.pullback (bunStackMap C (algHomEquivSpec (j : H →ₐ[k] A))))) := by
  rw [← (hM.tensor hM).class_eq_mul hM hM (Iso.refl _), inducedPullback_class,
    inducedPullback_class, StackModule.IsLineBundle.class_eq_iff] at h
  obtain ⟨e⟩ := h
  obtain ⟨i⟩ := nonempty_iso_sectionsLine hL (Bun.isLineBundle_detAdjoint H C)
  exact ⟨(sectionsLine hM).pullback (bunStackMap C (algHomEquivSpec (r : B →ₐ[k] A))),
    ⟨(StackLine.pullbackTensorIso _ _ _).trans (((sectionsTensorIso hM hM).pullback _).trans
      ((sectionsPullbackIso r (hM.tensor hM)).trans ((sectionsIso _ _ e.symm).trans
        ((sectionsPullbackIso j (Bun.isLineBundle_detAdjoint H C)).symm.trans
          (i.symm.pullback _)))))⟩⟩

end Roots

end LeviTwist

open LeviTwist

/-- **The determinant line has a square root on the stack of bundles for a Borel subgroup.** -/
theorem exists_borelRoot [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (P : BorelTorus k H Λ) {θ : C.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom))
    {L : StackLine (bunStack C P.ambientGroup)} (hL : IsDetLine L) :
    ∃ M : StackLine (bunStack C P.borelGroup),
      Nonempty (StackLine.Iso (M.tensor M) (L.pullback (bunStackMap C P.borelInclusion))) := by
  classical
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hdeg
  obtain ⟨t, ht, ⟨e⟩⟩ := FurtherNotions.exists_adjointComodule_iso_radical P hH
  have hO : (Scheme.Modules.structureModule C.left).IsVectorBundle :=
    Scheme.Modules.isVectorBundle_of_frames fun _ =>
      ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule (X := C.left) ⊤⟩
  have : Algebra.FiniteType k (AddMonoidAlgebra k Λ) :=
    Algebra.FiniteType.of_surjective (P.torus : H →ₐ[k] _) P.torus_surjective
  let j : H →ₐc[k] H ⧸ P.borel := Bialgebra.Quotient.mkBialgHom (R := k) P.borel
  have hR := Bun.isLineBundle_normalisedDet (C := C) P.radicalComodule hθ.isVectorBundle
  refine exists_root_of_inducedPullback_eq j r hR ?_ hL
  refine (inducedPullback_class_normalisedDet hO j _).trans
    ((class_normalisedDet_eq_inducedPullback hO P.torusRestriction r (fun V hV => ?_) _).trans
      (congrArg (inducedPullback r C) ?_))
  · obtain ⟨U, i, hi, hU, h⟩ := P.exists_invariant_subobject V
    exact ⟨U, i, hi, hU, lTensor_coact_of_radical hinj hr h⟩
  · refine (class_normalisedDet_eq_mul (M := t) (N' := FDComod.dual P.radicalComodule) ?_
      (Iso.refl _) hO hθ hθω).trans ?_
    · rw [FDComod.restrict_restrict]
      exact e
    · rw [Bun.class_normalisedDet_of_trivial t ht hO, one_mul]

end MainEquivalence
