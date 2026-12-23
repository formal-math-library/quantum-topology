import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.InfinityCat.OverEquivalentVertices
import Canon.Lemmas.LanglandsStatement.SatakeValues
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.RestrictedFamily
import Canon.Lemmas.SatakeTheory.Existence.StrictOnTuples
import Canon.Lemmas.SatakeTheory.Existence.Values.GrassmannianFunctor
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalRetracts
import Canon.Lemmas.SatakeTheory.Unique.Twist

/-!
# Satake values from the spaces with a point for each class of labels

Sheaves on the spaces of bundles on formal neighbourhoods restrict to the spaces with a point of the
classifying stack for each class of labels.  So a functor from the sheaves there to the half-twisted
crystals on the local Hecke spaces gives a map with the values of a Satake functor when it keeps
values of operations, colimits and crystals on tuples and has the right values at the sheaves given
by representations.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.nonempty_grassmannianRestriction_iso`: values on the Grassmannian up to isomorphism.
* `SatakeTheory.exists_hasSatakeValues_of_spectral`: the map with the values of a Satake functor.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

section Values

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- **Families of half-twisted crystals that are naturally equivalent over the operators** have
isomorphic values on the Grassmannian. -/
theorem nonempty_grassmannianRestriction_iso {A : SSet.{u + 1}}
    {S S' : A ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (h : AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S S') (F : A _⦋0⦌) {n : ℕ}
    (hM : (S.app _ F).1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))
    (hM' : (S'.app _ F).1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))) :
    Nonempty (hoObj (grassmannianRestriction (S.app _ F).1 hM) ≅
      hoObj (grassmannianRestriction (S'.app _ F).1 hM')) := by
  obtain ⟨R, hR⟩ := exists_grassmannianFunctor (k := k) (H := H) (X := X) n
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_right (automorphicFamily k H X).ι
    (r := sheafFamily.proj _ _) rfl h
  obtain ⟨y, hy, ⟨e⟩⟩ :=
    h'.exists_iso_hoObj F ⟨(S.app _ F).1, (vertex_mem_fibre_iff _ _ _).2 hM⟩ rfl
  obtain rfl : y = ⟨(S'.app _ F).1, (vertex_mem_fibre_iff _ _ _).2 hM'⟩ := Subtype.ext hy
  obtain ⟨i⟩ := hR ⟨(S.app _ F).1, (vertex_mem_fibre_iff _ _ _).2 hM⟩ hM
  obtain ⟨i'⟩ := hR ⟨(S'.app _ F).1, (vertex_mem_fibre_iff _ _ _).2 hM'⟩ hM'
  exact ⟨i.symm ≪≫ (hoFunctor.map R).toFunctor.mapIso e ≪≫ i'⟩

end Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}

/-- **A map with the values of a Satake functor** from one on the spaces with a point of the
classifying stack for each class of labels, with its values. -/
theorem exists_hasSatakeValues_of_spectral (hd : IsDualClassifyingStack P Pd η)
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))]
    {S₀ : sheafFamily (spectralSpace.toOperation X BG) (spectralSpace.toAlgebras X BG) ⟶
      (automorphicFamily k H X : SSet.{u + 1})}
    (hS₀ : PreservesValuesAndColimits (sheafFamily.proj _ _) (automorphicFamily.proj k H X) S₀)
    {t : (tupleSheaves X : SSet.{u + 1}) ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (ht : t ≫ (automorphicFamily k H X).ι = automorphicPullback H X)
    (hS₀t : AreNaturallyEquivalentOver (automorphicFamily.proj k H X)
      ((tupleSheaves X).ι ≫ sheafFamily.pullback (spectralSpace X BG).hom rfl rfl ≫ S₀) t)
    (hperv : ∀ (n : ℕ) (V : PowerRepresentation k Hd (n + 1)) O, IsGivenAtLabels X η n V O →
      ∀ hM, IsShiftedPerverse (n := n) (S₀.app _ O).1 hM)
    (hsimple : ∀ (V : FDComod.{u, u} k Hd) (μ : Module.Dual ℤ Λ) O, Simple V →
      Pd.IsHighestWeight V μ → IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O →
        ∀ hM x, IsSimpleOfWeightAt P (S₀.app _ O).1 hM x μ.toAddMonoidHom)
    (hdelta : ∀ (V : FDComod.{u, u} k Hd) O, Module.finrank k V = 1 →
      (∀ v, V.coact v = v ⊗ₜ[k] 1) → IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O →
        ∀ hM x, IsDeltaAtUnit P (S₀.app _ O).1 hM x) :
    ∃ (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))
      (r : representationFamily X BG ⟶
        sheafFamily (spectralSpace.toOperation X BG) (spectralSpace.toAlgebras X BG)),
      HasSatakeValues P Pd η S ∧
        AreNaturallyEquivalentOver (automorphicFamily.proj k H X) (r ≫ S₀) S ∧
        ∀ {n V F}, IsGivenByRepresentation X η n V F → IsGivenAtLabels X η n V (r.app _ F) := by
  have hη := hd.2.2.2
  obtain ⟨f, hf⟩ := exists_toRepresentations X BG (isEquivalence_toAnimated k) hη.2.1.2.1
  have e : representationPullback X BG ≫ restrictToClasses f ≫ S₀ =
      (tupleSheaves X).ι ≫ sheafFamily.pullback (spectralSpace X BG).hom rfl rfl ≫ S₀ :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S₀)
      (representationPullback_restrictToClasses f))).trans (Category.assoc _ _ _)
  obtain ⟨S, hid, hS⟩ := exists_isIdentityOnTuples (S := restrictToClasses f ≫ S₀) ht
    (by rw [e]; exact hS₀t)
  have hgiven {n V F} (hF : IsGivenByRepresentation X η n V F) :=
    isGivenAtLabels_restrictToClasses (isEquivalence_toAnimated k) hη.2.1.2.1 hf hF
  have hproj (F : (representationFamily X BG) _⦋0⦌) :
      ((restrictToClasses f ≫ S₀).app _ F).1.1 = (S.app _ F).1.1 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (CatTransfer.comp_eq_of_areNaturallyEquivalentOver hS) (op ⦋0⦌)) F
    exact h.symm
  refine ⟨S, restrictToClasses f, ⟨preservesValuesAndColimits_of_areNaturallyEquivalentOver hA hS
    (preservesValuesAndColimits_comp (preservesValuesAndColimits_restrictToClasses f) hS₀), hid,
    fun n V F hF hM => ?_, fun V μ F hV hμ hF hM x => ?_, fun V F hV hV' hF hM x => ?_, hd⟩,
    hS, hgiven⟩
  all_goals
    have hM' := (hproj F).trans hM
    obtain ⟨i⟩ := nonempty_grassmannianRestriction_iso hS F hM' hM
  · exact isShiftedPerverse_of_retract (Retract.ofIso i.symm) (hperv n V _ (hgiven hF) hM')
  · exact isSimpleOfWeightAt_of_iso i.symm x ((vertex_mem_fullSubcomplex_iff _).1 (S.app _ F).2)
      (hsimple V μ _ hV hμ (hgiven hF) hM' x)
  · exact isDeltaAtUnit_of_iso i.symm x (hdelta V _ hV hV' (hgiven hF) hM' x)

end SatakeTheory

end
