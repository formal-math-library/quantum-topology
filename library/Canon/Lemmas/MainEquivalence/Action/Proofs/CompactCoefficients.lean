import Canon.Lemmas.MainEquivalence.Action.Proofs.GlobalSections
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CorepresentedOfUniversalArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsLeftAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.Exists

/-!
# Langlands functors of compact crystals

Every compact half-twisted crystal corepresents a coefficient.  The left adjoint of the Langlands
functor with this coefficient takes the structure sheaf of the stack of local systems to the
crystal.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_hasLanglandsLaws_of_isCompact`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Every compact half-twisted crystal corepresents a coefficient**, which is right adjoint to a
functor that takes the ground field to the crystal. -/
theorem exists_isCompactlyCorepresented (hG : HopfAlgebra.IsReductive k H) (hL : IsDetLine L)
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0 A) :
    ∃ (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k))
      (Ψ : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L), IsCompactlyCorepresented coeff ∧
        Nonempty (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_halfTwisted L) Ψ ⊣
          StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff) ∧
        Nonempty ((StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
          Ψ).obj (hoObj (structureSheaf (point k))) ≅ hoObj A) := by
  have := quasicategory_dgAlgebra k
  have hst := isStableCategory_halfTwisted L
  have hstP := isStableCategory_qcoh (point k)
  have := hst.quasicategory
  have hC := isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L
  obtain ⟨Ψ, hΨ⟩ := exists_isTensorWith_halfTwisted hC A
  let K : QCat.{u + 1} := ⟨halfTwisted L, hst.quasicategory⟩
  let P : QCat.{u + 1} := ⟨(QCoh (point k) : SSet.{u + 1}), hstP.quasicategory⟩
  let F : P ⟶ K := ObjectProperty.homMk Ψ
  obtain ⟨R, ⟨adj⟩⟩ := IsCompactlyGenerated.exists_adjunction (K := P) (L := K)
    (isPerfectArtinStack_pointPrestack k).2.1
    (CoarseFunctor.Joint.isCompactlyGenerated_halfTwisted hG L hL) F
    (preservesSmallColimits_of_isTensorWith hC A hΨ)
  have := K.property
  have := P.property
  refine ⟨R.hom, Ψ, ⟨A, Ψ, hA, hΨ, (isRightAdjointOn_iff adj (𝟙 _) R.hom).2
    (areNaturallyEquivalent_refl _)⟩, ⟨adj.homotopyCategoryAdjunction⟩, ?_⟩
  obtain ⟨e, he⟩ := exists_invertibleEdge_of_isTensorWith hΨ
  obtain ⟨i, hi⟩ :=
    exists_isIso_homMk_halfTwisted (a := Ψ.app _ (structureSheaf (point k))) (b := A) e he
  exact ⟨@asIso _ _ _ _ _ hi⟩

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

open CoarseFunctor Tori in
/-- **The Langlands functor of a compact half-twisted crystal**: its left adjoint takes the
structure sheaf of the stack of local systems to the crystal. -/
theorem exists_hasLanglandsLaws_of_isCompact (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) {A : StableHomotopy (isStableCategory_halfTwisted L)}
    (hA : factorsFiniteSums.{u} _ A) :
    ∃ (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k))
      (c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG))
      (e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L)),
      IsCompactlyCorepresented coeff ∧ SSet.PreservesSmallColimits.{u} c ∧
        HasLanglandsLaws η S coeff c ∧
        Nonempty (e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh _) c) ∧
        Nonempty (e.obj (hoObj (structureSheaf (localSystems X BG))) ≅ A) := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨A, rfl⟩ := Truncated.HomotopyCategory.mk_surjective
    (V := (truncation 2).obj (halfTwisted L : SSet.{u + 1})) A
  obtain ⟨coeff, Ψ, hcoeff, ⟨adj⟩, ⟨i⟩⟩ := exists_isCompactlyCorepresented hG hL
    ((StableHomotopy.isCardinalCompact_iff
      (CoarseFunctor.Joint.isCompactlyGenerated_halfTwisted hG L hL).2.1 A).2 hA)
  obtain ⟨c, hc, hc'⟩ := CoarseFunctor.exists_hasLanglandsLaws hG hGd hη hL hS hcoeff
  have := CoarseFunctor.isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcoeff hc' hc
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  have := quasicategory_dgAlgebra k
  have := (isStableCategory_halfTwisted L).quasicategory
  have := (isStableCategory_qcoh (point k)).quasicategory
  have := (isStableCategory_qcoh (localSystems X BG)).quasicategory
  obtain ⟨t, ht⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (spectralFamily.proj X BG) (nerveMap PlainOperator.toHecke))
    (s := nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) (ComposableArrows.ext₀ rfl)
  obtain ⟨hR, -⟩ := CoarseFunctor.exists_plainMap_of_hasLanglandsLaws
    (j := spectralFamily.fromSheaves X BG ≫ t.inv) hG hS hLS hc'
    ((Category.assoc _ _ _).trans
      (congrArg (spectralFamily.fromSheaves X BG ≫ ·) ((Iso.inv_comp_eq t).2 ht.symm)))
  obtain ⟨⟨Γ, ⟨adjR⟩⟩, -⟩ := exists_globalSections (isCoCartesianFamily_moduleFamilyProj k) hLS
  have adjΓ : StableHomotopy.map (isStableCategory_qcoh (point k))
      (isStableCategory_qcoh (localSystems X BG))
      (underlyingPullback (toPoint (localSystems X BG))) ⊣
      StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _) Γ.hom :=
    adjR.homotopyCategoryAdjunction
  have h : AreNaturallyEquivalent coeff (c ≫ Γ.hom) := (isRightAdjointOn_iff adjR c coeff).1 hR
  obtain ⟨j⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) h
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh (localSystems X BG))] at j
  let adj' := Adjunction.ofIsRightAdjoint (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  refine ⟨coeff, c, _, hcoeff, hc, hc', ⟨adj'⟩, ⟨?_ ≪≫
    ((adjΓ.comp adj').leftAdjointUniq (adj.ofNatIsoRight j)).app _ ≪≫ i⟩⟩
  exact (StableHomotopy.map _ _ c).leftAdjoint.mapIso (eqToIso (congrArg hoObj
    (Subtype.ext (pullback_structureSheaf (toPoint (localSystems X BG)))).symm))

end SatakeTheory.MainEquivalence

end
