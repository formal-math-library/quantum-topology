import Canon.Lemmas.MainEquivalence.Deformations.Proofs.RestrictedRepresentations
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.RestrictedSheaves

/-!
# The sheaves of representations as a functor natural in the group

The sheaves of representations on the classifying stack of an affine group scheme are an additive
braided functor that takes short exact sequences to triangles.  Along a homomorphism of groups
pullback of sheaves is restriction of representations, as a monoidal functor.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsRealisation.sheaves`: the functor.
* `SatakeTheory.MainEquivalence.IsRealisation.exists_sheaves_iso`: pullback is restriction.
* `SatakeTheory.MainEquivalence.IsRealisation.exists_triangle`,
  `SatakeTheory.MainEquivalence.IsRealisation.exists_comp_eq`: short exact sequences.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {Z Z' : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {η' : classifyingPoints k H' ⟶ Z'.obj}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1})}
  {G' : (TrivialTorsors.sections k H' : SSet.{u + 1}) ⟶ (QCohTensor Z' : SSet.{u + 1})}
  {f : Z' ⟶ Z} {π : H →ₐc[k] H'}

/-- **The sheaves of representations.** -/
def IsRealisation.sheaves (hG : IsRealisation η G) : FDComod.{u, u} k H ⥤ sheafColours Z :=
  repColours k H ⋙ complexColours (D := sheafTensor Z)
    (isSymMonFunctor_toSections_comp hG.isSymMon)

instance (hG : IsRealisation η G) : hG.sheaves.Braided :=
  inferInstanceAs (repColours k H ⋙ complexColours (D := sheafTensor Z)
    (isSymMonFunctor_toSections_comp hG.isSymMon)).Braided

/-- They have the classes of the representations. -/
theorem IsRealisation.isRepresentationClass_sheaves (hG : IsRealisation η G)
    (U : FDComod.{u, u} k H) :
    IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (hG.sheaves.obj U)) := by
  obtain ⟨s, hs, hGR⟩ := hG.exists_lift
  exact isRepresentationClass_complexSheaf hs hG.isSymMon.1 hGR _

/-- **Pullback of sheaves of representations** is restriction of the representations. -/
theorem IsRealisation.exists_sheaves_iso (hf : IsInducedClassifyingMap π η' η f)
    (hG : IsRealisation η G) (hG' : IsRealisation η' G') :
    ∃ e : hG.sheaves ⋙ colourPullback f ≅ restrictRep π ⋙ hG'.sheaves,
      NatTrans.IsMonoidal e.hom := by
  obtain ⟨e, he⟩ := IsRealisation.exists_iso hf hG hG'
  let Ψ := complexColours (D := sheafTensor Z')
    (isSymMonFunctor_toSections_comp hG'.isSymMon)
  let Φ := complexColours (D := sheafTensor Z)
    (isSymMonFunctor_toSections_comp hG.isSymMon)
  let i := Functor.associator (repColours k H) Φ (colourPullback f) ≪≫
    Functor.isoWhiskerLeft (repColours k H) e ≪≫
    (Functor.associator (repColours k H) (restrictColours π) Ψ).symm ≪≫
    Functor.isoWhiskerRight (restrictRepColours π) Ψ ≪≫
    Functor.associator (restrictRep π) (repColours k H') Ψ
  exact ⟨i, inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator (repColours k H) Φ (colourPullback f)).hom ≫
      Functor.whiskerLeft (repColours k H) e.hom ≫
      (Functor.associator (repColours k H) (restrictColours π) Ψ).inv ≫
      Functor.whiskerRight (restrictRepColours π).hom Ψ ≫
      (Functor.associator (restrictRep π) (repColours k H') Ψ).hom))⟩

section Exact

attribute [local instance] additiveColours in
/-- They are additive. -/
theorem IsRealisation.additive_sheaves [Algebra.FiniteType k H] (hG : IsRealisation η G) :
    hG.sheaves.Additive := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have : PreservesFiniteCoproducts hG.sheaves := by
    let := preadditiveColours hm Z
    have : hG.sheaves.Additive := additive_repColours hG.isSymMon hG.isEquivalence
    infer_instance
  have : HasZeroObject (sheafColours Z) := hasZeroObjectColours hm Z
  exact additive_of_preservesFiniteCoproducts _

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

/-- **Short exact sequences of representations** give triangles of sheaves. -/
theorem IsRealisation.exists_triangle (hG : IsRealisation η G)
    {S : ShortComplex (FDComod.{u, u} k H)} (hS : S.ShortExact) :
    ∃ δ : (show ColoursQCoh hm Z from hG.sheaves.obj S.X₃) ⟶
        (show ColoursQCoh hm Z from hG.sheaves.obj S.X₁)⟦(1 : ℤ)⟧,
      Triangle.mk (C := ColoursQCoh hm Z) (hG.sheaves.map S.f) (hG.sheaves.map S.g) δ ∈
        distTriang _ :=
  exists_distinguished_repSheaves (hm := hm) hG.isSymMon hG.isEquivalence hS

omit [Quasicategory (DGAlgebra k)] in
/-- **Maps to the sheaf of a representation** that vanish in a quotient come from the kernel, also
after pullback. -/
theorem IsRealisation.exists_comp_eq (hG : IsRealisation η G)
    {S : ShortComplex (FDComod.{u, u} k H)} (hS : S.ShortExact) {Y : Prestack k}
    [I : HasZeroMorphisms (sheafColours Y)] (q : Y ⟶ Z) {A : sheafColours Y}
    {s : A ⟶ (colourPullback q).obj (hG.sheaves.obj S.X₂)}
    (h : s ≫ (colourPullback q).map (hG.sheaves.map S.g) = 0) :
    ∃ t, t ≫ (colourPullback q).map (hG.sheaves.map S.f) = s := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain rfl : I = @Preadditive.preadditiveHasZeroMorphisms _ _ (preadditiveColours hm Y) :=
    Subsingleton.elim _ _
  obtain ⟨δ, hδ⟩ := hG.exists_triangle hm hS
  let := commShiftPullback hm q
  have := isTriangulated_pullbackColourMap hm q
  obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₂ _
    ((pullbackColourMap hm q).map_distinguished _ hδ) s h
  exact ⟨t, ht.symm⟩

end Exact

end SatakeTheory.MainEquivalence

end
