import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.AffineBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.FramedBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Sheaves on stacks affine over one with a torsor

Let `L` be affine over a perfect Artin stack `Z` with a map to the classifying stack of a connected
reductive group, and suppose that on the torsor over `Z` that it gives the compact sheaves detect
which sheaves are bounded below.  Then a sheaf `M` on `L` is bounded below if for each compact sheaf
there is one bound for its maps to the products of `M` with all irreducible representations.  For
this property passes to the pushforward of `M` to `Z`, by the projection formula.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_tensorClass_iff`: the projection formula.
* `SatakeTheory.CoarseFunctor.isEventuallyCoconnective_of_frames`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasCoproductsColours

variable {k : Type u} [Field k] [CharZero k]

section Colours

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Y : Prestack k}

/-- The compact objects of the monoidal homotopy category see a sheaf as bounded below if the
compact sheaves do. -/
theorem factorsFiniteSums_le_boundedMapsTo_toColours {M : StableHomotopy (isStableCategory_qcoh Y)}
    (h : factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh Y)) ≤ boundedMapsTo M) :
    factorsFiniteSums.{u} (ColoursQCoh hm Y) ≤ boundedMapsTo ((toColours hm Y).obj M) :=
  fun K hK => by
  let E := toColours hm Y
  let : E.asEquivalence.functor.CommShift ℤ := (chosenColours hm Y).commShift
  let : E.inv.CommShift ℤ := E.asEquivalence.commShiftInverse ℤ
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := isStableCategory_qcoh Y)
    (isCocomplete_qcoh Y)
  let a : E.inv ⊣ E := E.asEquivalence.symm.toAdjunction
  exact (boundedMapsTo_obj_iff a).1 (h _ (Triangulated.factorsFiniteSums_obj a hK))

end Colours

variable {L Z : Prestack k} {f : L ⟶ Z}

/-- **The projection formula** for maps and a dualisable class. -/
theorem subsingleton_hom_tensorClass_iff {R : qcohHo.obj (op L) ⥤ qcohHo.obj (op Z)}
    (adj : sheafPullback f ⊣ R) {c : SheafClasses Z} (hc : c ∈ dualisableClasses Z)
    {K : qcohHo.obj (op Z)} {M : qcohHo.obj (op L)} :
    Subsingleton (K ⟶ (tensorClass c).obj (R.obj M)) ↔
      Subsingleton ((sheafPullback f).obj K ⟶ (tensorClass (pullbackClass f c)).obj M) := by
  obtain ⟨o, o', ⟨_⟩, rfl⟩ := hc
  let _ := BraidedCategory.exactPairing_swap o o'
  let _ := Functor.Monoidal.mapExactPairing (LanglandsSpectral.colourPullback f) o' o
  obtain ⟨a⟩ := nonempty_adjunction_tensorClass o' o
  obtain ⟨b⟩ := nonempty_adjunction_tensorClass ((LanglandsSpectral.colourPullback f).obj o')
    ((LanglandsSpectral.colourPullback f).obj o)
  rw [toSkeleton_colourPullback, toSkeleton_colourPullback] at b
  obtain ⟨i⟩ := nonempty_tensorClass_comp_sheafPullback_iso f (toSkeleton o')
  exact ((a.homEquiv K _).symm.trans ((adj.homEquiv _ M).symm.trans
    ((i.app K).homFromEquiv.trans (b.homEquiv _ M)))).subsingleton_congr

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj}

/-- The classes of representations are dualisable. -/
theorem mem_dualisableClasses_of_isRepresentationClass (hη : IsClassifyingStack k H η)
    {V : FDComod.{u, u} k H} {c : SheafClasses B} (hc : IsRepresentationClass η (degreeZero V) c) :
    c ∈ dualisableClasses B := by
  obtain ⟨V', -, h⟩ := exists_exactPairing_of_isRepresentationClass hη V
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hη
  obtain ⟨o, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨o', ho'⟩ := exists_sheafClass_eq (x (degreeZero V'))
  exact ⟨(toSheafColours B).obj (hoObj o), (toSheafColours B).obj (hoObj o'),
    h hc (show IsRepresentationClass η _ (sheafClass o') from ho' ▸ hx _), rfl⟩

/-- **Boundedness on stacks affine over one with a torsor** on which compact sheaves detect it. -/
theorem isEventuallyCoconnective_of_frames [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η) (hL : IsPerfectArtinStack L) (hZ : IsPerfectArtinStack Z)
    (hf : IsAffineMorphism (Hom.points f)) (v : Z ⟶ B)
    (h : ∀ N : (QCoh (torsor η v) : SSet.{u + 1}) _⦋0⦌,
      factorsFiniteSums.{u} (ColoursQCoh hm (torsor η v)) ≤
        boundedMapsTo ((hoToColours hm (torsor η v)).obj (hoObj N)) →
          IsEventuallyCoconnective (connectiveSheaves (torsor η v)) N)
    {M : StableHomotopy (isStableCategory_qcoh L)}
    (hM : ∀ K : StableHomotopy (isStableCategory_qcoh L), factorsFiniteSums.{u} _ K → ∃ b : ℤ,
      ∀ (V : FDComod.{u, u} k H) (c : SheafClasses B), IsRepresentationClass η (degreeZero V) c →
        ∀ i > b, Subsingleton (K⟦i⟧ ⟶ (tensorClass (pullbackClass (f ≫ v) c)).obj M)) :
    IsEventuallyCoconnective (connectiveSheaves L) M.as.as := by
  let hC := isStableCategory_qcoh L
  let hD := isStableCategory_qcoh Z
  obtain ⟨G, ⟨a⟩⟩ := exists_adjunction_underlyingPullback hm exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange f hC.quasicategory
    hD.quasicategory hL hZ
  have hG := preservesSmallColimits_of_adjunction hm exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange f hC.quasicategory
    hD.quasicategory a hL hZ
  let F : StableHomotopy hD ⥤ StableHomotopy hC := StableHomotopy.map hD hC (underlyingPullback f)
  let R : StableHomotopy hC ⥤ StableHomotopy hD := StableHomotopy.map hC hD G.hom
  let adj : F ⊣ R := a.homotopyCategoryAdjunction
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hD) (hD := hC)
    (preservesSmallColimits_underlyingPullback_field f)
  have : R.Additive := adj.right_adjoint_additive
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R := fun J =>
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _) hG J
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hC) (isCocomplete_qcoh L)
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hD) (isCocomplete_qcoh Z)
  refine isEventuallyCoconnective_of_affinePushforward hL.1 hZ.1 hf a.homotopyCategoryAdjunction
    (isEventuallyCoconnective_of_torsor hH hη v (h _
      (factorsFiniteSums_le_boundedMapsTo_toColours fun K hK =>
        boundedMapsTo_torsor hH hη v hZ (fun K hK => ?_) hK)))
  obtain ⟨b, hb⟩ := hM (F.obj K) (Triangulated.factorsFiniteSums_obj adj hK)
  refine ⟨b, fun V c hc i hi => ?_⟩
  refine (subsingleton_hom_tensorClass_iff adj (pullbackClass_mem_dualisableClasses v
    (mem_dualisableClasses_of_isRepresentationClass hη hc))).2 ?_
  have := hb V c hc i hi
  rw [← pullbackClass_pullbackClass] at this
  exact (((F.commShiftIso i).app K).homFromEquiv).subsingleton_congr.2 this

end SatakeTheory.CoarseFunctor

end
