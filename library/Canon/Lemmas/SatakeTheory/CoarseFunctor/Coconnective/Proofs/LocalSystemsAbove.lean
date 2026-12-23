import Canon.Lemmas.CategoryTheory.Triangulated.DualMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.ConnectiveProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LocalSystemsBound
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.SheafDegrees

/-!
# Sheaves on local systems bounded above at a point

Let `N` be a quasi-coherent sheaf on the local systems on a curve for a connected reductive group.
If for each compact sheaf the maps to the products of `N` with the values at a point of all
irreducible representations vanish above one degree, then `N` is bounded above.  For there is a
sheaf `M` such that the maps to `M` are dual to the cohomology of products with `N`, and upper
bounds for `N` are lower bounds for `M`.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `SatakeTheory.CoarseFunctor.exists_forall_subsingleton_hom_iff`: the dual sheaf.
* `SatakeTheory.CoarseFunctor.exists_connectiveHo_of_evaluations`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
  ClassicalLanglands SatakeTheory.Tori Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours isTriangulatedColours
  hasCoproductsColours preservesCoproducts_tensorRight commShiftToColours

section

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}

/-- On a perfect Artin stack each sheaf `N` has a dual sheaf `M` for the maps from the unit. -/
theorem exists_forall_subsingleton_hom_iff (hY : IsPerfectArtinStack Y) (N : ColoursQCoh hm Y) :
    ∃ M : ColoursQCoh hm Y, ∀ B, Subsingleton (B ⟶ M) ↔ Subsingleton (𝟙_ _ ⟶ B ⊗ N) := by
  have := locallySmallColours hm hY
  obtain ⟨L, x, hx, hdet⟩ := exists_dualisable_generators hm hY
  refine Triangulated.exists_forall_subsingleton_hom_iff x (fun l => ?_) hdet
    (factorsFiniteSums_of_exactPairing hY (𝟙_ _) (𝟙_ _)) N
  obtain ⟨P, ⟨_⟩⟩ := hx l 0
  let : ExactPairing (x l) P := exactPairingCongrLeft ((shiftFunctorZero _ ℤ).app (x l)).symm
  exact factorsFiniteSums_of_exactPairing hY _ P

/-- Maps to products with a class in the monoidal homotopy category. -/
theorem subsingleton_shift_hom_tensorClass_iff (V : ColoursQCoh hm Y)
    {K M : StableHomotopy (isStableCategory_qcoh Y)} (i : ℤ) :
    Subsingleton (K⟦i⟧ ⟶ (tensorClass (toSkeleton V)).obj M) ↔
      Subsingleton (((toColours hm Y).obj K)⟦i⟧ ⟶ V ⊗ (toColours hm Y).obj M) := by
  let E := toColours hm Y
  obtain ⟨e⟩ := nonempty_toSheafColours_comp_tensorRight_iso V
  exact ((Functor.FullyFaithful.ofFullyFaithful E).homEquiv.trans
    (((E.commShiftIso i).app K).homFromEquiv.trans
      (e.symm.app M ≪≫ β_ _ V).homToEquiv)).subsingleton_congr

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Sheaves on local systems** are bounded above if their products with the values at a point of
all irreducible representations are so for compact sheaves, with one bound for each of these. -/
theorem exists_connectiveHo_of_evaluations (hG : HopfAlgebra.IsReductive k (A := H))
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hN : ∀ (x : Prestack.point k ⟶ schemeDeRham X)
      (K : StableHomotopy (isStableCategory_qcoh (localSystems X BG))),
      factorsFiniteSums.{u} _ K → ∃ b : ℤ, ∀ (V : FDComod.{u, u} k H) (c : SheafClasses BG),
        IsRepresentationClass η (degreeZero V) c → ∀ i > b,
          Subsingleton (K⟦-i⟧ ⟶ (tensorClass (pullbackClass (evaluationAt x BG) c)).obj N)) :
    ∃ n : ℤ, connectiveHo (localSystems X BG)
      (N⟦n⟧ : StableHomotopy (isStableCategory_qcoh (localSystems X BG))) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have hL := isPerfectArtinStack_localSystems (X := X) hG hη
  let E := toColours hm (localSystems X BG)
  obtain ⟨M', hM'⟩ := exists_forall_subsingleton_hom_iff hL (E.obj N)
  let M := E.objPreimage M'
  have hM B : Subsingleton (B ⟶ E.obj M) ↔ Subsingleton (𝟙_ _ ⟶ B ⊗ E.obj N) :=
    ((E.objObjPreimageIso M').homToEquiv).subsingleton_congr.trans (hM' B)
  suffices h : IsEventuallyCoconnective (connectiveSheaves (localSystems X BG)) M.as.as by
    obtain ⟨n, hn⟩ := h
    have hs := isTStructure_connectiveSheaves hL.1
    refine ⟨n, connectiveHo_of_tensorClass hL (E := unitObject _) (sheafClass_structureSheaf _)
      fun A hA i hi => (subsingleton_shift_hom_tensorClass_iff (E.obj (hoObj A)) _).2 ?_⟩
    obtain ⟨A', hA'⟩ := DerivedFoundations.exists_isShift (isStableCategory_qcoh _) i A
    have h := (hA' A').2 ⟨Iso.refl _⟩
    have h' := (DerivedFoundations.mem_coconnectiveUpTo_iff hs n _).1 hn A'
      (DerivedFoundations.connectiveFrom_antitone hs (by lia) ⟨A, hA, h⟩)
    obtain ⟨j⟩ := nonempty_shift_hoToColours_iso (hm := hm) h
    obtain ⟨u⟩ := nonempty_toColours_unitObject_iso hm (localSystems X BG)
    exact ((shiftFunctor _ (-i)).mapIso u).homFromEquiv.subsingleton_congr.2
      ((Triangulated.subsingleton_shift_hom_iff hM _ i).1 ((j.homFromEquiv.trans
        (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm).subsingleton_congr.2 h'))
  refine isEventuallyCoconnective_of_evaluations hG hη fun x K hK => ?_
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_qcoh _)
  have : E.asEquivalence.functor.Additive := inferInstanceAs E.Additive
  have : E.asEquivalence.inverse.Additive := E.asEquivalence.toAdjunction.right_adjoint_additive
  have : E.asEquivalence.symm.inverse.Additive := inferInstanceAs E.Additive
  have hC := factorsFiniteSums_iff_exactPairing (hm := hm) hL
  obtain ⟨K', ⟨_⟩⟩ := (hC (E.obj K)).1
    (Triangulated.factorsFiniteSums_obj E.asEquivalence.toAdjunction hK)
  obtain ⟨b, hb⟩ := hN x (E.inv.obj K')
    (Triangulated.factorsFiniteSums_obj E.asEquivalence.symm.toAdjunction
      ((hC K').2 ⟨_, ⟨BraidedCategory.exactPairing_swap (E.obj K) K'⟩⟩))
  refine ⟨b, fun V c hc i hi => ?_⟩
  obtain ⟨V', -, hV⟩ := exists_exactPairing_of_isRepresentationClass hη V
  obtain ⟨w, hw, -⟩ := exists_isRepresentationClass hη
  obtain ⟨o, rfl⟩ := Quotient.exists_rep c
  obtain ⟨o', ho'⟩ := Quotient.exists_rep (w (degreeZero V'))
  obtain ⟨_⟩ := hV hc ((congrArg (IsRepresentationClass η _) ho').mpr (hw _))
  let F := colourPullback (evaluationAt x BG)
  let := Functor.Monoidal.mapExactPairing F o o'
  have h1 (o : sheafColours BG) : pullbackClass (evaluationAt x BG) ⟦o⟧ = toSkeleton (F.obj o) :=
    (toSkeleton_colourPullback _ _).symm
  have h := hb V' _ (hw _) i hi
  rw [← ho', h1, subsingleton_shift_hom_tensorClass_iff (hm := hm)] at h
  rw [h1, subsingleton_shift_hom_tensorClass_iff (hm := hm)]
  exact (Triangulated.subsingleton_hom_tensor_iff hM _ K' _ (F.obj o') i).2 (((shiftFunctor _
    (-i)).mapIso (E.asEquivalence.counitIso.app K')).homFromEquiv.subsingleton_congr.1 h)

end SatakeTheory.CoarseFunctor
