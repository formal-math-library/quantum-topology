import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointGysinMaps
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.RightAdjointDegrees
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleDegrees
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.CompactBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints

/-!
# Endomorphisms of the values of a Langlands functor at compact crystals

Let a Langlands functor `c` be bijective on maps to compact half-twisted crystals.  At a compact one
`x` the tensor product of `c x` with the value of a representation at a point of the curve is again
a value of `c` at a compact crystal, so it has no nonzero endomorphisms of high degree.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `CategoryTheory.Functor.eq_zero_of_shift`: maps to shifts along a functor.
* `SatakeTheory.MainEquivalence.nonempty_iso_tensorClass_of_pointValues`: values at a point.
* `SatakeTheory.MainEquivalence.exists_compact_of_pointValues`: compact crystals.
* `SatakeTheory.MainEquivalence.exists_forall_shift_eq_zero`: the endomorphisms.
-/

universe u

open Simplicial CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack MonoidalCategory
  SatakeTheory.Tori SatakeTheory.CoarseFunctor Limits
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

/-- All maps from an object to a shift of it are zero if this holds for an object with this value
under a functor that is full on them. -/
theorem CategoryTheory.Functor.eq_zero_of_shift {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D)
    [F.CommShift ℤ] [F.PreservesZeroMorphisms] {M : C} {N : D} (e : N ≅ F.obj M) {n : ℤ}
    (hF : Function.Surjective (F.map : (M ⟶ M⟦n⟧) → _)) (h : ∀ g : M ⟶ M⟦n⟧, g = 0)
    (f : N ⟶ N⟦n⟧) : f = 0 := by
  obtain ⟨g, hg⟩ := hF (e.inv ≫ f ≫ e.hom⟦n⟧' ≫ (F.commShiftIso n).inv.app M)
  rw [h g, F.map_zero] at hg
  exact (cancel_mono (e.hom⟦n⟧' ≫ (F.commShiftIso n).inv.app M)).1
    ((cancel_epi e.inv).1 (hg.symm.trans (by simp)))

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {A : Type*} [Category* A]

/-- **The value of a representation at a point of the curve**, as a tensor product. -/
theorem nonempty_iso_tensorClass_of_pointValues (V : A ⥤ sheafColours W)
    (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) (U : A)
    {N F : StableHomotopy (isStableCategory_qcoh (localSystems X W))}
    (j : (toColours _).obj N ≅ (colourPullback (pointSection _ z)).obj
      ((ColourProduct.pointValues X V).obj U) ⊗ (toColours _).obj F) :
    Nonempty (N ≅ (tensorClass (pullbackClass (evaluationAt (z ≫ entryPoint X PUnit.unit) W)
      (toSkeleton (V.obj U)))).obj F) := by
  have : (toColours (localSystems X W)).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor _)
  let o := (colourPullback (pointSection _ z)).obj ((ColourProduct.pointValues X V).obj U)
  have ho : toSkeleton o =
      pullbackClass (evaluationAt (z ≫ entryPoint X PUnit.unit) W) (toSkeleton (V.obj U)) := by
    refine Eq.trans ?_ (pullbackClass_atPoint_entryValue W z PUnit.unit (toSkeleton (V.obj U)))
    refine (Tori.toSkeleton_colourPullback _ _).trans ((congrArg (pullbackClass _)
      (Tori.toSkeleton_colourPullback _ _)).trans ((pullbackClass_pullbackClass _ _ _).trans ?_))
    exact (congrArg (pullbackClass · _) (Category.assoc _ _ _).symm).trans
      (pullbackClass_pullbackClass _ _ _).symm
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso o
  rw [← ho]
  exact ⟨(toColours _).preimageIso (j ≪≫ β_ _ _ ≪≫ i.app F)⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L) (hS : IsSatakeMap P Pd η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {V : FDComod.{u, u} k Hd ⥤ sheafColours BG}
  (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))

include hG hGd hη hS hc' hV

/-- The tensor product of the value of a representation at a point of the curve and the value of a
Langlands functor at a compact crystal is the value at a compact crystal. -/
theorem exists_compact_of_pointValues {F : StableHomotopy (isStableCategory_halfTwisted L)}
    (hF : factorsFiniteSums.{u} _ F) (z : point k ⟶ tuplesDeRham X PUnit.{u + 1})
    (U : FDComod.{u, u} k Hd) {N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (j : (toColours _).obj N ≅ (colourPullback (pointSection _ z)).obj
      ((ColourProduct.pointValues X V).obj U) ⊗ (toColours _).obj ((StableHomotopy.map
        (isStableCategory_halfTwisted L) (isStableCategory_qcoh (localSystems X BG)) c).obj F)) :
    ∃ F' : StableHomotopy (isStableCategory_halfTwisted L), factorsFiniteSums.{u} _ F' ∧
      Nonempty (N ≅ (StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c).obj F') := by
  -- the representation acts at the point
  obtain ⟨χ, hχ, h⟩ := exists_map_actionAtPoint_iso hG hGd hη hS hc'
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  have : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  obtain ⟨z', p, hz, hp⟩ := exists_withConstant_entryPoint (X := X) (ι := Labels.{u} 0)
    (z ≫ entryPoint X PUnit.unit)
  obtain ⟨O, hO⟩ := exists_sheafClass_eq
    (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (toSkeleton (V.obj U)))
  obtain ⟨e₁⟩ := nonempty_iso_tensorClass_of_pointValues V z U j
  obtain ⟨e₂⟩ := h hb (hp _) hO F
  rw [hz] at e₂
  refine ⟨_, ?_, ⟨e₁ ≪≫ e₂.symm⟩⟩
  -- its value is compact
  obtain ⟨O', ⟨a⟩, -⟩ := exists_satakeAt_adjunction hG hη (hS := hS) hb p ⟨O, U, _, hV U, hO⟩
  have hO' := preservesSmallColimits_actionAtPoint p O'.1 hG hb
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (isCocomplete_halfTwisted L)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_halfTwisted L) hO'
  have := fun J => FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_halfTwisted L)
    (isCocomplete_halfTwisted L) hO' J
  exact Triangulated.factorsFiniteSums_obj a hF

include hL hc

/-- **Endomorphisms of high degree** of the value of a representation at a point of the curve, times
the value of a Langlands functor at a compact crystal, are zero. -/
theorem exists_forall_shift_eq_zero
    (hff : ∀ {y : (halfTwisted L : SSet.{u + 1}) _⦋0⦌},
      IsCardinalCompact.{u} Cardinal.aleph0.{u} y →
      ∀ F : StableHomotopy (isStableCategory_halfTwisted L),
        Function.Bijective ((StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh (localSystems X BG)) c).map : (F ⟶ hoObj y) → _))
    {x : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} (hx : IsCardinalCompact.{u} Cardinal.aleph0.{u} x)
    (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) (U : FDComod.{u, u} k Hd)
    {N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (j : (toColours _).obj N ≅ (colourPullback (pointSection _ z)).obj
      ((ColourProduct.pointValues X V).obj U) ⊗ (toColours _).obj (hoObj (c.app _ x))) :
    ∃ b : ℤ, ∀ i, b < i → ∀ f : N ⟶ N⟦i⟧, f = 0 := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  have hi (y : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
      factorsFiniteSums.{u} (StableHomotopy (isStableCategory_halfTwisted L)) (hoObj y) ↔
        IsCardinalCompact.{u} Cardinal.aleph0.{u} y :=
    Vanishing.factorsFiniteSums_iff_isCardinalCompact (isCocomplete_halfTwisted L) _
  obtain ⟨F, hF, ⟨e⟩⟩ := exists_compact_of_pointValues hG hGd hη hS hc' hV ((hi x).2 hx) z U j
  obtain ⟨n, hn⟩ := exists_forall_hom_shift_eq_zero hG hL (isReadOn_halfTwistedTStructure hG L)
    hF hF
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (isCocomplete_halfTwisted L)
  exact ⟨n, fun i h => (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c).eq_zero_of_shift e
      (hff (y := (F⟦i⟧).as.as) ((hi _).1 ((factorsFiniteSums.{u} _).le_shift i _ hF)) F).2
        (hn i h)⟩

open LanglandsSpectral.RankOne in
attribute [local instance] preadditiveColours hasShiftColours in
/-- The same in the monoidal category of sheaves. -/
theorem exists_forall_colour_shift_eq_zero [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    (hff : ∀ {y : (halfTwisted L : SSet.{u + 1}) _⦋0⦌},
      IsCardinalCompact.{u} Cardinal.aleph0.{u} y →
      ∀ F : StableHomotopy (isStableCategory_halfTwisted L),
        Function.Bijective ((StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh (localSystems X BG)) c).map : (F ⟶ hoObj y) → _))
    {x : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} (hx : IsCardinalCompact.{u} Cardinal.aleph0.{u} x)
    (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) (U : FDComod.{u, u} k Hd)
    {N : ColoursQCoh hm (localSystems X BG)}
    (j : N ≅ (pullbackColourMap hm (pointSection _ z)).obj
      ((ColourProduct.pointValues X V).obj U) ⊗
        (MainEquivalence.toColours _).obj (hoObj (c.app _ x))) :
    ∃ b : ℤ, ∀ i, b < i → ∀ f : N ⟶ N⟦i⟧, f = 0 := by
  let E : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      ColoursQCoh hm (localSystems X BG) := MainEquivalence.toColours _
  have : E.IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor _)
  let : E.CommShift ℤ := (chosenColours hm (localSystems X BG)).commShift
  obtain ⟨b, hb⟩ := exists_forall_shift_eq_zero hG hGd hη hL hS hc hc' hV hff hx z U
    (E.objObjPreimageIso N ≪≫ j)
  exact ⟨b, fun i hi => E.eq_zero_of_shift (E.objObjPreimageIso N).symm E.map_surjective (hb i hi)⟩

end SatakeTheory.MainEquivalence

end
