import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RepresentationJoins
import Canon.Lemmas.MainEquivalence.Local.Proofs.SatakeStrictness
import Canon.Lemmas.MainEquivalence.Local.Proofs.StrictJoins
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection
import Canon.Lemmas.SatakeTheory.Existence.Duals.MappedJoins
import Canon.Lemmas.SatakeTheory.Unique.Twist

/-!
# Satake functors at exterior products of representations

A Satake functor takes the exterior product of representations of the dual group, over a colour
with several labels, to the join of its values over one label.  If one of the representations is
irreducible and not trivial, its value is strict.  So the value at the exterior product has the
bound at the trivial chains even after a shift.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `MainEquivalence.trivialCoaisle_spreadClass`: the value at an exterior product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsTheory DerivedGeometry MonoidalCategory SatakeTheory SatakeTheory.Tori
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (θ : CanonicalSquareRoot X.hom) (hHd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)

include θ hHd hdual hη hS in
/-- **The value at an exterior product of representations**, one of them irreducible and not
trivial, has the bound at the trivial chains even after a shift. -/
theorem trivialCoaisle_spreadClass [InnerFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))]
    {n : ℕ} {V : Labels.{u} n → FDComod.{u, u} k Hd} {i₀ : Labels.{u} n} [Simple (V i₀)]
    (hV : IsEmpty (V i₀ ≅ 𝟙_ _)) {c : Labels.{u} n → SheafClasses BG}
    (hc : ∀ i, IsRepresentationClass η (degreeZero (V i)) (c i))
    {A : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (hA : sheafClass A = spreadClass X c)
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (wholeObj.{u} n)) :
        SSet.{u + 1}) _⦋0⦌} (hx : x.1 = (S.app _ ((fromSpreadSheaves X BG n).app _ A).1).1) :
    trivialCoaisle hL hH (wholeObj.{u} n) ((hoObj x :
      StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X) (wholeObj.{u} n)))⟦(1 : ℤ)⟧) := by
  have := hHd.1
  have : Algebra.FiniteType k Hd := inferInstance
  have := hHd.isSemisimple_comod
  have : TensorCat.IsLocallyFinite k (FDComod.{u, u} k Hd) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  have := quasicategory_localHeckeSheaves (X := X) hH
  have hP := hasTuples_localHeckeSheaves (X := X) hH
  have hΦ : PreservesValuesAndColimits (representationFamily.proj X BG) (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
        (S ≫ (automorphicFamily k H X).ι) :=
    preservesValuesAndColimits_comp hS.1 (preservesValuesAndColimits_automorphicInclusion hH)
  obtain ⟨R, -, _, hRl, hR⟩ := exists_representationLabels X hη
  have := preservesFiniteCoproducts_imageFunctor hq hP hΦ (F := R)
  have hF := (hasStrictValues_of_isSatakeMap (hL := hL) (hH := hH) (hq := hq) θ hHd hdual hη hRl hR
    hS hΦ hP).1
  have hF𝒬 (V) : halfTwisted k H X ((imageFunctor hq hP R hΦ).toFunctor.obj V) :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (S.app _ (R.toFunctor.obj V).as.as).2
  obtain ⟨J, hJ⟩ := exists_sheafClass_eq (∏ i : Fin (n + 1), pullbackClass
    (ObjectProperty.homMk (powerEval BG (n + 1) i)) (c ⟨i⟩))
  have hJ' := isValueJoin_of_exteriorClass hη hR (U := fun i => V ⟨i⟩) (c := fun i => c ⟨i⟩)
    (fun i => hc ⟨i⟩) hJ
  obtain ⟨e⟩ := sheafClass_eq_iff.1 (hA.trans (c := sheafClass
      ((underlyingPullback (spreadValues X BG n)).app _ J)) (by
    rw [← pullbackClass_sheafClass, hJ, map_prod]
    refine (Equiv.ulift.symm.prod_comp fun i => pullbackClass (entryValue X BG i) (c i)).symm.trans
      (Finset.prod_congr rfl fun i _ => ?_)
    rw [pullbackClass_pullbackClass]
    exact congrArg (pullbackClass · (c ⟨i⟩))
      (ObjectProperty.hom_ext _ (powerLift_powerEval _ i)).symm))
  let b := (fibreHo (representationFamily.proj X BG) (wholeObj.{u} n)).mapIso
    ((mapHo (fromSpreadSheaves X BG n)).mapIso e.symm)
  have hb : (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (wholeObj.{u} n)) b.hom :=
    isHomLift_fibreHo_map _
  have key := hJ'.map (S := imageFunctor hq hP R hΦ)
    (fun Y Z f x => keepsAt_of_preservesValuesAndColimits hr hq hΦ f x) fun V =>
      ⟨Iso.refl _, IsHomLift.id ((imageFunctor hq hP R hΦ).obj_toFunctor V)⟩
  obtain ⟨_, h⟩ := x
  subst hx
  exact hF.trivialCoaisle_shift_of_isValueJoin hF𝒬 (V := fun i => V ⟨i⟩) (i₀ := i₀.down)
    (o := Equiv.refl _) hV (J := hoObj ⟨_, h⟩)
      (key.of_iso (i := (mapHo (S ≫ (automorphicFamily k H X).ι)).mapIso b) (Hecke.isHomLift_map
        ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hΦ.choose)) hb))

end MainEquivalence

end
