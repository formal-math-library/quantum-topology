import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CompositeBoundsTwoStep
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftInvarianceConverse
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftOfInvariant
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductImageLeftInvariance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeSurjective
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.WindowBound

/-!
# The bounds along the composites for three windows

Every cohomology module of the image of two windows along the composition of graphs is the lift of
a module of the window between their ends, and the image is in degrees at least minus the dimension
of the middle one. So for three windows the bounds along the composites of two compositions of
graphs need only the comparison for the product with the third lift.

## Main results

* `LanglandsSatake.exists_windowModules_graphLift_iso_productImage`
* `LanglandsSatake.isGE_directImage_homology_windows_left`,
  `LanglandsSatake.isGE_directImage_homology_windows_right`
* `LanglandsSatake.isGE_directImage_composite_windows`,
  `LanglandsSatake.isGE_directImage_composite_homology_windows`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory Opposite
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod smooth_graphComp

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H Λ} (hG : HopfAlgebra.IsReductive k H)
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  {a b c d : ℕ}

include hG in
/-- **The cohomology of the image of two windows are lifts of windows.** -/
theorem exists_windowModules_graphLift_iso_productImage (hab : a ≤ b) (hbc : b ≤ c)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : windowModules ρ P b c A) (hB : windowModules ρ P a b B) (m : ℤ) :
    ∃ T, windowModules ρ P a c T ∧
      Nonempty ((homologyFunctor _ m).obj ((directImage (graphComp ρ a b c)).obj
        ((singleFunctor _ 0).obj (liftProduct ρ a b c A B))) ≅ (graphLift ρ a c).obj T) := by
  have : Algebra.Smooth k H := hG.1
  have hac : a ≤ c := hab.trans hbc
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hac
  have hV := isHolonomicDModule_productImage ρ (a := a) hA.1.1 hB.1.1 m
  obtain ⟨T, hT, hTW, ⟨eT⟩⟩ := exists_graphLift_iso_of_invariant (M := a) (N := e) hG P ρ hV
    (isZeroOn_productImage ρ hA.1.1 hB.1.1 hab hbc m)
    (isInvariantAlong_rightJetAction_productImage ρ hA.1.1 hB.1.1
      (smoothOfRelativeDimension_jets hG (2 * a)) hab m)
  have hqc := (IsHolonomicDModule (X := graphAmbient ρ a (a + e))).prop_of_iso eT.symm hV
  have hleft := isInvariantAlong_leftTranslation_productImage ρ (a := a) hA.1.1 hB.1.1
    (smoothOfRelativeDimension_jets hG (2 * (a + e))) hbc hA.1.2.2 m
  have hsat := isSatakeModule_of_isInvariantAlong_graphLift hG P ρ (M := a) (N := e) hT hTW
    (hleft.of_iso eT.symm) hqc.isQuasicoherent
  exact ⟨T, (windowModules_iff hac).2 ⟨hsat.1, by rw [Nat.add_sub_cancel_left]; exact hsat.2⟩,
    ⟨eT.symm⟩⟩

variable [∀ Z : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Z))).IsLeftAdjoint]
  (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient d k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
  {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (hA : windowModules ρ P c d A) (hB : windowModules ρ P b c B) (hC : windowModules ρ P a b C)

include hG hab hbc hcd hA hB hC in
/-- **The bound along the second composition for the product of three windows, the first one
taken on the left.** -/
theorem isGE_directImage_homology_windows_left
    (hK : ∀ r j, Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule
            (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct _ (graphAmbient ρ a b)).obj ((extendFromOpen
            (relativeDimensionPart (graphComp ρ b c d) r) (differentialOperatorSheaf _)).obj
              (liftProduct ρ b c d A B))).obj ((graphLift ρ a b).obj C)))) ≅
      ((externalProduct _ (graphAmbient ρ a b)).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (graphComp ρ b c d)).sheafHom).obj
          ((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart (graphComp ρ b c d) r)
            (differentialOperatorSheaf _)).obj (liftProduct ρ b c d A B)))))).obj
              ((graphLift ρ a b).obj C))) (m : ℤ) :
    ((directImage (graphComp ρ a b d)).obj ((singleFunctor _ 0).obj ((homologyFunctor _ m).obj
      ((directImage (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)))).obj
        ((singleFunctor _ 0).obj (((externalProduct _ _).obj (liftProduct ρ b c d A B)).obj
          ((graphLift ρ a b).obj C))))))).IsGE (-(jetsDimension k H (2 * b) : ℤ)) :=
  isGE_directImage_homology_composite_left ρ P _ hC hK
    (fun m => exists_windowModules_graphLift_iso_productImage hG hbc hcd hA hB m)
    (fun _ _ hT hT' => isGE_directImage_graphComp_windows hG hab (hbc.trans hcd) hT hT') m

include hG hab hbc hcd hA hB hC in
/-- **The bound along the second composition for the product of three windows, the first one
taken on the right.** -/
theorem isGE_directImage_homology_windows_right
    (hK : ∀ r j, Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule
            (prod.map (𝟙 (graphAmbient ρ c d)) (graphComp ρ a b c))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct (graphAmbient ρ c d) _).obj
            ((graphLift ρ c d).obj A)).obj ((extendFromOpen
              (relativeDimensionPart (graphComp ρ a b c) r) (differentialOperatorSheaf _)).obj
                (liftProduct ρ a b c B C))))) ≅
      ((externalProduct (graphAmbient ρ c d) _).obj ((graphLift ρ c d).obj A)).obj
        ((homologyFunctor _ j).obj
          ((kInjectiveDerived (transferBimodule (graphComp ρ a b c)).sheafHom).obj
            ((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart (graphComp ρ a b c) r)
              (differentialOperatorSheaf _)).obj (liftProduct ρ a b c B C))))))) (m : ℤ) :
    ((directImage (graphComp ρ a c d)).obj ((singleFunctor _ 0).obj ((homologyFunctor _ m).obj
      ((directImage (prod.map (𝟙 (graphAmbient ρ c d)) (graphComp ρ a b c))).obj
        ((singleFunctor _ 0).obj (((externalProduct _ _).obj ((graphLift ρ c d).obj A)).obj
          (liftProduct ρ a b c B C))))))).IsGE (-(jetsDimension k H (2 * c) : ℤ)) :=
  isGE_directImage_homology_composite_right ρ P _ hA hK
    (fun m => exists_windowModules_graphLift_iso_productImage hG hab hbc hB hC m)
    (fun _ _ hT hT' => isGE_directImage_graphComp_windows hG (hab.trans hbc) hcd hT hT') m

include hG hab hbc hcd hA hB hC in
/-- **The bound along `(graphComp b c d × 1) ≫ graphComp a b d` for three windows.** -/
theorem isGE_directImage_composite_windows
    (hK : ∀ r j, Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule
            (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct _ (graphAmbient ρ a b)).obj ((extendFromOpen
            (relativeDimensionPart (graphComp ρ b c d) r) (differentialOperatorSheaf _)).obj
              (liftProduct ρ b c d A B))).obj ((graphLift ρ a b).obj C)))) ≅
      ((externalProduct _ (graphAmbient ρ a b)).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (graphComp ρ b c d)).sheafHom).obj
          ((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart (graphComp ρ b c d) r)
            (differentialOperatorSheaf _)).obj (liftProduct ρ b c d A B)))))).obj
              ((graphLift ρ a b).obj C))) :
    ((directImage (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫
      graphComp ρ a b d)).obj ((singleFunctor _ 0).obj
        (((externalProduct _ _).obj (liftProduct ρ b c d A B)).obj
          ((graphLift ρ a b).obj C)))).IsGE
      (-(jetsDimension k H (2 * c) : ℤ) + -(jetsDimension k H (2 * b) : ℤ)) := by
  have := isGE_directImage_graphComp_windows hG hbc hcd hA hB
  exact isGE_directImage_composite ρ P _ hC
    (isHolonomicDModule_externalProduct inferInstance
        (isHolonomicDModule_liftProduct ρ hA.1.1 hB.1.1)
      (isHolonomicDModule_graphLift ρ hC.1.1))
    hK (fun m => exists_windowModules_graphLift_iso_productImage hG hbc hcd hA hB m)
    fun _ _ hT hT' => isGE_directImage_graphComp_windows hG hab (hbc.trans hcd) hT hT'

set_option maxHeartbeats 800000 in
-- the products of four graphs are compared by unfolding
include hG hab hbc hcd in
/-- **The bound along the composite for four windows**, the last two composed first: the
cohomology along `1 × graphComp a b c` of a product of four windows is in degrees at least minus
the sum of the dimensions of the other middle windows along the composite. -/
theorem isGE_directImage_composite_homology_windows {e : ℕ} (hde : d ≤ e)
    {A' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient e k))}
    (hA' : windowModules ρ P d e A') (hA : windowModules ρ P c d A) (hB : windowModules ρ P b c B)
    (hC : windowModules ρ P a b C)
    (hKg : ∀ r j, Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (prod.map
            (𝟙 (graphAmbient ρ d e ⨯ graphAmbient ρ c d)) (graphComp ρ a b c))).sheafHom).obj
          ((singleFunctor _ 0).obj
              (((externalProduct (graphAmbient ρ d e ⨯ graphAmbient ρ c d) _).obj
            (liftProduct ρ c d e A' A)).obj ((extendFromOpen
              (relativeDimensionPart (graphComp ρ a b c) r) (differentialOperatorSheaf _)).obj
                (liftProduct ρ a b c B C))))) ≅
      ((externalProduct (graphAmbient ρ d e ⨯ graphAmbient ρ c d) _).obj
        (liftProduct ρ c d e A' A)).obj ((homologyFunctor _ j).obj
          ((kInjectiveDerived (transferBimodule (graphComp ρ a b c)).sheafHom).obj
            ((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart (graphComp ρ a b c) r)
              (differentialOperatorSheaf _)).obj (liftProduct ρ a b c B C)))))))
    (hKf : ∀ T, windowModules ρ P a c T → ∀ r j, Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule
            (prod.map (graphComp ρ c d e) (𝟙 (graphAmbient ρ a c)))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct _ (graphAmbient ρ a c)).obj ((extendFromOpen
            (relativeDimensionPart (graphComp ρ c d e) r) (differentialOperatorSheaf _)).obj
              (liftProduct ρ c d e A' A))).obj ((graphLift ρ a c).obj T)))) ≅
      ((externalProduct _ (graphAmbient ρ a c)).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (graphComp ρ c d e)).sheafHom).obj
          ((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart (graphComp ρ c d e) r)
            (differentialOperatorSheaf _)).obj (liftProduct ρ c d e A' A)))))).obj
              ((graphLift ρ a c).obj T))) (m : ℤ) :
    ((directImage (prod.map (graphComp ρ c d e) (𝟙 (graphAmbient ρ a c)) ≫
      graphComp ρ a c e)).obj ((singleFunctor _ 0).obj ((homologyFunctor _ m).obj
        ((directImage (prod.map (𝟙 (graphAmbient ρ d e ⨯ graphAmbient ρ c d))
          (graphComp ρ a b c))).obj ((singleFunctor _ 0).obj
            (((externalProduct (graphAmbient ρ d e ⨯ graphAmbient ρ c d) _).obj
              (liftProduct ρ c d e A' A)).obj (liftProduct ρ a b c B C))))))).IsGE
      (-(jetsDimension k H (2 * d) : ℤ) + -(jetsDimension k H (2 * c) : ℤ)) := by
  have := compactSpace_prod (graphAmbient ρ b c) (graphAmbient ρ a b)
  have : Smooth (prod.map (𝟙 (graphAmbient ρ d e ⨯ graphAmbient ρ c d))
      (graphComp ρ a b c)).left :=
    MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_prod_map_id _ _).map (Over.forget _)).flip (smooth_graphComp ρ a b c)
  obtain ⟨K⟩ := nonempty_homology_directImage_id_map_iso (graphComp ρ a b c)
    (liftProduct ρ a b c B C) (liftProduct ρ c d e A' A) hKg m
  obtain ⟨T, hT, ⟨i⟩⟩ := exists_windowModules_graphLift_iso_productImage hG hab hbc hB hC m
  exact @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
    ((directImage _).mapIso ((singleFunctor _ 0).mapIso
      (K ≪≫ ((externalProduct (graphAmbient ρ d e ⨯ graphAmbient ρ c d) _).obj _).mapIso i).symm)) _
    (isGE_directImage_composite_windows hG (hab.trans hbc) hcd hde hA' hA hT (hKf T hT))

end SatakePackage.LanglandsSatake

end
