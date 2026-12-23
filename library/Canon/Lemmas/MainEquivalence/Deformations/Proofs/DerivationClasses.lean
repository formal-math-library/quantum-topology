import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ContinuedDerivations
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Operators that continue a derivation give classes of deformations

Let a derivation of representations give the classes of the representations along a first-order
thickening of a point of the local systems.  Then each operator that continues this derivation gives
the class of its sheaf, as soon as the sheaf is seen on vectors that come from products.

## Main results

* `SatakeTheory.MainEquivalence.ContinuesDerivation.givesClass`
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
open AlgebraicGeometry LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
open SatakeTheory.Tori
open SSet (hoObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Inverse images of shifts of the structure sheaf. -/
theorem nonempty_pullback_shift_structureSheaf_iso {Y Z : Prestack k} (f : Y ⟶ Z) (i : ℤ) :
    Nonempty ((pullbackColourMap hm f).obj ((toColours Z).obj ((hoObj (structureSheaf Z))⟦i⟧)) ≅
      (toColours Y).obj ((hoObj (structureSheaf Y))⟦i⟧)) := by
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Z)
    (hD := isStableCategory_qcoh Y) (preservesSmallColimits_underlyingPullback_field f)
  exact ⟨((CoarseFunctor.toColoursPull hm f).app _).symm ≪≫ (toColours Y).mapIso
    (((CoarseFunctor.hoPull f).commShiftIso i).app _ ≪≫ (shiftFunctor _ i).mapIso
      (eqToIso (CoarseFunctor.hoPull_obj_unitObject f)))⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {A : Type*} [Category* A]
  [MonoidalCategory A] [BraidedCategory A] [Preadditive A] {W : Prestack k}
  {V : A ⥤ sheafColours W} [V.Monoidal] {Q : A} {w : NaturalDerivation (𝟭 A) Q}
  {T : sheafColours (localSystems X W)} {γ : (ColourProduct.pointValues X V).obj Q ⟶
    (LanglandsSpectral.colourPullback (forgetTuple X W PUnit)).obj T}

/-- **An operator that continues a derivation gives the class of the deformation** of its sheaf,
along each first-order thickening along which the derivation gives the classes of the
representations. -/
theorem ContinuesDerivation.givesClass {M : ColoursQCoh hm (localSystems X W)} {b : M ⟶ M ⊗ T}
    (hb : ContinuesDerivation V w γ b) {O : Prestack k} {D : SplitThickening hm O}
    {f : O ⟶ localSystems X W}
    {κ : (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).obj T ⟶ D.triangle.degree}
    (hκ : ∀ U, D.GivesClassOver f κ (tuplesDeRham X PUnit)
      (withCoefficients (ColourProduct.pointValues X V) (w.app U) γ))
    (hM : HasVectorsFrom (Set.range fun i : ℤ => (toColours _).obj
      ((hoObj (structureSheaf (localSystems X W)))⟦i⟧)) (fun _ g => IsOperatorOn
        (fun U => withCoefficients (ColourProduct.pointValues X V) (w.app U) γ) g)
      (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl) M) :
    GivesClass D.triangle (pullbackColourMap hm D.retraction) (pullbackColourMap hm f) κ b := by
  have := fun B A => D.isIso_projectionMap B A
  let := D.pushLax
  obtain ⟨E, hE⟩ := exists_naturalDerivation D.isDerivation
    (R := pullbackColourMap hm D.retraction) (pullbackColourMap hm f)
  have hE₁ {N : ColoursQCoh hm (localSystems X W)} {g : N ⟶ N ⊗ T}
      (hg : IsOperatorOn (fun U => withCoefficients (ColourProduct.pointValues X V) (w.app U) γ)
        g) : E.app N = withCoefficients _ g κ := by
    obtain ⟨m, M, η, hη, h⟩ := hg
    rw [withCoefficients, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
    exact (hE N).unique ((M.givesClassOver D f κ hκ).of_universal
      (isUniversallyLeftAdjointable_prodFst_tuplesDeRham X _) hη h)
  have hE₂ : ∀ U ∈ Set.range fun i : ℤ => (toColours _).obj
      ((hoObj (structureSheaf (localSystems X W)))⟦i⟧), E.app U = 0 := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨a⟩ := nonempty_pullback_shift_structureSheaf_iso (hm := hm) f i
    obtain ⟨b⟩ := nonempty_pullback_shift_structureSheaf_iso (hm := hm) D.retraction i
    have h : GivesClass D.triangle (pullbackColourMap hm D.retraction) (pullbackColourMap hm f) κ
      _ := givesClass_zero (b ≪≫ a.symm)
    refine (hE _).unique (Eq.mpr ?_ h)
    rw [GivesClass, withCoefficients, Functor.map_zero, Limits.zero_comp]
  have h (p : Preadditive (ColoursQCoh hm (localSystems X W))) (hp : p = preadditiveColours hm _)
      (hb : ContinuesOperators (C := ColoursQCoh hm (localSystems X W)) (Set.range fun i : ℤ =>
        (toColours _).obj ((hoObj (structureSheaf (localSystems X W)))⟦i⟧)) (fun _ g =>
          IsOperatorOn (fun U => withCoefficients (ColourProduct.pointValues X V) (w.app U) γ) g)
            b) :
      withCoefficients (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl) b κ = E.app M := by
    subst hp
    exact hb.eq_app hM κ E hE₁ hE₂
  rw [GivesClass, h _ (additiveColours_eq _) hb]
  exact hE M

end SatakeTheory.MainEquivalence

end
