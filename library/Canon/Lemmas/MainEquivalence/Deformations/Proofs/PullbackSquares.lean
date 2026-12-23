import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourSquare
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback

/-!
# Commutative squares of prestacks and inverse images of sheaves

Inverse images along the two sides of a commutative square of prestacks are equal functors.  The
identification is monoidal, and a base change for affine maps along pullback squares.  Along the
squares of two products with one prestack, universal arrows change base.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pullbackSquare`: the identification.
* `SatakeTheory.MainEquivalence.isIso_exchangeMap_pullbackSquare`: base change.
* `SatakeTheory.MainEquivalence.isUniversalArrowTo_prodMap`: universal arrows.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsSpectral
open LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

section Products

variable {k : Type u} [Field k] {P O Y Y' Z : Prestack k}

theorem prodMap_square (i : P ⟶ O) (g : Y' ⟶ Y) :
    prod.map (𝟙 P) g ≫ prod.map i (𝟙 Y) = prod.map i (𝟙 Y') ≫ prod.map (𝟙 O) g := by
  simp only [prodMap_comp_prodMap, Category.comp_id, Category.id_comp]

theorem prodMap_id_fst (P : Prestack k) (g : Y' ⟶ Y) :
    prod.map (𝟙 P) g ≫ prod.fst P Y = prod.fst P Y' :=
  (prod.map_fst (𝟙 P) g).trans (Category.comp_id _)

/-- Universal left adjointability of projections depends on the second factor only. -/
theorem isUniversallyLeftAdjointable_prodFst_of_hom [CharZero k]
    (hY : IsUniversallyLeftAdjointable (prod.fst Z Y)) (f : O ⟶ Z) :
    IsUniversallyLeftAdjointable (prod.fst O Y) :=
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  hY.of_isPullback (leftFibrations_points_prodFst Z Y) (isPullback_prodMap_fst f Y)

end Products

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

section Squares

variable {P B Y Z : Prestack k} {a : Y ⟶ P} {p : P ⟶ B} {b : Y ⟶ Z} {f : Z ⟶ B}
  (w : a ≫ p = b ≫ f)

include w in
theorem pullbackColourMap_square : pullbackColourMap hm f ⋙ pullbackColourMap hm b =
    pullbackColourMap hm p ⋙ pullbackColourMap hm a :=
  (pullbackColourMap_comp hm w.symm).trans (pullbackColourMap_comp hm rfl).symm

/-- Inverse images along the sides of a commutative square.  The isomorphism is the identification
of equal functors; it does not unfold. -/
def pullbackSquare : pullbackColourMap hm f ⋙ pullbackColourMap hm b ≅
    pullbackColourMap hm p ⋙ pullbackColourMap hm a :=
  (exists_eq (a' := eqToIso (pullbackColourMap_square hm w))).choose

theorem pullbackSquare_eq : pullbackSquare hm w = eqToIso (pullbackColourMap_square hm w) :=
  (exists_eq (a' := eqToIso (pullbackColourMap_square hm w))).choose_spec

instance : NatTrans.IsMonoidal (pullbackSquare hm w).hom := by
  let i := eqToIso (pullbackColourMap_comp hm w.symm)
  let j := eqToIso (pullbackColourMap_comp hm (rfl : a ≫ p = _))
  have hi : NatTrans.IsMonoidal i.hom := isMonoidal_pullbackColourMap_comp hm w.symm
  have hj : NatTrans.IsMonoidal j.hom := isMonoidal_pullbackColourMap_comp hm rfl
  have h : (pullbackSquare hm w).hom = i.hom ≫ j.inv := by
    simp [pullbackSquare_eq, i, j]
  rw [h]
  infer_instance

theorem pullbackSquare_hom_app (M : ColoursQCoh hm B) :
    ∃ h, (pullbackSquare hm w).hom.app M = eqToHom h := by
  rw [pullbackSquare_eq, eqToIso.hom, eqToHom_app]
  exact ⟨_, rfl⟩

variable {w}

/-- **Base change** along a pullback square. -/
theorem isIso_exchangeMap_pullbackSquare (hp : SSet.leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p))
    (hsq : IsPullback (Hom.points a) (Hom.points b) (Hom.points p) (Hom.points f))
    {G : ColoursQCoh hm P ⥤ ColoursQCoh hm B} (adj : pullbackColourMap hm p ⊣ G)
    {G' : ColoursQCoh hm Y ⥤ ColoursQCoh hm Z} (adj' : pullbackColourMap hm b ⊣ G') (M) :
    IsIso (adj.exchangeMap adj' (pullbackSquare hm w).hom M) := by
  obtain ⟨e, -, he, h⟩ := exists_baseChangeSquare hm p hp ha f w hsq
  have h' : (pullbackSquare hm w).hom = e.hom := by
    ext A
    obtain ⟨_, h₁⟩ := pullbackSquare_hom_app hm w A
    obtain ⟨_, h₂⟩ := he A
    rw [h₁, h₂]
  rw [h']
  exact h adj adj' M

end Squares

variable {O Z Y : Prestack k}

/-- **Universal arrows change base** along maps of the first factor. -/
theorem isUniversalArrowTo_prodMap (hY : IsUniversallyLeftAdjointable (prod.fst Z Y)) (f : O ⟶ Z)
    {M : ColoursQCoh hm (prod Z Y)} {N : ColoursQCoh hm Z}
    {m : M ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj N}
    (h : (pullbackColourMap hm (prod.fst Z Y)).IsUniversalArrowTo m) :
    (pullbackColourMap hm (prod.fst O Y)).IsUniversalArrowTo
      ((pullbackColourMap hm (prod.map f (𝟙 Y))).map m ≫
        (pullbackSquare hm (prod.map_fst f (𝟙 Y)).symm).hom.app N) := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  exact isUniversalArrowTo_colourPullback_push (prod.map_fst f (𝟙 Y)) (fun ζ hζ =>
    (hY.isLeftAdjointableAt_field (𝟙 Z)).isKeptUniversal_of_isPullback
      (leftFibrations_points_prodFst Z Y) (isPullback_prodMap_fst f Y) (prod.map_fst f (𝟙 Y)) hζ) h
        fun A => (pullbackSquare_hom_app hm _ A).choose_spec

end SatakeTheory.MainEquivalence

end
