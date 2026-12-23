import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootFamily
import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ProductWeights
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# Products with universal arrows

Let `S` and `T` be morphisms from a stack of chains to a stack of bundles.  A D-module `K` on the
chains acts on a D-module `M` on the bundles with the value `N`, when the product of `K` with the
pullback of `M` along `S` has an arrow universal to pullback of `N` along `T`.

## Main definitions and results

* `SatakeTheory.Tori.VanishesAt`: a D-module vanishes at a point.
* `SatakeTheory.Tori.HasProductArrow`: the universal arrow.
* `SatakeTheory.Tori.isZero_of_sheafClass_eq_mul`, `SatakeTheory.Tori.isZero_iff_of_isUnit`: products
  with zero and with invertible sheaves.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory DerivedGeometry InfinityCat SSet
  LanglandsSpectral LanglandsTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj)
open DerivedGeometry.Prestack (sheafPullback pullbackClass sheafClass qcohHo underlyingPullback)

noncomputable section

namespace SatakeTheory.Tori

section Products

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Prestack k}
  {A B M : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- The product of a sheaf with zero is zero. -/
theorem isZero_of_sheafClass_eq_mul (h : sheafClass M = sheafClass A * sheafClass B)
    (hA : IsZero (hoObj A)) : IsZero (hoObj M) := by
  have := quasicategory_dgAlgebra k
  have : (toSheafColours Y).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor Y)
  obtain ⟨i⟩ : Nonempty ((toSheafColours Y).obj (hoObj M) ≅
      (toSheafColours Y).obj (hoObj B) ⊗ (toSheafColours Y).obj (hoObj A)) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
      rw [Skeleton.toSkeleton_tensorObj, mul_comm]
      exact h)
  have hA' : IsZero ((toSheafColours Y).obj (hoObj A)) :=
    IsZero.of_full_of_faithful_of_isZero (toSheafColours Y).inv _
      (hA.of_iso ((toSheafColours Y).asEquivalence.unitIso.app _).symm)
  exact IsZero.of_full_of_faithful_of_isZero (toSheafColours Y) _
    ((RK1.isZero_tensor_qcoh (isCoCartesianFamily_moduleFamilyProj k) _ hA').of_iso i)

/-- A product with an invertible sheaf is zero exactly when the other factor is. -/
theorem isZero_iff_of_isUnit (h : sheafClass M = sheafClass A * sheafClass B)
    (hB : IsUnit (sheafClass B)) : IsZero (hoObj M) ↔ IsZero (hoObj A) := by
  refine ⟨fun hM => ?_, isZero_of_sheafClass_eq_mul h⟩
  obtain ⟨C, hC⟩ := hB.exists_right_inv
  obtain ⟨C, rfl⟩ := Prestack.exists_sheafClass_eq C
  exact isZero_of_sheafClass_eq_mul (A := M) (B := C) (by rw [h, mul_assoc, hC, mul_one]) hM

/-- Pullback of a sheaf, in the homotopy category. -/
theorem hoObj_underlyingPullback (f : X ⟶ Y) :
    hoObj ((underlyingPullback f).app _ M) = (sheafPullback f).obj (hoObj M) :=
  rfl

/-- The pullback of a product with a sheaf that pulls back to zero is zero. -/
theorem isZero_obj_of_sheafClass_eq_mul (h : sheafClass M = sheafClass A * sheafClass B) (f : X ⟶ Y)
    (hA : IsZero ((sheafPullback f).obj (hoObj A))) : IsZero ((sheafPullback f).obj (hoObj M)) := by
  rw [← hoObj_underlyingPullback] at hA ⊢
  refine isZero_of_sheafClass_eq_mul (B := (underlyingPullback f).app _ B) ?_ hA
  rw [← Prestack.pullbackClass_sheafClass, h, map_mul, Prestack.pullbackClass_sheafClass,
    Prestack.pullbackClass_sheafClass]

/-- The pullback of a product with a sheaf that pulls back to an invertible one is zero exactly when
that of the other factor is. -/
theorem isZero_obj_iff_of_isUnit (h : sheafClass M = sheafClass A * sheafClass B) (f : X ⟶ Y)
    (hB : IsUnit (pullbackClass f (sheafClass B))) :
    IsZero ((sheafPullback f).obj (hoObj M)) ↔ IsZero ((sheafPullback f).obj (hoObj A)) := by
  rw [Prestack.pullbackClass_sheafClass] at hB
  rw [← hoObj_underlyingPullback, ← hoObj_underlyingPullback]
  refine isZero_iff_of_isUnit ?_ hB
  rw [← Prestack.pullbackClass_sheafClass, h, map_mul, Prestack.pullbackClass_sheafClass,
    Prestack.pullbackClass_sheafClass]

/-- Sheaves have equal classes along two morphisms when their pullbacks are isomorphic. -/
theorem pullbackClass_eq_iff_nonempty_iso {f : X ⟶ Y} {f' : X ⟶ Z}
    {N : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} :
    pullbackClass f (sheafClass M) = pullbackClass f' (sheafClass N) ↔
      Nonempty ((sheafPullback f).obj (hoObj M) ≅ (sheafPullback f').obj (hoObj N)) := by
  rw [Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_sheafClass,
    Prestack.sheafClass_eq_iff, hoObj_underlyingPullback, hoObj_underlyingPullback]
  rfl

/-- A map to a pullback that is an isomorphism along a morphism gives equal classes there. -/
theorem pullbackClass_eq_of_isIso {f : X ⟶ Y} {t : Y ⟶ Z}
    {N : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {η : hoObj M ⟶ (sheafPullback t).obj (hoObj N)}
    (h : IsIso ((sheafPullback f).map η)) :
    pullbackClass f (sheafClass M) = pullbackClass f (pullbackClass t (sheafClass N)) := by
  rw [Prestack.pullbackClass_sheafClass t, pullbackClass_eq_iff_nonempty_iso,
    hoObj_underlyingPullback]
  exact ⟨@asIso _ _ _ _ _ h⟩

end Products

variable {k : Type u} [Field k] [CharZero k] {V W Y : ClassicalPrestack k}

/-- Classes of D-modules pull back along composites. -/
theorem pullbackClass_deRhamMap_comp (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (J : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) (c : Prestack.SheafClasses Y.deRham) :
    pullbackClass (deRhamMap (F.comp J)) c =
      pullbackClass (deRhamMap F) (pullbackClass (deRhamMap J) c) := by
  rw [Hecke.deRhamMap_comp, ← Prestack.pullbackClass_pullbackClass]

/-- A D-module vanishes at a point when its pullback to the morphisms out of it is zero. -/
def VanishesAt (M : qcohHo.obj (op W.deRham)) (a : W.obj) : Prop :=
  IsZero ((sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op a))))).obj M)

/-- A product vanishes at a point where a factor does. -/
theorem VanishesAt.of_sheafClass_eq_mul {P K : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    {c : Prestack.SheafClasses W.deRham} (h : sheafClass P = sheafClass K * c) {a : W.obj}
    (hK : VanishesAt (hoObj K) a) : VanishesAt (hoObj P) a := by
  obtain ⟨C, rfl⟩ := Prestack.exists_sheafClass_eq c
  exact isZero_obj_of_sheafClass_eq_mul h _ hK

/-- **The universal arrow of a product**: the product of `K` with the pullback of `M` along `S` has
an arrow universal to pullback of `N` along `T`, and an element of the centre of the points fixes
it. -/
def HasProductArrow (z : W.baseCenter) (S T : W.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (K : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌)
    (M N : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  have := Prestack.quasicategory_qcoh W.deRham
  ∃ (P : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌)
    (η : hoObj P ⟶ (sheafPullback (deRhamMap T)).obj (hoObj N)),
    (sheafPullback (deRhamMap T)).IsUniversalArrowTo η ∧
      (W.hoCentre z).app (hoObj P) = 𝟙 (hoObj P) ∧
        sheafClass P = sheafClass K * pullbackClass (deRhamMap S) (sheafClass M)

end SatakeTheory.Tori

end
