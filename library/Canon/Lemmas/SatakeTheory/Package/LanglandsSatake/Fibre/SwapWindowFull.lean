import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceExact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapWindowSlices

/-!
# The direct image at the origin read on graphs is full on holonomic modules

Inverse image along an isomorphism is an equivalence and the direct image from the slice at the
origin is bijective on the maps of holonomic modules, so the one read on graphs is surjective on
them.

## Main results

* `LanglandsSatake.surjective_map_originSliceImage`: the surjectivity.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison LanglandsStatement Abelian

open scoped Polynomial

open Polynomial (X C)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

/-- A functor isomorphic to one surjective on the maps between two objects is so as well. -/
theorem surjective_map_of_natIso {A B : Type*} [Category A] [Category B] {F G : A ⥤ B} (e : F ≅ G)
    {M N : A} (h : Function.Surjective (F.map : (M ⟶ N) → _)) :
    Function.Surjective (G.map : (M ⟶ N) → _) := fun φ => by
  obtain ⟨f, hf⟩ := h (e.hom.app M ≫ φ ≫ e.inv.app N)
  refine ⟨f, (cancel_epi (e.hom.app M)).1 ?_⟩
  rw [← e.hom.naturality, hf]
  simp

/-- A full functor followed by one surjective on the maps between the images is surjective. -/
theorem surjective_map_comp {A B D : Type*} [Category A] [Category B] [Category D] (F : A ⥤ B)
    [F.Full] (G : B ⥤ D) {M N : A}
    (h : Function.Surjective (G.map : (F.obj M ⟶ F.obj N) → _)) :
    Function.Surjective ((F ⋙ G).map : (M ⟶ N) → _) :=
  h.comp F.map_surjective

/-- An exact functor surjective on classes of degree zero is surjective on maps. -/
theorem surjective_map_of_surjective_mapExactFunctor {A B : Type*} [Category A] [Abelian A]
    [HasExt.{u} A] [Category B] [Abelian B] [HasExt.{u} B] (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {M N : A}
    (h : Function.Surjective fun x : Ext M N 0 => x.mapExactFunctor F) :
    Function.Surjective (F.map : (M ⟶ N) → _) := fun φ => by
  obtain ⟨x, hx⟩ := h (Ext.mk₀ φ)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective M N).2 x
  exact ⟨f, (Ext.mk₀_bijective _ _).1 (by simpa only [Ext.mapExactFunctor_mk₀] using hx)⟩

section Line

variable {k R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing R] [Algebra k R]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) [Algebra.Smooth k R] (φ : R →ₐ[k] k)
  {r : R} (h0 : φ r = 0) (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)
  {Y : Over (Spec (CommRingCat.of k))} (V : SmoothVariety k) (hV : V.obj = Y) [Smooth Y.hom]
  [Smooth (Y ⨯ baseOver k R).hom]

include I h0 huniq hd hV in
/-- The direct image from a slice over a curve of parameters is surjective on maps of holonomic
modules. -/
theorem surjective_map_sliceImage
    {F : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (Y ⨯ baseOver k R))}
    (hF : F = sliceImage prod.fst (parameterFunction Y r))
    {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) : Function.Surjective (F.map : (M ⟶ N) → _) := by
  subst hV hF
  obtain ⟨_, _, _, -⟩ := exact_sliceImage_parameterFunction V r
  have := enoughInjectives_differentialOperatorSheaf V.obj
  exact surjective_map_of_surjective_mapExactFunctor _
    (bijective_mapExactFunctor_sliceImage I φ h0 huniq hd V hM hN 0).2

end Line

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (b : ℕ)
  [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) [Algebra.Smooth k k[X]]
  [Smooth (ρ.latticeAmbient b k).hom] [Smooth (ρ.latticeAmbient b k ⨯ baseOver k k[X]).hom]
  [Smooth (graphAmbient ρ 0 b).hom]
  (q : ρ.latticeAmbient b k ⟶ graphAmbient ρ 0 b) [IsIso q.left]

include I in
/-- **The direct image at the origin read on graphs is full on holonomic modules.** -/
theorem surjective_map_originSliceImage
    {M N : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
    (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N) :
    Function.Surjective ((originSliceImage ρ b q).map : (M ⟶ N) → _) := by
  have := isEquivalence_modulePullback_of_isIso q
  obtain ⟨e⟩ := nonempty_originSliceImage_iso ρ b q (rfl : (0 : k) = 0)
  refine surjective_map_of_natIso e.symm ?_
  exact surjective_map_comp (modulePullback q) (lineSliceImage ρ b 0)
    (surjective_map_sliceImage I (r := (X - C 0 : k[X])) (Polynomial.aeval 0) (by simp)
      (fun φ hφ => Polynomial.algHom_ext (by
        simpa [sub_eq_zero, Polynomial.C_eq_algebraMap] using hφ))
      (smoothOfRelativeDimension_line k) (Y := ρ.latticeAmbient b k) (ambientVariety ρ b) rfl
      (F := lineSliceImage ρ b 0) rfl (isHolonomicDModule_transferPullback q hM)
      (isHolonomicDModule_transferPullback q hN))

end SatakePackage.LanglandsSatake

end
