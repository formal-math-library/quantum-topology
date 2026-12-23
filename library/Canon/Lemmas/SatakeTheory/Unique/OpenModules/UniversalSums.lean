/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.Decomposition

/-!
# Universal maps to families of big Satake modules

Let `U` be affine and smooth, and let `M` be a family over `U` of big Satake modules at a level.
The universal maps to `M` from the external products with the intersection cohomology modules of
the level present `M` as their coproduct in the category of quasi-coherent D-modules.

## Main results

* `SatakeTheory.nonempty_isColimit_of_universal`
-/

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃ u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsSatake
  LanglandsStatement Limits MatrixRealisation TopologicalSpace

namespace SatakeTheory

/-- Universal maps present an object of a full subcategory as a coproduct if they do so in the
ambient category. -/
theorem nonempty_isColimit_of_fullSubcategory {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C] {J : Type*} [HasCoproductsOfShape J C]
    {P : ObjectProperty A} {Q : ObjectProperty C} {T : A ⥤ B ⥤ C} {I : J → B}
    {Y : J → P.FullSubcategory ⥤ Q.FullSubcategory}
    (hY : ∀ j, Nonempty (Y j ⋙ Q.ι ≅ P.ι ⋙ T.flip.obj (I j))) {Z : A} (hZ : P Z)
    {E : J → P.FullSubcategory} {M : Q.FullSubcategory} {u : ∀ j, (Y j).obj (E j) ⟶ M}
    (hu : ∀ j X, Function.Bijective fun f : X ⟶ E j => (Y j).map f ≫ u j)
    (h : ∀ v : ∀ j, (T.obj (E j).obj).obj (I j) ⟶ M.obj, (∀ j, Function.Bijective
      fun f : Z ⟶ (E j).obj => (T.map f).app (I j) ≫ v j) → IsIso (Sigma.desc v)) :
    Nonempty (IsColimit (Cofan.mk M u)) := by
  let a (j) : ((Y j).obj (E j)).obj ≅ (T.obj (E j).obj).obj (I j) := (hY j).some.app (E j)
  have := h (fun j => (a j).inv ≫ (u j).hom) fun j => by
    have hP := P.fullyFaithfulι.map_bijective ⟨Z, hZ⟩ (E j)
    have hQ := Q.fullyFaithfulι.map_bijective ((Y j).obj ⟨Z, hZ⟩) M
    have hz := (((hY j).some.app ⟨Z, hZ⟩).homCongr (Iso.refl M.obj)).bijective
    refine (Function.Bijective.of_comp_iff _ hP).1
      ((congrArg Function.Bijective (funext fun f => ?_)).mp ((hz.comp hQ).comp (hu j _)))
    simpa [a] using ((hY j).some.inv.naturality_assoc f (u j).hom).symm
  have h : Sigma.desc (fun j => (u j).hom) =
      (Sigma.mapIso a).hom ≫ Sigma.desc fun j => (a j).inv ≫ (u j).hom :=
    Sigma.hom_ext _ _ fun j => by simp
  exact ⟨isColimitOfIsColimitCofanMkObj Q.ι _ u
    (@Cofan.isColimitOfIsIsoSigmaDesc _ _ _ _ _ (Cofan.mk _ _) (h ▸ inferInstance))⟩

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient smooth_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {N : ℕ}
  {U : Over (Spec (CommRingCat.of k))} [IsAffine U.left] [Smooth U.hom]

include hG in
/-- **A family of big Satake modules is the coproduct of its universal maps** from the external
products with the intersection cohomology modules of the level. -/
theorem nonempty_isColimit_of_universal (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P)
    {M : DModule (U ⨯ ρ.latticeAmbient N k)} (hM : IsBigSatakeFamily ρ P N U M.obj)
    {J : Type*} {l : J → X →+ ℤ} (hl : Function.Injective l)
    (hl' : Set.range l = {ν | P.IsDominant ν ∧ ρ.IsBounded N (P.loopPoint ν)})
    {I : J → SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hI : ∀ j, ρ.IsIntersectionCohomology P N (l j) (I j))
    {Y : J → DModule U ⥤ DModule (U ⨯ ρ.latticeAmbient N k)}
    (hY : ∀ j, Nonempty (Y j ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ (externalProduct U (ρ.latticeAmbient N k)).flip.obj (I j)))
    {E : J → DModule U} {u : ∀ j, (Y j).obj (E j) ⟶ M}
    (hu : ∀ j A, Function.Bijective fun f : A ⟶ E j => (Y j).map f ≫ u j) :
    Nonempty (IsColimit (Cofan.mk _ u)) := by
  have : Algebra.Smooth k H := hG.1
  have : Finite J := (Set.finite_range_iff hl).1
    (hl' ▸ (ρ.finite_setOf_isBounded_loopPoint hG P).subset fun m hm => hm.2)
  exact nonempty_isColimit_of_fullSubcategory (Z := operatorModule U) hY
    isQuasicoherentDModule_unit hu fun _ =>
      isIso_sigma_desc_of_universal hG hdec hM hl hl' hI

end SatakeTheory
