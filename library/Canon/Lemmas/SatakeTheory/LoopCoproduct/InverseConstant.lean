/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Fibre.ProductSupport
import Canon.Lemmas.LanglandsSatake.Fibre.SupportedProducts
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Universal
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyCup
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.SupportedImage

/-!
# Inverse images of constant sheaves on closed subsets

Along a smooth map the inverse image of the constant sheaf on a closed subset is the constant sheaf
on its preimage: the right adjoint of the inverse image takes holonomic complexes on the preimage to
holonomic complexes on the subset.

## Main results

* `SatakeTheory.holonomicOn_kInjectiveDerived`: the right adjoint.
* `SatakeTheory.IsConstantComplex.inverseImage`: the inverse image of a constant sheaf.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry DerivedCategory
open ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
open TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] HasDerivedCategory.standard DerivedCategory.kInjectiveDerivedCommShift

section Adjunction

/-- Unique extensions along `t` into the values of a right adjoint are unique extensions along its
image under the left adjoint. -/
theorem existsUnique_comp_of_adjunction {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {R : D ⥤ C} (adj : F ⊣ R) {O K : C} {t : O ⟶ K} {O' N : D} (e : O' ≅ F.obj O)
    (ht : ∀ f : O ⟶ R.obj N, ∃! g : K ⟶ R.obj N, t ≫ g = f) (φ : O' ⟶ N) :
    ∃! g : F.obj K ⟶ N, e.hom ≫ F.map t ≫ g = φ := by
  obtain ⟨g, hg, hg'⟩ := ht (adj.homEquiv _ _ (e.inv ≫ φ))
  have key : ∀ g : K ⟶ R.obj N, t ≫ g = adj.homEquiv _ _ (e.inv ≫ φ) ↔
      e.hom ≫ F.map t ≫ (adj.homEquiv _ _).symm g = φ := fun g => by
    rw [← adj.homEquiv_naturality_left_symm, ← Iso.eq_inv_comp, Equiv.symm_apply_eq]
  refine ⟨(adj.homEquiv _ _).symm g, (key g).1 hg, fun g₁ h₁ => ?_⟩
  rw [Equiv.eq_symm_apply]
  exact hg' _ ((key _).2 (by rwa [Equiv.symm_apply_apply]))

end Adjunction

section Triangulated

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  (Z : Closeds X.left)

/-- The holonomic complexes on a closed subset form a triangulated subcategory. -/
theorem isTriangulated_holonomicOn :
    (holonomicOn X Z).IsTriangulated ∧ (holonomicOn X Z).IsClosedUnderIsomorphisms := by
  have := isTriangulated_supportOutside Z.compl (differentialOperatorSheaf X)
  constructor
  · exact inferInstanceAs
      (holonomicComplexes X ⊓ supportOutside Z.compl (differentialOperatorSheaf X)).IsTriangulated
  · exact inferInstanceAs (holonomicComplexes X ⊓
      supportOutside Z.compl (differentialOperatorSheaf X)).IsClosedUnderIsomorphisms

variable {X Z}

/-- A triangulated property of the holonomic modules on a closed subset is one of all holonomic
complexes on it. -/
theorem prop_of_holonomicOn
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h : ∀ M, IsHolonomicDModule M →
      (∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M)) →
        P ((singleFunctor _ 0).obj M))
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hA : holonomicOn X Z A) : P A := by
  let S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) := fun M =>
    IsHolonomicDModule M ∧
      ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M)
  have : S.IsClosedUnderIsomorphisms := ⟨fun φ h =>
    ⟨(isClosedUnderIsomorphisms_isHolonomicDModule (X := X)).of_iso φ h.1, fun x hx =>
      (h.2 x hx).of_iso ((SheafOfModules.stalkAb _ x).mapIso φ).symm⟩⟩
  obtain ⟨⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩, hs⟩ := hA
  refine prop_of_homology_mem P S (fun n M hM => ?_) A a b fun i _ _ =>
    ⟨hH i, fun x hx => isZero_stalkAb_homology_of_mem hs i hx⟩
  exact P.prop_of_iso (((singleFunctors _).shiftIso (-n) n 0 (by omega)).app M)
    (P.le_shift (-n) _ (h M hM.1 hM.2))

/-- A triangulated functor takes the holonomic complexes on a closed subset to a triangulated
subcategory if it takes the holonomic modules on it there. -/
theorem obj_of_holonomicOn {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (G : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) ⥤ D) [G.CommShift ℤ]
    [G.IsTriangulated] (Q : ObjectProperty D) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    (h : ∀ M, IsHolonomicDModule M →
      (∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M)) →
        Q (G.obj ((singleFunctor _ 0).obj M)))
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hA : holonomicOn X Z A) : Q (G.obj A) :=
  prop_of_holonomicOn (Q.inverseImage G) h hA

end Triangulated

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {P X : Over (Spec (CommRingCat.of k))} [Smooth P.hom] [Smooth X.hom] (hP : smoothSeparated k P)
  (hX : smoothSeparated k X) (f : P ⟶ X) [Smooth f.left] {Z : Closeds X.left}

include hP hX in
/-- The right adjoint of the inverse image takes a holonomic complex on the preimage of a closed
subset to one on that subset. -/
theorem holonomicOn_kInjectiveDerived
    [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf P))).IsLeftAdjoint]
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf P))}
    (hN : holonomicOn P (Z.preimage f.left.continuous) N) :
    holonomicOn X Z ((kInjectiveDerived (transferBimodule f).sheafHom).obj N) := by
  obtain ⟨_, _⟩ := isTriangulated_holonomicOn X Z
  refine obj_of_holonomicOn (kInjectiveDerived (transferBimodule f).sheafHom) (holonomicOn X Z)
    (fun M hM h0 => ⟨?_, ?_⟩) hN
  · exact holonomicComplexes_kInjectiveDerived hP hX f hM
  · exact supportOutside_of_isZero_stalkAb_homology (R := differentialOperatorSheaf X)
      (U := Z.compl) fun i x hx => isZero_stalk_homology_kInjectiveDerived hP hX f hM (W := Z.compl)
        (isZeroOn_of_isZero_stalkAb fun y hy => h0 y hy) i hx

attribute [local instance] preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback

omit [IsAlgClosed k] in
/-- The inverse image of a holonomic complex on a closed subset is one on its preimage. -/
theorem holonomicOn_inverseImage
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : holonomicOn X Z K) :
    holonomicOn P (Z.preimage f.left.continuous) ((modulePullback f).mapDerivedCategory.obj K) := by
  obtain ⟨_, _⟩ := isTriangulated_holonomicOn P (Z.preimage f.left.continuous)
  refine obj_of_holonomicOn (modulePullback f).mapDerivedCategory
    (holonomicOn P (Z.preimage f.left.continuous)) (fun M hM h0 => ?_) hK
  let e : (singleFunctor _ 0).obj ((modulePullback f).obj M) ≅
      (modulePullback f).mapDerivedCategory.obj ((singleFunctor _ 0).obj M) :=
    ((modulePullback f).mapDerivedCategorySingleFunctor 0).symm.app M
  have h₁ : IsHolonomicDModule ((modulePullback f).obj M) :=
    isHolonomicDModule_transferPullback f hM
  refine (holonomicOn P (Z.preimage f.left.continuous)).prop_of_iso e
    ⟨holonomicComplexes_of_module (X := P) h₁, ?_⟩
  refine supportOutside_of_isZero_stalkAb_homology (R := differentialOperatorSheaf P)
    (U := (Z.preimage f.left.continuous).compl) fun i x hx => ?_
  have h₂ : IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf P) x).obj
      ((modulePullback f).obj M)) :=
    @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_stalk_transferPullback f M
      (AddCommGrpCat.subsingleton_of_isZero (h0 _ hx)))
  by_cases hi : i = 0
  · subst hi
    exact h₂.of_iso ((SheafOfModules.stalkAb _ x).mapIso
      ((singleFunctorCompHomologyFunctorIso _ 0).app ((modulePullback f).obj M)))
  · exact ((SheafOfModules.stalkAb _ x).map_isZero (isZero_homology_singleFunctor_obj _ hi))

include hP hX in
/-- **The inverse image of the constant sheaf on a closed subset along a smooth map is the constant
sheaf on its preimage.** -/
theorem IsConstantComplex.inverseImage
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {t : (singleFunctor _ 0).obj (structureModule X) ⟶ K} (ht : IsConstantComplex Z t) :
    IsConstantComplex (Z.preimage f.left.continuous)
      (pullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t) := by
  refine ⟨holonomicOn_inverseImage f ht.1, fun N hN φ => ?_⟩
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf P)
  let adj₀ : modulePullback f ⊣ (transferBimodule f).sheafHom :=
    (transferBimodule f).sheafTensorAdjunction
  let adj := adj₀.mapDerivedCategory
  let e : (singleFunctor _ 0).obj (structureModule P) ≅
      (modulePullback f).mapDerivedCategory.obj ((singleFunctor _ 0).obj (structureModule X)) :=
    (singleFunctor _ 0).mapIso (transferPullbackEvalIso f).symm ≪≫
      ((modulePullback f).mapDerivedCategorySingleFunctor 0).symm.app _
  obtain ⟨g, hg, hg'⟩ := existsUnique_comp_of_adjunction adj e
    (ht.2 _ (holonomicOn_kInjectiveDerived hP hX f hN)) φ
  have he : ∀ g : (modulePullback f).mapDerivedCategory.obj K ⟶ N,
      pullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t ≫ g =
        e.hom ≫ (modulePullback f).mapDerivedCategory.map t ≫ g := fun g => by
    simp only [pullbackClass, e, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Category.assoc]
    rfl
  exact ⟨g, (he g).trans hg, fun g₁ h₁ => hg' g₁ ((he g₁).symm.trans h₁)⟩

end SatakeTheory

end
