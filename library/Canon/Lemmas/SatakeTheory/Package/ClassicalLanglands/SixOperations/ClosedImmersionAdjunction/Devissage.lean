import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DerivedUnit
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RestrictedPresentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Vanishing
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedSupport
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Dévissage for the adjoint of a closed direct image

Let `f : X ⟶ Y` be a closed embedding and `T` a bimodule in the situation of Kashiwara's unit. The
derived functor of `M ↦ Hom(T, f⁻¹M)` sees only sections supported on the image. So it maps bounded
complexes with cohomology in a class `S` to ones with cohomology in `S'` when `S` is kept by
sections with support and its supported members are direct images of members of `S'`.

## Main results

* `ClassicalLanglands.RelativeBimodule.isIso_derivedEmbeddingAdjunction_unit_app`
* `ClassicalLanglands.RelativeBimodule.boundedHomologyIn_kInjectiveDerived_embeddingRestriction`
-/

noncomputable section

universe w w' w'' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Opposite DerivedCategory

namespace SatakePackage.CategoryTheory

/-- The unit of an adjunction is invertible at an object where the left adjoint is bijective on
maps into it. -/
theorem Adjunction.isIso_unit_app_of_bijective_map {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {F : C₁ ⥤ C₂}
    {G : C₂ ⥤ C₁} (adj : F ⊣ G) {B : C₁}
    (h : ∀ A, Function.Bijective (F.map : (A ⟶ B) → _)) : IsIso (adj.unit.app B) := by
  refine (isIso_iff_yoneda_map_bijective _).2 fun A => ?_
  have key : (fun φ : A ⟶ B => φ ≫ adj.unit.app B) = adj.homEquiv A _ ∘ F.map :=
    funext fun φ => ((adj.homEquiv_unit _ _ _).trans (adj.unit.naturality φ).symm).symm
  exact key ▸ (adj.homEquiv A _).bijective.comp (h A)

/-- A triangulated functor that kills the third object of a distinguished triangle carries a
property from the image of the first object to that of the second. -/
theorem Functor.prop_obj_of_isZero_obj₃ {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    [HasZeroObject C₁]
    [HasZeroObject C₂] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [Preadditive C₁] [Preadditive C₂]
    [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
    [Pretriangulated C₁] [Pretriangulated C₂] (F : C₁ ⥤ C₂) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty C₂) [P.IsClosedUnderIsomorphisms] {A N B : C₁} {a : A ⟶ N} {b : N ⟶ B}
    {δ : B ⟶ A⟦(1 : ℤ)⟧} (h : Triangle.mk a b δ ∈ distTriang C₁) (hB : IsZero (F.obj B))
    (hA : P (F.obj A)) : P (F.obj N) := by
  have : IsIso (F.map a) :=
    (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ h)).1 hB
  exact P.prop_of_iso (asIso (F.map a)) hA

end SatakePackage.CategoryTheory

namespace SatakePackage.DerivedCategory

/-- If the derived functor of an exact functor `F` has a right adjoint whose unit is invertible at
bounded objects, the right adjoint takes single objects in the image of a member of `S` to bounded
objects with cohomology in `S`. -/
theorem boundedHomologyIn_obj_single_map {C₁ C₂ : Type*} [Category C₁] [Category C₂] [Abelian C₁]
    [Abelian C₂] [HasDerivedCategory.{w'} C₁] [HasDerivedCategory.{w} C₂] (F : C₁ ⥤ C₂)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {G : DerivedCategory C₂ ⥤ DerivedCategory C₁} (adj : F.mapDerivedCategory ⊣ G)
    (hunit : ∀ {B : DerivedCategory C₁}, TStructure.t.bounded B → IsIso (adj.unit.app B))
    (S : ObjectProperty C₁) [S.IsClosedUnderIsomorphisms] [S.ContainsZero] {N₀ : C₁} (hN₀ : S N₀)
    {M : C₂} (e : F.obj N₀ ≅ M) (n : ℤ) :
    boundedHomologyIn S (G.obj ((singleFunctor C₂ n).obj M)) := by
  let S₀ := (singleFunctor C₁ n).obj N₀
  have hb : TStructure.t.bounded S₀ :=
    ⟨⟨n, inferInstanceAs (((singleFunctor C₁ n).obj N₀).IsGE n)⟩,
      ⟨n, inferInstanceAs (((singleFunctor C₁ n).obj N₀).IsLE n)⟩⟩
  have := hunit hb
  refine (boundedHomologyIn S).prop_of_iso (asIso (adj.unit.app S₀) ≪≫ G.mapIso
    ((F.mapDerivedCategorySingleFunctor n).app N₀ ≪≫ (singleFunctor _ n).mapIso e))
      ⟨hb, fun i => ?_⟩
  rcases eq_or_ne i n with rfl | hi
  · exact S.prop_of_iso ((singleFunctorCompHomologyFunctorIso _ i).app N₀).symm hN₀
  · refine S.prop_of_isZero ?_
    rcases lt_or_gt_of_ne hi with hi | hi
    · exact isZero_of_isGE ((singleFunctor C₁ n).obj N₀) n i hi
    · exact isZero_of_isLE ((singleFunctor C₁ n).obj N₀) n i hi

end SatakePackage.DerivedCategory

namespace SatakePackage.ClassicalLanglands.RelativeBimodule

open _root_.ClassicalLanglands _root_.ClassicalLanglands.RelativeBimodule

open SatakePackage

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj)
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R')] [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [PreservesFiniteLimits T.embeddingImage] [PreservesFiniteColimits T.embeddingImage]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]
  (hf : Topology.IsClosedEmbedding f)
  (hT : ∀ N : SheafOfModules.{u} R', IsAnnihilated (T.sheafTensorOnSheaves.obj N))
  (hflat : T.IsStalkFlat) (h : T.IsKashiwaraNear)

include hflat h

/-- The unit of the derived adjunction is invertible at bounded objects, where the left adjoint is
fully faithful. -/
theorem isIso_derivedEmbeddingAdjunction_unit_app
    {B : DerivedCategory (SheafOfModules.{u} R')} (hB : TStructure.t.bounded B) :
    IsIso ((T.derivedEmbeddingAdjunction hf hT).unit.app B) := by
  exact (T.derivedEmbeddingAdjunction hf hT).isIso_unit_app_of_bijective_map
    fun A => bijective_map_embeddingImage hf hflat h A B hB

variable {D : Opens Y} (hD : (D : Set Y) = (Set.range f)ᶜ)
  [HasDerivedCategory.{w''} (SheafOfModules.{u} (restrictSheafRing D R))]
  (S : ObjectProperty (SheafOfModules.{u} R)) [S.IsClosedUnderIsomorphisms]
  (S' : ObjectProperty (SheafOfModules.{u} R')) [S'.IsClosedUnderIsomorphisms] [S'.ContainsZero]
  [S'.IsClosedUnderKernels] [S'.IsClosedUnderCokernels] [S'.IsClosedUnderExtensions]

omit [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint] hflat h in
include hD in
/-- Dévissage for a right adjoint `G` of a closed direct image. -/
private theorem boundedHomologyIn_of_adjunction
    {G : DerivedCategory (SheafOfModules.{u} R) ⥤ DerivedCategory (SheafOfModules.{u} R')}
    (adj : T.embeddingImage.mapDerivedCategory ⊣ G)
    (hunit : ∀ {B : DerivedCategory (SheafOfModules.{u} R')}, TStructure.t.bounded B →
      IsIso (adj.unit.app B))
    (hzero : (Opens.map f).obj D = ⊥ →
      ∀ {J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R)) ⥤
        DerivedCategory (SheafOfModules.{u} R)} (_ : (restrictModules D R).mapDerivedCategory ⊣ J)
        (B : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R))),
        IsZero (G.obj (J.obj B)))
    (hΓ : ∀ (J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R)) ⥤
        DerivedCategory (SheafOfModules.{u} R))
      (adj : (restrictModules D R).mapDerivedCategory ⊣ J)
      {A N : DerivedCategory (SheafOfModules.{u} R)} (a : A ⟶ N)
      (δ : J.obj ((restrictModules D R).mapDerivedCategory.obj N) ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk a (adj.unit.app N) δ ∈ distTriang _ →
        boundedHomologyIn S N → boundedHomologyIn S A)
    (hess : ∀ M, S M → (∀ y, y ∉ Set.range f → IsZero ((SheafOfModules.stalkAb R y).obj M)) →
      ∃ N, S' N ∧ Nonempty (T.embeddingImage.obj N ≅ M))
    {N : DerivedCategory (SheafOfModules.{u} R)} (hN : boundedHomologyIn S N) :
    boundedHomologyIn S' (G.obj N) := by
  let : G.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  have : G.IsTriangulated := adj.isTriangulated_rightAdjoint
  have hD' : (Opens.map f).obj D = ⊥ :=
    eq_bot_iff.2 fun x hx => ((hD.le (show f x ∈ D from hx)) (Set.mem_range_self x)).elim
  obtain ⟨J, adjJ, Γ, adj', -, -, htri⟩ := exists_supportOutside_adjunction D R
  obtain ⟨δ, hΔ⟩ := htri N
  have hA := hΓ J adjJ _ δ hΔ hN
  refine CategoryTheory.Functor.prop_obj_of_isZero_obj₃ G (boundedHomologyIn S') hΔ
    (hzero hD' adjJ ((restrictModules D R).mapDerivedCategory.obj N)) ?_
  -- dévissage on the sections supported on the image
  let Ssupp : ObjectProperty (SheafOfModules.{u} R) := fun M => S M ∧
    ∀ y, y ∉ Set.range f → IsZero ((SheafOfModules.stalkAb R y).obj M)
  have : Ssupp.IsClosedUnderIsomorphisms := ⟨fun φ h => ⟨S.prop_of_iso φ h.1,
    fun y hy => (h.2 y hy).of_iso ((SheafOfModules.stalkAb R y).mapIso φ).symm⟩⟩
  refine boundedHomologyIn_obj_of_single Ssupp G S' (fun n M hM => ?_)
    ⟨hA.1, fun i => ⟨hA.2 i, fun y hy => ?_⟩⟩
  · obtain ⟨N₀, hN₀, ⟨e⟩⟩ := hess M hM.1 hM.2
    exact DerivedCategory.boundedHomologyIn_obj_single_map T.embeddingImage adj hunit S' hN₀ e n
  · have h0 : IsZero ((restrictModules D R).obj
        ((homologyFunctor _ i).obj (Γ.obj N).obj)) :=
      ((homologyFunctor _ i).map_isZero (Γ.obj N).property).of_iso
        (((restrictModules D R).mapDerivedHomologyIso i).app _).symm
    have hy' : y ∈ D := hD.ge hy
    have : Subsingleton ((SheafOfModules.stalkAb (restrictSheafRing D R) ⟨y, hy'⟩).obj
        ((restrictModules D R).obj ((homologyFunctor _ i).obj (Γ.obj N).obj))) :=
      AddCommGrpCat.subsingleton_of_isZero ((SheafOfModules.stalkAb _ _).map_isZero h0)
    have hsub := (SixOperations.SheafRightQuotient.bijective_restrictStalkHom D
      ((homologyFunctor _ i).obj (Γ.obj N).obj) ⟨y, hy'⟩).2.subsingleton
    exact @AddCommGrpCat.isZero_of_subsingleton _ hsub

include hf hT hD in
/-- **Dévissage for the derived adjoint of a closed direct image.** -/
theorem boundedHomologyIn_kInjectiveDerived_embeddingRestriction
    (hΓ : ∀ (J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R)) ⥤
        DerivedCategory (SheafOfModules.{u} R))
      (adj : (restrictModules D R).mapDerivedCategory ⊣ J)
      {A N : DerivedCategory (SheafOfModules.{u} R)} (a : A ⟶ N)
      (δ : J.obj ((restrictModules D R).mapDerivedCategory.obj N) ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk a (adj.unit.app N) δ ∈ distTriang _ →
        boundedHomologyIn S N → boundedHomologyIn S A)
    (hess : ∀ M, S M → (∀ y, y ∉ Set.range f → IsZero ((SheafOfModules.stalkAb R y).obj M)) →
      ∃ N, S' N ∧ Nonempty (T.embeddingImage.obj N ≅ M))
    {N : DerivedCategory (SheafOfModules.{u} R)} (hN : boundedHomologyIn S N) :
    boundedHomologyIn S' ((kInjectiveDerived T.embeddingRestriction).obj N) :=
  boundedHomologyIn_of_adjunction T hD S S' (T.derivedEmbeddingAdjunction hf hT)
    (fun hb => T.isIso_derivedEmbeddingAdjunction_unit_app hf hT hflat h hb)
    (fun hD' _ adjJ B => T.isZero_kInjectiveDerived_embeddingRestriction_obj hf hT hD' adjJ B)
    hΓ hess hN

end SatakePackage.ClassicalLanglands.RelativeBimodule

end
