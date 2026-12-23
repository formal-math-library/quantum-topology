import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedTriangulated
import Canon.Lemmas.LanglandsSatake.DerivedCategory.KInjectiveMateResolution
import Canon.Lemmas.LanglandsSatake.DerivedCategory.RightAdjointDegreeZero
import Canon.Lemmas.LanglandsSatake.Kunneth.AdaptedObjects
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.AdaptedResolution
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.DimensionShift

/-!
# The derived mate on a class with effacing objects

Let `θ : a ⋙ F' ⟶ F ⋙ b` and let every object of a class `S` embed, with quotient in `S`, into
a finite sum of objects with injective resolutions exact under `G`, whose images under `b` have
ones exact under `G'`, and at which the mate of `θ` is invertible. Then the derived mate is
invertible at the shifts of the objects of `S`. The objects of `S` need no resolution by such
objects, and the effacing objects need not make up a class containing all injectives.

## Main results

* `LanglandsSatake.isIso_derivedMate_app_single_of_effaceable`
-/

noncomputable section

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits DerivedCategory

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift Abelian.hasFiniteBiproducts

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- Invertibility of a component passes to that of a transformation equal to the given one, with
the source, the target and the object also equal. By reflexivity this compares transformations
without unfolding them. -/
theorem isIso_app_congr {C D : Type*} [Category* C] [Category* D] {F G F' G' : C ⥤ D} {α : F ⟶ G}
    {β : F' ⟶ G'} {X X' : C} (hi : IsIso (α.app X)) (hF : F = F') (hG : G = G') (h : α ≍ β)
    (hX : X = X') : IsIso (β.app X') := by
  subst hF hG hX
  exact eq_of_heq h ▸ hi

/-- A natural map of additive functors is invertible at a finite sum of objects at which it is. -/
theorem isIso_app_biproduct {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    {D : Type*} [Category* D] [Preadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)
    {ι : Type} [Fintype ι] (P : ι → C) [∀ x, IsIso (α.app (P x))] : IsIso (α.app (⨁ P)) := by
  classical
  refine ⟨∑ x, G.map (biproduct.π P x) ≫ inv (α.app (P x)) ≫ F.map (biproduct.ι P x), ?_, ?_⟩
  · simp only [Preadditive.comp_sum, ← α.naturality_assoc, IsIso.hom_inv_id_assoc, ← F.map_comp,
      ← Functor.map_sum, biproduct.total, CategoryTheory.Functor.map_id]
  · simp only [Preadditive.sum_comp, Category.assoc, α.naturality, IsIso.inv_hom_id_assoc,
      ← G.map_comp, ← Functor.map_sum, biproduct.total, CategoryTheory.Functor.map_id]

/-- An additive functor vanishes at a finite sum of objects at which it vanishes. -/
theorem isZero_obj_biproduct {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] {ι : Type} [Fintype ι]
    (P : ι → C) (h : ∀ x, IsZero (F.obj (P x))) : IsZero (F.obj (⨁ P)) := by
  classical
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← biproduct.total, Functor.map_sum]
  exact Finset.sum_eq_zero fun x _ => by
    rw [Functor.map_comp, (h x).eq_of_tgt (F.map (biproduct.π P x)) 0, zero_comp]

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {A' : Type u₃} [Category.{v₃} A'] [Abelian A'] [HasDerivedCategory.{w₃} A']
  {B' : Type u₄} [Category.{v₄} B'] [Abelian B'] [HasDerivedCategory.{w₄} B']
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
  {F' : A' ⥤ B'} {G' : B' ⥤ A'} [F'.Additive] [G'.Additive]
  (adj : F ⊣ G) (adj' : F' ⊣ G')
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [(Qh (C := B)).IsLeftAdjoint] [(Qh (C := B')).IsLeftAdjoint]
  {a : A ⥤ A'} [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : B ⥤ B'} [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ F' ⟶ F ⋙ b)

/-- The derived mate is invertible at the shifts of an object with resolutions exact under `G`
and, after `b`, under `G'`, at which the mate is invertible. -/
theorem isIso_derivedMate_app_of_adapted_single [PreservesFiniteLimits G] [PreservesFiniteLimits G']
    {J : B} (hθ : IsIso ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ θ)).natTrans.app J))
    (R : InjectiveResolution J)
    (hR : ∀ n : ℤ, 0 < n → ((G.mapHomologicalComplex (.up ℤ)).obj R.cochainComplex).ExactAt n)
    (R' : InjectiveResolution (b.obj J))
    (hR' : ∀ n : ℤ, 0 < n → ((G'.mapHomologicalComplex (.up ℤ)).obj R'.cochainComplex).ExactAt n)
    (i : ℤ) : IsIso ((derivedMate adj adj' θ).app (((singleFunctor B 0).obj J)⟦i⟧)) := by
  let X := ((CochainComplex.singleFunctor B 0).obj J)⟦i⟧
  let Y := ((CochainComplex.singleFunctor B' 0).obj (b.obj J))⟦i⟧
  let eX : (b.mapHomologicalComplex (.up ℤ)).obj X ≅ Y :=
    ((b.mapHomologicalComplex (.up ℤ)).commShiftIso i).app _ ≪≫
      (shiftFunctor _ i).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex b (.up ℤ) 0).app J)
  have hX := isIso_derivedUnitApp_single G R hR i
  have hY : IsIso (derivedUnitApp G'
      ((b.mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.quotient B (.up ℤ)).obj X))) := by
    let α : G'.mapHomotopyCategory (.up ℤ) ⋙ Qh ⟶ Qh ⋙ kInjectiveDerived G' :=
      { app := derivedUnitApp G'
        naturality := fun _ _ f =>
          (Functor.map_comp _ _ _).symm.trans
            ((congrArg (G'.mapHomotopyCategory (.up ℤ) ⋙ Qh).map
              ((Adjunction.ofIsLeftAdjoint (Qh (C := B'))).unit.naturality f)).trans
              (Functor.map_comp _ _ _)) }
    exact (NatTrans.isIso_app_iff_of_iso α ((b.mapHomotopyCategoryFactors (.up ℤ)).app X ≪≫
      (HomotopyCategory.quotient B' (.up ℤ)).mapIso eX)).2 (isIso_derivedUnitApp_single G' R' hR' i)
  have hh : IsIso (Qh.map ((homotopyMate adj adj' θ).app
      ((HomotopyCategory.quotient B (.up ℤ)).obj X))) := by
    have := isIso_homotopyMate_app adj adj' θ X fun n => by
      by_cases hn : n + i = 0
      · exact (NatTrans.isIso_app_iff_of_iso _ (CochainComplex.shiftFunctorObjXIso
          ((CochainComplex.singleFunctor B 0).obj J) i n 0 hn.symm ≪≫
            HomologicalComplex.singleObjXSelf (.up ℤ) 0 J)).2 hθ
      · have hz : IsZero (X.X n) :=
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 J (n + i) hn).of_iso
            (CochainComplex.shiftFunctorObjXIso _ i n (n + i) rfl)
        exact ⟨0, ((G ⋙ a).map_isZero hz).eq_of_src _ _,
          ((b ⋙ G').map_isZero hz).eq_of_src _ _⟩
    exact Functor.map_isIso _ _
  obtain ⟨eJ⟩ := nonempty_single_shift_iso (B := B) J i
  exact (NatTrans.isIso_app_iff_of_iso _ eJ).2 (isIso_derivedMate_app adj adj' θ _ hX hY hh)

variable (S : ObjectProperty B)
  (heff : ∀ K, S K → ∃ (ι : Type) (_ : Fintype ι) (J : ι → B) (m : K ⟶ ⨁ J),
    Mono m ∧ S (cokernel m) ∧ ∀ x,
      IsIso ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ θ)).natTrans.app (J x)) ∧
        HasAdaptedResolution G (J x) ∧ HasAdaptedResolution G' (b.obj (J x)))

include heff

/-- **The derived mate is invertible** at the shifts of the objects of the class. -/
theorem isIso_derivedMate_app_single_of_effaceable {K : B} (hK : S K) (m : ℤ) :
    IsIso ((derivedMate adj adj' θ).app (((singleFunctor B 0).obj K)⟦m⟧)) := by
  have : PreservesLimitsOfSize.{0, 0} G := adj.rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{0, 0} G' := adj'.rightAdjoint_preservesLimits
  let e (K : B) (i : ℤ) : b.mapDerivedCategory.obj (((singleFunctor B 0).obj K)⟦i⟧) ≅
      ((singleFunctor B' 0).obj (b.obj K))⟦i⟧ :=
    (b.mapDerivedCategory.commShiftIso i).app _ ≪≫
      (shiftFunctor _ i).mapIso ((b.mapDerivedCategorySingleFunctor 0).app K)
  refine isIso_app_single_of_effaceable (derivedMate adj adj' θ) S
    (fun K _ i j hij => ⟨?_, ?_⟩) (fun K hK => ?_) hK m
  · have : (((singleFunctor B 0).obj K)⟦i⟧).IsGE (-i) :=
      TStructure.t.isGE_shift _ 0 i (-i) (by omega)
    have := adj.isGE_kInjectiveDerived_obj (((singleFunctor B 0).obj K)⟦i⟧) (-i)
    exact (a.map_isZero (isZero_of_isGE _ (-i) j (by omega))).of_iso
      ((a.mapDerivedHomologyIso j).app _)
  · have : (((singleFunctor B' 0).obj (b.obj K))⟦i⟧).IsGE (-i) :=
      TStructure.t.isGE_shift _ 0 i (-i) (by omega)
    have := adj'.isGE_kInjectiveDerived_obj (((singleFunctor B' 0).obj (b.obj K))⟦i⟧) (-i)
    exact (isZero_of_isGE _ (-i) j (by omega)).of_iso
      ((homologyFunctor A' j).mapIso ((kInjectiveDerived G').mapIso (e K i)))
  · obtain ⟨ι, _, P, m, hm, hQ, hP⟩ := heff K hK
    refine ⟨⨁ P, m, hm, hQ, fun i => ?_⟩
    let S₀ := singleFunctor B 0 ⋙ shiftFunctor (DerivedCategory B) i
    have key : ∀ x, IsIso ((derivedMate adj adj' θ).app (S₀.obj (P x))) ∧ ∀ j : ℤ, 0 < i + j →
        IsZero ((homologyFunctor A' j).obj ((kInjectiveDerived G ⋙ a.mapDerivedCategory).obj
          (S₀.obj (P x)))) ∧
        IsZero ((homologyFunctor A' j).obj ((b.mapDerivedCategory ⋙ kInjectiveDerived G').obj
          (S₀.obj (P x)))) := fun x => by
      obtain ⟨hθ, hJ, hJ'⟩ := hP x
      obtain ⟨R, hR⟩ := hJ.exists_cochainComplex
      obtain ⟨R', hR'⟩ := hJ'.exists_cochainComplex
      refine ⟨?_, fun j hij => ⟨?_, ?_⟩⟩
      · exact isIso_derivedMate_app_of_adapted_single adj adj' θ hθ R hR R' hR' i
      · exact (a.map_isZero (isZero_homology_kInjectiveDerived_single G R hR hij.ne')).of_iso
          ((a.mapDerivedHomologyIso j).app _)
      · exact (isZero_homology_kInjectiveDerived_single G' R' hR' hij.ne').of_iso
          ((homologyFunctor A' j).mapIso ((kInjectiveDerived G').mapIso (e (P x) i)))
    refine ⟨?_, fun j hij => ⟨?_, ?_⟩⟩
    · have : ∀ x, IsIso ((Functor.whiskerLeft S₀ (derivedMate adj adj' θ)).app (P x)) :=
        fun x => (key x).1
      exact isIso_app_biproduct (Functor.whiskerLeft S₀ (derivedMate adj adj' θ)) P
    · exact isZero_obj_biproduct
        (S₀ ⋙ (kInjectiveDerived G ⋙ a.mapDerivedCategory) ⋙ homologyFunctor A' j) P
        fun x => ((key x).2 j hij).1
    · exact isZero_obj_biproduct
        (S₀ ⋙ (b.mapDerivedCategory ⋙ kInjectiveDerived G') ⋙ homologyFunctor A' j) P
        fun x => ((key x).2 j hij).2

end SatakePackage.LanglandsSatake

end
