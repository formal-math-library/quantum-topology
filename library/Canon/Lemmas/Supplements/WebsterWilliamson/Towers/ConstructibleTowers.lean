import Canon.Lemmas.Supplements.WebsterWilliamson.PerfectComplexes
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.ModuleLevels
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.ModuleResolutions
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.UniversalBounds

/-!
# Constructible complexes as towers

A sequence of bounded complexes of modules over the rings `O / ℓ ^ m` with constructible cohomology
sheaves gives a constructible complex of `ℓ`-adic sheaves, if each complex is the derived tensor
product of the next one.

## Main result

* `Supplements.Towers.exists_triangEnvelope`
-/

open CategoryTheory Limits Opposite DerivedCategory WebsterWilliamson
open Supplements.WebsterWilliamson FurtherNotions.WebsterWilliamson Adic

noncomputable section

namespace Supplements.Towers

/-- An object without maps to the objects on which a transformation vanishes. -/
theorem eq_zero_of_comp_singleFunctor_map_app {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] {D : A ⥤ A} [D.PreservesZeroMorphisms] [PreservesFiniteLimits D]
    {τ : 𝟭 A ⟶ D} {K : DerivedCategory A}
    (hK : ∀ (N : A) (i : ℤ), τ.app N = 0 → ∀ f : K ⟶ (singleFunctor A i).obj N, f = 0) {W : A}
    (hW : τ.app (D.obj W) = D.map (τ.app W)) {i : ℤ} {f : K ⟶ (singleFunctor A i).obj W}
    (hf : f ≫ (singleFunctor A i).map (τ.app W) = 0) : f = 0 :=
  eq_zero_of_comp_singleFunctor_map (fun i ↦ hK _ i (app_kernel_eq_zero τ W))
    (fun i ↦ hK _ i (app_cokernel_eq_zero hW)) hf

/-- Universal transition maps of isomorphic objects. -/
theorem bijective_comp_map_of_iso {P P' : Type*} [Category* P] [Category* P'] {s : P ⥤ P'}
    {X X' V : P} {Y Y' : P'} {u : Y ⟶ s.obj X} {u' : Y' ⟶ s.obj X'} (i : X ≅ X') (j : Y ≅ Y')
    (h : u ≫ s.map i.hom = j.hom ≫ u') (hu : Function.Bijective fun f : X' ⟶ V ↦ u' ≫ s.map f) :
    Function.Bijective fun f : X ⟶ V ↦ u ≫ s.map f := by
  convert j.symm.homFromEquiv.bijective.comp (hu.comp i.homFromEquiv.bijective) using 1
  ext f
  simp [← reassoc_of% h, ← Functor.map_comp]

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- The transition maps of a system of modules vanish, if the map to the delayed system does. -/
theorem forall_towerTransition_app_eq_zero_iff {V : Adic.ModuleSystem S F E} :
    (∀ n, (towerTransition (monotone_reducedSheaf S F E)
      (moduleSystemEquivalence S F E) n).app V = 0) ↔ (toDelayModule S F E).app V = 0 := by
  refine ⟨fun h ↦ ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (Endofunctor.Algebra.Hom.ext (delay.hom_ext fun n ↦ ?_))), fun h n ↦
      ObjectProperty.hom_ext _ (WeilModule.hom_ext congr(($h).hom.hom.f.app (op (n + 1))))⟩
  exact congr(($(h n)).hom.hom.f)

/-- A bounded complex without maps to the systems of modules with zero transition maps has no maps
to the complexes whose cohomology is zero in the sense of Artin and Rees. -/
theorem leftOrthogonal_nullComplex {K : Plus (Adic.ModuleSystem S F E)} {b : ℤ} (hb : K.IsLE b)
    (hK : ∀ (N : Adic.ModuleSystem S F E) (i : ℤ), (toDelayModule S F E).app N = 0 →
      ∀ f : K.obj ⟶ (singleFunctor _ i).obj N, f = 0) :
    (nullComplex S F E).leftOrthogonal K := by
  intro N f hN
  obtain ⟨c, hc⟩ := N.property
  have : K.obj.IsLE b := (K.isLE_ι_obj_iff b).2 hb
  exact ObjectProperty.hom_ext _ (eq_zero_of_singleFunctor (P := ModuleSystem.nullModule S F E) b
    (fun W hW i g ↦ ModuleSystem.eq_zero_of_nullModule (fun W g hg ↦
      eq_zero_of_comp_singleFunctor_map_app hK (ModuleSystem.toDelayModule_delayModule W) hg) hW g)
        hc hN f.hom)

theorem exists_epi_mono_prime_smul (V : WeilModule S F (IntegerRing E)) :
    ∃ (P : _) (p : P ⟶ V), Epi p ∧ Mono (ℓ • 𝟙 P) :=
  WeilModule.exists_epi_mono_smul_id (fun x hx ↦ (mul_eq_zero.1 ((nsmul_eq_mul ℓ x).symm.trans
    hx)).resolve_left (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)) V

variable [∀ m, HasDerivedCategory (reducedSheaf S F E m).FullSubcategory]

/-- A sequence of bounded complexes of modules over the rings `O / ℓ ^ m` with constructible
cohomology sheaves and universal transition maps is the sequence of the members of a constructible
complex. -/
theorem exists_triangEnvelope [FiniteDimensional ℚ_[ℓ] E] [S.IsAlgebraic]
    {K : ∀ m, DerivedCategory (reducedSheaf S F E m).FullSubcategory}
    {u : ∀ m, K (m + 1) ⟶
      (classInclusion (monotone_reducedSheaf S F E) m).mapDerivedCategory.obj (K m)}
    (hu : ∀ m V i, Function.Bijective fun f : K m ⟶ (singleFunctor _ i).obj V ↦
      u m ≫ (classInclusion (monotone_reducedSheaf S F E) m).mapDerivedCategory.map f)
    (hK : ∀ m i, constructibleSheaf S F _ ((homologyFunctor _ i).obj (K m)).obj.obj.a) {a b : ℤ}
    (ha : (K 1).IsGE a) (hb : (K 1).IsLE b) :
    ∃ L : Plus (Adic.ModuleSystem S F E),
      ((torsionFreeSheaf S F E).map (Plus.singleFunctor _ 0)).triangEnvelope L ∧
      ∃ i : ∀ m, (towerMember (moduleSystemEquivalence S F E) m).mapDerivedCategory.obj L.obj ≅ K m,
        ∀ m, (i (m + 1)).hom ≫ u m =
          memberTransition (monotone_reducedSheaf S F E) (moduleSystemEquivalence S F E) m L.obj ≫
            (classInclusion (monotone_reducedSheaf S F E) m).mapDerivedCategory.map (i m).hom := by
  obtain ⟨L, i, h⟩ := exists_towerMember_iso (monotone_reducedSheaf S F E)
    (moduleSystemEquivalence S F E) K u
  have hL m V j := bijective_comp_map_of_iso (i m) (i (m + 1)) (h m) (hu m V j)
  have h₀ {j : ℤ} (hj : IsZero ((homologyFunctor _ j).obj (K 1))) :
      IsZero ((homologyFunctor _ j).obj L) :=
    isZero_homologyFunctor_towerMember (B := reducedSheaf S F E) (c := ℓ) (fun _ _ ↦ Iff.rfl)
      exists_epi_mono_prime_smul (fun m V ↦ (hL m V j).2)
        (hj.of_iso ((homologyFunctor _ j).mapIso (i 1)))
  let L' : Plus (Adic.ModuleSystem S F E) :=
    ⟨L, a, (isGE_iff _ _).2 fun j hj ↦ h₀ (isZero_of_isGE _ a j hj)⟩
  have hL' : L'.IsLE b := (L'.isLE_ι_obj_iff b).1
    ((isLE_iff _ _).2 fun j hj ↦ h₀ (isZero_of_isLE _ b j hj))
  refine ⟨L', triangEnvelope_of_leftOrthogonal (leftOrthogonal_nullComplex hL' fun N j hN ↦
    (forall_bijective_memberTransition_iff _ _).1 hL N j
      (forall_towerTransition_app_eq_zero_iff.2 hN)) (fun j ⟨m⟩ ↦ ?_) hL', i, fun m ↦ (h m).symm⟩
  let M := towerMember (moduleSystemEquivalence S F E) m
  let x : (homologyFunctor _ j).obj (K m) ≅ M.obj ((homologyFunctor _ j).obj L) :=
    (homologyFunctor _ j).mapIso (i m).symm ≪≫ (M.mapDerivedHomologyIso j).app L
  exact (constructibleSheaf S F _).prop_of_iso ((ObjectProperty.ι _ ⋙ ObjectProperty.ι _ ⋙
    Endofunctor.Algebra.forget _).mapIso x) (hK m j)

end Supplements.Towers
