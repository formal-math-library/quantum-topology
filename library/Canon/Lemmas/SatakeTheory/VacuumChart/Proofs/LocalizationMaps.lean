import Canon.Lemmas.ClassicalLanglands.SixOperations.ExtendFromPart
import Canon.Lemmas.LanglandsSatake.DerivedCategory.ExactBifunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.OperatorExtension

/-!
# Complexes over the operators and their localisations

A complex of modules over the differential operators of a smooth algebra maps to its localisation
at a function. Maps to the complex that are zero where the function is invertible are zero after
this map, and on cohomology it is the localisation at the powers of the function.

## Main results

* `SatakeTheory.CoarseFunctor.exists_map_localization`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.SmoothCrystals DerivedCategory
open SatakeTheory.CoarseFunctor.Joint (derivedPullback isInverseImageAlong_derivedPullback)
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor

/-- A transformation from the identity to an exact functor gives one on the derived category, which
is the given one on cohomology. -/
theorem exists_natTrans_mapDerivedCategory {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] {E : A ⥤ A} [E.Additive] [PreservesFiniteLimits E]
    [PreservesFiniteColimits E] (η : 𝟭 A ⟶ E) :
    ∃ τ : 𝟭 (DerivedCategory A) ⟶ E.mapDerivedCategory, ∀ K i,
      Nonempty (Arrow.mk (η.app ((homologyFunctor A i).obj K)) ≅
        Arrow.mk ((homologyFunctor A i).map (τ.app K))) := by
  let F : ComposableArrows (A ⥤ A) 1 := ComposableArrows.mk₁ η
  have : ∀ c, (F.obj c).Additive := fun c => by
    fin_cases c
    · exact inferInstanceAs (𝟭 A).Additive
    · exact inferInstanceAs E.Additive
  have : ∀ c, PreservesFiniteLimits (F.obj c) := fun c => by
    fin_cases c
    · exact inferInstanceAs (PreservesFiniteLimits (𝟭 A))
    · exact inferInstanceAs (PreservesFiniteLimits E)
  have : ∀ c, PreservesFiniteColimits (F.obj c) := fun c => by
    fin_cases c
    · exact inferInstanceAs (PreservesFiniteColimits (𝟭 A))
    · exact inferInstanceAs (PreservesFiniteColimits E)
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  let e := ClassicalLanglands.mapDerivedCategoryIdIso (𝟭 A) (Iso.refl _)
  refine ⟨e.inv ≫ NatTrans.mapDerived η, fun K i => ?_⟩
  have h := LanglandsSatake.mapDerivedHomologyIso_hom_naturality F f i K
  exact ⟨(Arrow.isoMk (((homologyFunctor A i).mapIso (e.app K)).symm ≪≫
    ((F.obj 0).mapDerivedHomologyIso i).app K) (((F.obj 1).mapDerivedHomologyIso i).app K)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) ((homologyFunctor A i).map_comp _ _).symm))))).symm⟩

/-- A map of modules that is the localisation at the powers of an element of the ring. -/
private def IsPowerLocalization {R : Type u} [Ring R] (r : R) {M N : ModuleCat.{u} R} (u : M ⟶ N) :
    Prop :=
  (∀ x, u x = 0 → ∃ m : ℕ, r ^ m • x = 0) ∧ (∀ y : N, ∃ (m : ℕ) (x : M), r ^ m • y = u x) ∧
    Function.Bijective fun y : N => r • y

private theorem IsPowerLocalization.of_iso {R : Type u} [Ring R] {r : R}
    {M N M' N' : ModuleCat.{u} R} {u : M ⟶ N} {u' : M' ⟶ N'} (h : IsPowerLocalization r u)
    (i : Arrow.mk u ≅ Arrow.mk u') : IsPowerLocalization r u' := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  let a : M ≅ M' := Arrow.leftFunc.mapIso i
  let b : N ≅ N' := Arrow.rightFunc.mapIso i
  have hab (x : M) : b.toLinearEquiv (u x) = u' (a.toLinearEquiv x) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom i.hom.w.symm) x
  refine ⟨fun x hx => ?_, fun y => ?_, fun y z hyz => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := a.toLinearEquiv.surjective x
    obtain ⟨m, hm⟩ := h₁ x (b.toLinearEquiv.injective ((hab x).trans (hx.trans (map_zero _).symm)))
    exact ⟨m, by rw [← map_smul, hm, map_zero]⟩
  · obtain ⟨y, rfl⟩ := b.toLinearEquiv.surjective y
    obtain ⟨m, x, hx⟩ := h₂ y
    exact ⟨m, a.toLinearEquiv x, by rw [← map_smul, hx, hab]⟩
  · obtain ⟨y, rfl⟩ := b.toLinearEquiv.surjective y
    obtain ⟨z, rfl⟩ := b.toLinearEquiv.surjective z
    refine congrArg _ (h₃.1 (b.toLinearEquiv.injective ?_))
    simpa only [map_smul] using hyz
  · obtain ⟨z, hz⟩ := h₃.2 (b.toLinearEquiv.symm y)
    exact ⟨b.toLinearEquiv z, by simp [← map_smul, hz]⟩

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

section Modules

attribute [local instance] functionsModule

variable [Algebra.Smooth k A] [Algebra A B] [IsScalarTower k A B] [Algebra.FormallyEtale A B]

variable (k A B) in
/-- The inverse image of a module, over the operators of the source. -/
private def localized : ModuleCat.{u} (differentialOperators k A) ⥤
    ModuleCat.{u} (differentialOperators k A) :=
  inverseImage k A B ⋙ ModuleCat.restrictScalars (Spencer.extendOperator k A B)

variable (k A B) in
/-- The map of a module to its inverse image. -/
private def toLocalized : 𝟭 _ ⟶ localized k A B where
  app M := ModuleCat.ofHom (Y := (localized k A B).obj M)
    { toFun := Spencer.toInverseImage B M
      map_add' := map_add _
      map_smul' := Spencer.toInverseImage_smul M }
  naturality _ _ _ := rfl

private theorem isPowerLocalization_toLocalized (a : A) [IsLocalization.Away a B]
    (M : ModuleCat.{u} (differentialOperators k A)) : IsPowerLocalization
      (mulOperator a : differentialOperators k A) ((toLocalized k A B).app M) := by
  have h : IsLocalizedModule (Submonoid.powers a) (TensorProduct.mk A B M 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers a) B _).2
      (TensorProduct.isBaseChange A M B)
  have key (b : A) (y : B ⊗[A] M) : ((mulOperator b : differentialOperators k A) •
      (show (localized k A B).obj M from y) : (localized k A B).obj M) = b • y := by
    have hb : Spencer.extendOperator k A B (mulOperator b) = mulOperator (algebraMap A B b) :=
      Spencer.extendOperator_eq fun r => (map_mul (algebraMap A B) b r).symm
    exact (congrArg (fun P => inducedAction M (mulOperator_smul M) P y) hb).trans
      ((inducedAction_mulOperator M (mulOperator_smul M) _ y).trans (algebraMap_smul B b y))
  have hu := (Module.End.isUnit_iff _).1 (h.map_units ⟨a, Submonoid.mem_powers a⟩)
  refine ⟨fun x hx => ?_, fun y => ?_, fun y z hyz => ?_, fun y => ?_⟩
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ := h.exists_of_eq (x₁ := x) (x₂ := 0) (hx.trans (map_zero _).symm)
    exact ⟨n, by rw [← map_pow]; exact hn.trans (smul_zero _)⟩
  · obtain ⟨⟨x, _, n, rfl⟩, hx⟩ := h.surj y
    exact ⟨n, x, by rw [← map_pow]; exact (key _ y).trans hx⟩
  · exact hu.1 ((key a y).symm.trans (hyz.trans (key a z)))
  · obtain ⟨z, hz⟩ := hu.2 y
    exact ⟨z, (key a z).trans hz⟩

end Modules

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Localisation of complexes over the operators**: maps to a complex that are zero where a
function is invertible are zero after a map that is the localisation on cohomology. -/
theorem exists_map_localization [Algebra.Smooth k A] (f : A →ₐ[k] B) (a : A)
    (hf : letI := f.toRingHom.toAlgebra; IsLocalization.Away a B)
    (L : DerivedCategory (ModuleCat.{u} (differentialOperators k A))) :
    ∃ (L' : DerivedCategory (ModuleCat.{u} (differentialOperators k A))) (u : L ⟶ L'),
      (∀ {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} (ξ : K ⟶ L),
        (derivedPullback f).map ξ = 0 → ξ ≫ u = 0) ∧
      ∀ i : ℤ, (∀ x, (homologyFunctor _ i).map u x = 0 →
          ∃ m : ℕ, mulOperator (k := k) a ^ m • x = 0) ∧
        (∀ y : (homologyFunctor (ModuleCat.{u} (differentialOperators k A)) i).obj L',
          ∃ (m : ℕ) (x : _), mulOperator (k := k) a ^ m • y = (homologyFunctor _ i).map u x) ∧
        Function.Bijective fun y : (homologyFunctor
          (ModuleCat.{u} (differentialOperators k A)) i).obj L' => mulOperator (k := k) a • y := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have := hf
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers a)
  have : Module.Flat A B := IsLocalization.flat B (Submonoid.powers a)
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := A) (S := B)
  obtain ⟨d⟩ := Joint.IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback f)
  let ρ : ModuleCat.{u} (differentialOperators k B) ⥤ ModuleCat.{u} (differentialOperators k A) :=
    ModuleCat.restrictScalars (Spencer.extendOperator k A B)
  have : PreservesFiniteLimits ρ := ⟨fun _ _ _ => ⟨fun {_} => inferInstance⟩⟩
  have : PreservesFiniteColimits ρ := ⟨fun _ _ _ => ⟨fun {_} => inferInstance⟩⟩
  have : PreservesFiniteLimits (localized k A B) := comp_preservesFiniteLimits _ ρ
  have : PreservesFiniteColimits (localized k A B) := comp_preservesFiniteColimits _ ρ
  have : (localized k A B).Additive := inferInstanceAs (inverseImage k A B ⋙ ρ).Additive
  obtain ⟨τ, hτ⟩ := exists_natTrans_mapDerivedCategory (toLocalized k A B)
  refine ⟨_, τ.app L, fun ξ h => ?_, fun i =>
    (isPowerLocalization_toLocalized a _).of_iso (hτ L i).some⟩
  let e : (localized k A B).mapDerivedCategory ≅ derivedPullback f ⋙ ρ.mapDerivedCategory :=
    Functor.mapDerivedComp (inverseImage k A B) ρ ≪≫ Functor.isoWhiskerRight d.symm _
  have h' : (localized k A B).mapDerivedCategory.map ξ = 0 := by
    rw [← cancel_mono (e.hom.app L), e.hom.naturality, Functor.comp_map, h, Functor.map_zero,
      comp_zero, zero_comp]
  exact (τ.naturality ξ).trans ((congrArg (_ ≫ ·) h').trans comp_zero)

end SatakeTheory.CoarseFunctor
