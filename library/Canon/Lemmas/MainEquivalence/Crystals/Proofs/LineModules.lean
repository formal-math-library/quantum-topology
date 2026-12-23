import Canon.Lemmas.MainEquivalence.Crystals.FiniteDescent
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InvertibleAway
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SectionModule
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TensorClasses
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.UnitDegree

/-!
# The module of an invertible crystal

An invertible crystal on a smooth domain is a module over the operators in one degree, and this
module is finite over the functions: near each prime it is the module of functions with another
action of the operators.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_inverseImage_iso_functions`: near a prime.
* `SatakeTheory.CoarseFunctor.Joint.exists_finite_sheafClass_eq`: invertible crystals are finite
  modules.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TensorProduct
open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.MainEquivalence
open DerivedGeometry.SmoothCrystals (PrincipalParts functionsMap functionsModule inverseImage
  inverseImageFunctions preservesFiniteLimits_colimits_inverseImage)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B]

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- Tensor products commute with shifts. -/
theorem nonempty_hoTensor_shift_iso {Y : Prestack k} (c : SheafClasses Y)
    (Z : StableHomotopy (isStableCategory_qcoh Y)) (j : ℤ) :
    Nonempty ((hoTensor c).obj (Z⟦j⟧) ≅ ((hoTensor c).obj Z)⟦j⟧) := by
  obtain ⟨T, hT, e⟩ := exists_tensorClass_eq_map c
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) hT
  have e' : hoTensor c = StableHomotopy.map _ _ T := e
  rw [e']
  exact ⟨((StableHomotopy.map _ _ T).commShiftIso j).app Z⟩

/-- The modules of translates are the cohomology of the complex. -/
theorem nonempty_affineModule_shift_iso
    (Z : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (.of k A))))) (n : ℤ) :
    Nonempty ((affineModule k A).obj (Z⟦n⟧) ≅
      (DerivedCategory.homologyFunctor _ n).obj ((moduleCrystal k A).inv.obj Z)) := by
  let E := moduleCrystal k A
  obtain ⟨i⟩ := nonempty_moduleCrystal_shift_iso k A (E.inv.obj Z) n
  let c (W : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (.of k A))))) :
    E.obj (E.inv.obj W) ≅ W := E.asEquivalence.counitIso.app W
  let S : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (.of k A)))) ⥤
    StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (.of k A)))) := shiftFunctor _ n
  let j : E.inv.obj (S.obj Z) ≅ (E.inv.obj Z)⟦n⟧ :=
    E.preimageIso (c (S.obj Z) ≪≫ S.mapIso (c Z).symm ≪≫ i.symm)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k A)) 0
  exact ⟨H.mapIso j ≪≫ (H.shiftIso n 0 n (add_zero n)).app _⟩

/-- In coordinates the complex of the structure sheaf is the module of functions. -/
theorem nonempty_inv_unitObject_iso {n : ℕ} (c : CoordinateSystem k A (Fin n)) :
    Nonempty ((moduleCrystal k A).inv.obj (unitObject ((deRhamSpec k).obj (op (.of k A)))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of (differentialOperators k A) A)) := by
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k A)
  have := isSeparated_algSpec (CommAlgCat.of k A)
  obtain ⟨b, -, hb, ⟨ψ⟩⟩ := isCrystalFunctor_moduleCrystal k A c
  obtain ⟨i⟩ := nonempty_iso_structureSheaf_crystals (𝟙 _) hb
  let E := moduleCrystal k A
  let L := ModuleCat.of (differentialOperators k A) A
  let j : unitObject ((deRhamSpec k).obj (op (.of k A))) ≅
      E.obj ((DerivedCategory.singleFunctor _ 0).obj L) :=
    i ≪≫ (ψ.app _).symm ≪≫ E.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app L).symm
  exact ⟨E.inv.mapIso j ≪≫ (E.asEquivalence.unitIso.app _).symm⟩

/-- In coordinates the structure sheaf has no cohomology in other degrees. -/
theorem isZero_affineModule_unitObject {n : ℕ} (c : CoordinateSystem k A (Fin n)) {l : ℤ}
    (hl : l ≠ 0) : IsZero ((affineModule k A).obj
      ((unitObject ((deRhamSpec k).obj (op (.of k A))))⟦l⟧)) := by
  obtain ⟨i⟩ := nonempty_inv_unitObject_iso c
  obtain ⟨d⟩ := nonempty_affineModule_shift_iso (unitObject ((deRhamSpec k).obj (op (.of k A)))) l
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k A)) l
  refine IsZero.of_iso ?_ (d ≪≫ H.mapIso i)
  rcases lt_or_gt_of_ne hl with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 l h
  · exact DerivedCategory.isZero_of_isLE _ 0 l h

/-- In coordinates the module of the structure sheaf is that of functions. -/
theorem nonempty_affineModule_unitObject_iso {n : ℕ} (c : CoordinateSystem k A (Fin n)) {l : ℤ}
    (hl : l = 0) : Nonempty ((affineModule k A).obj
      ((unitObject ((deRhamSpec k).obj (op (.of k A))))⟦l⟧) ≅
        ModuleCat.of (differentialOperators k A) A) := by
  obtain ⟨i⟩ := nonempty_inv_unitObject_iso c
  obtain ⟨d⟩ := nonempty_affineModule_shift_iso (unitObject ((deRhamSpec k).obj (op (.of k A)))) l
  subst hl
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k A)) 0
  exact ⟨d ≪≫ H.mapIso i ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _⟩

omit [CharZero k] [Algebra.Smooth k B] in
/-- The derived inverse image along the structure map of an algebra. -/
theorem isDerivedInverseImage_toAlgHom [Algebra A B] [IsScalarTower k A B] :
    IsDerivedInverseImage k A B (derivedPullback (IsScalarTower.toAlgHom k A B)) := by
  have key : ∀ (i j : Algebra A B) (hi : @IsScalarTower k A B _ i.toSMul _)
      (hj : @IsScalarTower k A B _ j.toSMul _), i = j →
      ∀ G, @IsDerivedInverseImage k A B _ _ _ _ _ i hi _ _ _ _ G →
        @IsDerivedInverseImage k A B _ _ _ _ _ j hj _ _ _ _ G := by
    rintro i _ hi hj rfl G h
    exact h
  let f := IsScalarTower.toAlgHom k A B
  exact key f.toRingHom.toAlgebra ‹_› (@IsScalarTower.of_algebraMap_eq k A B _ _ _ _
    f.toRingHom.toAlgebra _ fun c => (f.commutes c).symm) ‹_›
      (Algebra.algebra_ext _ _ fun _ => rfl) _ (isInverseImageAlong_derivedPullback f)

variable (k A B) in
/-- The modules of flat inverse images are inverse images. -/
theorem nonempty_inverseImage_iso_moduleAlong [Algebra A B] [IsScalarTower k A B]
    [Module.Flat A B] : Nonempty (affineModule k A ⋙ inverseImage k A B ≅
      moduleAlong (IsScalarTower.toAlgHom k A B)) := by
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := A) (S := B)
  obtain ⟨e⟩ := nonempty_inv_square (r := 𝟭 (AffineCrystals k A)) (E := complexCrystal k A)
    (E' := complexCrystal k B) (Functor.leftUnitor _)
    (derivedPullbackCompModuleCrystal (IsScalarTower.toAlgHom k A B))
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isDerivedInverseImage_toAlgHom (k := k) (A := A) (B := B))
  exact ⟨Functor.isoWhiskerLeft (complexCrystal k A).inv
    (((inverseImage k A B).mapDerivedHomologyIso 0).symm ≪≫
      Functor.isoWhiskerRight d.symm _) ≪≫ Functor.isoWhiskerRight e _⟩

omit [Algebra.Smooth k A] in
/-- The modules of the shifted structure sheaf along a map of algebras. -/
theorem nonempty_moduleAlong_unitObject_iso (f : A →ₐ[k] B) (i j : ℤ) :
    Nonempty ((moduleAlong f).obj
      (((unitObject ((deRhamSpec k).obj (op (.of k A))))⟦j⟧)⟦i⟧) ≅
        (affineModule k B).obj ((unitObject ((deRhamSpec k).obj (op (.of k B))))⟦j + i⟧)) := by
  let F := (deRhamSpec k).map (CommAlgCat.ofHom f).op
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field F)
  let O := unitObject ((deRhamSpec k).obj (op (.of k A)))
  let e : (hoPull F).obj ((O⟦j⟧)⟦i⟧) ≅
      (unitObject ((deRhamSpec k).obj (op (.of k B))))⟦j + i⟧ :=
    (hoPull F).mapIso ((shiftFunctorAdd _ j i).app O).symm ≪≫
      ((hoPull F).commShiftIso (j + i)).app O ≪≫
        (shiftFunctor _ (j + i)).mapIso (eqToIso (hoPull_obj_unitObject F))
  exact ⟨(affineModule k B).mapIso e⟩

/-- **Near each prime the modules of an invertible crystal** are zero except in one degree, where
the module is that of functions, with another action of the operators. -/
theorem exists_inverseImage_iso_functions (p : Ideal A) [p.IsPrime]
    {c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k A)))} (hc : IsUnit c) :
    ∃ (i : ℤ), ∃ b ∉ p, ∃ (_ : Algebra.Smooth k (Localization.Away b))
      (σ : differentialOperators k (Localization.Away b) →+*
        differentialOperators k (Localization.Away b)), (∀ r, σ (mulOperator r) = mulOperator r) ∧
      (∀ j ≠ i, IsZero ((inverseImage k A (Localization.Away b)).obj
        ((affineModule k A).obj (((hoTensor c).obj (unitObject _))⟦j⟧)))) ∧
      Nonempty ((inverseImage k A (Localization.Away b)).obj
        ((affineModule k A).obj (((hoTensor c).obj (unitObject _))⟦i⟧)) ≅
          (ModuleCat.restrictScalars σ).obj (ModuleCat.of
            (differentialOperators k (Localization.Away b)) (Localization.Away b))) := by
  obtain ⟨i, q, ⟨θ⟩, b, hb, _, n, c₀, hq⟩ := exists_shift_hasUnitValue_away p hc
  obtain ⟨σ, hσ, ⟨e⟩⟩ := exists_restrictScalars_iso_of_hasUnitValue _ c₀ hq
  let R : ModuleCat.{u} (differentialOperators k (Localization.Away b)) ⥤
    ModuleCat.{u} (differentialOperators k (Localization.Away b)) := ModuleCat.restrictScalars σ
  let O := unitObject ((deRhamSpec k).obj (op (.of k A)))
  have : Module.Flat A (Localization.Away b) := IsLocalization.flat _ (.powers b)
  obtain ⟨ε⟩ := nonempty_inverseImage_iso_moduleAlong k A (Localization.Away b)
  have key (j : ℤ) : Nonempty ((inverseImage k A (Localization.Away b)).obj
      ((affineModule k A).obj (((hoTensor c).obj O)⟦j⟧)) ≅ R.obj
        ((affineModule k (Localization.Away b)).obj
          ((unitObject ((deRhamSpec k).obj (op (.of k (Localization.Away b)))))⟦j + i⟧))) := by
    obtain ⟨l⟩ := nonempty_hoTensor_shift_iso c O j
    obtain ⟨m⟩ := nonempty_moduleAlong_unitObject_iso
      (IsScalarTower.toAlgHom k A (Localization.Away b)) i j
    let O' : StableHomotopy (isStableCategory_qcoh _) := O⟦j⟧
    obtain ⟨t⟩ := nonempty_obj_iso_of_factors θ e O'
    exact ⟨ε.app _ ≪≫ (moduleAlong _).mapIso l.symm ≪≫ t ≪≫ R.mapIso m⟩
  refine ⟨-i, b, hb, ‹_›, σ, hσ, fun j hj => ?_, ?_⟩
  · obtain ⟨l⟩ := key j
    exact (Functor.map_isZero R (isZero_affineModule_unitObject c₀ fun h => hj (by lia))).of_iso l
  · obtain ⟨l⟩ := key (-i)
    obtain ⟨m⟩ := nonempty_affineModule_unitObject_iso c₀ (neg_add_cancel i)
    exact ⟨l ≪≫ R.mapIso m⟩

attribute [local instance] functionsModule
omit [CharZero k] [Algebra.Smooth k A] [Algebra.Smooth k B]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- A module with functions, twisted by an endomorphism that keeps functions, as a module over the
functions. -/
theorem nonempty_linearEquiv_of_restrictScalars [Algebra A B] [IsScalarTower k A B]
    [∀ n, Module.Finite A (PrincipalParts k A n)] [∀ n, Module.Projective A (PrincipalParts k A n)]
    {σ : differentialOperators k B →+* differentialOperators k B}
    (hσ : ∀ r, σ (mulOperator r) = mulOperator r)
    {M : ModuleCat.{u} (differentialOperators k A)}
    (e : (inverseImage k A B).obj M ≅
      (ModuleCat.restrictScalars σ).obj (ModuleCat.of (differentialOperators k B) B)) :
    Nonempty (B ⊗[A] M ≃ₗ[B] B) := by
  let i : (inverseImage k A B).obj M ≃+ B := e.toLinearEquiv.toAddEquiv
  have hi (r : B) (x : (inverseImage k A B).obj M) :
      i ((mulOperator r : differentialOperators k B) • x) = r * i x := by
    have h : i ((mulOperator r : differentialOperators k B) • x) =
        (σ (mulOperator r) : differentialOperators k B).1 (i x) :=
      e.toLinearEquiv.map_smul (mulOperator r) x
    rw [h, hσ]
    rfl
  exact ⟨(inverseImageFunctions M).symm.trans
    { i with map_smul' := fun r x => hi r x }⟩

/-- **The modules of an invertible crystal on a smooth domain** are zero except in one degree, where
the module is finite over functions. -/
theorem exists_finite_affineModule [IsDomain A]
    {c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k A)))} (hc : IsUnit c) :
    ∃ i : ℤ, (∀ j ≠ i, IsZero ((affineModule k A).obj (((hoTensor c).obj (unitObject _))⟦j⟧))) ∧
      Module.Finite A ((affineModule k A).obj (((hoTensor c).obj (unitObject _))⟦i⟧)) := by
  let H (j : ℤ) : ModuleCat.{u} (differentialOperators k A) :=
    (affineModule k A).obj (((hoTensor c).obj (unitObject _))⟦j⟧)
  have key (p : PrimeSpectrum A) : ∃ i : ℤ, ∃ b ∉ p.asIdeal,
      (∀ j ≠ i, Subsingleton (Localization.Away b ⊗[A] H j)) ∧
        Nonempty (Localization.Away b ⊗[A] H i ≃ₗ[Localization.Away b] Localization.Away b) := by
    obtain ⟨i, b, hb, _, σ, hσ, h₀, ⟨e⟩⟩ := exists_inverseImage_iso_functions p.asIdeal hc
    refine ⟨i, b, hb, fun j hj => ?_, nonempty_linearEquiv_of_restrictScalars hσ e⟩
    exact ModuleCat.subsingleton_of_isZero (h₀ j hj)
  choose i b hb h₀ h₁ using key
  let p₀ : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  have hf (q) : Module.Flat A (Localization.Away (b q)) := IsLocalization.flat _ (.powers (b q))
  have hinj (q) : Function.Injective (algebraMap A (Localization.Away (b q))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors
      fun h : b q = 0 => hb q (by rw [h]; exact q.asIdeal.zero_mem))
  have hi (p) : i p = i p₀ := by
    by_contra h
    let B := Localization.Away (b p)
    let C := Localization.Away (b p₀)
    have h₂ : Subsingleton (C ⊗[A] H (i p)) := h₀ p₀ (i p) h
    obtain ⟨e⟩ := h₁ p
    have e' : C ⊗[A] B ≃ₗ[A] B ⊗[A] (C ⊗[A] H (i p)) :=
      (TensorProduct.congr (.refl A C) (e.symm.restrictScalars A)).trans
        (TensorProduct.leftComm A C B (H (i p)))
    have h₃ : Subsingleton (B ⊗[A] (C ⊗[A] H (i p))) := inferInstance
    have h₄ : Function.Injective (LinearMap.lTensor C (Algebra.linearMap A B)) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (hinj p)
    have h₅ : Subsingleton (C ⊗[A] A) := (e'.injective.comp h₄).subsingleton
    have := (hinj p₀).nontrivial
    exact not_subsingleton C (TensorProduct.rid A C).symm.injective.subsingleton
  have hS (p : PrimeSpectrum A) : ∃ q, p ∈ Set.range
      (PrimeSpectrum.comap (algebraMap A (Localization.Away (b q)))) :=
    ⟨p, (PrimeSpectrum.localization_away_comap_range _ (b p)).symm.subset (hb p)⟩
  refine ⟨i p₀, fun j hj => ?_, ?_⟩
  · have : Subsingleton (H j) := _root_.MainEquivalence.subsingleton_of_forall_tensorProduct
      (fun q => Localization.Away (b q)) hS fun q => h₀ q j (hi q ▸ hj)
    exact ModuleCat.isZero_of_subsingleton (H j)
  · have hp (q) : Algebra.FinitePresentation A (Localization.Away (b q)) :=
      IsLocalization.Away.finitePresentation (b q)
    refine _root_.MainEquivalence.finite_of_forall_tensorProduct
      (fun q => Localization.Away (b q)) hS fun q => ?_
    obtain ⟨e⟩ := hi q ▸ h₁ q
    exact .equiv e.symm

/-- A crystal whose modules are zero except in one degree is the crystal of the module in this
degree. -/
theorem sheafClass_moduleCrystal_affineModule
    {c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k A)))} {i : ℤ}
    (h₀ : ∀ j ≠ i, IsZero ((affineModule k A).obj (((hoTensor c).obj (unitObject _))⟦j⟧))) :
    sheafClass ((moduleCrystal k A).obj ((DerivedCategory.singleFunctor _ i).obj
      ((affineModule k A).obj (((hoTensor c).obj (unitObject _))⟦i⟧)))).as.as = c := by
  let X := (hoTensor c).obj (unitObject ((deRhamSpec k).obj (op (CommAlgCat.of k A))))
  let K := (moduleCrystal k A).inv.obj X
  have h (j : ℤ) (hj : j ≠ i) : IsZero ((DerivedCategory.homologyFunctor _ j).obj K) := by
    obtain ⟨e⟩ := nonempty_affineModule_shift_iso X j
    exact (h₀ j hj).of_iso e.symm
  have : K.IsGE i := (DerivedCategory.isGE_iff K i).2 fun j hj => h j hj.ne
  have : K.IsLE i := (DerivedCategory.isLE_iff K i).2 fun j hj => h j hj.ne'
  obtain ⟨L, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K i
  obtain ⟨e'⟩ := nonempty_affineModule_shift_iso X i
  let l : (affineModule k A).obj (X⟦i⟧) ≅ L :=
    e' ≪≫ (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ i).app L
  have h' : sheafClass X.as.as = c :=
    (sheafClass_hoTensor c _).trans
      ((congrArg (· * c) (sheafClass_structureSheaf _)).trans (one_mul c))
  exact (sheafClass_eq_iff.2 ⟨(moduleCrystal k A).mapIso
    ((DerivedCategory.singleFunctor _ i).mapIso l ≪≫ e.symm) ≪≫
      (moduleCrystal k A).asEquivalence.counitIso.app X⟩).trans h'

/-- **An invertible crystal on a smooth domain is a finite module** with operators, in one
degree. -/
theorem exists_finite_sheafClass_eq [IsDomain A]
    {c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k A)))} (hc : IsUnit c) :
    ∃ (i : ℤ) (L : ModuleCat.{u} (differentialOperators k A)), Module.Finite A L ∧
      sheafClass ((moduleCrystal k A).obj
        ((DerivedCategory.singleFunctor _ i).obj L)).as.as = c := by
  obtain ⟨i, h₀, h₁⟩ := exists_finite_affineModule hc
  exact ⟨i, _, h₁, sheafClass_moduleCrystal_affineModule h₀⟩

end SatakeTheory.CoarseFunctor.Joint

end
