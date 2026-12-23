/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.ExtendedResolution
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SingleHomology
import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.Exact
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.Homology

/-!
# The derived tensor product over `O` keeps holonomic complexes

The complexes whose derived tensor product with a fixed one is holonomic are closed under triangles,
so two modules in degree zero suffice. Their tensor product over `k` is a module in degree zero, and
the cohomology of the bidifferential operators tensored with its resolution is known.

## Main statements

* `SatakeTheory.SixOperations.holonomicComplexes_derivedTensorProduct`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits HomologicalComplex Opposite TopologicalSpace ClassicalLanglands

namespace SatakeTheory.SixOperations

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {E : Type u'} [Category.{v'} E] [Abelian E] [HasDerivedCategory.{w'} E]
  {G : CochainComplex C ℤ × CochainComplex C ℤ ⥤ CochainComplex E ℤ}
  (hG : ((quasiIso C (ComplexShape.up ℤ)).prod (quasiIso C (ComplexShape.up ℤ))).IsInvertedBy
    (G ⋙ DerivedCategory.Q))

variable {A : Type*} [Category* A] [Abelian A]
  {G₀ : CochainComplex C ℤ × CochainComplex C ℤ ⥤ CochainComplex A ℤ} {F : A ⥤ E} [F.Additive]
  (hG₀ : G = G₀ ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
  {D : DerivedCategory C × DerivedCategory C ⥤ DerivedCategory C}
  {H : DerivedCategory E ⥤ DerivedCategory C}
  (hD : D = Localization.lift (G ⋙ DerivedCategory.Q) hG
    (DerivedCategory.Q.prod DerivedCategory.Q) ⋙ H) {Φ : E ⥤ CochainComplex C ℤ} {i : ℤ}
  (θ : DerivedCategory.singleFunctor E 0 ⋙ H ⋙ DerivedCategory.homologyFunctor C i ≅
    Φ ⋙ homologyFunctor C (ComplexShape.up ℤ) i)

include hG₀ hD θ in
/-- The cohomology of a derived bifunctor on two complexes whose image is in degree zero. -/
theorem nonempty_homology_iso {K L : CochainComplex C ℤ} {M N : DerivedCategory C}
    (a : M ≅ DerivedCategory.Q.obj K) (b : N ≅ DerivedCategory.Q.obj L) {P : ℤ → A}
    (hP : (G₀.obj (K, L)).X = P) (hz : ∀ n, n ≠ 0 → IsZero (P n)) :
    Nonempty ((DerivedCategory.homologyFunctor C i).obj (D.obj (M, N)) ≅
      (Φ.obj (F.obj (P 0))).homology i) := by
  subst hG₀ hD hP
  let K' : CochainComplex E ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (G₀.obj (K, L))
  have : K'.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff K' 0).2 fun n hn =>
    F.map_isZero (hz n hn.ne)
  have : K'.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff K' 0).2 fun n hn =>
    F.map_isZero (hz n hn.ne')
  obtain ⟨B, ⟨e⟩⟩ := K'.exists_iso_single 0
  let e₀ : B ≅ K'.X 0 := (singleObjXSelf (ComplexShape.up ℤ) 0 B).symm ≪≫ Hom.isoApp e.symm 0
  exact ⟨(H ⋙ DerivedCategory.homologyFunctor C i).mapIso
    ((Localization.lift _ hG _).mapIso (Iso.prod a b) ≪≫
      (Localization.fac _ hG (DerivedCategory.Q.prod DerivedCategory.Q)).app (K, L) ≪≫
        DerivedCategory.Q.mapIso e ≪≫ ((DerivedCategory.singleFunctorIsoCompQ E 0).app B).symm) ≪≫
      θ.app B ≪≫ (Φ ⋙ homologyFunctor C (ComplexShape.up ℤ) i).mapIso e₀⟩

variable {T : TopCat.{u}} {k : Type u} [Field k]
  {R S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} (α : constRing T k ⟶ R.obj)
  (B : RelativeBimodule (𝟙 T) S.obj R.obj) (A : SheafOfModules.{u} R)

/-- What holds for the tensor product with every flat resolution holds for the chosen one. -/
theorem tensorResolution_induction (P : CochainComplex (SheafOfModules.{u} S) ℤ → Prop)
    (h : ∀ (Q : CochainComplex (PresheafOfModules.{u} R.obj) ℤ)
      (ε : Q ⟶ (single _ (ComplexShape.up ℤ) 0).obj A.val), QuasiIso ε →
      (∀ p x, Projective ((DerivedTensor.moduleStalk R.obj x).obj (Q.X p))) →
        P ((B.sheafTensor.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q)) :
    P ((RelativeBimodule.tensorResolution α B).obj A) :=
  h _ _ ((inducedResolution α).quasiIso_extendAugmentation_app A.val)
    fun p x => DerivedTensor.projective_moduleStalk_extendResolution α A.val x p

/-- In positive degrees the tensored resolution has no cohomology. -/
theorem isZero_homology_tensorResolution {i : ℤ} (hi : 0 < i) :
    IsZero (((RelativeBimodule.tensorResolution α B).obj A).homology i) :=
  (exactAt_iff_isZero_homology _ _).1 (ExactAt.of_isZero (B.sheafTensor.map_isZero
    (isZero_extend_X _ _ i fun n (hn : -(n : ℤ) = i) => by omega)))

end General

open AlgebraicGeometry DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  (hK : ∀ p : ℤ, p ≠ 0 → IsZero (K.X p)) (hL : ∀ p : ℤ, p ≠ 0 → IsZero (L.X p))

include hK hL in
/-- The tensor product over `k` of two modules in degree zero is zero in other degrees. -/
theorem isZero_externalObj (n : ℤ) (hn : n ≠ 0) : IsZero (externalObj K L n) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  ext U z
  refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
    (f := 𝟙 ((externalSections K L U.unop).X n)) (g := 0) fun p q h a b => ?_)) z
  change externalTmul K L h a b = 0
  rcases eq_or_ne p 0 with hp | hp
  · have := ModuleCat.subsingleton_of_isZero
      ((linearSections X U.unop).map_isZero (hL q (by omega)))
    rw [externalTmul, Subsingleton.elim (α := (linearSections X U.unop).obj (L.X q)) b 0]
    exact (congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _)
  · have := ModuleCat.subsingleton_of_isZero ((linearSections X U.unop).map_isZero (hK p hp))
    rw [externalTmul, Subsingleton.elim (α := (linearSections X U.unop).obj (K.X p)) a 0]
    exact (congrArg _ (TensorProduct.zero_tmul _ _)).trans (map_zero _)

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

include hK hL in
/-- The cohomology of the derived tensor product of two modules is that of the bidifferential
operators tensored with the resolution of their tensor product over `k`. -/
theorem nonempty_homology_derivedTensorProduct_iso
    {M N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (a : M ≅ DerivedCategory.Q.obj K) (b : N ≅ DerivedCategory.Q.obj L) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor _ i).obj ((derivedTensorProduct X).obj (M, N)) ≅
      ((RelativeBimodule.tensorResolution (biConstantsHom X) (bidifferentialBimodule X)).obj
        ((biModuleSheafify X).obj (externalObj K L 0))).homology i) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  exact nonempty_homology_iso (externalTensor_isInvertedBy X) (G₀ := externalFunctor X)
    (F := biModuleSheafify X) rfl (D := derivedTensorProduct X) rfl
    (RelativeBimodule.derivedTensorSingleHomology (biConstantsHom X) (bidifferentialBimodule X) i)
    a b (P := externalObj K L) rfl (isZero_externalObj hK hL)

variable [CharZero k] [Smooth X.hom] [QuasiCompact X.hom]

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include hK in
/-- The bidifferential operators tensored with the resolution of the tensor product over `k` of two
holonomic modules have holonomic cohomology, zero in low degrees. -/
theorem homology_tensorResolution (hM : IsHolonomicDModule (K.X 0))
    (hN : IsHolonomicDModule (L.X 0)) :
    (∃ c : ℤ, ∀ i < c, IsZero (((RelativeBimodule.tensorResolution (biConstantsHom X)
      (bidifferentialBimodule X)).obj ((biModuleSheafify X).obj (externalObj K L 0))).homology i)) ∧
    ∀ i, IsHolonomicDModule (((RelativeBimodule.tensorResolution (biConstantsHom X)
      (bidifferentialBimodule X)).obj ((biModuleSheafify X).obj (externalObj K L 0))).homology i) :=
  tensorResolution_induction (biConstantsHom X) (bidifferentialBimodule X) _
    (fun C => (∃ c : ℤ, ∀ i < c, IsZero (C.homology i)) ∧ ∀ i, IsHolonomicDModule (C.homology i))
    fun _ ε hε hQ => @homology_sheafTensor k _ _ X _ K L hK hM hN _ ε hε hQ _

include hK hL in
/-- The derived tensor product of two holonomic modules is a holonomic complex. -/
theorem holonomicComplexes_of_isHolonomicDModule
    {M N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (a : M ≅ DerivedCategory.Q.obj K) (b : N ≅ DerivedCategory.Q.obj L)
    (hM : IsHolonomicDModule (K.X 0)) (hN : IsHolonomicDModule (L.X 0)) :
    holonomicComplexes X ((derivedTensorProduct X).obj (M, N)) := by
  obtain ⟨⟨c, hc⟩, h⟩ := homology_tensorResolution hK hM hN
  have f := fun i => (nonempty_homology_derivedTensorProduct_iso hK hL a b i).some
  refine ⟨⟨⟨c, ⟨?_⟩⟩, 0, ⟨?_⟩⟩,
    fun i => (IsHolonomicDModule (X := X)).prop_of_iso (f i).symm (h i)⟩
  · exact ((DerivedCategory.isGE_iff _ c).2 fun i hi => (hc i hi).of_iso (f i)).ge
  · exact ((DerivedCategory.isLE_iff _ 0).2 fun i hi =>
      (isZero_homology_tensorResolution (biConstantsHom X) (bidifferentialBimodule X)
        ((biModuleSheafify X).obj (externalObj K L 0)) hi).of_iso (f i)).le

omit [QuasiCompact X.hom] in
/-- A triangulated property of the holonomic modules in degree zero is one of all holonomic
complexes. -/
theorem prop_of_holonomicComplexes
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h : ∀ M, IsHolonomicDModule M → P ((DerivedCategory.singleFunctor _ 0).obj M))
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hA : holonomicComplexes X A) : P A := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := hA
  refine DerivedCategory.prop_of_homology_mem P (IsHolonomicDModule (X := X)) (fun n M hM => ?_)
    A a b fun i _ _ => hH i
  exact P.prop_of_iso
    (((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by omega)).app M)
    (P.le_shift (-n) _ (h M hM))

variable (X) in
/-- **The derived tensor product over `O` of holonomic complexes is a holonomic complex.** -/
theorem holonomicComplexes_derivedTensorProduct :
    ∀ A B, holonomicComplexes X A → holonomicComplexes X B →
      holonomicComplexes X ((derivedTensorProduct X).obj (A, B)) := by
  intro A B hA hB
  have := isTriangulated_inverseImage_sectL_derivedTensorProduct X (holonomicComplexes X) B
  refine prop_of_holonomicComplexes
    ((holonomicComplexes X).inverseImage (Prod.sectL _ B ⋙ derivedTensorProduct X))
    (fun M hM => ?_) hA
  have := isTriangulated_inverseImage_sectR_derivedTensorProduct X (holonomicComplexes X)
    ((DerivedCategory.singleFunctor _ 0).obj M)
  refine prop_of_holonomicComplexes
    ((holonomicComplexes X).inverseImage (Prod.sectR _ _ ⋙ derivedTensorProduct X))
    (fun N hN => ?_) hB
  have hS : ∀ {P : SheafOfModules.{u} (differentialOperatorSheaf X)}, IsHolonomicDModule P →
      IsHolonomicDModule (((single _ (ComplexShape.up ℤ) 0).obj P).X 0) := fun {P} =>
    (IsHolonomicDModule (X := X)).prop_of_iso (singleObjXSelf (ComplexShape.up ℤ) 0 P).symm
  exact holonomicComplexes_of_isHolonomicDModule
    (K := (single _ (ComplexShape.up ℤ) 0).obj M) (L := (single _ (ComplexShape.up ℤ) 0).obj N)
    (fun p hp => isZero_single_obj_X (ComplexShape.up ℤ) 0 M p hp)
    (fun p hp => isZero_single_obj_X (ComplexShape.up ℤ) 0 N p hp)
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M)
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N) (hS hM) (hS hN)

end SatakeTheory.SixOperations
