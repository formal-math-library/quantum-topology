import Canon.Lemmas.MainEquivalence.Contraction.Proofs.DirectImage
import Canon.Lemmas.MainEquivalence.TwoCharts.Proofs.AffineDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.FlatCrystals

/-!
# The free crystal on a smooth affine scheme

The differential operators of a smooth algebra are flat over the functions, so the values of the
free crystal at field points have no homology in positive degrees. Its pullbacks to affine schemes
of finite type are then bounded at smooth charts by the dimension.

Maps from the translates of the free crystal are the cohomology of a crystal.

## Main results

* `SatakeTheory.MainEquivalence.fieldBound_freeCrystal`
* `SatakeTheory.MainEquivalence.hasChartBound_freeCrystal_pullback`
* `SatakeTheory.MainEquivalence.isZero_homology_of_freeCrystal`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet AlgebraicGeometry DerivedCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.SmoothCrystals (openSections fromKFlat openOperatorsEquiv smooth_functions)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

attribute [local instance] DerivedGeometry.sectionsAlgebra smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- On an affine scheme of finite type crystals bounded at field points are bounded at smooth
charts. -/
theorem hasChartBound_of_fieldBound [IsAlgClosed k] {B : CommAlgCat.{u} k} [Algebra.FiniteType k B]
    {r : ℕ} (hr : ringKrullDim B ≤ r)
    {F : (QCoh (schemePrestack (specOver B)).deRham : SSet.{u + 1}) _⦋0⦌} {m : ℤ}
    (hF : fieldBound (schemePrestack (specOver B)).deRham m (hoObj F)) :
    HasChartBound (schemePrestack (specOver B)) (r + m) F := by
  intro d z hz n hn
  refine valueVanishes_of_models F (r + m) (fun a _ _ hfin e he R hR y hy φ hφ n hn =>
    (fieldBound_hoObj_iff F).1 hF R y hy hR n ?_) hz hn
  obtain ⟨A, x⟩ := a
  let P := schemePrestack (specOver B)
  let a : P.obj := ⟨A, x⟩
  let S := algSpec.fullyFaithful (R := CommRingCat.of k)
  let x' : specOver A ⟶ specOver B := x
  let f := (S.preimage x').unop.hom
  have : Algebra.FiniteType k A := ‹_›
  have h : ringKrullDim A ≤ ringKrullDim B := ringKrullDim_le_of_finite_rationalFibres f fun g => by
    let b : P.obj := ((Scheme.schemePoints (CommRingCat.of k)).obj (specOver B)).elementsMk
      (CommAlgCat.of k k) ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g).op)
    let φ (v : {v : A →ₐ[k] k // v.comp f = g}) : a ⟶ b :=
      CategoryOfElements.homMk _ _ (CommAlgCat.ofHom v.1) (by
        change (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom v.1).op ≫ x' = _
        rw [← S.map_preimage x', ← Functor.map_comp]
        exact congrArg (fun w => (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom w).op) v.2)
    have := hfin b ⟨Iso.refl _⟩
    exact Finite.of_injective (β := {f : P.p.obj a ⟶ P.p.obj b // ∃ φ : a ⟶ b, P.p.map φ = f})
      (fun v => ⟨CommAlgCat.ofHom v.1, φ v, rfl⟩)
      fun v w h => Subtype.ext (congrArg (fun w => w.1.hom) h)
  have : (e : WithBot ℕ∞) ≤ r := he ▸ h.trans hr
  have : e ≤ r := by exact_mod_cast this
  lia

/-- **The sections of the sheaf of differential operators** over an affine open are free. -/
theorem nonempty_openSections_operatorModule_iso {X : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] {W : X.left.Opens} (hW : IsAffineOpen W) :
    Nonempty ((openSections hW).obj (operatorModule X) ≅ ModuleCat.of
      (differentialOperators k Γ(X.left, W)) (differentialOperators k Γ(X.left, W))) := by
  let S := (differentialOperatorSheaf X).obj.obj (op W)
  let e : differentialOperators k Γ(X.left, W) ≃+* S := (openOperatorsEquiv hW).symm.toRingEquiv
  have i := ModuleCat.restrictScalarsIsoOfEquiv (R := differentialOperators k Γ(X.left, W))
    (S := S) e
  refine ⟨?_ ≪≫ i⟩
  exact Iso.refl _

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The free module of rank one over isomorphic smooth algebras. -/
theorem nonempty_derivedPullback_freeObject_iso_of_bijective {A B : Type u} [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B] [Algebra.Smooth k B]
    {f : A →ₐ[k] B} (hf : Function.Bijective f) {d : ℕ} (c : CoordinateSystem k A (Fin d)) :
    Nonempty ((derivedPullback f).obj (freeObject (differentialOperators k A)) ≅
      freeObject (differentialOperators k B)) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : Algebra.FormallyEtale A B := .of_equiv (AlgEquiv.ofBijective (Algebra.ofId A B) hf)
  obtain ⟨i⟩ := nonempty_derivedPullback_freeObject_iso k A B
  exact ⟨i ≪≫ (c.etaleUnitIso (c.ofFormallyEtale B) fun _ => rfl).symm⟩

variable [IsAlgClosed k]

/-- The free crystal over the functions on a smooth affine scheme is bounded at field points. -/
theorem fieldBound_freeCrystal_sections {X : (smoothSeparatedFiniteType k).FullSubcategory}
    (hX : IsAffineOpen (⊤ : X.obj.left.Opens)) {d : ℕ}
    (c : CoordinateSystem k Γ(X.obj.left, ⊤) (Fin d)) :
    haveI := smooth_functions (k := k) hX
    fieldBound (schemePrestack (specOver (CommAlgCat.of k Γ(X.obj.left, ⊤)))).deRham 0
      (freeCrystal k Γ(X.obj.left, ⊤)) := by
  let (X : (smoothSeparatedFiniteType k).FullSubcategory) :=
    HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨E, hE, -, hT, -, -, -, hE'⟩ := exists_monoidal_isCrystalComparison k
  have := smooth_functions (k := k) hX
  obtain ⟨i⟩ := hE'.nonempty_openSections_iso hX (moduleCrystal k _)
    (isCrystalFunctor_moduleCrystal k _ c)
  obtain ⟨j⟩ := nonempty_openSections_operatorModule_iso hX
  let M : (flatDModules X.obj).FullSubcategory := ⟨_, flatDModules_operatorModule X.obj⟩
  let K := (flatSingle X.obj).obj M
  let K₀ := (fromKFlat X.obj).obj K
  let S := openSections hX
  let e : K₀ ≅ (CochainComplex.singleFunctor _ 0).obj (operatorModule X.obj) :=
    (flatSingleIso X.obj).app M
  let D := differentialOperators k Γ(X.obj.left, ⊤)
  let b : (S.mapHomologicalComplex _).obj K₀ ≅
      (CochainComplex.singleFunctor _ 0).obj (ModuleCat.of D D) :=
    (S.mapHomologicalComplex _).mapIso e ≪≫
      (HomologicalComplex.singleMapHomologicalComplex S (ComplexShape.up ℤ) 0).app _ ≪≫
      (CochainComplex.singleFunctor _ 0).mapIso j
  let a : (complexCrystal k Γ(X.obj.left, ⊤)).obj (Q.obj ((S.mapHomologicalComplex _).obj K₀)) ≅
      freeCrystal k Γ(X.obj.left, ⊤) :=
    (complexCrystal k _).mapIso (Q.mapIso b ≪≫ (singleFunctorIsoCompQ _ 0).symm.app _)
  have h : fieldBound (schemePrestack X.obj).deRham 0 ((E X).obj (Q.obj K₀)) :=
    (fieldBound _ 0).prop_of_iso ((E X).mapIso
      ((singleFunctorIsoCompQ (DModule X.obj) 0).app (operatorModule X.obj) ≪≫ Q.mapIso e.symm))
      (fieldBound_flatCrystal hE hT (flatDModules_operatorModule X.obj))
  exact (fieldBound _ 0).prop_of_iso (i.app K ≪≫ a) (fieldBound_sheafPullback _ h)

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- **The free crystal** on a smooth affine scheme with coordinates is bounded at field points. -/
theorem fieldBound_freeCrystal {d : ℕ} (c : CoordinateSystem k R (Fin d)) :
    fieldBound (schemePrestack (specOver (CommAlgCat.of k R))).deRham 0 (freeCrystal k R) := by
  let X : (smoothSeparatedFiniteType k).FullSubcategory := ⟨_, smoothSeparatedFiniteType_spec R⟩
  have : IsAffine X.obj.left := inferInstanceAs (IsAffine (Spec _))
  have hX : IsAffineOpen (⊤ : X.obj.left.Opens) := isAffineOpen_top _
  have := smooth_of_fullSubcategory X
  have := smooth_functions (k := k) hX
  obtain ⟨c'⟩ := nonempty_coordinateSystem_spec (B := CommAlgCat.of k R) c
  let f : Γ(X.obj.left, ⊤) →ₐ[k] R := (functionsOnSpec k (CommAlgCat.of k R)).symm.toAlgHom
  obtain ⟨v⟩ := nonempty_derivedPullback_freeObject_iso_of_bijective (f := f)
    (functionsOnSpec k (CommAlgCat.of k R)).symm.bijective c'
  exact (fieldBound _ 0).prop_of_iso (((complexCrystal k R).mapIso v.symm ≪≫
    (derivedPullbackCompModuleCrystal f).app _).symm)
    (fieldBound_sheafPullback _ (fieldBound_freeCrystal_sections (X := X) hX c'))

/-- **Pullbacks of translates of the free crystal** to an affine scheme of finite type are bounded
at its smooth charts by its dimension. -/
theorem hasChartBound_freeCrystal_pullback {C : Type u} [CommRing C] [Algebra k C]
    [Algebra.FiniteType k C] {d : ℕ} (c : CoordinateSystem k R (Fin d)) {r : ℕ}
    (hr : ringKrullDim C ≤ r) (f : R →ₐ[k] C) {j : ℤ} {F : AffineCrystals k R}
    (i : (freeCrystal k R)⟦j⟧ ≅ F) :
    HasChartBound (schemePrestack (specOver (CommAlgCat.of k C))) (r + j)
      ((algHomPullback (deRhamSpec k) f).obj F).as.as := by
  let P := schemePrestack (specOver (CommAlgCat.of k R))
  have h : fieldBound P.deRham j F := by
    let := InfinityCat.suspensionHasShift (isStableCategory_qcoh P.deRham)
    have h := (fieldBound_shift_iff (InfinityCat.suspensionShiftIso
      (isStableCategory_qcoh P.deRham)) j).2 (fieldBound_freeCrystal c)
    rw [zero_add] at h
    exact (fieldBound _ j).prop_of_iso i h
  exact hasChartBound_of_fieldBound hr (fieldBound_sheafPullback _ h)

omit [IsAlgClosed k] in
/-- **A crystal without maps from a translate of the free crystal** has no cohomology in this
degree. -/
theorem isZero_homology_of_freeCrystal {M : AffineCrystals k R} {j : ℤ}
    (h : Subsingleton ((freeCrystal k R)⟦-j⟧ ⟶ M)) :
    IsZero ((homologyFunctor _ j).obj ((complexCrystal k R).inv.obj M)) := by
  let E := complexCrystal k R
  obtain ⟨i⟩ := nonempty_moduleCrystal_shift_iso k R (freeObject (differentialOperators k R)) (-j)
  let i' : (freeCrystal k R)⟦-j⟧ ≅ E.obj ((freeObject (differentialOperators k R))⟦-j⟧) := i.symm
  exact isZero_homology_of_free_shift j fun _ => E.map_injective ((cancel_epi i'.hom).1
    ((cancel_mono (E.asEquivalence.counitIso.hom.app M)).1 (h.elim _ _)))

end SatakeTheory.MainEquivalence

end
