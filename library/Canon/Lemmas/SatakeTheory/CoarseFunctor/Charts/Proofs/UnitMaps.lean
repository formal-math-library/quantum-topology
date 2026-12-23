import Canon.Lemmas.Algebra.Homology.DerivedCategory.PresentedAdjoint
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.UnitCrystal

/-!
# Maps from the unit on the chart of a point with values in the ground field

A point of a prestack with values in the ground field has a chart on which crystals are complexes
of vector spaces.  The unit is the ground field, so the cohomology of the fibre of a crystal
consists of the maps from the translates of the unit.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isEquivalence_derivedPullback`: inverse images along isomorphisms.
* `SatakeTheory.CoarseFunctor.Joint.exists_unit_map`: elements of the cohomology are maps.
-/

noncomputable section

universe u

open CategoryTheory DerivedCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement Opposite
open DerivedGeometry.Prestack (isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)
open SmoothCrystals (functionsModule)

/-- Elements of the cohomology of a complex of modules are maps from translates of the free module,
seen from maps of complexes. -/
private theorem exists_shift_freeObject_hom {R : Type u} [Ring R]
    [HasDerivedCategory.{u} (ModuleCat.{u} R)] {K : DerivedCategory (ModuleCat.{u} R)} {q : ℤ}
    (ε : (homologyFunctor (ModuleCat.{u} R) q).obj K) :
    ∃ y : (freeObject R)⟦-q⟧ ⟶ K, ∀ {K' : DerivedCategory (ModuleCat.{u} R)} (f : K ⟶ K'),
      y ≫ f = 0 → (homologyFunctor (ModuleCat.{u} R) q).map f ε = 0 := by
  let adj : shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (-q) ⊣ shiftFunctor _ q :=
    (shiftEquiv _ q).symm.toAdjunction
  let x := (homologyClass K q).symm ε
  refine ⟨(adj.homEquiv _ _).symm x, fun {K'} f h => ?_⟩
  have hx : x ≫ f⟦q⟧' = 0 := by
    have := adj.homEquiv_naturality_right ((adj.homEquiv _ _).symm x) f
    rw [h, Equiv.apply_symm_apply] at this
    rw [← this, adj.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  have := homologyClass_comp f x
  rw [hx, map_zero, AddEquiv.apply_symm_apply] at this
  exact this.symm

/-- Maps to the values of a full functor, seen from maps in the source. -/
private theorem exists_hom_of_full {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Limits.HasZeroMorphisms B] [Limits.HasZeroMorphisms C] {T : A ⥤ C} {t : A ⥤ B} {Q : B ⥤ C}
    [Q.Full] [Q.PreservesZeroMorphisms] (i : T ≅ t ⋙ Q) {U : B} {P : C} (w : Q.obj U ≅ P) {F : A}
    (y : P ⟶ T.obj F) :
    ∃ u : U ⟶ t.obj F, ∀ {G : A} (φ : F ⟶ G), u ≫ t.map φ = 0 → y ≫ T.map φ = 0 := by
  refine ⟨Q.preimage (w.hom ≫ y ≫ i.hom.app F), fun {G} φ h => ?_⟩
  rw [← cancel_mono (i.hom.app G), ← cancel_epi w.hom, Category.assoc, i.hom.naturality φ]
  have := congrArg Q.map h
  rw [Q.map_comp, Q.map_preimage, Q.map_zero] at this
  simpa using this

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Derived inverse image along an isomorphism** is an equivalence. -/
theorem isEquivalence_derivedPullback {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    [CommRing B] [Algebra k B] [Algebra.Smooth k B] (e : A ≃ₐ[k] B) :
    (derivedPullback (e : A →ₐ[k] B)).IsEquivalence := by
  have h₁ : AlgHom.id k A = (e.symm : B →ₐ[k] A).comp (e : A →ₐ[k] B) :=
    AlgHom.ext fun x => (e.symm_apply_apply x).symm
  have h₂ : AlgHom.id k B = (e : A →ₐ[k] B).comp (e.symm : B →ₐ[k] A) :=
    AlgHom.ext fun x => (e.apply_symm_apply x).symm
  obtain ⟨i⟩ := IsInverseImageAlong.nonempty_comp_iso h₁ (isInverseImageAlong_derivedPullback _)
    (isInverseImageAlong_derivedPullback _) (isInverseImageAlong_derivedPullback _)
  obtain ⟨i'⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k A)).nonempty_id_iso
  obtain ⟨j⟩ := IsInverseImageAlong.nonempty_comp_iso h₂ (isInverseImageAlong_derivedPullback _)
    (isInverseImageAlong_derivedPullback _) (isInverseImageAlong_derivedPullback _)
  obtain ⟨j'⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k B)).nonempty_id_iso
  exact (CategoryTheory.Equivalence.mk _ _ (i ≪≫ i').symm (j ≪≫ j')).isEquivalence_functor

variable [CharZero k]

section

attribute [local instance] functionsModule

/-- The crystal of the free module on the point is the unit. -/
theorem nonempty_crystal_freeObject_iso :
    Nonempty ((crystal k k).obj (freeObject (differentialOperators k k)) ≅
      unitObject ((deRhamSpec k).obj (op (CommAlgCat.of k k)))) := by
  have h : Function.Bijective (LinearMap.toSpanSingleton (differentialOperators k k) k 1) :=
    ⟨fun P Q h => Subtype.ext (LinearMap.ext_ring h), fun c => ⟨mulOperator (k := k) c, mul_one c⟩⟩
  obtain ⟨i⟩ := Transforms.nonempty_specCrystal_functions_iso
    (CoordinateSystem.ofMvPolynomial (MvPolynomial.isEmptyAlgEquiv k (Fin 0)))
  exact ⟨(crystal k k).mapIso ((singleFunctor _ 0).mapIso
    (LinearEquiv.ofBijective _ h).toModuleIso) ≪≫ i⟩

end

variable {X : ClassicalPrestack k} {b : X.obj} [Algebra.Smooth k (X.p.obj b)]

section

variable (e : X.p.obj b →ₐ[k] k)

/-- **The complexes of the translates of the unit** at a point are translates of the free module. -/
theorem nonempty_derivedPullback_unit_iso (j : ℤ) :
    Nonempty ((derivedPullback e).obj
      ((chartOperators b).obj ((unitObject _ : ChartCrystal b)⟦j⟧)) ≅
        (freeObject (differentialOperators k k))⟦j⟧) := by
  let u' := unitObject (schemeDeRham (pointSpec b))
  have hu : (ofScheme b).obj u' = unitObject _ := hoPull_obj_unitObject _
  obtain ⟨_, _⟩ : ∃ _ : (ofScheme b).CommShift ℤ, (ofScheme b).IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨s⟩ := nonempty_toComplex_shift_iso b u' j
  obtain ⟨f⟩ := nonempty_crystal_freeObject_iso (k := k)
  let i₁ : (unitObject _ : ChartCrystal b)⟦j⟧ ≅ (ofScheme b).obj (u'⟦j⟧) :=
    eqToIso (congrArg (fun z => z⟦j⟧) hu.symm) ≪≫ (((ofScheme b).commShiftIso j).app u').symm
  let i₂ : (chartOperators b).obj ((unitObject _ : ChartCrystal b)⟦j⟧) ≅
      ((toComplex b).obj u')⟦j⟧ := (chartOperators b).mapIso i₁ ≪≫
    (toComplex b).mapIso ((ofScheme b).asEquivalence.unitIso.app _).symm ≪≫ s
  let i₃ : (derivedPullback e).obj ((toComplex b).obj u') ≅ freeObject _ :=
    (crystal k k).preimageIso ((derivedPullbackCompCrystal e).app _ ≪≫
      (algHomPullback (deRhamSpec k) e).mapIso
        ((crystal k (X.p.obj b)).asEquivalence.counitIso.app u') ≪≫
      eqToIso (hoPull_obj_unitObject _) ≪≫ f.symm)
  exact ⟨(derivedPullback e).mapIso i₂ ≪≫ ((derivedPullback e).commShiftIso j).app _ ≪≫
    (shiftFunctor _ j).mapIso i₃⟩

/-- The complex of a crystal at a point with values in the ground field. -/
theorem nonempty_chartComplex_point_iso {a : X.obj} [Algebra.Smooth k (X.p.obj a)] (z : a ⟶ b)
    {z₀ : X.p.obj a →ₐ[k] k} (hz : z₀ = e.comp (X.p.map z).hom) :
    Nonempty (chartComplex a ⋙ derivedPullback z₀ ≅
      toChart b ⋙ chartOperators b ⋙ derivedPullback e) := by
  obtain ⟨i₁⟩ := nonempty_chartComplex_iso z
  obtain ⟨i₂⟩ := nonempty_chartOperators_iso b
  obtain ⟨i₃⟩ := (isInverseImageAlong_derivedPullback (X.p.map z).hom).nonempty_comp_iso hz
    (isInverseImageAlong_derivedPullback e) (isInverseImageAlong_derivedPullback z₀)
  exact ⟨Functor.isoWhiskerLeft _ i₃.symm ≪≫ Functor.isoWhiskerRight (i₁ ≪≫ i₂.symm) _⟩

end

/-- **Elements of the cohomology of the fibre** of a crystal at a point are maps from translates of
the unit, seen from maps of crystals. -/
theorem exists_unit_map {a : X.obj} [Algebra.Smooth k (X.p.obj a)] (z : a ⟶ b)
    (e : X.p.obj b ≃ₐ[k] k) {z₀ : X.p.obj a →ₐ[k] k}
    (hz : z₀ = (e : X.p.obj b →ₐ[k] k).comp (X.p.map z).hom)
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} {q : ℤ}
    (ε : (homologyFunctor (ModuleCat.{u} (differentialOperators k k)) q).obj
      ((derivedPullback z₀).obj ((chartComplex a).obj F))) :
    ∃ u : (unitObject _ : ChartCrystal b)⟦-q⟧ ⟶ (toChart b).obj F,
      ∀ {G : StableHomotopy (isStableCategory_qcoh X.deRham)} (φ : F ⟶ G),
        u ≫ (toChart b).map φ = 0 →
          (homologyFunctor (ModuleCat.{u} (differentialOperators k k)) q).map
            ((derivedPullback z₀).map ((chartComplex a).map φ)) ε = 0 := by
  have := isEquivalence_derivedPullback e
  obtain ⟨i⟩ := nonempty_chartComplex_point_iso (e : X.p.obj b →ₐ[k] k) z hz
  obtain ⟨w⟩ := nonempty_derivedPullback_unit_iso (b := b) (e : X.p.obj b →ₐ[k] k) (-q)
  obtain ⟨y, hy⟩ := exists_shift_freeObject_hom ε
  have : (chartOperators b ⋙ derivedPullback (e : X.p.obj b →ₐ[k] k)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  obtain ⟨u, hu⟩ := exists_hom_of_full i w y
  exact ⟨u, fun φ h => hy _ (hu φ h)⟩

end SatakeTheory.CoarseFunctor.Joint

end
