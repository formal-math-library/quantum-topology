import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.InfinityCat.DerivedCategory
import Canon.Lemmas.ClassicalLanglands.Exponential.Action
import Canon.Lemmas.FurtherTheory.DeRhamLine.PlainComplexes
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.SatakeTheory.ForgetfulFunctor.SemifreeComplex
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Objects that a localisation identifies

Objects with equivalent images in a localisation have isomorphic images under every functor that
inverts the same maps.  Over the polynomials the complex of the free module of rank one is that of
the structure sheaf of affine space.

## Main results

* `SatakeTheory.nonempty_iso_of_isLocalization`
* `SatakeTheory.exists_quasiIso_unit`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry
  CobordismGeneral.Localisation

namespace SatakeTheory

section Localisation

variable {A C : Type (u + 1)} [Category.{u} A] [Category.{u} C]

/-- Equivalent vertices of the nerve of a category are isomorphic objects. -/
theorem nonempty_iso_of_vertexIso {x y : C}
    (h : (nerve C).VertexIso (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y)) :
    Nonempty (x ≅ y) := by
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := nerve C) i.hom
  have := (isInvertibleEdge_iff_isIso_homEquiv e).1
    ((isInvertibleEdge_iff_edge e).2 ((isInvertibleEdge_iff_isIso_homMk e).2 (he ▸ i.isIso_hom)))
  exact ⟨@asIso _ _ _ _ (nerve.homEquiv e) this⟩

/-- **Objects with equivalent images in a localisation have isomorphic images under every functor
that inverts the maps.** -/
theorem nonempty_iso_of_isLocalization {W : MorphismProperty A} {L : SSet.{u + 1}} {T : nerve A ⟶ L}
    (hT : InfinityCat.IsLocalization T {e | W (show ComposableArrows A 1 from e).hom}) {x y : A}
    (h : L.VertexIso (T.app (op ⦋0⦌) (ComposableArrows.mk₀ x))
      (T.app (op ⦋0⦌) (ComposableArrows.mk₀ y)))
    {H : A ⥤ C} (hH : ∀ ⦃x y : A⦄ (f : x ⟶ y), W f → IsIso (H.map f)) :
    Nonempty (H.obj x ≅ H.obj y) := by
  have := hT.1
  obtain ⟨G, hG⟩ := exists_extension (isLocalizationAt_mem_of_isLocalization hT) inferInstance
    (nerveMap H) fun e he => by
      obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      have := hH f he
      exact (nerveMap_app_mk₁ H f).symm ▸ isInvertibleEdge_nerve_mk₁ (H.map f)
  have hv := fun z : A => nonempty_hoIso_app_of_diagramVertex hG (ComposableArrows.mk₀ z)
  simp only [nerveMap_app_mk₀] at hv
  obtain ⟨i⟩ := nonempty_hoIso_map G h
  exact nonempty_iso_of_vertexIso ⟨(hv x).some.symm ≪≫ i ≪≫ (hv y).some⟩

/-- Maps that agree on a category up to natural equivalence have equivalent values on objects. -/
theorem vertexIso_of_areNaturallyEquivalent {D L : SSet.{u + 1}} {p : nerve A ⟶ D} {F : D ⟶ L}
    {Φ : A ⥤ C} {T : nerve C ⟶ L} (h : AreNaturallyEquivalent (p ≫ F) (nerveMap Φ ≫ T)) (x : A) :
    L.VertexIso (F.app (op ⦋0⦌) (p.app (op ⦋0⦌) (ComposableArrows.mk₀ x)))
      (T.app (op ⦋0⦌) (ComposableArrows.mk₀ (Φ.obj x))) := by
  obtain ⟨e, he⟩ := h.exists_edge (ComposableArrows.mk₀ x)
  have e' : (nerveMap Φ ≫ T).app (op ⦋0⦌) (ComposableArrows.mk₀ x) =
      T.app (op ⦋0⦌) (ComposableArrows.mk₀ (Φ.obj x)) :=
    congrArg (T.app (op ⦋0⦌)) (nerveMap_app_mk₀ _ _)
  exact e' ▸ nonempty_hoIso_of_edge e he

/-- The value of a functor on the derived infinity-category at a fibrant complex. -/
abbrev derivedValueAt {A : Type (u + 1)} [Category.{u} A] [Abelian A] {L : SSet.{u + 1}}
    (F : derivedInfinityCategory A ⟶ L) (M : (IsFibrantComplex A).FullSubcategory) : L _⦋0⦌ :=
  F.app (op ⦋0⦌) ((derivedOfFibrant A).app (op ⦋0⦌) (ComposableArrows.mk₀ M))

end Localisation

section Fibres

variable {C D S : SSet.{u}} {q : D ⟶ S} {s : S _⦋0⦌} {F : C ⟶ (fibre q s : SSet.{u})} {G : C ⟶ D}

/-- A map into a fibre and one that is naturally equivalent to it over the base have equivalent
values in the fibre. -/
theorem vertexIso_of_areNaturallyEquivalentOver
    (h : AreNaturallyEquivalentOver q (F ≫ (fibre q s).ι) G) {c : C _⦋0⦌}
    {y : (fibre q s : SSet.{u}) _⦋0⦌} (hy : G.app _ c = y.1) :
    (fibre q s : SSet.{u}).VertexIso (F.app _ c) y := by
  have := h.innerFibration
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  have hbase : q.app _ (MapEdge.component H h₀ h₁ c).edge = S.σ 0 s := by
    refine (app_component_eq hq c).trans (congrArg (S.σ 0) ?_)
    rw [Category.assoc, fibre_ι_comp, comp_const, const_app_zero]
  obtain ⟨e, he, he'⟩ := exists_invertible_fibre_edge (hH c) hbase
  have hx : (fibre q s : SSet.{u}).δ 1 e = F.app _ c := Subtype.ext
    ((congrArg (D.δ 1) he).trans (MapEdge.component H h₀ h₁ c).src_eq)
  have hy' : (fibre q s : SSet.{u}).δ 0 e = y := Subtype.ext
    ((congrArg (D.δ 0) he).trans ((MapEdge.component H h₀ h₁ c).tgt_eq.trans hy))
  have i := nonempty_hoIso_of_edge _ he'
  rwa [hx, hy'] at i

end Fibres

section Unit

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

attribute [local instance] degreeZeroModule

/-- The free module of rank one over an algebra in degree zero. -/
abbrev unitModule : SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj :=
  SemifreeModule.unit (CommDGAlgCat.ofAlgebra k A).obj

variable {k A} in
/-- It has no elements outside degree zero. -/
theorem part_unitModule_eq_zero {n : ℤ} (hn : n ≠ 0) (x : part (unitModule k A).toDGModule n) :
    x = 0 :=
  Subtype.ext (Finsupp.ext fun i => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg
    (show n - 0 ≠ 0 by rwa [sub_zero]) (x.2 i))

/-- The coefficient of the generator. -/
def unitCoefficient : ((semifreeComplex k A).obj (unitModule k A)).X 0 ⟶ ModuleCat.of A A :=
  ModuleCat.ofHom (X := part (unitModule k A).toDGModule 0)
    { toFun := fun x => (show PUnit.{u + 1} →₀ A from x.1) PUnit.unit
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- It is an isomorphism. -/
theorem isIso_unitCoefficient : IsIso (unitCoefficient k A) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨fun _ _ h => Subtype.ext (Finsupp.ext fun _ => h), fun a =>
      ⟨(⟨Finsupp.single PUnit.unit a, fun _ =>
        CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) (A := A) a⟩ :
        part (unitModule k A).toDGModule 0), Finsupp.single_eq_same⟩⟩

/-- Its complex, mapped to the algebra in degree zero. -/
def unitToSingle : (semifreeComplex k A).obj (unitModule k A) ⟶
    (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.down ℤ) 0).obj (ModuleCat.of A A) :=
  HomologicalComplex.mkHomToSingle (unitCoefficient k A) fun i hi =>
    ModuleCat.hom_ext (LinearMap.ext fun x => by
      obtain rfl : x = 0 := part_unitModule_eq_zero (n := i) (by rintro rfl; simp at hi) x
      exact (map_zero _).trans (map_zero _).symm)

/-- It is an isomorphism. -/
theorem isIso_unitToSingle : IsIso (unitToSingle k A) := by
  have : ∀ n, IsIso ((unitToSingle k A).f n) := fun n => by
    by_cases hn : n = 0
    · subst hn
      have := isIso_unitCoefficient k A
      rw [unitToSingle, HomologicalComplex.mkHomToSingle_f]
      infer_instance
    · have h : Limits.IsZero (((semifreeComplex k A).obj (unitModule k A)).X n) :=
        @ModuleCat.isZero_of_subsingleton _ _ _
          ⟨fun x y => (part_unitModule_eq_zero hn x).trans (part_unitModule_eq_zero hn y).symm⟩
      exact Limits.isIso_of_isTerminal h.isTerminal
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).isTerminal _
  exact HomologicalComplex.Hom.isIso_of_components (unitToSingle k A)

/-- Its homology in degree zero is the algebra. -/
theorem nonempty_homology_unit_iso :
    Nonempty (((semifreeComplex k A).obj (unitModule k A)).homology 0 ≅ ModuleCat.of A A) := by
  have := isIso_unitToSingle k A
  exact ⟨asIso (HomologicalComplex.homologyMap (unitToSingle k A) 0) ≪≫
    (HomologicalComplex.homologyFunctorSingleIso _ _ 0).app _⟩

end Unit

section Restriction

open FurtherTheory.DeRhamLine

/-- A module has a fibrant resolution. -/
theorem exists_fibrant_resolution {C : Type u} [Ring C] (V : ModuleCat.{u} C) :
    ∃ (M : (IsFibrantComplex (ModuleCat.{u} C)).FullSubcategory)
      (j : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj V ⟶ M.obj), QuasiIso j := by
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{u} (ModuleCat.{u} C)
  exact ⟨R.obj _, η.app _, (hη _).2⟩

variable {B C : Type u} [Ring B] [Ring C] (φ : B →+* C) {V : ModuleCat.{u} C}
  {M : ChainComplex (ModuleCat.{u} C) ℤ}
  (j : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj V ⟶ M)

/-- A resolution of a module, with scalars restricted. -/
def restrictedResolution :
    (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
        ((ModuleCat.restrictScalars.{u} φ).obj V) ⟶
      ((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.down ℤ)).obj M :=
  (HomologicalComplex.singleMapHomologicalComplex _ _ 0).inv.app V ≫
    ((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.down ℤ)).map j

/-- It is one of the restricted module. -/
theorem quasiIso_restrictedResolution [QuasiIso j] : QuasiIso (restrictedResolution φ j) := by
  have := quasiIso_restrictScalars_map φ j
  exact quasiIso_comp _ _

/-- So the homology in degree zero is the restricted module. -/
theorem nonempty_homology_restrict_iso [QuasiIso j] :
    Nonempty ((((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex
      (ComplexShape.down ℤ)).obj M).homology 0 ≅ (ModuleCat.restrictScalars.{u} φ).obj V) := by
  have := quasiIso_restrictedResolution φ j
  exact ⟨(asIso (HomologicalComplex.homologyMap (restrictedResolution φ j) 0)).symm ≪≫
    (HomologicalComplex.homologyFunctorSingleIso _ _ 0).app _⟩

variable (M) in
/-- Restriction of scalars commutes with homology. -/
theorem nonempty_homology_restrictScalars (i : ℤ) :
    Nonempty ((((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex
      (ComplexShape.down ℤ)).obj M).homology i ≅
        (ModuleCat.restrictScalars.{u} φ).obj (M.homology i)) := by
  let G := ModuleCat.restrictScalars.{u} φ
  have hexact : (∀ T : ShortComplex (ModuleCat.{u} C), T.Exact → (T.map G).Exact) ↔
      (Limits.PreservesFiniteLimits G ∧ Limits.PreservesFiniteColimits G) :=
    (Functor.exact_tfae _).out 1 3
  obtain ⟨_, _⟩ := hexact.1 fun T hT => by
    rw [ShortComplex.moduleCat_exact_iff] at hT ⊢
    exact hT
  exact ⟨(M.sc i).mapHomologyIso G⟩

end Restriction

section Modules

variable {k : Type u} [CommRing k] {n : ℕ}
  {T : nerve (ChainComplex (ModuleCat.{u} (MvPolynomial (Fin n) k)) ℤ) ⟶
    moduleCategory (polynomialDGAlgebra k n)}
  (h : AreNaturallyEquivalentOver (modProj _)
    (nerveMap (semifreeComplex k _) ≫ T ≫ (InfinityCat.underlying (modProj _)).ι)
    (nerveMap (semifreeSingle _) ≫ constantForms (polynomialDGAlgebra k n)))

include h

/-- A functor that takes the complexes of semifree modules to the modules does so on objects. -/
theorem vertexIso_moduleObject (N : SemifreeModuleCat (polynomialDGAlgebra k n).1.obj) :
    (moduleCategory (polynomialDGAlgebra k n)).VertexIso
      (T.app (op ⦋0⦌) (ComposableArrows.mk₀ ((semifreeComplex k _).obj N))) (moduleObject _ N) := by
  have h' := vertexIso_of_areNaturallyEquivalentOver
    (F := nerveMap (semifreeComplex k (MvPolynomial (Fin n) k)) ≫ T) h
    (c := ComposableArrows.mk₀ N) (y := moduleObject _ N) (Subtype.ext
      (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl)))
  have e : (nerveMap (semifreeComplex k (MvPolynomial (Fin n) k)) ≫ T).app (op ⦋0⦌)
      (ComposableArrows.mk₀ N) =
        T.app (op ⦋0⦌) (ComposableArrows.mk₀ ((semifreeComplex k _).obj N)) :=
    congrArg (T.app (op ⦋0⦌)) (nerveMap_app_mk₀ _ _)
  exact e ▸ h'

/-- **If a localisation does so, a functor that inverts the maps has the same value on a complex and
on the module to which it goes.** -/
theorem nonempty_iso_of_vertexIso_moduleObject
    {W : MorphismProperty (ChainComplex (ModuleCat.{u} (MvPolynomial (Fin n) k)) ℤ)}
    (hT : InfinityCat.IsLocalization T {e | W (show ComposableArrows _ 1 from e).hom})
    {M : ChainComplex (ModuleCat.{u} (MvPolynomial (Fin n) k)) ℤ}
    {N : SemifreeModuleCat (polynomialDGAlgebra k n).1.obj}
    (hM : (moduleCategory (polynomialDGAlgebra k n)).VertexIso (moduleObject _ N)
      (T.app (op ⦋0⦌) (ComposableArrows.mk₀ M)))
    {C : Type (u + 1)} [Category.{u} C]
    {H : ChainComplex (ModuleCat.{u} (MvPolynomial (Fin n) k)) ℤ ⥤ C}
    (hH : ∀ ⦃X Y⦄ (f : X ⟶ Y), W f → IsIso (H.map f)) :
    Nonempty (H.obj ((semifreeComplex k _).obj N) ≅ H.obj M) := by
  obtain ⟨i⟩ := vertexIso_moduleObject h N
  obtain ⟨i'⟩ := hM
  exact nonempty_iso_of_isLocalization hT ⟨i ≪≫ i'⟩ hH

/-- If moreover the restriction of a resolution of a module goes to the free module of rank one,
then the restriction of the module is free of rank one. -/
theorem nonempty_restrict_iso {C : Type u} [Ring C] (φ : MvPolynomial (Fin n) k →+* C)
    (hT : InfinityCat.IsLocalization T {e | QuasiIso (show ComposableArrows _ 1 from e).hom})
    {V : ModuleCat.{u} C} {M : ChainComplex (ModuleCat.{u} C) ℤ}
    (j : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj V ⟶ M) [QuasiIso j]
    (hM : (moduleCategory (polynomialDGAlgebra k n)).VertexIso (unitObject _)
      (T.app (op ⦋0⦌) (ComposableArrows.mk₀
        (((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.down ℤ)).obj M)))) :
    Nonempty (ModuleCat.of _ (MvPolynomial (Fin n) k) ≅
      (ModuleCat.restrictScalars.{u} φ).obj V) := by
  obtain ⟨i⟩ := nonempty_iso_of_vertexIso_moduleObject h
    (W := HomologicalComplex.quasiIso _ (ComplexShape.down ℤ)) hT (N := unitModule k _) hM
    (H := HomologicalComplex.homologyFunctor _ _ 0) fun X Y f (hf : QuasiIso f) =>
      (inferInstance : IsIso (HomologicalComplex.homologyMap f 0))
  obtain ⟨i₁⟩ := nonempty_homology_unit_iso k (MvPolynomial (Fin n) k)
  obtain ⟨i₂⟩ := nonempty_homology_restrict_iso φ j
  exact ⟨i₁.symm ≪≫ i ≪≫ i₂⟩

end Modules

section Connections

open AffineDModule

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The module of a connection is the one underlying its D-module. -/
def connectionIso {N : ModuleCat.{u} (MvPolynomial (Fin n) k)} (c : Connection N) :
    N ≅ functions c.toDModule where
  hom := ModuleCat.ofHom (Y := functions c.toDModule)
    { toFun := fun m => c.sectionOf m
      map_add' := fun _ _ => rfl
      map_smul' := fun p m => (c.ofPolynomial_smul_section p m).symm }
  inv := ModuleCat.ofHom (X := functions c.toDModule)
    { toFun := fun m => (show N from m)
      map_add' := fun _ _ => rfl
      map_smul' := fun p m => c.ofPolynomial_smul_section p (show N from m) }

/-- **Over the polynomials, a resolution of the D-module of a connection on the free module of rank
one is one of that module.** -/
theorem exists_quasiIso_unit
    (c : Connection (ModuleCat.of (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)))
    {M : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin n))) ℤ}
    (j : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj c.toDModule ⟶ M) [QuasiIso j] :
    ∃ f : (semifreeComplex k _).obj (unitModule k (MvPolynomial (Fin n) k)) ⟶
      ((ModuleCat.restrictScalars.{u} (WeylAlgebra.ofPolynomial (R := k) (σ := Fin n)).toRingHom
        ).mapHomologicalComplex (ComplexShape.down ℤ)).obj M, QuasiIso f := by
  have := isIso_unitToSingle k (MvPolynomial (Fin n) k)
  have := quasiIso_restrictedResolution
    (WeylAlgebra.ofPolynomial (R := k) (σ := Fin n)).toRingHom j
  exact ⟨unitToSingle k _ ≫ (HomologicalComplex.single _ _ 0).map (connectionIso c).hom ≫
    restrictedResolution _ j, inferInstance⟩

end Connections

end SatakeTheory
