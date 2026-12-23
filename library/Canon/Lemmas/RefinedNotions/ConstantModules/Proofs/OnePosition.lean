import Canon.Lemmas.Algebra.SimplicialModules.ConstantRing
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreLocalisation
import Canon.Lemmas.FurtherTheory.DerivedGeometry.SimplicialModules.MemberLocalisation
import Canon.Lemmas.RefinedNotions.ConstantModules.Constants
import Canon.Models.SatakeTheory.ModulesOfComplexes

/-!
# Complexes of modules localise to the modules over an algebra

The semifree complexes of modules over a commutative algebra `A`, taken as constant simplicial
modules, localise at the quasi-isomorphisms to the modules over `A` in the family of modules over
simplicial algebras.

## Main definitions and results

* `RefinedNotions.ConstantModules.constantSingle A`: a complex as a constant simplicial module;
* `RefinedNotions.ConstantModules.isLocalizationAt_constantSingle`: the localisation;
* `RefinedNotions.ConstantModules.exists_isLocalizationAt_semifreeSingle`: it is that of single
  complexes in the map that takes tuples of complexes to tuples of modules.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry SimplicialDifferential
  DerivedGeometry.SimplicialModuleTuple CobordismGeneral.Localisation SatakeTheory
  FurtherTheory.DeRhamLine

noncomputable section

namespace RefinedNotions.ConstantModules

variable {k : Type u} [CommRing k]

/-- A map of semifree modules, as a map of tuples with one position, on elements. -/
theorem extend_semifreeSingle_map {R : CommDGAlgCat.{u} k} {M N : SemifreeModuleCat R.obj}
    (f : M ⟶ N) {a j : Fin 1} (ha : a ∈ Koszul.fibre ((semifreeSingle R).map f).1.indexHom j)
    (x : M.toDGModule.carrier) :
    (((semifreeSingle R).map f).1.maps j).extend ha x = f.hom.toLinearMap x := by
  obtain rfl : a = j := Subsingleton.elim _ _
  exact MultilinearMap.extend_ofSemilinear (φ := 𝟙 R.obj) (M := fun _ : Fin 1 => M.toDGModule)
    (ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) a) ha f.hom.toLinearMap.toAddMonoidHom
    f.hom.map_mem (fun r u => f.hom.toLinearMap.map_smul r u) f.hom.map_d x

variable (k) in
/-- **Semifree modules localise the complexes of modules.** -/
theorem isLocalizationAt_semifreeComplex (A : Type u) [CommRing A] [Algebra k A]
    {D : SSet.{u + 1}} [Quasicategory D]
    {loc : nerve (ChainComplex (ModuleCat.{u} A) ℤ) ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} A)
      (ComplexShape.down ℤ))) loc) :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms
      (CommDGAlgCat.ofAlgebra k A).obj)) (nerveMap (semifreeComplex k A) ≫ loc) := by
  obtain ⟨L, i, hL, hi⟩ := InfinityCat.exists_isLocalizationAt
    (nerveEdges (SemifreeModuleCat.quasiIsomorphisms (CommDGAlgCat.ofAlgebra k A).obj))
  have : Quasicategory L := hL
  obtain ⟨Φ, ⟨_, _, Ψ, h₁, h₂⟩, hne⟩ := exists_isEquivalence_plainComplex hi hloc
  have hΨ : InfinityCat.IsEquivalence Ψ := ⟨‹_›, ‹_›, Φ, h₂.symm, h₁.symm⟩
  refine isLocalizationAt_of_natEquiv inferInstance ‹Quasicategory D›
    (isLocalizationAt_comp_of_isEquivalence hi hΨ) ?_
  have e₁ := natEquiv_comp_right (natEquiv_symm hne) Ψ
  have e₂ := natEquiv_comp_left (nerveMap (plainComplex k A) ≫ loc)
    (natEquiv_of_areNaturallyEquivalent h₁)
  simp only [Category.assoc, Category.comp_id] at e₁ e₂
  exact natEquiv_trans e₁ (natEquiv_trans (natEquiv_symm e₂) (natEquiv_symm
    (natEquiv_nerveMap_comp_of_app hloc.1 (semifreeToPlain k A) quasiIso_semifreeToPlain)))

variable (A : CommAlgCat.{u} k)

/-- A semifree complex of `A`-modules, as a constant simplicial tuple with one position. -/
def constantSingle : SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj ⥤
    (base k).Fiber (singleBase ((SimplicialObject.const (CommAlgCat.{u} k)).obj A)) where
  obj M := ⟨(constants A).obj ((semifreeSingle _).obj M), rfl⟩
  map f := ⟨(constants A).map ((semifreeSingle _).map f),
    IsHomLift.map (base k) ((constants A).map ((semifreeSingle _).map f))⟩
  map_id M := Subtype.ext
    ((congrArg (constants A).map ((semifreeSingle _).map_id M)).trans ((constants A).map_id _))
  map_comp f g := Subtype.ext
    ((congrArg (constants A).map ((semifreeSingle _).map_comp f g)).trans
      ((constants A).map_comp _ _))

variable {A} {M N : SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj}

variable (M) in
/-- The operators of a constant tuple are the identity. -/
theorem levelMap_constantSingle {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l)
    (x : (fibreLevel ((constantSingle A).obj M) n).carrier) :
    ((constantSingle A).obj M).1.levelMap (onlyPosition ((constantSingle A).obj M)) θ x = x :=
  ((constantSingle A).obj M).1.levelMap_id (onlyPosition ((constantSingle A).obj M)) n x

variable (M) in
/-- The elements of one degree of a constant tuple are those of the complex. -/
def constantTermIso (m : ℤ) : degreeTerm ((constantSingle A).obj M) m ≅
    (constantModules (CommRingCat.of A)).obj (((semifreeComplex k A).obj M).X m) where
  hom := PresheafOfModules.homMk
    { app := fun _ => AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => ⟨x.1, x.2⟩) fun _ _ => rfl)
      naturality := fun n l θ => AddCommGrpCat.ext fun x => Subtype.ext
        (levelMap_constantSingle M θ x.1) }
    fun _ _ _ => rfl
  inv := PresheafOfModules.homMk
    { app := fun _ => AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => ⟨x.1, x.2⟩) fun _ _ => rfl)
      naturality := fun n l θ => AddCommGrpCat.ext fun x => Subtype.ext
        (levelMap_constantSingle M θ x.1).symm }
    fun _ _ _ => rfl

variable (M) in
/-- The complex of a constant tuple is the constant complex. -/
def constantComplexIso : (fibreComplex _).obj ((constantSingle A).obj M) ≅
    (constantComplexes (CommRingCat.of A)).obj ((semifreeComplex k A).obj M) :=
  HomologicalComplex.Hom.isoOfComponents (constantTermIso M) fun i j h => by
    obtain rfl : j + 1 = i := h
    refine PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have hd : ((semifreeComplex k A).obj M).d (j + 1) j = partBoundary M.toDGModule j :=
      ChainComplex.of_d (fun n => ModuleCat.of A (part M.toDGModule n))
        (partBoundary M.toDGModule) j
    refine (congrArg (fun f => ((constantModules (CommRingCat.of A)).map f).app n
      ((constantTermIso M (j + 1)).hom.app n x)) hd).trans ?_
    exact Subtype.ext (degreeValue_d ((constantSingle A).obj M) (j + 1) j rfl n x).symm

variable (A) in
/-- The complexes of constant tuples are the constant complexes, naturally. -/
def constantSingleComplexIso : constantSingle A ⋙ fibreComplex _ ≅
    semifreeComplex k A ⋙ constantComplexes (CommRingCat.of A) :=
  NatIso.ofComponents constantComplexIso fun {M N} f => by
    refine HomologicalComplex.hom_ext _ _ fun m => PresheafOfModules.hom_ext fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    refine (degreeValue_fibreTermMap ((constantSingle A).map f) m n x).trans ?_
    exact extend_semifreeSingle_map f _ x.1

variable (A) in
/-- **Semifree complexes, taken as constants, localise to the modules over the algebra.** -/
theorem isLocalizationAt_constantSingle {D : SSet.{u + 1}} [Quasicategory D]
    {l : nerve ((base k).Fiber
      (singleBase ((SimplicialObject.const (CommAlgCat.{u} k)).obj A))) ⟶ D}
    (hl : IsLocalizationAt
      (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) l) :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms
      (CommDGAlgCat.ofAlgebra k A).obj)) (nerveMap (constantSingle A) ≫ l) := by
  have h := isLocalizationAt_semifreeComplex k A (isLocalizationAt_nerveMap_constantComplexes_comp
    (CommRingCat.of A) (isLocalizationAt_nerveMap_fibreResolution_comp _ hl))
  let Rs := fibreResolution ((SimplicialObject.const (CommAlgCat.{u} k)).obj A)
  let counit : fibreComplex _ ⋙ Rs ⟶ 𝟭 _ :=
    { app := tupleCounit, naturality := fun _ _ g => tupleCounit_naturality g }
  have e₁ : NatEquiv (nerveMap ((constantSingle A ⋙ fibreComplex _) ⋙ Rs) ≫ l)
      (nerveMap (constantSingle A) ≫ l) :=
    natEquiv_nerveMap_comp_of_app hl.1 (Functor.whiskerLeft (constantSingle A) counit) fun M =>
      (verticalQuasiIso_iff_fibreComplex (tupleCounit _)).2 (by
        rw [fibreComplex_map_tupleCounit]
        exact quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit _))
  have e₂ : NatEquiv (nerveMap ((constantSingle A ⋙ fibreComplex _) ⋙ Rs) ≫ l)
      (nerveMap ((semifreeComplex k A ⋙ constantComplexes (CommRingCat.of A)) ⋙ Rs) ≫ l) :=
    natEquiv_nerveMap_comp_of_app hl.1 (Functor.whiskerRight (constantSingleComplexIso A).hom Rs)
      fun M => verticalQuasiIso_fibreResolution_map (quasiIso_le_totalQuasiIsos _ (by
        have : IsIso ((constantSingleComplexIso A).hom.app M) := inferInstance
        exact quasiIso_of_isIso _))
  exact isLocalizationAt_of_natEquiv inferInstance ‹_› h (natEquiv_trans (natEquiv_symm e₂) e₁)

variable (A) in
/-- **Single semifree complexes localise to the modules over the algebra** under the map that takes
tuples of complexes to tuples of modules. -/
theorem exists_isLocalizationAt_semifreeSingle :
    ∃ l : nerve (SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj) ⟶
        (underlying (algebraModulesProj ((SimplicialObject.const (CommAlgCat.{u} k)).obj A)) :
          SSet.{u + 1}),
      l ≫ (underlying _).ι = nerveMap (semifreeSingle _) ≫ toModules A ∧
        IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms
          (CommDGAlgCat.ofAlgebra k A).obj)) l := by
  obtain ⟨_, e, hl, h⟩ := FurtherTheory.SimplicialModules.exists_isLocalizationAt_fibreUnit
    ((SimplicialObject.const (CommAlgCat.{u} k)).obj A)
  refine ⟨nerveMap (constantSingle A) ≫ fibreUnit _ ≫ e.hom,
    (cancel_mono (InfinityCat.fibre _ _).ι).1 ?_, isLocalizationAt_constantSingle A hl⟩
  refine (congrArg (nerveMap (constantSingle A) ≫ ·) h).trans ?_
  exact (congrArg (nerveMap (semifreeSingle _) ≫ ·) (toModules_ι A)).symm

end RefinedNotions.ConstantModules

end
