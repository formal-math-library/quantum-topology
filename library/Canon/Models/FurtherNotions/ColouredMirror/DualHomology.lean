/-
The homology of the dual of a complex of circles is the dual of its homology.
-/
import Canon.Models.FurtherNotions.ColouredMirror.FieldTheory
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The homology of the dual of a complex of circles

Khovanov's field theory on the dual of a formal sum of collections of circles is the dual of that on
the sum, naturally.  So, over a field, the homology of the dual of a complex of circles is the dual
of the homology of the complex.

## Main definitions

* `FurtherNotions.ColouredMirror.dualModule`: the dual of a module, as a functor.
* `FurtherNotions.ColouredMirror.fieldPart`: the field theory of a degree on formal sums.
* `FurtherNotions.ColouredMirror.fieldPartDual`: the field theory on duals.

## Main results

* `FurtherNotions.ColouredMirror.nonempty_homology_dualModule`: universal coefficients over a field.
* `FurtherNotions.ColouredMirror.nonempty_homology_dualComplex`: the homology of a dual complex.
-/

namespace FurtherNotions

namespace ColouredMirror

open BarNatan CategoryTheory FurtherTheory.CobordismDual Limits Opposite

/-- The dual of a module, as a functor. -/
def dualModule (R : Type) [CommRing R] : (ModuleCat.{0} R)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (Module.Dual R M.unop)
  map f := ModuleCat.ofHom f.unop.hom.dualMap
  map_id _ := rfl
  map_comp _ _ := rfl

instance (R : Type) [CommRing R] : (dualModule R).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.ext fun x =>
    φ.map_add (f.unop.hom x) (g.unop.hom x))

/-- Over a field it is exact. -/
theorem preservesHomology_dualModule (K : Type) [Field K] : (dualModule K).PreservesHomology :=
  ((Functor.exact_tfae (dualModule K)).out 1 2).1 fun S hS => by
    have h := (ShortComplex.moduleCat_exact_iff_range_eq_ker S.unop).1 hS.unop
    refine (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 ?_
    change LinearMap.range S.f.unop.hom.dualMap = LinearMap.ker S.g.unop.hom.dualMap
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.ker_dualMap_eq_dualAnnihilator_range]
    exact congrArg Submodule.dualAnnihilator h.symm

/-- **Universal coefficients over a field**: the homology of a dual complex is the dual of the
homology. -/
theorem nonempty_homology_dualModule (K : Type) [Field K] {c : ComplexShape ℤ}
    (L : HomologicalComplex (ModuleCat.{0} K) c) (i : ℤ) :
    Nonempty ((((dualModule K).mapHomologicalComplex c.symm).obj L.op).homology i ≅
      ModuleCat.of K (Module.Dual K (L.homology i))) :=
  haveI := preservesHomology_dualModule K
  ⟨(L.op.sc i).mapHomologyIso (dualModule K) ≪≫ (dualModule K).mapIso (L.homologyOp i)⟩

/-- Khovanov's field theory of the degree `q` on formal sums of shifted collections of circles. -/
noncomputable abbrev fieldPart (R : Type) [CommRing R] (q : ℤ) :
    Mat_ (ShiftedDotted R 0) ⥤ ModuleCat.{0} R :=
  haveI : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q)

variable {R : Type} [CommRing R]

/-- On one shifted collection of circles: the part of degree `q` of the dual as a dual module. -/
noncomputable def partDual (q : ℤ) (X : ShiftedDotted R 0) :
    (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q).obj (dualObj X) ≅
      (dualModule R).obj (op ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval (-q)).obj X)) :=
  (LinearEquiv.ofBijective (partPairing q X) (bijective_partPairing q X)).toModuleIso

/-- It is natural. -/
theorem partDual_naturality (q : ℤ) {X Y : ShiftedDotted R 0} (h : X ⟶ Y) :
    (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q).map (dualMap h) ≫ (partDual q X).hom =
      (partDual q Y).hom ≫
        (dualModule R).map ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval (-q)).map h).op :=
  ModuleCat.hom_ext (LinearMap.ext fun g => LinearMap.ext fun f => partPairing_comp q h g f)

/-- On one shifted collection of circles, as a formal sum, the field theory of the dual is the dual
of the field theory. -/
noncomputable def singleDual (q : ℤ) (X : ShiftedDotted R 0) :
    (fieldPart R q).obj ((dualMat 0 R).obj (op ((Mat_.embedding _).obj X))) ≅
      (dualModule R).obj (op ((fieldPart R (-q)).obj ((Mat_.embedding _).obj X))) :=
  haveI : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  (Mat_.embeddingLiftIso (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q)).app (dualObj X) ≪≫
    partDual q X ≪≫ (dualModule R).mapIso
      ((Mat_.embeddingLiftIso (ShiftedDotted.tqftPart R ⋙ GradedObject.eval (-q))).app X).op

/-- It is natural. -/
theorem singleDual_naturality (q : ℤ) {X Y : ShiftedDotted R 0} (h : X ⟶ Y) :
    (fieldPart R q).map ((dualMat 0 R).map ((Mat_.embedding _).map h).op) ≫ (singleDual q X).hom =
      (singleDual q Y).hom ≫
        (dualModule R).map ((fieldPart R (-q)).map ((Mat_.embedding _).map h)).op := by
  have : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  let a := Mat_.embeddingLiftIso (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q)
  let b := Mat_.embeddingLiftIso (ShiftedDotted.tqftPart R ⋙ GradedObject.eval (-q))
  have h1 : (fieldPart R q).map ((Mat_.embedding _).map (dualMap h)) ≫ a.hom.app (dualObj X) =
      a.hom.app (dualObj Y) ≫ (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q).map (dualMap h) :=
    a.hom.naturality (dualMap h)
  have h2 : (fieldPart R (-q)).map ((Mat_.embedding _).map h) ≫ b.hom.app Y =
      b.hom.app X ≫ (ShiftedDotted.tqftPart R ⋙ GradedObject.eval (-q)).map h :=
    b.hom.naturality h
  have h3 := congrArg (fun f => (dualModule R).map (Quiver.Hom.op f)) h2
  simp only [op_comp, Functor.map_comp] at h3
  change (fieldPart R q).map ((Mat_.embedding _).map (dualMap h)) ≫ a.hom.app (dualObj X) ≫
      (partDual q X).hom ≫ (dualModule R).map (b.hom.app X).op =
    (a.hom.app (dualObj Y) ≫ (partDual q Y).hom ≫ (dualModule R).map (b.hom.app Y).op) ≫
      (dualModule R).map ((fieldPart R (-q)).map ((Mat_.embedding _).map h)).op
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, Category.assoc, h3, ← Category.assoc
    ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval q).map (dualMap h)), partDual_naturality,
    Category.assoc]

/-- **The field theory on duals is the dual of the field theory**, naturally. -/
noncomputable def fieldPartDual (R : Type) [CommRing R] (q : ℤ) :
    dualMat 0 R ⋙ fieldPart R q ≅ (fieldPart R (-q)).op ⋙ dualModule R :=
  haveI : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  haveI : HasFiniteBiproducts (ModuleCat.{0} R)ᵒᵖ := Abelian.hasFiniteBiproducts
  let α : ((fieldPart R (-q)).op ⋙ dualModule R).rightOp ≅ (dualMat 0 R ⋙ fieldPart R q).rightOp :=
    Mat_.ext (NatIso.ofComponents (fun X => (singleDual q X).op) fun h =>
      Quiver.Hom.unop_inj (singleDual_naturality q h).symm)
  NatIso.ofComponents (fun M => (α.app M.unop).unop) fun f =>
    (congrArg Quiver.Hom.unop (α.hom.naturality f.unop)).symm

/-- **The homology of the dual of a complex of circles**, over a field, is the dual of its
homology. -/
theorem nonempty_homology_dualComplex (K : Type) [Field K] {c : ComplexShape ℤ}
    (L : HomologicalComplex (Mat_ (ShiftedDotted K 0)) c) (q i : ℤ) :
    Nonempty ((((fieldPart K q).mapHomologicalComplex c.symm).obj (dualComplex L)).homology i ≅
      ModuleCat.of K (Module.Dual K
        ((((fieldPart K (-q)).mapHomologicalComplex c).obj L).homology i))) := by
  obtain ⟨e⟩ :=
    nonempty_homology_dualModule K (((fieldPart K (-q)).mapHomologicalComplex c).obj L) i
  let β := fieldPartDual K q
  let f : ((fieldPart K q).mapHomologicalComplex c.symm).obj (dualComplex L) ≅
      ((dualModule K).mapHomologicalComplex c.symm).obj
        (((fieldPart K (-q)).mapHomologicalComplex c).obj L).op :=
    HomologicalComplex.Hom.isoOfComponents (fun p => β.app (op (L.X p)))
      fun p r _ => (β.hom.naturality (L.d r p).op).symm
  exact ⟨(HomologicalComplex.homologyFunctor _ _ i).mapIso f ≪≫ e⟩

end ColouredMirror

end FurtherNotions
