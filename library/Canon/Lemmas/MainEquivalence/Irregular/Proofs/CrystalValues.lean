/-
Complexes of crystals on the affine Grassmannian with parameters.
-/
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegral
import Canon.MainEquivalence.FramedLoops

/-!
# Complexes of crystals at the bundles that loops make

A crystal on the affine Grassmannian with parameters has a complex of modules over the differential
operators at each loop over a smooth algebra. Arcs do not change these complexes, and they are
compatible with inverse images.

## Main definitions

* `SatakeTheory.MainEquivalence.framedLoopHom`: maps of points of the affine Grassmannian.
* `SatakeTheory.MainEquivalence.LoopValues.ofCrystals`: the complexes.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack HopfAlgebra
  LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : CommAlgCat.{u} k}

/-- The map of points of the affine Grassmannian with parameters over a map of algebras that changes
the loops by arcs. -/
def framedLoopHom {S S' : CommAlgCat.{u} k} (φ : R ⟶ S) (f : S ⟶ S') {g : LoopGroup k H S}
    {g' : LoopGroup k H S'} (h : g'⁻¹ * pointsMap k H (mapCoeffAlgHom f.hom) g ∈
      (ArcGroup.toLoopGroup k H S').range) : framedLoop φ g ⟶ framedLoop (φ ≫ f) g' where
  fst := (⟨f, fun _ => by rwa [DiscChange.loops_ofUnit_one]⟩ :
    FramedChain.Hom (⟨S, fun _ => g⟩ : FramedChain k H 1) ⟨S', fun _ => g'⟩)
  snd := ⟨f, (PuncturedDiscData.testHom_comp φ f).symm⟩
  w := (Category.comp_id _).trans (Category.id_comp _).symm

variable [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The complexes of crystals at points that a map joins. -/
theorem nonempty_chartComplex_framedLoop {S S' : CommAlgCat.{u} k} [hS : Algebra.Smooth k S]
    [hS' : Algebra.Smooth k S'] (φ : R ⟶ S) (f : S ⟶ S') {g : LoopGroup k H S}
    {g' : LoopGroup k H S'} (h : g'⁻¹ * pointsMap k H (mapCoeffAlgHom f.hom) g ∈
      (ArcGroup.toLoopGroup k H S').range) :
    haveI : Algebra.Smooth k ((framedLoops H R).p.obj (framedLoop φ g)) := hS
    haveI : Algebra.Smooth k ((framedLoops H R).p.obj (framedLoop (φ ≫ f) g')) := hS'
    Nonempty (Joint.chartComplex (framedLoop φ g) ⋙ Joint.derivedPullback f.hom ≅
      Joint.chartComplex (framedLoop (φ ≫ f) g')) := by
  have : Algebra.Smooth k ((framedLoops H R).p.obj (framedLoop φ g)) := hS
  have : Algebra.Smooth k ((framedLoops H R).p.obj (framedLoop (φ ≫ f) g')) := hS'
  exact Joint.nonempty_chartComplex_iso (framedLoopHom φ f h)

variable {C : Type*} [Category* C]
  (Θ : C ⥤ StableHomotopy (isStableCategory_qcoh (framedLoops H R).deRham))

/-- The complexes of crystals on the affine Grassmannian with parameters. -/
def LoopValues.ofCrystals : LoopValues k H R C where
  obj {S} _ _ hS φ g :=
    haveI : Algebra.Smooth k ((framedLoops H R).p.obj
      (framedLoop (S := .of k S) (CommAlgCat.ofHom φ) g)) := hS
    Θ ⋙ Joint.chartComplex (framedLoop (S := .of k S) (CommAlgCat.ofHom φ) g)
  pullback {S S'} _ _ _ _ _ _ φ g f := by
    obtain ⟨e⟩ := nonempty_chartComplex_framedLoop (S := .of k S) (S' := .of k S')
      (CommAlgCat.ofHom φ) (CommAlgCat.ofHom f) (g := g) (g' := pointsMap k H (mapCoeffAlgHom f) g)
      (by rw [CommAlgCat.hom_ofHom, inv_mul_cancel]; exact one_mem _)
    exact ⟨Functor.isoWhiskerLeft Θ e⟩
  arc {S} _ _ _ φ g c := by
    obtain ⟨e⟩ := nonempty_chartComplex_framedLoop (S := .of k S) (S' := .of k S)
      (CommAlgCat.ofHom φ) (𝟙 _) (g := g * ArcGroup.toLoopGroup k H S c) (g' := g) (by
        rw [← DiscChange.loops_ofUnit_one, DiscChange.ofUnit_id_one, DiscChange.loops_id,
          inv_mul_cancel_left]
        exact ⟨c, rfl⟩)
    obtain ⟨i⟩ := (Joint.isInverseImageAlong_derivedPullback (AlgHom.id k S)).nonempty_id_iso
    exact ⟨Functor.isoWhiskerLeft Θ ((Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ i.symm ≪≫ e)⟩

end SatakeTheory.MainEquivalence
