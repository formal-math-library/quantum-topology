import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules

/-!
# Crystals of the lifts of Satake modules to graphs

The lift of a Satake module of level `b` to the graphs between the windows of levels `a` and `b`
gives a crystal on the space of these graphs.  It is placed in the degree in which, on the locus of
the graphs of loops, it is the pullback of the crystal of the module along the lattice of a graph.

## Main definitions

* `SatakeTheory.OneLabel.graphCrystal`: the crystals.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory LanglandsStatement LanglandsSatake DerivedGeometry

namespace SatakeTheory.OneLabel

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The space of graphs, as a smooth separated scheme of finite type. -/
@[reducible] def graphSmooth (a b : ℕ) : (smoothSeparatedFiniteType k).FullSubcategory :=
  ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩

/-- The points of the space of graphs. -/
@[reducible] def graphPoints (a b : ℕ) : ClassicalPrestack k :=
  ClassicalPrestack.ofFunctor ((Scheme.schemePoints (.of k)).obj (graphAmbient ρ a b))

/-- The dimension of the space of graphs of self-dual windows, less that of the jets. -/
def graphDegree (a b : ℕ) : ℤ :=
  (a + b) ^ 2 * ∑ j, ρ.size j ^ 2 - jetsDimension k H (2 * a)

end

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

/-- The lifts of Satake modules to graphs are quasi-coherent. -/
theorem isQuasicoherentDModule_graphLift {a b : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : ρ.IsSatakeModule P b M) :
    isQuasicoherentDModule (graphAmbient ρ a b) ((graphLift ρ a b).obj M) :=
  haveI := smooth_graphAmbient ρ a b
  isQuasicoherent_of_isHolonomic (isHolonomicDModule_graphLift ρ hM.1)

/-- The lifts of Satake modules to graphs. -/
def satakeLift (a b : ℕ) :
    (ρ.IsSatakeModule P b).FullSubcategory ⥤ DModule (graphAmbient ρ a b) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ graphLift ρ a b) fun M =>
    isQuasicoherentDModule_graphLift ρ P M.property

variable [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule Y.obj)]
  (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (LanglandsTheory.CrystalPoint.schemePrestack Y.obj).deRham :
      SSet.{u + 1}))

/-- The crystals of the lifts of Satake modules to graphs. -/
def graphCrystal (a b : ℕ) :
    (ρ.IsSatakeModule P b).FullSubcategory ⥤ Crystals (graphPoints ρ a b) :=
  satakeLift ρ P a b ⋙
    DerivedCategory.singleFunctor (DModule (graphSmooth ρ a b).obj) (graphDegree ρ a b) ⋙
      E (graphSmooth ρ a b)

end SatakeTheory.OneLabel

end
