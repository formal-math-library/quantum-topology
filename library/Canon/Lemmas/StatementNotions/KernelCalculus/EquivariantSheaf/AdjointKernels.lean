/-
Adjoint kernels from triangles of kernels.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.Exactness

/-!
# Adjoint kernels from triangles of kernels

Let a kernel `G` move sheaves to sheaves and a kernel `Q` in the other direction have amplitude
`[0, 2]`, or `[-2, 0]`.  If a morphism of kernels from the identity to the composite of one order
has as third object a twist of the identity two degrees up, then a morphism from the composite of
the other order to the identity whose transform is split after `G` and after `Q` has as transform
the counit of an adjunction, and dually for a unit.
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open DerivedCategory (homologyFunctor singleFunctor)

section TwistShift

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- The cohomology of a twisted shift, naturally. -/
def homologyTwistShiftIso (c s j i : ℤ) (h : s + j = i) :
    (X.derivedTwist c ⋙ shiftFunctor _ s) ⋙ homologyFunctor X.Modules j ≅
      homologyFunctor X.Modules i ⋙ X.twist c :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((homologyFunctor X.Modules 0).shiftIso s j i h) ≪≫
    (X.twist c).mapDerivedHomologyIso i

/-- A twisted shift has no cohomology in a degree if the object has none in the moved degree. -/
theorem isZero_homology_twist_shift {A : DerivedCategory X.Modules} (c s j i : ℤ) (h : s + j = i)
    (hA : IsZero ((homologyFunctor X.Modules i).obj A)) :
    IsZero ((homologyFunctor X.Modules j).obj (((X.derivedTwist c).obj A)⟦s⟧)) :=
  ((X.twist c).map_isZero hA).of_iso ((homologyTwistShiftIso c s j i h).app A)

end TwistShift

variable {ι κ : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder κ] [Fintype κ] [Nonempty
  κ] {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} [IsNoetherianFlat X] (c : ℤ)

omit [IsNoetherianFlat X] in
/-- The transforms of a triangle of kernels at an object form a triangle. -/
theorem exists_distTriang_fourierMukai_app (A : DerivedCategory X.Modules)
    {K₁ K₂ K₃ : DerivedCategory (X.prod X).Modules} {f : K₁ ⟶ K₂} {g : K₂ ⟶ K₃}
    {h : K₃ ⟶ K₁⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang _) :
    ∃ δ, Triangle.mk (((fourierMukai X X).map f).app A) (((fourierMukai X X).map g).app A) δ ∈
      distTriang _ := by
  let Φ := (derivedTensor (X.prod X)).obj ((derivedPullback (Map.fst X X)).obj A) ⋙
    derivedPushforwardSnd X X
  exact ⟨_, Φ.map_distinguished _ hT⟩

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram
