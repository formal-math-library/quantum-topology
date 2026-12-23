import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.FramedCharts
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TrivialCoaisle
import Canon.Lemmas.SatakeTheory.Values.Proofs.StandardPoints

/-!
# Sheaves on a diagonal at a chart

The crystal at the trivial chains of a sheaf supported where two labels agree vanishes on the part
of a chart where a function is invertible, when the points with these labels are disjoint there.

## Main results

* `SatakeTheory.isZero_away_of_isSupportedOnDiagonal`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke InfinityCat
open DerivedGeometry.Prestack hiding dmodPullback
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback classicalPointAt)
open scoped Simplicial

namespace SatakeTheory

section Points

variable {k : Type u} [Field k] {P : CommAlgCat.{u} k ⥤ Type u} {B C : CommAlgCat.{u} k}
  (x : P.obj B)

/-- The points of a functor that come from the part of a chart where a function is invertible. -/
theorem exists_hom_of_away {τ : B} {l : B ⟶ C} (hl : IsUnit (l.hom τ))
    (b : (coyoneda.obj (Opposite.op C)).Elements) {c : P.Elements}
    (m : (pointChart x).obj ((basePoint l).obj b) ⟶ c) :
    ∃ f : B ⟶ c.1, IsUnit (f.hom τ) ∧ P.map f x = c.2 := by
  obtain ⟨S, g⟩ := b
  obtain ⟨R, y⟩ := c
  obtain ⟨n, hn⟩ := m
  refine ⟨(l ≫ g) ≫ n, ?_, (Functor.map_comp_apply P _ _ _).trans hn⟩
  exact (hl.map g.hom).map n.hom

/-- The classical point of a point of the spectrum of an algebra over a chart. -/
theorem classicalPointAt_specToFunctor (l : B ⟶ C)
    (p : (dgPoints (schemeDeRham (specOver C)) : SSet.{u + 1}) _⦋0⦌) :
    classicalPointAt ((dgPointsMap (deRhamMap (specToFunctor x))).app _
      ((dgPointsMap (specDeRhamMap l)).app _ p)) =
        (pointChart x).obj ((basePoint l).obj ((algebraPoints C).obj (classicalPointAt p))) := by
  refine (classicalPointAt_dgPointsMap (specToFunctor x) _).trans ?_
  refine (congrArg (specToFunctor x).obj (classicalPointAt_dgPointsMap _ p)).trans ?_
  exact congrArg (pointChart x).obj (Functor.congr_obj (algebraPoints_naturality l).symm _)

end Points

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- **Sheaves supported where two labels agree** vanish on the part of a chart where they are
disjoint. -/
theorem isZero_away_of_isSupportedOnDiagonal (hq : IsCoCartesianFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    {W : FactorisationOperad.{u + 1}} {s : Fin W.index.card} {i j : (W.colour s).Label}
    {N : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) W)}
    (hN : IsSupportedOnDiagonal (fun {Y Z} => sheafTransport hq (Y := Y) (Z := Z)) i j N)
    {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    {x : (colourTuples X (W.colour s)).obj (CommAlgCat.of k B)} {τ : B}
    (hτ : ∀ {R : CommAlgCat.{u} k} (f : CommAlgCat.of k B ⟶ R), IsUnit (f.hom τ) →
      LiesOffGraphs (fun _ : PUnit.{1} => (((colourTuples X (W.colour s)).map f x).1 i).left) (𝟙 _)
        (((colourTuples X (W.colour s)).map f x).1 j).left) :
    Limits.IsZero (hoObj ((underlyingPullback (awayDeRham τ)).app _
      ((dmodPullback (specToFunctor x)).app _ ((trivialCrystal hL hH W s).app _ N.as.as)))) := by
  have : Algebra.FiniteType k (Localization.Away τ) := .trans (S := B) ‹_› inferInstance
  have : LocallyOfFiniteType (specOver (CommAlgCat.of k (Localization.Away τ))).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 ‹_›)
  refine (Tori.isZero_iff_forall_homologyVanishes _).2 fun y n => ?_
  refine forall_homologyVanishes_of_fieldAlgebraPoints _ (fun R p hp hR n => ?_) y n
  refine forall_homologyVanishes_pullback (awayDeRham τ) _ p n
    (forall_homologyVanishes_pullback (deRhamMap (specToFunctor x)) _ _ n ?_)
  obtain ⟨z, m, hz, -, h⟩ := exists_standardPoint hR.2
    ((algebra_dgPointsMap _ _).trans ((algebra_dgPointsMap _ _).trans hp))
  refine h _ n (homologyVanishes_of_isSupportedOnDiagonal hq hN (hz ▸ hR.1) ?_ n)
  have hu : IsUnit ((CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away τ))).hom τ) :=
    IsLocalization.Away.algebraMap_isUnit τ
  obtain ⟨f, hf, hfx⟩ := exists_hom_of_away x hu _
    (eqToHom (classicalPointAt_specToFunctor x _ p).symm ≫ m)
  have : Nontrivial z.pt.1 := (isField_pt (w := z) (hz ▸ hR.1)).nontrivial
  have h' := hτ f hf
  rw [hfx] at h'
  exact fun e => h' (Classical.arbitrary (PrimeSpectrum z.pt.1)) ⟨⟩ (by rw [e, Category.id_comp])

end SatakeTheory

end
