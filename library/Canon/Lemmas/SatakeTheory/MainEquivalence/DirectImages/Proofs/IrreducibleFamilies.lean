import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.LanglandsStatement.LocalSystems.Irreducible.Finite
import Canon.Lemmas.LanglandsStatement.LocalSystems.Irreducible.Points
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.FiniteGenerators
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.NoetherianCharts
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineDirectImages
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.ChartSystems

/-!
# Direct images of irreducible families of local systems

The isomorphisms of an irreducible family of local systems for a semisimple group with another one
are finite over the product of the parameters.  So the direct image of the structure sheaf along the
graph of an irreducible family is coherent.

## Main results

* `SatakeTheory.MainEquivalence.AffineFamily.IsGivenBy.exists_generators`
* `SatakeTheory.MainEquivalence.AffineFamily.IsGivenBy.noetherianSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Module TensorProduct SSet InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (PointDerivation adjointCoact)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {φ : SystemMap H X BG} {C : TwoChartCover X.hom}
  {E : C.toTwoChartCurve.CoordinateFields} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {F : AffineFamily (localSystems X BG) A.toBunPoint.algebra}

/-- **The direct image along the graph of an irreducible family** of local systems for a semisimple
group is finitely generated on smooth charts, and has no sections of other degrees. -/
theorem AffineFamily.IsGivenBy.exists_generators (hF : F.IsGivenBy φ A)
    (hH : HopfAlgebra.IsReductive k H) (hZ : LieAlgebra.center k (PointDerivation k H) = ⊥)
    (hη : IsClassifyingStack k H η) (hφ : IsSystemMap η φ) (hE : E.IsDual)
    (hA : A.IsIrreducible E hb) {y : (localSystems X BG).points _⦋0⦌}
    (hy : IsSmoothPoint (localSystems X BG) y) (D : DirectImage (prod.lift (𝟙 F.base) F.map)) :
    (∃ (m : ℕ) (s : Fin m → ChartSections y D.sheaf), ∀ t, ∃ f : Fin m →
      End (unitObject (prod F.base (pointSlice (localSystems X BG) y))), t = ∑ l, f l ≫ s l) ∧
    ∀ n : ℤ, n ≠ 0 →
      Subsingleton ((unitObject (prod F.base (pointSlice (localSystems X BG) y)))⟦n⟧ ⟶
        (hoPull (chartMap F.base y)).obj D.sheaf) := by
  have := hH.1
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (localSystems X BG).points :=
    quasicategory_of_leftFibrations (localSystems X BG).property
  obtain ⟨Φ, _, _, hΦ, hΦA⟩ := exists_chartSystemMap hφ hE
  obtain ⟨T, D', hD', hA⟩ := hA
  obtain ⟨e, he⟩ := hΦA A hD'
  obtain ⟨e', he'⟩ := hF
  obtain ⟨e'', h⟩ := TwoCells.exists_homMk_eq (edgeClass e' ≫ edgeClass e)
  have he'' : IsInvertibleEdge e'' := by
    rw [isInvertibleEdge_iff_isIso_class] at he he' ⊢
    rw [h]
    infer_instance
  obtain ⟨_, hc⟩ := exists_isStronglyInitial_dgPoints_of_point (isEquivalence_toAnimated k)
    ⟨_, F.isStronglyInitial_point⟩
  refine F.exists_generators_of_finite hΦ (isPerfectArtinStack_prod
    (isPerfectArtinStack_of_isStronglyInitial hc) (isPerfectArtinStack_localSystems hH hη)).1.2.1
      he'' (fun h hu => TwoChartSystem.finite_productMap hH hZ h hA hu) hy D

open MonoidalCategory LanglandsTheory LanglandsSpectral.RankOne

attribute [local instance] preadditiveColours hasShiftColours

/-- **The direct image along the graph of an irreducible family** of local systems for a semisimple
group is coherent on smooth charts. -/
theorem AffineFamily.IsGivenBy.noetherianSheaves [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} [IsNoetherianRing A.toBunPoint.algebra]
    (hF : F.IsGivenBy φ A) (hH : HopfAlgebra.IsReductive k H)
    (hZ : LieAlgebra.center k (PointDerivation k H) = ⊥) (hη : IsClassifyingStack k H η)
    (hφ : IsSystemMap η φ) (hE : E.IsDual) (hA : A.IsIrreducible E hb)
    {y : (localSystems X BG).points _⦋0⦌} (hy : IsSmoothPoint (localSystems X BG) y)
    (D : DirectImage (prod.lift (𝟙 F.base) F.map)) :
    SatakeTheory.noetherianSheaves hm (prod F.base (pointSlice (localSystems X BG) y))
        ((pullbackColourMap hm (chartMap F.base y)).obj ((toColours hm _).obj D.sheaf)) ∧
      ∃ l : ℤ, ∀ m < l,
        ∀ f : (𝟙_ (ColoursQCoh hm (prod F.base (pointSlice (localSystems X BG) y))))⟦m⟧ ⟶
          (pullbackColourMap hm (chartMap F.base y)).obj ((toColours hm _).obj D.sheaf), f = 0 := by
  have := hH.1
  obtain ⟨⟨_, s, hs⟩, h₀⟩ := hF.exists_generators hH hZ hη hφ hE hA hy D
  exact noetherianSheaves_of_generators (isQuasiSmoothStack_and_atlas_localSystems X hH BG η hη).1
    F.isStronglyInitial_point F.proj_point hy hs h₀

end SatakeTheory.MainEquivalence
