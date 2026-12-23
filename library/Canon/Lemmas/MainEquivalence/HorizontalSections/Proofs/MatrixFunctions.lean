import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.PointValues
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.DualMatrixFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.RepresentedFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveWeights

/-!
# Functions on local systems of a subgroup as matrix functions

A homomorphism `M ⟶ G` of reductive groups takes `M`-local systems on a curve to `G`-local systems.
If the map of classifying stacks is affine, the `M`-local systems that a given family of `G`-local
systems comes from form an affine family.  Each function on it is a matrix function at a point `x`
of the curve: a vector of a representation of `G` that `M` fixes, evaluated by a linear form on the
values at `x` of the family of `G`-local systems.

## Main results

* `MainEquivalence.exists_eq_matrixFunction`: functions on the values at a point.
* `MainEquivalence.exists_eq_matrixFunction_localSystems`: functions on local systems.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Simplicial DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral HopfAlgebra SatakeTheory
open SatakeTheory.CoarseFunctor (evaluationAt)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {R W Z T : Prestack k} {C H : Type u}
  [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k C] [ConnectedSpace (PrimeSpectrum C)]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k C ⟶ Z.obj} {η' : classifyingPoints k H ⟶ W.obj} {φ : C →ₐc[k] H}
  {v : W ⟶ Z}

/-- Functions on the base change of `BM ⟶ BG` to an affine prestack are matrix functions, with the
vector on `BM`. -/
theorem exists_eq_matrixFunction (hC : IsReductive k C) (hH : IsReductive k H)
    (hη : IsClassifyingStack k C η) (hη' : IsClassifyingStack k H η')
    (hφ : IsInducedClassifyingMap φ η' η v) (hv : SSet.leftFibrations (Hom.points v))
    (ha : IsAffineMorphism (Hom.points v)) {r : R ⟶ W} {s : R ⟶ T} {q : T ⟶ Z}
    (sq : IsPullback (Hom.points r) (Hom.points s) (Hom.points v) (Hom.points q))
    (h : r ≫ v = s ≫ q) {y : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (a : 𝟙_ (sheafColours R) ⟶ 𝟙_ _) :
    ∃ (V : FDComod.{u, u} k C) (E : sheafColours Z)
      (_ : IsRepresentationClass η (degreeZero V) (toSkeleton E))
      (u : 𝟙_ _ ⟶ (colourPullback v).obj E) (w : (colourPullback q).obj E ⟶ 𝟙_ _),
      matrixFunction h u w = a := by
  obtain ⟨V, E, hE, u, w, rfl⟩ :=
    exists_eq_matrixFunction_symm hC hH hη hη' hφ hv ha sq h hy a
  obtain ⟨V', -, hV'⟩ := SatakeTheory.CoarseFunctor.exists_exactPairing_of_isRepresentationClass hη V
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη
  obtain ⟨E', hE'⟩ : ∃ E' : sheafColours Z, toSkeleton E' = c (degreeZero V') :=
    Quotient.exists_rep _
  have hE₁ : IsRepresentationClass η (degreeZero V') (toSkeleton E') := hE' ▸ hc _
  obtain ⟨p⟩ := hV' hE hE₁
  obtain ⟨u', w', h'⟩ := exists_matrixFunction_eq h p u w
  exact ⟨V', E', hE₁, u', w', h'⟩

/-- **Functions on a family of `M`-local systems with given `G`-local systems** are matrix functions
of the values at a point. -/
theorem exists_eq_matrixFunction_localSystems
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [GeometricallyConnected X.hom]
    [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left]
    (x : point k ⟶ schemeDeRham X) (hC : IsReductive k C) (hH : IsReductive k H)
    (hη : IsClassifyingStack k C η) (hη' : IsClassifyingStack k H η')
    (hφ : IsInducedClassifyingMap φ η' η v) (hv : SSet.leftFibrations (Hom.points v))
    (ha : IsAffineMorphism (Hom.points v)) {r : R ⟶ localSystems X W} {s : R ⟶ T}
    {q : T ⟶ localSystems X Z} (sq : IsPullback (Hom.points r) (Hom.points s)
      (Hom.points (localSystemsMap X v)) (Hom.points q))
    (h : (r ≫ evaluationAt x W) ≫ v = s ≫ q ≫ evaluationAt x Z)
    {y : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (a : 𝟙_ (sheafColours R) ⟶ 𝟙_ _) :
    ∃ (V : FDComod.{u, u} k C) (E : sheafColours Z)
      (_ : IsRepresentationClass η (degreeZero V) (toSkeleton E))
      (u : 𝟙_ _ ⟶ (colourPullback v).obj E)
      (w : (colourPullback (q ≫ evaluationAt x Z)).obj E ⟶ 𝟙_ _), matrixFunction h u w = a := by
  let p := q ≫ evaluationAt x Z
  have sq' := (strictPullback.isPullback_points p v hv).flip
  let ρ₀ := sq'.lift (Hom.points (r ≫ evaluationAt x W)) (Hom.points s)
    (congrArg Hom.points h)
  let ρ : R ⟶ strictPullback p v hv := ObjectProperty.homMk (Over.homMk ρ₀
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ T.proj) (sq'.lift_snd _ _ _)).trans (Hom.points_proj s))))
  have hr : ρ ≫ strictPullback.snd p v hv = r ≫ evaluationAt x W :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq'.lift_fst _ _ _))
  have hs : ρ ≫ strictPullback.fst p v hv = s :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq'.lift_snd _ _ _))
  obtain ⟨b, rfl⟩ := exists_map_value_eq x hv ha sq sq' hr hs hy a
  obtain ⟨V, E, hE, u, w, rfl⟩ := exists_eq_matrixFunction hC hH hη hη' hφ hv ha sq'
    (strictPullback.condition p v hv).symm hy b
  exact ⟨V, E, hE, u, w, (map_matrixFunction _ u w hr hs h).symm⟩

end MainEquivalence

end
