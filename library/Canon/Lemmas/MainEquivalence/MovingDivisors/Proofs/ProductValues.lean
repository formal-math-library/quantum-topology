import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeConvolution
import Canon.Lemmas.MainEquivalence.MovingDivisors.OffArrows
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledPairs
import Canon.MainEquivalence.ZerosOfSection

/-!
# Sheaves on pairs of bundles with the values of products of kernels

Take pairs of bundles that agree off the zeros of a section of a line bundle. Over an affine space
over a smooth domain let the second bundle come from the first one by loops at framed points. For
the sheaves here the value at such a pair is a retract of a product of kernels, one at each of the
points.

## Main definitions

* `SatakeTheory.MainEquivalence.secondArrow`: the second bundle of a pair on the part.
* `SatakeTheory.MainEquivalence.HasProductValues`: the sheaves with these values.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
open LanglandsTheory LanglandsSpectral LanglandsStatement LanglandsSatake HopfAlgebra MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor ofFunctorMap)
open DerivedGeometry.Prestack (SheafClasses)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
  {ι : Type u} [Finite ι] (D : CellDatum k H ι Λ (Λ →+ ℤ))
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} (s : SectionOfLine ℓ)

/-- The value of a kernel at a pair of loops over different algebras. -/
def kernelValue (V : ρ.SatakeCategory P) {A A' B : CommAlgCat.{u} k} (f : A ⟶ B)
    (g : LoopGroup k H A) (f' : A' ⟶ B) (g' : LoopGroup k H A') :
    SheafClasses (ofFunctor (coyoneda.obj (op B))).deRham :=
  toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
    ⟨B, ![(DiscChange.ofUnit f 1).loops H g, (DiscChange.ofUnit f' 1).loops H g']⟩))).obj
      (satakeKernel C V))

variable (V : ℕ → ρ.SatakeCategory P) [Algebra.FinitePresentation k H]

/-- The algebra over which a bundle with a root is defined, as an algebra over the base. -/
def rootStructure (Q : (squareRootGerbe (lineOver L S)).obj) : S ⟶ Q.point.fst.algebra :=
  Q.point.snd.2 ≫ Q.point.iso.inv

/-- The arrow from a bundle to the second bundle of a pair, where they agree, if the first bundle of
the pair is an inverse image of the given one. -/
abbrev secondArrow {Q : (squareRootGerbe (lineOver L S)).obj}
    {w : (rootedPairsOff L s.partToBase s.partToCurve).obj} (μ : Q ⟶ w.fst) :
    PartialBundle.restriction (p := s.partToBase) s.partToCurve Q.point.fst (rootStructure Q) ⟶
      .restriction s.partToCurve w.snd.point.fst (rootStructure w.snd) :=
  (restrictRoots L s.partToBase s.partToCurve).map μ ≫ w.iso.hom

/-- **Values of products of kernels**: over an affine space, and after an extension of the
parameters, the value of a sheaf at a pair is a retract of a product of kernels, one at each of the
zeros, up to a factor that comes from the parameters. -/
def HasProductValues (K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham) :
    Prop :=
  ∀ {Q : (squareRootGerbe (lineOver L S)).obj} {J : Type u} [Fintype J]
    {F : J → FramedPoint Q.point.fst} {n : J → ℕ} {g : J → LoopGroup k H Q.point.fst.algebra}
    {σ : Type u} {u : J → LoopGroup k H (MvPolynomial σ Q.point.fst.algebra)}
    {w : (rootedPairsOff L s.partToBase s.partToCurve).obj} (μ : Q ⟶ w.fst)
    (e : CommAlgCat.of k (MvPolynomial σ Q.point.fst.algebra) ≅ w.fst.point.fst.algebra),
    Algebra.Smooth k Q.point.fst.algebra → IsDomain Q.point.fst.algebra → Finite σ →
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k Q.point.fst.algebra _) ≫ e.hom =
      μ.point.fst.map →
    AreApart (fun j => (F j).point) → (∀ j, 0 < n j) →
    (s.pullback (X ◁ (algSpec (.of k)).map (rootStructure Q).op)).HasZeros
      (fun i : Σ j, Fin (n j) => (F i.1).point) →
    (∀ j, ∃ x : ι → LaurentSeries (MvPolynomial σ Q.point.fst.algebra),
      u j = (D.lpos.map fun i => D.x i (x i)).prod) →
    PartialBundle.HasLoops (secondArrow s μ) F (fun j =>
      ((DiscChange.ofUnit (μ.point.fst.map ≫ w.iso.hom.map) 1).loops H (g j))⁻¹ *
        (DiscChange.ofUnit (e.hom ≫ w.iso.hom.map) 1).loops H (u j)) →
    ∃ (R : CommAlgCat.{u} k) (q : Q.point.fst.algebra ⟶ R)
      (N : sheafColours (ofFunctor (coyoneda.obj (op R))).deRham),
      Algebra.Smooth k R ∧ IsDomain R ∧ Function.Injective q.hom ∧
        ∀ {w' : (rootedPairsOff L s.partToBase s.partToCurve).obj} (m : w ⟶ w')
          (r : R ⟶ w'.fst.point.fst.algebra), μ.point.fst.map ≫ m.fst.point.fst.map = q ≫ r →
            ∃ Y, (toSkeleton Y : SheafClasses _) =
              toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map r.op)))).obj N) *
              ∏ j, kernelValue C (V (n j)) (μ.point.fst.map ≫ m.fst.point.fst.map) (g j)
                (e.hom ≫ m.fst.point.fst.map) (u j) ∧
              Nonempty (Retract ((colourPullback (deRhamMap (pointsTo w'))).obj K) Y)

end SatakeTheory.MainEquivalence

end
