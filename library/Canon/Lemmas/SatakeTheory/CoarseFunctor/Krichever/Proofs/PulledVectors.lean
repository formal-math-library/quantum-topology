import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FibreVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedConvolution
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Vectors in fibres along commutative squares

Sheaves on a prestack `S` with vectors in their pullbacks to `P` pull back along a commutative
square to sheaves on `B` with vectors in their pullbacks to `Q`.  If the square is cartesian, this
keeps universal vectors, also after tensor products with sheaves on `B`.

## Main definitions

* `SatakeTheory.CoarseFunctor.pullbackSquare`: pullbacks along a square.
* `SatakeTheory.CoarseFunctor.pullVector`: a vector along a square.
* `SatakeTheory.CoarseFunctor.PoleVectors.pull` and
  `SatakeTheory.CoarseFunctor.RepresentationVectors.pull`: objects with vectors along a square.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_pullVector`: universal vectors.
* `SatakeTheory.CoarseFunctor.RepresentationVectors.bijective_pull`: maps from a bundle at a point.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
open LanglandsSpectral.RankOne Limits Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

theorem exists_eqToIso_app {C D : Type*} [Category* C] [Category* D] {F G H : C ⥤ D} (h : F = H)
    (h' : G = H) (s : C) : ∃ e, ((eqToIso h).hom ≫ (eqToIso h').inv).app s = eqToHom e := by
  subst h h'
  exact ⟨rfl, by simp⟩

theorem isUniversalArrowTo_vector {C D C' D' : Type*} [Category* C] [Category* D] [Category* C']
    [Category* D'] [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D'] (P : C ⥤ D)
    (Q : D ⥤ D') (R : C ⥤ C') (T : C' ⥤ D') [Q.Monoidal] [T.LaxMonoidal] (τ : P ⋙ Q ⟶ R ⋙ T)
    {s : C} {K : C'} {u : 𝟙_ D ⟶ P.obj s} {e : (P ⋙ Q).obj s = (R ⋙ T).obj s}
    (he : τ.app s = eqToHom e)
    (h : T.IsUniversalArrowTo ((Q.map u ≫ eqToHom e) ▷ T.obj K ≫ μ T (R.obj s) K)) :
    T.IsUniversalArrowTo (squareVector Q τ u ▷ T.obj K ≫ μ T (R.obj s) K) := by
  rw [squareVector, he, mapVector, Category.assoc, comp_whiskerRight, Category.assoc]
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2 h

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {P S B Q : Prestack k} {p : P ⟶ S} {q : Q ⟶ P}
  {b : Q ⟶ B} {r : B ⟶ S} (w : q ≫ p = b ≫ r)

variable (hm) in
/-- Pullbacks along a commutative square. -/
def pullbackSquare : pullbackColourMap hm p ⋙ pullbackColourMap hm q ⟶
    pullbackColourMap hm r ⋙ pullbackColourMap hm b :=
  (eqToIso (pullbackColourMap_comp hm w)).hom ≫ (eqToIso (pullbackColourMap_comp hm rfl)).inv

instance isMonoidal_pullbackSquare : NatTrans.IsMonoidal (pullbackSquare hm w) :=
  have : NatTrans.IsMonoidal (eqToIso (pullbackColourMap_comp hm w)).hom :=
    isMonoidal_pullbackColourMap_comp hm w
  have : NatTrans.IsMonoidal (eqToIso (pullbackColourMap_comp hm (rfl : b ≫ r = b ≫ r))).hom :=
    isMonoidal_pullbackColourMap_comp hm rfl
  inferInstanceAs (NatTrans.IsMonoidal (_ ≫ _))

theorem exists_pullbackSquare_app (s : ColoursQCoh hm S) :
    ∃ e, (pullbackSquare hm w).app s = eqToHom e :=
  have h : pullbackSquare hm w = (eqToIso (pullbackColourMap_comp hm w)).hom ≫
    (eqToIso (pullbackColourMap_comp hm rfl)).inv := rfl
  (exists_eqToIso_app (pullbackColourMap_comp hm w) (pullbackColourMap_comp hm rfl) s).imp
    fun _ he => (congrArg (fun t => NatTrans.app t s) h).trans he

section Vectors

variable {s : ColoursQCoh hm S} (u : 𝟙_ _ ⟶ (pullbackColourMap hm p).obj s)

/-- A vector in the pullback to `P` as a vector in the pullback to `Q`. -/
def pullVector : 𝟙_ _ ⟶ (pullbackColourMap hm b).obj ((pullbackColourMap hm r).obj s) :=
  squareVector (pullbackColourMap hm q) (pullbackSquare hm w) u

theorem pullVector_eq :
    pullVector w u = squareVector (pullbackColourMap hm q) (pullbackSquare hm w) u :=
  rfl

variable {u}

/-- **Universal vectors** stay universal along a cartesian square, also after tensor products. -/
theorem isUniversalArrowTo_pullVector (hp : IsUniversallyLeftAdjointable p)
    (hp' : SSet.leftFibrations (Prestack.Hom.points p))
    (sq : IsPullback (Prestack.Hom.points q) (Prestack.Hom.points b) (Prestack.Hom.points p)
      (Prestack.Hom.points r)) (hu : (pullbackColourMap hm p).IsUniversalArrowTo u)
    (K : ColoursQCoh hm B) : (pullbackColourMap hm b).IsUniversalArrowTo
      (pullVector w u ▷ (pullbackColourMap hm b).obj K ≫
        μ (pullbackColourMap hm b) ((pullbackColourMap hm r).obj s) K) := by
  obtain ⟨e, he⟩ := exists_pullbackSquare_app w s
  exact isUniversalArrowTo_vector (pullbackColourMap hm p) (pullbackColourMap hm q)
    (pullbackColourMap hm r) (pullbackColourMap hm b) (pullbackSquare hm w) he
      (isUniversalArrowTo_eqToHom_tensor hm hp hp' sq hu K e)

end Vectors

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap

/-- Objects for the bounds for the poles along a commutative square. -/
def PoleVectors.pull (D : PoleVectors (pullbackColourMap hm p)) :
    PoleVectors (pullbackColourMap hm b) :=
  D.square (pullbackColourMap hm q) (pullbackSquare hm w)

theorem PoleVectors.pull_eq (D : PoleVectors (pullbackColourMap hm p)) :
    D.pull w = D.square (pullbackColourMap hm q) (pullbackSquare hm w) :=
  rfl

theorem PoleVectors.pull_coef (D : PoleVectors (pullbackColourMap hm p)) (n i : ℤ) :
    (D.pull w).coef n i = pullVector w (D.coef n i) :=
  rfl

theorem PoleVectors.HasSteps.pull {D : PoleVectors (pullbackColourMap hm p)} {s : ColoursQCoh hm S}
    {u : 𝟙_ _ ⟶ (pullbackColourMap hm p).obj s} (h : D.HasSteps u) :
    (D.pull w).HasSteps (pullVector w u) := by
  rw [PoleVectors.pull_eq, pullVector_eq]
  exact HasSteps.square (pullbackColourMap hm q) (pullbackSquare hm w) h

theorem PoleVectors.HasOperator.pull {D : PoleVectors (pullbackColourMap hm p)} {m : ℤ → ℤ → k}
    {e : ℤ} (h : D.HasOperator m e) : (D.pull w).HasOperator m e := by
  rw [PoleVectors.pull_eq]
  exact HasOperator.square (pullbackColourMap hm q) (pullbackSquare hm w) h

/-- Objects for the representations along a commutative square. -/
def RepresentationVectors.pull {H : Type u} [CommRing H] [HopfAlgebra k H]
    (R : RepresentationVectors (pullbackColourMap hm p) k H) :
    RepresentationVectors (pullbackColourMap hm b) k H :=
  R.square (pullbackColourMap hm q) (pullbackSquare hm w)

theorem RepresentationVectors.pull_eq {H : Type u} [CommRing H] [HopfAlgebra k H]
    (R : RepresentationVectors (pullbackColourMap hm p) k H) :
    R.pull w = R.square (pullbackColourMap hm q) (pullbackSquare hm w) :=
  rfl

/-- Maps from a bundle at a point are given by their values on coordinates of the bundle. -/
theorem RepresentationVectors.bijective_pull {H : Type u} [CommRing H] [HopfAlgebra k H]
    {R : RepresentationVectors (pullbackColourMap hm p) k H} {V : FDComod.{u, u} k H} {n : ℕ}
    {c : Module.Basis (Fin n) k V} (hR : ∀ N, Function.Bijective
      fun (g : (pullbackColourMap hm p).obj (R.obj V) ⟶ N) i => R.vector V (c.coord i) ≫ g)
    {s : ColoursQCoh hm B} {u : 𝟙_ _ ⟶ (pullbackColourMap hm b).obj s}
    (hu : ∀ K, (pullbackColourMap hm b).IsUniversalArrowTo
      (u ▷ (pullbackColourMap hm b).obj K ≫ μ (pullbackColourMap hm b) s K)) (M) :
    Function.Bijective fun (φ : (R.pull w).obj V ⊗ s ⟶ M) i =>
      vectorMul (pullbackColourMap hm b) ((R.pull w).vector V (c.coord i)) u ≫
        (pullbackColourMap hm b).map φ := by
  obtain ⟨e, he⟩ := exists_pullbackSquare_app w (R.obj V)
  have : IsIso ((pullbackSquare hm w).app (R.obj V)) := he ▸ inferInstance
  rw [RepresentationVectors.pull_eq]
  exact bijective_square (pullbackColourMap hm q) (pullbackSquare hm w) hR hu M

end SatakeTheory.CoarseFunctor

end
