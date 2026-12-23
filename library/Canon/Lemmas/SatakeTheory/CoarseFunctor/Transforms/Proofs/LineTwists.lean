import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ExponentialModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ExponentialGenerators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PulledProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.UnitCrystal

/-!
# The exponential crystal at sums of functions

A function on an affine scheme pulls a crystal on the line back. The exponential crystal turns sums
of functions into tensor products: on a smooth scheme its inverse images are modules over the
operators with a generator that transforms like the exponential of the function.

## Main definitions

* `SatakeTheory.Transforms.functionTwist`: the inverse image under a function.

## Main results

* `SatakeTheory.Transforms.nonempty_functionTwist_add`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement SSet Simplicial SatakeTheory.CoarseFunctor.Joint
open DerivedCategory (singleFunctor homologyFunctor)
open DerivedGeometry.SmoothCrystals (functionsModule)
open InfinityCat.Operators (underlyingToColoursIso)
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

/-- The inverse image of a crystal on the line under a function. -/
abbrev functionTwist (E : Crystals (affineLine k)) {R : CommAlgCat.{u} k} (r : R) :
    Crystals (schemePoints (testScheme R)) :=
  (atPoint (BasedFunctor.id _) (affineLine.point k R r)).obj E

/-- Inverse images under the images of a function. -/
theorem nonempty_functionTwist_map (E : Crystals (affineLine k)) {R S : CommAlgCat.{u} k}
    (φ : R ⟶ S) (r : R) : Nonempty (functionTwist E (φ.hom r) ≅
      (Crystals.pull (affineMap φ)).obj (functionTwist E r)) := by
  obtain ⟨m, hm⟩ := exists_hom_pointPrestack (X := affineLine k) (affineLine.point k S (φ.hom r))
    (universalPoint S)
  let h : affineLine.point k R r ⟶ affineLine.point k S (φ.hom r) :=
    CategoryOfElements.homMk _ _ φ rfl
  have h' : imageMap (pointPrestack (affineLine.point k S (φ.hom r))) (h ≫ m) = φ :=
    (congrArg (· ≫ _) ((affineLine k).p.map_comp h m)).trans ((Category.assoc _ _ _).trans
      ((congrArg (φ ≫ ·) (hm.trans (universalHom_universalPoint S))).trans (Category.comp_id φ)))
  obtain ⟨i⟩ := Crystals.nonempty_pull_iso_pointPrestack _ (h ≫ m) h'
  exact ⟨i.app E⟩

section Smooth

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : CommAlgCat.{u} k} [Algebra.Smooth k S]

/-- A crystal whose cohomology modules vanish in degrees other than zero is the crystal of the one
in degree zero. -/
theorem nonempty_moduleCrystal_iso {K : Crystals (affinePoints S)}
    {N : ModuleCat.{u} (differentialOperators k S)}
    (hK : ∀ i ≠ 0, IsZero ((pointCohomology (universalPoint S) i).obj K))
    (e : (pointCohomology (universalPoint S) 0).obj K ≅ N) :
    Nonempty ((moduleCrystal S).obj N ≅ K) := by
  let A := Crystals.toStable (affinePoints S) ⋙ chartComplex (universalPoint S)
  have : (A.obj K).IsGE 0 := (DerivedCategory.isGE_iff _ 0).2 fun i hi => hK i hi.ne
  have : (A.obj K).IsLE 0 := (DerivedCategory.isLE_iff _ 0).2 fun i hi => hK i hi.ne'
  obtain ⟨i⟩ := (A.obj K).nonempty_iso_single_homology 0
  obtain ⟨j⟩ := nonempty_chartComplex_moduleCrystal S
  obtain ⟨a⟩ := nonempty_chartComplex_universalPoint S
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤
      StableHomotopy (isStableCategory_qcoh (affinePoints S).deRham) := crystal k S
  have : E.IsEquivalence := isEquivalence_crystal k S
  have : (affineComplex S).IsEquivalence :=
    inferInstanceAs (Crystals.toStable (affinePoints S) ⋙ E.inv).IsEquivalence
  exact ⟨(affineComplex S).preimageIso (a.symm.app _ ≪≫ j.app N ≪≫
    (singleFunctor _ 0).mapIso e.symm ≪≫ i.symm ≪≫ a.app K)⟩

variable {n : ℕ} (c : CoordinateSystem k S (Fin n))

attribute [local instance] functionsModule in
/-- The cohomology modules of the tensor product with the crystal of a module that has an
exponential generator. -/
theorem exists_generatorProducts {t : S} {M : ModuleCat.{u} (differentialOperators k S)} {g : M}
    (hg : IsExponentialGenerator c t g) (F : Crystals (affinePoints S)) (i : ℤ) :
    ∃ τ : (pointCohomology (universalPoint S) i).obj F →+ M →+
      (pointCohomology (universalPoint S) i).obj ((moduleCrystal S).obj M ⊗ F),
        IsOperatorProduct τ := by
  obtain ⟨β⟩ := nonempty_chartComplex_moduleCrystal S
  let K : Discrete PUnit.{1} ⥤ Crystals (affinePoints S) :=
    Functor.fromPUnit ((moduleCrystal S).obj M)
  let κ : Discrete PUnit.{1} ⥤ ModuleCat.{u} (differentialOperators k S) := Functor.fromPUnit M
  let β' : K ⋙ Crystals.toStable (affinePoints S) ⋙ chartComplex (universalPoint S) ≅
      κ ⋙ singleFunctor (ModuleCat.{u} (differentialOperators k S)) 0 :=
    Discrete.natIso fun _ => β.app M
  have hM : Module.Projective S M := .of_equiv hg.equiv
  obtain ⟨τ, -, hτ⟩ := exists_tensorProducts (X := affinePoints S) (w := universalPoint S) c
    (M := K) (κ := κ) (fun _ => hM) β' (add_zero i)
  exact ⟨τ ⟨⟨⟩⟩ F, hτ _ F⟩

/-- **Tensor products of crystals of modules with exponential generators.** -/
theorem nonempty_moduleCrystal_tensor_iso {s t : S}
    {M N T : ModuleCat.{u} (differentialOperators k S)} {g : M} {h : N} {l : T}
    (hg : IsExponentialGenerator c s g) (hh : IsExponentialGenerator c t h)
    (hl : IsExponentialGenerator c (s + t) l) :
    Nonempty ((moduleCrystal S).obj T ≅ (moduleCrystal S).obj M ⊗ (moduleCrystal S).obj N) := by
  obtain ⟨β⟩ := nonempty_chartComplex_moduleCrystal S
  let F : Crystals (affinePoints S) := (moduleCrystal S).obj N
  choose τ hτ using exists_generatorProducts c hg F
  let e (i : ℤ) : (pointCohomology (universalPoint S) i).obj F ≅
      (homologyFunctor _ i).obj ((singleFunctor _ 0).obj N) :=
    (homologyFunctor _ i).mapIso (β.app N)
  let e₀ : N ≅ (pointCohomology (universalPoint S) 0).obj F :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} (differentialOperators k S))
      0).symm.app N ≪≫ (e 0).symm
  have hl' : IsExponentialGenerator c (t + s) l := add_comm s t ▸ hl
  obtain ⟨i⟩ := ((hτ 0).isExponentialGenerator (hh.map_iso e₀) hg).nonempty_iso hl'
  have hz (j : ℤ) (hj : j ≠ 0) : IsZero ((homologyFunctor
      (ModuleCat.{u} (differentialOperators k S)) j).obj ((singleFunctor _ 0).obj N)) :=
    hj.lt_or_gt.elim (fun h => DerivedCategory.isZero_of_isGE _ 0 j h)
      fun h => DerivedCategory.isZero_of_isLE _ 0 j h
  exact nonempty_moduleCrystal_iso (fun j hj => (hτ j).isZero ((hz j hj).of_iso (e j))) i

variable {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (he : IsExponentialCrystal e)

include he

/-- The inverse image of the exponential crystal is the crystal of a module with an exponential
generator. -/
theorem exists_moduleCrystal_iso (t : S) :
    ∃ (M : ModuleCat.{u} (differentialOperators k S)) (g : M), IsExponentialGenerator c t g ∧
      Nonempty ((moduleCrystal S).obj M ≅
        functionTwist ((Crystals.ofStable _).obj (hoObj e)) t) := by
  obtain ⟨M, g, ⟨i⟩, hg, hD⟩ := exists_exponentialModule he.1 c t
  refine ⟨M, g, ⟨hg, hD⟩, ⟨?_⟩⟩
  let f := pointPrestack (affineLine.point k S t)
  let ν : Crystals.ofStable (affineLine k) ⋙ Crystals.pull f ≅ StableHomotopy.map
      (isStableCategory_qcoh _) (isStableCategory_qcoh _) (underlyingPullback (deRhamMap f)) ⋙
        Crystals.ofStable _ :=
    underlyingToColoursIso
      (LanglandsSpectral.isSymmetricMonoidalFunctor_pullback (deRhamMap f))
  exact (Crystals.ofStable (affinePoints S)).mapIso i ≪≫ (ν.app (hoObj e)).symm

end Smooth

section Main

omit [CharZero k] in
/-- Two functions come from an algebra with coordinates. -/
theorem exists_coordinateSystem_map {R : CommAlgCat.{u} k} (r s : R) :
    ∃ (S : CommAlgCat.{u} k) (_ : Algebra.Smooth k S) (_ : CoordinateSystem k S (Fin 2))
      (φ : S ⟶ R) (x y : S), φ.hom x = r ∧ φ.hom y = s :=
  ⟨.of k (MvPolynomial (Fin 2) k), { : Algebra.Smooth k (MvPolynomial (Fin 2) k) },
    ⟨MvPolynomial.X, KaehlerDifferential.mvPolynomialBasis k _,
      KaehlerDifferential.mvPolynomialBasis_apply k _⟩,
    CommAlgCat.ofHom (MvPolynomial.aeval ![r, s]), MvPolynomial.X 0, MvPolynomial.X 1,
    MvPolynomial.aeval_X _ 0, MvPolynomial.aeval_X _ 1⟩

variable {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (he : IsExponentialCrystal e) {R : CommAlgCat.{u} k}

include he

/-- **The exponential crystal at zero.** -/
theorem nonempty_functionTwist_zero :
    Nonempty (functionTwist ((Crystals.ofStable _).obj (hoObj e)) (0 : R) ≅ 𝟙_ _) := by
  have (R : Type u) [CommRing R] [Algebra k R] : HasDerivedCategory.{u}
      (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  obtain ⟨S, _, c, φ, -⟩ := exists_coordinateSystem_map (0 : R) 0
  obtain ⟨M, g, hg, ⟨i⟩⟩ := exists_moduleCrystal_iso c he 0
  obtain ⟨j⟩ := hg.nonempty_iso (.functions c)
  obtain ⟨a⟩ := nonempty_moduleCrystal_functions_iso S c
  obtain ⟨b⟩ := nonempty_functionTwist_map ((Crystals.ofStable _).obj (hoObj e)) φ 0
  exact ⟨eqToIso (congrArg (functionTwist _) (map_zero φ.hom).symm) ≪≫ b ≪≫
    (Crystals.pull (affineMap φ)).mapIso (i.symm ≪≫ (moduleCrystal S).mapIso j ≪≫ a) ≪≫
      (Functor.Monoidal.εIso (Crystals.pull (affineMap φ))).symm⟩

/-- **The exponential crystal at a sum of functions.** -/
theorem nonempty_functionTwist_add (r s : R) :
    Nonempty (functionTwist ((Crystals.ofStable _).obj (hoObj e)) (r + s) ≅
      functionTwist ((Crystals.ofStable _).obj (hoObj e)) r ⊗
        functionTwist ((Crystals.ofStable _).obj (hoObj e)) s) := by
  have (R : Type u) [CommRing R] [Algebra k R] : HasDerivedCategory.{u}
      (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  obtain ⟨S, _, c, φ, x, y, rfl, rfl⟩ := exists_coordinateSystem_map r s
  obtain ⟨M, g, hg, ⟨i⟩⟩ := exists_moduleCrystal_iso c he x
  obtain ⟨N, h, hh, ⟨j⟩⟩ := exists_moduleCrystal_iso c he y
  obtain ⟨T, l, hl, ⟨m⟩⟩ := exists_moduleCrystal_iso c he (x + y)
  obtain ⟨a⟩ := nonempty_moduleCrystal_tensor_iso c hg hh hl
  let b (t : S) := (nonempty_functionTwist_map ((Crystals.ofStable _).obj (hoObj e)) φ t).some
  exact ⟨eqToIso (congrArg (functionTwist _) (map_add φ.hom x y).symm) ≪≫ b (x + y) ≪≫
    (Crystals.pull (affineMap φ)).mapIso (m.symm ≪≫ a ≪≫ (i ⊗ᵢ j)) ≪≫
      (Functor.Monoidal.μIso (Crystals.pull (affineMap φ)) _ _).symm ≪≫
        ((b x).symm ⊗ᵢ (b y).symm)⟩

end Main

end SatakeTheory.Transforms

end
