import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.KernelProducts
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SmallerBase

/-!
# Vanishing for products of kernels with more parameters

The product of kernels at universal loops over an affine space over `B` has no coefficient over `B`
if one of the given loops over `B` is nowhere in its orbit.

## Main results

* `HopfAlgebra.CellDatum.sum_residueCharacter_eq`: the sum of all residues of several universal
  loops after a change of coefficients.
* `SatakeTheory.MainEquivalence.isZero_colourCoefficient_prod_affineSpace`: vanishing.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry
  LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel LanglandsStatement LanglandsSatake
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctor ofFunctorMap)
open DerivedGeometry.Prestack (QCoh SheafClasses)
open ClassicalLanglands (pushforwardDModule)
open SSet (hoObj)
open scoped Simplicial

open MvPolynomial in
/-- The values of the sum of all residues of several loops do not depend on the coefficients. -/
theorem HopfAlgebra.CellDatum.sum_residueCharacter_eq {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {ι : Type u} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : CellDatum k H ι X Y) (b : D.P.Base) {J : Type u} [Fintype J] {m : J → ι → ℤ} {ν : Y}
    {A B A' B' : CommAlgCat.{u} k} {f : A ⟶ B} {g : A' ⟶ B'} {d : ℕ}
    {e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (m j) ν) (MvPolynomial (Fin d) A)) ⟶ A'}
    {a : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (m j) ν) (MvPolynomial (Fin d) B)) ⟶ B'}
    (h : CommAlgCat.ofHom (mapAlgHom (mapAlgHom f.hom)) ≫ a = e ≫ g) (φ : A) :
    g (e (C (C φ) + ∑ j, rename (Sigma.mk j) (D.residueCharacter b (m j) ν _) :
      MvPolynomial (Σ j, D.OrbitIndex b (m j) ν) (MvPolynomial (Fin d) A))) =
      a (C (C (f φ)) + ∑ j, rename (Sigma.mk j) (D.residueCharacter b (m j) ν _) :
        MvPolynomial (Σ j, D.OrbitIndex b (m j) ν) (MvPolynomial (Fin d) B)) := by
  let t : MvPolynomial (Fin d) A →ₐ[k] MvPolynomial (Fin d) B := mapAlgHom f.hom
  refine (congr($(h.symm) _)).trans (congrArg a ?_)
  refine (map_add (mapAlgHom t) _ _).trans (congrArg₂ (· + ·) ((map_C _ _).trans
    (congrArg C (map_C _ φ))) ((map_sum (mapAlgHom t) _ _).trans
      (Finset.sum_congr rfl fun j _ => ?_)))
  refine (map_rename _ _ _).trans (congrArg (rename _) ?_)
  exact D.map_residueCharacter_eq b (m j) ν (f := mapAlgHom t) fun i => map_X _ i

namespace SatakeTheory.MainEquivalence

/-- The class of an inverse image along a composition of maps of spectra. -/
theorem toSkeleton_colourPullback_comp {k : Type u} [Field k] [CharZero k]
    {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C)
    (N : sheafColours (ofFunctor (coyoneda.obj (op A))).deRham) :
    (toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map (f ≫ g).op)))).obj N) :
      SheafClasses _) = toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map
        g.op)))).obj ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map f.op)))).obj N)) := by
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback,
    Tori.toSkeleton_colourPullback]
  symm
  exact Prestack.pullbackClass_pullbackClass _ _ _

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include hH hroot hev htor hlpos in
/-- **Products of kernels over an affine space**: there is no coefficient over the algebra below it
if one of the loops over this algebra is nowhere in its orbit. -/
theorem isZero_colourCoefficient_prod_affineSpace
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e)) 0 W)
    {J : Type u} [Fintype J] {V : J → ρ.SatakeCategory P} {r : J}
    {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : IsConvolution L (V r) 1 Φ) {κ : X →+ ℤ} (hκ' : ∀ j ∈ b.support, 0 ≤ D.P.root' j κ)
    (hκ : zeroColours (Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height κ).obj z ⟶ Q)}) (Φ.obj W))
    {c : J → ℕ} (hc : 1 ≤ c r)
    {B : CommAlgCat.{u} k} [Algebra.Smooth k B] {g : J → LoopGroup k H B}
    (hg : (⟨B, fun _ => g r⟩ : FramedChain k H 1) ∈ Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b (c r • b.height) κ).obj z ⟶ Q)}) {d : ℕ}
    {Z : ClassicalPrestack k} {w : Z.obj} [Algebra.Smooth k (Z.p.obj w)]
    (a : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (c j • b.height) (0 : X →+ ℤ))
      (MvPolynomial (Fin d) B)) ≅ Z.p.obj w) {f : B ⟶ Z.p.obj w}
    (hf : CommAlgCat.ofHom (IsScalarTower.toAlgHom k B _) ≫ a.hom = f)
    (φ : MvPolynomial (Fin d) B) {T : sheafColours Z.deRham}
    {N : sheafColours (ofFunctor (coyoneda.obj (op B))).deRham}
    (i : toSkeleton ((colourPullback (deRhamMap (pointsTo w))).obj T) =
      toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map f.op)))).obj N) *
      ∏ j, (toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
        ⟨_, ![(DiscChange.ofUnit f 1).loops H (g j),
          (DiscChange.ofUnit (CommAlgCat.ofHom ((MvPolynomial.rename (Sigma.mk j)).restrictScalars
            k) ≫ a.hom) 1).loops H (D.orbitLoop b (c j • b.height) 0 _)]⟩))).obj
              (satakeKernel L (V j))) : SheafClasses _)) :
    IsZero ((colourCoefficient w f (a.hom (MvPolynomial.C φ + ∑ j,
      MvPolynomial.rename (Sigma.mk j) (D.residueCharacter b (c j • b.height) 0 _)))).obj T) := by
  let S : CommAlgCat.{u} k := .of k (MvPolynomial (Fin d) B)
  let s : B ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B _)
  let f' : S ⟶ Z.p.obj w := CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ a.hom
  have hs : s ≫ f' = f := hf
  have : Algebra.Smooth B (MvPolynomial (Fin d) B) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k S := .comp k B (MvPolynomial (Fin d) B)
  have key := isZero_colourCoefficient_prod hH R hroot hev htor hlpos he hW hΦ hκ' hκ hc
    (g := fun j => (DiscChange.ofUnit s 1).loops H (g j))
    (mem_avoiding_of_hom (FramedChain.toPush (⟨B, fun _ => g r⟩ : FramedChain k H 1) s) hg) a
    (f := f') rfl φ (T := T)
    (N := (colourPullback (deRhamMap (ofFunctorMap (coyoneda.map s.op)))).obj N) ?_
  · have h := CoarseFunctor.Joint.isZero_coefficient_comp key s.hom 0
    rw [map_zero, add_zero] at h
    exact hs ▸ h
  · subst hs
    refine i.trans (congrArg₂ (· * ·) (toSkeleton_colourPullback_comp s f' N)
      (Finset.prod_congr rfl fun j _ => ?_))
    rw [DiscChange.ofUnit_comp_one, DiscChange.loops_comp]

end SatakeTheory.MainEquivalence

end
