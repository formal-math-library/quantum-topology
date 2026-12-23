import Canon.Lemmas.MainEquivalence.CasselmanShalika.HigherPoles
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.KernelPairs
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.LocalVanishing
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.TranslatedOrbits
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ResidueValues
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SmallerBase

/-!
# Vanishing of Whittaker coefficients for higher poles

The convolution of an object `V` of the Satake category with the exponential on the orbit of `1` is
zero off one orbit of the loops in `N`.  At a loop `g` off this orbit, the crystal of `V` has no
Whittaker coefficient: its integral at `g⁻¹ n` over the loops `n` in `N` with poles of order at most
`c ht β` along the positive roots `β`, against the exponential of the sum of the residues, is zero.

For `c = 1` this is the vanishing along the orbit of `1`.  In general `n` is a product `u n'`, where
`n'` is in that orbit and the coordinates of `u` are coefficients.

## Main results

* `SatakeTheory.MainEquivalence.isZero_coefficient_residues`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry
  LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel LanglandsStatement LanglandsSatake
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctor ofFunctorMap)
open DerivedGeometry.Prestack (QCoh)
open ClassicalLanglands (pushforwardDModule)
open SSet (hoObj)
open LaurentSeries (mapCoeffAlgHom)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

open CoarseFunctor (hoPull)
open InfinityCat.Operators (underlyingToColoursIso)
open CoarseFunctor.Joint (coefficient isZero_coefficient_comp nonempty_hoPull_coefficient_iso)

section Spectra

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images along the maps of spectra of a commutative square. -/
theorem colourPullback_square {A A' A'' C : CommAlgCat.{u} k} {f : A ⟶ A'} {g : A' ⟶ C}
    {f' : A ⟶ A''} {g' : A'' ⟶ C} (h : f ≫ g = f' ≫ g')
    (N : sheafColours (ofFunctor (coyoneda.obj (op A))).deRham) :
    (colourPullback (deRhamMap (ofFunctorMap (coyoneda.map g.op)))).obj
        ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map f.op)))).obj N) =
      (colourPullback (deRhamMap (ofFunctorMap (coyoneda.map g'.op)))).obj
        ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map f'.op)))).obj N) := by
  have key {A₁ : CommAlgCat.{u} k} (a : A ⟶ A₁) (b : A₁ ⟶ C) :
      (ofFunctorMap (coyoneda.map b.op)).comp (ofFunctorMap (coyoneda.map a.op)) =
        ofFunctorMap (coyoneda.map (a ≫ b).op) := by
    rw [op_comp, Functor.map_comp]
    rfl
  rw [← colourPullback_deRhamMap_comp_obj, ← colourPullback_deRhamMap_comp_obj, key, key, h]

/-- Coefficients on the spectrum of an algebra and on that of an isomorphic one. -/
theorem isZero_coefficient_of_bijective
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {A A' : CommAlgCat.{u} k} {f : A ⟶ A'} (hf : Function.Bijective f.hom)
    [Algebra.Smooth k ((ofFunctor (coyoneda.obj (op A))).p.obj ⟨_, 𝟙 _⟩)]
    [Algebra.Smooth k ((ofFunctor (coyoneda.obj (op A'))).p.obj ⟨_, 𝟙 _⟩)]
    {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] {g : S →ₐ[k] A} {ψ : A}
    {T : StableHomotopy (Prestack.isStableCategory_qcoh (ofFunctor (coyoneda.obj (op A))).deRham)}
    (h : IsZero ((coefficient (⟨_, 𝟙 _⟩ : (ofFunctor (coyoneda.obj (op A'))).obj) (f.hom.comp g)
      (f.hom ψ)).obj ((hoPull (deRhamMap (ofFunctorMap (coyoneda.map f.op)))).obj T))) :
    IsZero ((coefficient (⟨_, 𝟙 _⟩ : (ofFunctor (coyoneda.obj (op A))).obj) g ψ).obj T) := by
  let x : (ofFunctor (coyoneda.obj (op A'))).obj := ⟨_, 𝟙 _⟩
  let y : (ofFunctor (coyoneda.obj (op A))).obj := ⟨_, 𝟙 _⟩
  let m : y ⟶ (ofFunctorMap (coyoneda.map f.op)).obj x := CategoryOfElements.homMk _ _ f
    ((Category.id_comp f).trans (Category.comp_id f).symm :)
  obtain ⟨i⟩ := nonempty_hoPull_coefficient_iso (ofFunctorMap (coyoneda.map f.op)) m (φ := f)
    (hφ := IsHomLift.map (ofFunctor (coyoneda.obj (op A))).p m) hf (f := g) (ψ := ψ) rfl rfl
  exact h.of_iso (i.symm.app T)

end Spectra

attribute [local instance 0] HahnSeries.instAlgebra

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
/-- **Local vanishing for higher poles.**  The convolution `Φ W` of `V` with the Whittaker crystal
`W` of `1` is zero off the orbit of `t ^ κ`, the loop `g` over `B` is nowhere in this orbit, and `n`
is the universal loop in `N` with poles of order at most `c ht β`.  Then the crystal of `V` at
`g⁻¹ n`, times any crystal on `Spec B`, has no coefficient over `B` for the sum of the residues. -/
theorem isZero_coefficient_residues
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e)) 0 W)
    {V : ρ.SatakeCategory P}
    {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : IsConvolution L V 1 Φ) {κ : X →+ ℤ} (hκ' : ∀ j ∈ b.support, 0 ≤ D.P.root' j κ)
    (hκ : zeroColours (Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height κ).obj z ⟶ Q)}) (Φ.obj W)) {c : ℕ} (hc : 1 ≤ c)
    {B : CommAlgCat.{u} k} [Algebra.Smooth k B] {g : LoopGroup k H B}
    (hg : (⟨B, fun _ => g⟩ : FramedChain k H 1) ∈ Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b (c • b.height) κ).obj z ⟶ Q)})
    [Algebra.Smooth k ((ofFunctor (coyoneda.obj (op (.of k (MvPolynomial
      (D.OrbitIndex b (c • b.height) (0 : X →+ ℤ)) B))))).p.obj ⟨_, 𝟙 _⟩)]
    {T : StableHomotopy (Prestack.isStableCategory_qcoh (ofFunctor (coyoneda.obj
      (op (.of k (MvPolynomial (D.OrbitIndex b (c • b.height) (0 : X →+ ℤ)) B))))).deRham)}
    {N : sheafColours (ofFunctor (coyoneda.obj (op B))).deRham}
    (i : (toSheafColours _).obj T ≅ (colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
        ⟨_, ![(DiscChange.ofUnit (toOrbit D b (c • b.height) 0 B) 1).loops H g,
          D.orbitLoop b (c • b.height) 0 B]⟩))).obj (satakeKernel L V) ⊗
      (colourPullback (deRhamMap (ofFunctorMap
        (coyoneda.map (toOrbit D b (c • b.height) 0 B).op)))).obj N) :
    IsZero ((coefficient (⟨_, 𝟙 _⟩ : (ofFunctor (coyoneda.obj
      (op (.of k (MvPolynomial (D.OrbitIndex b (c • b.height) (0 : X →+ ℤ)) B))))).obj)
        (toOrbit D b (c • b.height) 0 B).hom (D.residueCharacter b (c • b.height) 0 B)).obj T) := by
  have := hH.1
  obtain ⟨I, _, u, hu, e', he', hψ⟩ := exists_orbitLoop_smul R hroot hev htor hlpos hc (D := D)
  obtain ⟨f, hf⟩ := hu κ hκ'
  obtain ⟨e₁, he₁⟩ := MvPolynomial.exists_algEquiv_map B e'
  let B' : CommAlgCat.{u} k := .of k (MvPolynomial I B)
  let ν : MvPolynomial I k →ₐ[k] MvPolynomial I B := MvPolynomial.mapAlgHom (Algebra.ofId k B)
  let j : B →ₐ[k] MvPolynomial I B := IsScalarTower.toAlgHom k B _
  let g' := (pointsMap k H (mapCoeffAlgHom ν) u)⁻¹ * pointsMap k H (mapCoeffAlgHom j) g
  have hg' : IsZero ((colourPullback (deRhamMap (LoopFamily.ofLoop (A := B') g').point)).obj
      (Φ.obj W)) :=
    (isZero_colourPullback_iff _).2 (zeroColours_anti (by
      rintro _ ⟨z, rfl⟩
      exact mem_avoiding_of_reachedBy hf hg ⟨z, ⟨𝟙 _⟩⟩) hκ)
  have hs (A : Type u) [CommRing A] (J : Type u) [Finite J] : Algebra.Smooth A (MvPolynomial J A) :=
    ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k B' := .comp k B (MvPolynomial I B)
  have : Algebra.Smooth k ((ofFunctor (coyoneda.obj (op (.of k (MvPolynomial
      (D.OrbitIndex b b.height (0 : X →+ ℤ)) B'))))).p.obj ⟨_, 𝟙 _⟩) :=
    .comp k B' (MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) B')
  let f₁ : CommAlgCat.of k (MvPolynomial (D.OrbitIndex b (c • b.height) (0 : X →+ ℤ)) B) ⟶
      .of k (MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) B') :=
    CommAlgCat.ofHom (e₁.toAlgHom.restrictScalars k)
  let F := ofFunctorMap (coyoneda.map f₁.op)
  have h₁ : f₁.hom.comp (toOrbit D b (c • b.height) 0 B).hom =
      (toOrbit D b b.height 0 B').hom.comp j := AlgHom.ext fun x => e₁.commutes x
  obtain ⟨a⟩ := nonempty_satakeKernel_iso L V f₁
    (l := ![(DiscChange.ofUnit (toOrbit D b (c • b.height) 0 B) 1).loops H g,
      D.orbitLoop b (c • b.height) 0 B])
    (l' := ![(DiscChange.ofUnit (toOrbit D b b.height 0 B') 1).loops H g',
      D.orbitLoop b b.height 0 B'])
    (pointsMap k H (mapCoeffAlgHom (toOrbit D b b.height 0 B').hom)
      (pointsMap k H (mapCoeffAlgHom ν) u))⁻¹ (Fin.forall_fin_two.2 ⟨by
        have h := (pointsMap_mapCoeff_eq h₁ g).trans (pointsMap_mapCoeff_eq rfl g).symm
        simp only [Matrix.cons_val_zero]
        rw [DiscChange.loops_ofUnit_one, DiscChange.loops_ofUnit_one, h, map_mul, map_inv,
          mul_assoc, inv_mul_cancel]
        exact one_mem _, inv_mul_orbitLoop_mem he' he₁⟩)
  have i' : (toSheafColours _).obj ((hoPull (deRhamMap F)).obj T) ≅
      (colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
        ⟨_, ![(DiscChange.ofUnit (toOrbit D b b.height 0 B') 1).loops H g',
          D.orbitLoop b b.height 0 B']⟩))).obj (satakeKernel L V) ⊗
      (colourPullback (deRhamMap (ofFunctorMap
        (coyoneda.map (toOrbit D b b.height 0 B').op)))).obj
          ((colourPullback (deRhamMap (ofFunctorMap
            (coyoneda.map (CommAlgCat.ofHom j).op)))).obj N) :=
    ((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap F))).app T).symm ≪≫
      (colourPullback (deRhamMap F)).mapIso i ≪≫
      (Functor.Monoidal.μIso (colourPullback (deRhamMap F)) _ _).symm ≪≫
      (a ⊗ᵢ eqToIso (colourPullback_square (f := toOrbit D b (c • b.height) 0 B) (g := f₁)
        (f' := CommAlgCat.ofHom j) (g' := toOrbit D b b.height 0 B') (CommAlgCat.hom_ext h₁) N))
  have key := isZero_coefficient_comp
    (isZero_coefficient_satakeKernel hH R hroot hev htor hlpos he hW hΦ hg' i') j 0
  refine isZero_coefficient_of_bijective (f := f₁) e₁.bijective ?_
  have h₂ : f₁.hom (D.residueCharacter b (c • b.height) 0 B) =
      D.orbitCharacter b b.height 0 B' + (toOrbit D b b.height 0 B').hom 0 := by
    rw [map_zero, add_zero, ← D.map_residueCharacter_eq b (c • b.height) 0
      (f := MvPolynomial.mapAlgHom (Algebra.ofId k B)) (by simp)]
    refine (he₁ _).trans ((congrArg _ hψ).trans (D.map_orbitCharacter_eq b b.height 0 fun i => ?_))
    exact MvPolynomial.map_X _ i
  rw [h₁, h₂]
  exact key

end SatakeTheory.MainEquivalence
