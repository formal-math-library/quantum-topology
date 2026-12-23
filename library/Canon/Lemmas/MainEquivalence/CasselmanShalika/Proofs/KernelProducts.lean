import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SeveralOrbits

/-!
# Vanishing of Whittaker coefficients for products of kernels

At finitely many points of a curve take universal loops in `N`, with poles of bounded order, and at
each of the points the crystal of an object of the Satake category, at the difference of a given
loop and the universal one. The product of these crystals has no coefficient for the sum of all
residues if one of the given loops is off the orbit where the convolution of its object with the
exponential lives.

## Main results

* `SatakeTheory.MainEquivalence.isZero_colourCoefficient_prod`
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

namespace SatakeTheory.MainEquivalence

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
/-- **Products of kernels**, one at each of the points, times a crystal that does not depend on the
universal loops, have no coefficient for the sum of all residues, if one of the loops `g` is nowhere
in its orbit. -/
theorem isZero_colourCoefficient_prod
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e)) 0 W)
    {J : Type u} [Fintype J] {V : J → ρ.SatakeCategory P} {r : J}
    {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : IsConvolution L (V r) 1 Φ) {κ : X →+ ℤ} (hκ' : ∀ j ∈ b.support, 0 ≤ D.P.root' j κ)
    (hκ : zeroColours (Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height κ).obj z ⟶ Q)}) (Φ.obj W))
    {c : J → ℕ} (hc : 1 ≤ c r)
    {S : CommAlgCat.{u} k} [Algebra.Smooth k S] {g : J → LoopGroup k H S}
    (hg : (⟨S, fun _ => g r⟩ : FramedChain k H 1) ∈ Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b (c r • b.height) κ).obj z ⟶ Q)})
    {Z : ClassicalPrestack k} {w : Z.obj} [Algebra.Smooth k (Z.p.obj w)]
    (a : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (c j • b.height) (0 : X →+ ℤ)) S) ≅
      Z.p.obj w) {f : S ⟶ Z.p.obj w}
    (hf : CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ a.hom = f) (φ : S)
    {T : sheafColours Z.deRham} {N : sheafColours (ofFunctor (coyoneda.obj (op S))).deRham}
    (i : toSkeleton ((colourPullback (deRhamMap (pointsTo w))).obj T) =
      toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map f.op)))).obj N) *
      ∏ j, (toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
        ⟨_, ![(DiscChange.ofUnit f 1).loops H (g j),
          (DiscChange.ofUnit (CommAlgCat.ofHom ((MvPolynomial.rename (Sigma.mk j)).restrictScalars
            k) ≫ a.hom) 1).loops H (D.orbitLoop b (c j • b.height) 0 S)]⟩))).obj
              (satakeKernel L (V j))) : SheafClasses _)) :
    IsZero ((colourCoefficient w f (a.hom (MvPolynomial.C φ + ∑ j,
      MvPolynomial.rename (Sigma.mk j) (D.residueCharacter b (c j • b.height) 0 S)))).obj T) := by
  classical
  let I (j : J) := D.OrbitIndex b (c j • b.height) (0 : X →+ ℤ)
  -- the polynomials in the variables of the other labels
  let B : CommAlgCat.{u} k := .of k (MvPolynomial (Σ j : {j // j ≠ r}, I j) S)
  let m : B ⟶ Z.p.obj w := CommAlgCat.ofHom ((MvPolynomial.rename fun x : Σ j : {j // j ≠ r}, I j =>
    (⟨x.1.1, x.2⟩ : Σ j, I j)).restrictScalars k) ≫ a.hom
  let s : S ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _)
  let n (j : {j // j ≠ r}) : CommAlgCat.of k (MvPolynomial (I j) S) ⟶ B :=
    CommAlgCat.ofHom ((MvPolynomial.rename fun x =>
      (⟨j, x⟩ : Σ j : {j // j ≠ r}, I j)).restrictScalars k)
  let n' (j : J) : CommAlgCat.of k (MvPolynomial (I j) S) ⟶ Z.p.obj w :=
    CommAlgCat.ofHom ((MvPolynomial.rename (Sigma.mk j)).restrictScalars k) ≫ a.hom
  have hs : s ≫ m = f := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.hom)
    (CommAlgCat.hom_ext (AlgHom.ext fun x => MvPolynomial.rename_C _ x))).trans hf)
  have hn (j : {j // j ≠ r}) : n j ≫ m = n' j :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.hom) (CommAlgCat.hom_ext (AlgHom.ext fun x =>
      MvPolynomial.rename_rename _ _ x)))
  have hl {A A' A'' : CommAlgCat.{u} k} {φ : A ⟶ A'} {χ : A' ⟶ A''} {ψ : A ⟶ A''} 
      (h : φ ≫ χ = ψ) (l : LoopGroup k H A) : ((DiscChange.ofUnit ψ 1).loops H l)⁻¹ *
        (DiscChange.ofUnit χ 1).loops H ((DiscChange.ofUnit φ 1).loops H l) = 1 := by
    rw [← h, DiscChange.ofUnit_comp_one, DiscChange.loops_comp, inv_mul_cancel]
  -- the kernels at the loops over an algebra
  let K {A : CommAlgCat.{u} k} (j : J) (σ : S ⟶ A)
      (τ : CommAlgCat.of k (MvPolynomial (I j) S) ⟶ A) :
      SheafClasses (ofFunctor (coyoneda.obj (op A))).deRham :=
    toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
      ⟨A, ![(DiscChange.ofUnit σ 1).loops H (g j), (DiscChange.ofUnit τ 1).loops H
        (D.orbitLoop b (c j • b.height) 0 S)]⟩))).obj (satakeKernel L (V j)))
  let q := Prestack.pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map m.op)))
  have hK (j : {j // j ≠ r}) : q (K j s (n j)) = K j f (n' j) :=
    (Tori.toSkeleton_colourPullback _ _).symm.trans (Prestack.toSkeleton_eq_toSkeleton_iff.2
      (nonempty_satakeKernel_iso L (V j) m 1 (Fin.forall_fin_two.2 ⟨by
        rw [mul_one, ← DiscChange.loops_ofUnit_one]
        exact (hl hs _) ▸ one_mem _, by
        rw [mul_one, ← DiscChange.loops_ofUnit_one]
        exact (hl (hn j) _) ▸ one_mem _⟩)))
  obtain ⟨N', hN'⟩ := Quotient.exists_rep (Prestack.pullbackClass (deRhamMap (ofFunctorMap
    (coyoneda.map s.op))) (toSkeleton N) * ∏ j : {j // j ≠ r}, K j s (n j))
  have hN : q (Prestack.pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map s.op)))
      (toSkeleton N)) = toSkeleton ((colourPullback (deRhamMap (ofFunctorMap
        (coyoneda.map f.op)))).obj N) := by
    rw [Tori.toSkeleton_colourPullback, ← hs]
    exact Prestack.pullbackClass_pullbackClass _ _ _
  refine isZero_colourCoefficient_orbits hH R hroot hev htor hlpos he hW hΦ hκ' hκ hc hg a hf φ
    (N := N') (Prestack.toSkeleton_eq_toSkeleton_iff.1 (Eq.trans (b := _ * ∏ j, K j f (n' j)) i
      (.trans ?_ (Skeleton.toSkeleton_tensorObj _ _).symm))).some
  refine (congrArg _ (Fintype.prod_eq_mul_prod_subtype_ne _ r)).trans ((mul_left_comm _ _ _).trans
    (congrArg (K r f (n' r) * ·) ?_))
  refine .trans ?_ ((congrArg q hN'.symm).trans (Tori.toSkeleton_colourPullback _ N').symm)
  rw [map_mul, map_prod]
  exact congrArg₂ (· * ·) hN.symm (Finset.prod_congr rfl fun j _ => (hK j).symm)

end SatakeTheory.MainEquivalence

end
