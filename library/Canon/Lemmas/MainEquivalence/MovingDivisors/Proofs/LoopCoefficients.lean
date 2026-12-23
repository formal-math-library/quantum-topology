import Canon.Lemmas.MainEquivalence.MovingDivisors.FamilyProducts.BaseChange
import Canon.Lemmas.MainEquivalence.MovingDivisors.PolynomialPushouts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FamilyValues
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.UniversalValues

/-!
# Kernels without coefficients

Let the pairs of a family come from the first points by given loops and universal loops of `N`, and
let the values of a kernel there be products of kernels. If the given loops are not all in the
orbits where the convolutions with the exponential live, the kernel has no coefficients over an
extension of the parameters.

## Main results

* `SatakeTheory.MainEquivalence.exists_isZero_kernelCoefficient_of_avoiding`: one loop is nowhere in
  its orbit.
* `SatakeTheory.MainEquivalence.exists_isZero_kernelCoefficient_of_loops`: over each extension one
  loop is not in its orbit.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
  LanglandsStatement LanglandsSatake MainEquivalence
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh SheafClasses)
open SSet (hoObj)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

/-- Injective maps of algebras under a composition with the image of a morphism. -/
theorem injective_map_comp {k : Type u} [CommRing k] {Y U : ClassicalPrestack k}
    {F : Y.toBasedCategory ⥤ᵇ U.toBasedCategory} {y y' : Y.obj} {x : U.obj} {m : x ⟶ F.obj y}
    (hm : Function.Injective (U.p.map m).hom) {n : y ⟶ y'}
    (hn : Function.Injective (Y.p.map n).hom) :
    Function.Injective (U.p.map (m ≫ F.map n)).hom := by
  have hF : U.p.IsHomLift (Y.p.map n) (F.map n) := (F.isHomLift_iff _ _).2 inferInstance
  have he {A B : CommAlgCat.{u} k} (e : A = B) : Function.Injective (eqToHom e).hom := by
    subst e
    exact Function.injective_id
  rw [Functor.map_comp, IsHomLift.fac' U.p (Y.p.map n) (F.map n)]
  exact ((he _).comp (hn.comp (he _))).comp hm

/-- The loops of a commutative square of maps. -/
theorem loops_eq_of_comp_eq {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
    {A B B' C : CommAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C}
    (h : f ≫ g = f' ≫ g') (l : LoopGroup k H A) :
    (DiscChange.ofUnit (f ≫ g) 1).loops H l =
      (DiscChange.ofUnit g' 1).loops H ((DiscChange.ofUnit f' 1).loops H l) := by
  rw [h, DiscChange.ofUnit_comp_one, DiscChange.loops_comp]

section Families

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}

/-- The values of a kernel depend only on the loops over the algebra of the value. -/
theorem kernelValue_eq {V : ρ.SatakeCategory P} {A A' A₁ A₁' B : CommAlgCat.{u} k} {f : A ⟶ B}
    {g : LoopGroup k H A} {f' : A' ⟶ B} {g' : LoopGroup k H A'} {f₁ : A₁ ⟶ B}
    {g₁ : LoopGroup k H A₁} {f₁' : A₁' ⟶ B} {g₁' : LoopGroup k H A₁'}
    (h : (DiscChange.ofUnit f 1).loops H g = (DiscChange.ofUnit f₁ 1).loops H g₁)
    (h' : (DiscChange.ofUnit f' 1).loops H g' = (DiscChange.ofUnit f₁' 1).loops H g₁') :
    kernelValue L V f g f' g' = kernelValue L V f₁ g₁ f₁' g₁' := by
  rw [kernelValue, kernelValue, h, h']

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
  {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include hH hroot hev htor hlpos in
/-- **Kernels with the values of products**, over an affine space over the parameters, have no
coefficients over an extension of the parameters over which one of the loops is nowhere in its
orbit. -/
theorem exists_isZero_kernelCoefficient_of_avoiding
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e)) 0 W)
    {J : Type u} [Fintype J] {V : J → ρ.SatakeCategory P} {r : J}
    {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : IsConvolution L (V r) 1 Φ) {κ : X →+ ℤ} (hκ' : ∀ j ∈ b.support, 0 ≤ D.P.root' j κ)
    (hκ : zeroColours (Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height κ).obj z ⟶ Q)}) (Φ.obj W))
    {n : J → ℕ} (hn : 1 ≤ n r) {S : CommAlgCat.{u} k} {T₁ T₂ Y : ClassicalPrestack k}
    {τ₁ : T₁.toBasedCategory ⥤ᵇ Y.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {b₀ : (affineBase S).toBasedCategory ⥤ᵇ Y.toBasedCategory} {q : (fiberProduct τ₁ b₀).obj}
    {z : (fiberProduct τ₂ b₀).obj} (c : FamilyProduct q z) {B : CommAlgCat.{u} k}
    [Algebra.Smooth k B] [Nontrivial B] {f : (fiberProduct τ₁ b₀).p.obj q ⟶ B}
    (hf : Function.Injective f.hom)
    {h : J → LoopGroup k H ((fiberProduct τ₁ b₀).p.obj q)}
    (hg : (⟨B, fun _ => (DiscChange.ofUnit f 1).loops H (h r)⟩ : FramedChain k H 1) ∈
      Kashiwara.avoiding (framedChains k H 1)
        {Q | ∃ z, Nonempty ((orbitPoint D b (n r • b.height) κ).obj z ⟶ Q)}) {d : ℕ}
    (a : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (n j • b.height) (0 : X →+ ℤ))
      (MvPolynomial (Fin d) ((fiberProduct τ₁ b₀).p.obj q))) ≅ (fiberProduct τ₁ τ₂).p.obj c.pair)
    (ha : CommAlgCat.ofHom (IsScalarTower.toAlgHom k ((fiberProduct τ₁ b₀).p.obj q) _) ≫ a.hom =
      c.fromLeft) {φ : (fiberProduct τ₁ b₀).p.obj q} {ψ : T₂.p.obj z.fst}
    (hψ : c.fromRight ψ = a.hom (MvPolynomial.C (MvPolynomial.C φ) + ∑ j,
      MvPolynomial.rename (Sigma.mk j) (D.residueCharacter b (n j • b.height) 0 _)))
    {K : sheafColours (fiberProduct τ₁ τ₂).deRham}
    {N : sheafColours (ofFunctor (coyoneda.obj (op B))).deRham}
    (i : ∀ {w : (fiberProduct τ₁ τ₂).obj} (m : c.pair ⟶ w) (r : B ⟶ (fiberProduct τ₁ τ₂).p.obj w),
      c.fromLeft ≫ (fiberProduct τ₁ τ₂).p.map m = f ≫ r →
        ∃ Y, (toSkeleton Y : SheafClasses _) =
          toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map r.op)))).obj N) *
          ∏ j, kernelValue L (V j) (c.fromLeft ≫ (fiberProduct τ₁ τ₂).p.map m) (h j)
            (CommAlgCat.ofHom ((MvPolynomial.rename (R := MvPolynomial (Fin d)
              ((fiberProduct τ₁ b₀).p.obj q)) (Sigma.mk j)).restrictScalars k) ≫ a.hom ≫
                (fiberProduct τ₁ τ₂).p.map m) (D.orbitLoop b (n j • b.height) 0 _) ∧
          Nonempty (Retract ((colourPullback (deRhamMap (pointsTo w))).obj K) Y))
    {U : ClassicalPrestack k} (F : (fiberProduct τ₁ b₀).toBasedCategory ⥤ᵇ U.toBasedCategory)
    {x : U.obj} (μ : x ⟶ F.obj q) (hμ : Function.Injective (U.p.map μ).hom) :
    ∃ (q' : (fiberProduct τ₁ b₀).obj) (μ' : x ⟶ F.obj q') (c' : FamilyProduct q' z)
      (_ : Algebra.Smooth k (T₁.p.obj q'.fst))
      (_ : Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj c'.pair)), Nontrivial (T₁.p.obj q'.fst) ∧
        Function.Injective (U.p.map μ').hom ∧ ∀ A, IsZero ((kernelCoefficient K c' ψ).obj A) := by
  let Z := fiberProduct τ₁ b₀
  obtain ⟨q', ν, hν⟩ := Z.exists_lift q f
  obtain rfl : Z.p.obj q' = B := @IsHomLift.codomain_eq _ _ _ _ Z.p _ _ _ _ f ν hν
  obtain rfl : f = Z.p.map ν := @IsHomLift.eq_of_isHomLift _ _ _ _ Z.p _ _ f ν hν
  obtain ⟨c', m', h₁, h₂, hp⟩ := c.exists_baseChange ν
  obtain ⟨a', ha', hm⟩ := CommAlgCat.exists_iso_mvPolynomial hp a ha
  have hB : Algebra.Smooth k (T₁.p.obj q'.fst) := ‹Algebra.Smooth k (Z.p.obj q')›
  have hc' : Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj c'.pair) :=
    CommAlgCat.smooth_of_iso_mvPolynomial a'
  refine ⟨q', μ ≫ F.map ν, c', hB, hc', ‹Nontrivial (Z.p.obj q')›, injective_map_comp hμ hf, ?_⟩
  obtain ⟨Y, hY, ⟨s⟩⟩ := i ((pairsOver _ _ b₀).map m') c'.fromLeft hp.w.symm
  intro A
  have hψ' : c'.fromRight ψ = a'.hom (MvPolynomial.C (MvPolynomial.C (Z.p.map ν φ)) + ∑ j,
      MvPolynomial.rename (Sigma.mk j) (D.residueCharacter b (n j • b.height) 0 _)) :=
    (congr($(FamilyProduct.fromRight_eq h₂) ψ)).trans ((congrArg (Z.p.map m'.fst) hψ).trans
      (D.sum_residueCharacter_eq b hm φ))
  have h := isZero_colourCoefficient_prod_affineSpace hH R hroot hev htor hlpos he hW hΦ hκ' hκ hn
    (g := fun j => (DiscChange.ofUnit (Z.p.map ν) 1).loops H (h j)) hg (Z := affineBase _)
    (w := basePoint ((fiberProduct τ₁ τ₂).p.obj c'.pair)) a' ha'
    (MvPolynomial.C (Z.p.map ν φ)) (c'.toSkeleton_tensorObj A (hY.trans (congrArg (_ * ·)
      (Finset.prod_congr rfl fun j _ => kernelValue_eq (loops_eq_of_comp_eq hp.w.symm (h j))
        (D.loops_rename_orbitLoop_eq b hm j)))))
  exact c'.isZero_kernelCoefficient s hψ' h

end Families

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) [Algebra.Smooth k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Finite ι]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base} {P : Pinning k H Λ}
  (R : RootDecomposition P.toBorelTorus.torus D.P) (hD : D.torus = P.torus)
  (hb : P.HasBasedRootDatum D.P b) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} {L : StackLine (bunStack X (hopfGroup k H))}
  {ρ : MatrixRealisation k H}
  {hP : ∀ N M, ρ.IsSatakeModule P.toBorelTorus N M → ρ.IsSatakeModule P.toBorelTorus (N + 1)
    ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {C : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include hG R hD hb hroot hev hlpos in
/-- **Kernels at universal loops** have no coefficients over an extension of the parameters, if over
each extension one of the given loops is not in its orbit. -/
theorem exists_isZero_kernelCoefficient_of_loops
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (SSet.hoObj e)) 0 W)
    {V : ℕ → ρ.SatakeCategory P.toBorelTorus}
    {Φ : ℕ → sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : ∀ n, IsConvolution C (V n) 1 (Φ n)) {κ : Λ →+ ℤ}
    (hκ' : ∀ j ∈ b.support, 0 ≤ D.P.root' j κ)
    (hκ : ∀ n, zeroColours (Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height (n • κ)).obj z ⟶ Q)}) ((Φ n).obj W))
    {K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
    (hK : HasProductValues C D s V K) {S' : CommAlgCat.{u} k}
    {b₀ : (affineBase S').toBasedCategory ⥤ᵇ
      (partialBundles s.partToBase (hopfGroup k H)).toBasedCategory}
    {q z : (fiberProduct (restrictRoots L s.partToBase s.partToCurve) b₀).obj}
    (c : FamilyProduct q z) [Algebra.Smooth k q.fst.point.fst.algebra]
    [IsDomain q.fst.point.fst.algebra] {J : Type u} [Fintype J] {n : J → ℕ} (hn : ∀ j, 0 < n j)
    {l : ℕ} (hl : 0 < l) {m : J → ι → ℤ} (hm : ∀ j, m j = (n j * l) • b.height)
    {G : J → FramedPoint q.fst.point.fst} (hG' : AreApart (fun j => (G j).point))
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map (rootStructure q.fst).op)).HasZeros
        (fun i : Σ j, Fin (n j) => (G i.1).point))
    {h : J → LoopGroup k H q.fst.point.fst.algebra} {d : ℕ}
    (e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (m j) (0 : Λ →+ ℤ))
      (MvPolynomial (Fin d) q.fst.point.fst.algebra)) ≅ c.pair.fst.point.fst.algebra)
    (he' : CommAlgCat.ofHom (IsScalarTower.toAlgHom k q.fst.point.fst.algebra _) ≫ e.hom =
      c.left.fst.point.fst.map)
    (hmod : PartialBundle.HasLoops (secondArrow s (w := c.pair) c.left.fst) G (fun j =>
        ((DiscChange.ofUnit (c.left.fst.point.fst.map ≫ c.pair.iso.hom.map) 1).loops H (h j))⁻¹ *
          (DiscChange.ofUnit (CommAlgCat.ofHom ((MvPolynomial.rename (R := MvPolynomial (Fin d)
            q.fst.point.fst.algebra) (Sigma.mk j)).restrictScalars k) ≫ e.hom ≫ c.pair.iso.hom.map)
              1).loops H (D.orbitLoop b (m j) 0 _)))
    {ψ : (squareRootGerbe (lineOver L S)).p.obj z.fst} {φ : q.fst.point.fst.algebra}
    (hψ : c.fromRight ψ = e.hom (MvPolynomial.C (MvPolynomial.C φ) + ∑ j,
      MvPolynomial.rename (Sigma.mk j) (D.residueCharacter b (m j) 0 _)))
    (hoff : ∀ {B : CommAlgCat.{u} k} (f : q.fst.point.fst.algebra ⟶ B), Nontrivial B →
      _root_.IsReduced B → ∃ j, ∀ z, IsEmpty ((orbitPoint D b (m j) (n j • κ)).obj z ⟶
        (⟨B, fun _ => (DiscChange.ofUnit f 1).loops H (h j)⟩ : FramedChain k H 1)))
    {U : ClassicalPrestack k} (F : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      b₀).toBasedCategory ⥤ᵇ U.toBasedCategory) {x : U.obj} (μ : x ⟶ F.obj q)
    (hμ : Function.Injective (U.p.map μ).hom) :
    ∃ (q' : (fiberProduct (restrictRoots L s.partToBase s.partToCurve) b₀).obj) (μ' : x ⟶ F.obj q')
      (c' : FamilyProduct q' z)
      (_ : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj q'.fst))
      (_ : Algebra.Smooth k ((fiberProduct _ _).p.obj c'.pair)),
        Nontrivial ((squareRootGerbe (lineOver L S)).p.obj q'.fst) ∧
          Function.Injective (U.p.map μ').hom ∧
            ∀ A, IsZero ((kernelCoefficient K c' ψ).obj A) := by
  obtain rfl : m = fun j => (n j * l) • b.height := funext hm
  obtain ⟨B, f, N, r, hB, hB', hf, hr, hN⟩ := hK.exists_avoiding hG R hD hb hroot hev hlpos
    hn hG' hz e he' hmod hoff
  have h₁ : ∀ j ∈ b.support, 0 ≤ D.P.root' j (n r • κ) := fun j hj =>
    (map_nsmul (D.P.root' j) _ _).symm ▸ nsmul_nonneg (hκ' j hj) _
  exact (exists_isZero_kernelCoefficient_of_avoiding hG R hroot hev hD hlpos he hW
    (V := fun j => V (n j)) (hΦ (n r)) h₁ (hκ (n r)) (n := fun j => n j * l) (Nat.mul_pos (hn r) hl)
    c hf hr e he' hψ (K := K) (N := N) hN F μ hμ :)

end SatakeTheory.MainEquivalence

end
