import Canon.Lemmas.MainEquivalence.Atlas.CorepresentedValues
import Canon.Lemmas.MainEquivalence.Atlas.Proofs.NaturalVacuum
import Canon.Lemmas.MainEquivalence.Coefficients.ConstantType
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ConstantCoefficient
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FibreProductBundles
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TypeCohomology
import Canon.Lemmas.MainEquivalence.DeepBundles.ConstantAtlas
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.HalfTwistedCoefficients

/-!
# The vacuum coefficient as the cohomology of a coefficient at a type

The vacuum coefficient of half-twisted crystals is a coefficient on the stack of bundles with a
fixed bundle `F` for the maximal torus. These are the bundles for the Borel subgroup of the constant
type `F`, so maps to the vacuum coefficient are the cohomology of the coefficient at this type, on
any free atlas and for any square roots of the line on the bundles for the Borel subgroup.

## Main results

* `SatakeTheory.MainEquivalence.exists_vacuum_cohomology_addEquiv`: the vacuum coefficient.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsStatement Opposite
open HopfAlgebra.BorelTorus LanglandsTheory.BunPicard TensorProduct SatakeTheory MainEquivalence
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.MainEquivalence
open SSet Simplicial
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace CategoryTheory

/-- Natural equivalences follow isomorphisms of composites of functors. -/
theorem exists_natural_addEquiv_of_comp {C Z Z' Z'' : Type*} [Category* C] [Preadditive C]
    [Category* Z] [Category* Z'] [Category* Z''] {c : Z ⥤ C} {O : C} {I : Z ⥤ Z'} {J : Z' ⥤ Z''}
    {K : Z'' ⥤ AddCommGrpCat.{u}} {S' : Z ⥤ AddCommGrpCat.{u}}
    (h : ∃ φ : ∀ N, (O ⟶ c.obj N) ≃+ K.obj (J.obj (I.obj N)), ∀ {N N'} (f : N ⟶ N') (x),
      φ N' (x ≫ c.map f) = K.map (J.map (I.map f)) (φ N x)) (e : Nonempty (I ⋙ J ⋙ K ≅ S')) :
    ∃ φ : ∀ N, (O ⟶ c.obj N) ≃+ S'.obj N, ∀ {N N'} (f : N ⟶ N') (x),
      φ N' (x ≫ c.map f) = S'.map f (φ N x) :=
  exists_natural_addEquiv_of_iso (S := I ⋙ J ⋙ K) h e

end CategoryTheory

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace SatakeTheory.MainEquivalence

/-- Isomorphic families of bundles have inverse maps of their algebras. -/
theorem hom_map_inv_map {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {A B : BunPoint X G} (e : A ≅ B) (t : B.algebra) : e.hom.map (e.inv.map t) = t :=
  congrArg (fun f : B ⟶ B => f.map t) e.inv_hom_id

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} {H : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.Pinning k H Λ}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hinj : Function.Injective P.toBorelTorus.productHom)
  (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
  {F : SchemeTorsor P.toBorelTorus.torusGroup X}

/-- A free atlas of the bundles of constant type is one of the stack of bundles with fixed torus
bundle. -/
theorem isFreeAtlas_constantTypePoint {b : BundlesOfType X (groupMap r) (constantType F)}
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b) :
    IsFreeAtlas (bunUnipotentStack P.toBorelTorus X F).p (constantTypePoint hinj hr F b) := by
  have := isEquivalence_constantTypeFunctor hinj hr F
  exact IsFreeAtlas.map_of_isEquivalence
    (p := BundlesOfType.toAlgebra X (groupMap r) (constantType F))
    (F := constantTypeFunctor hinj hr F) (Iso.refl _) hb

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {L : StackLine (bunStack X (hopfGroup k H))} {M : ModuleCat.{u} k} [Module.Invertible k M]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
  {rt : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
  (j : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)
  {ψ : ∀ E : BundlesOfType X (groupMap r) (constantType F), E.right.algebra}
  (hψ : ∀ {E E' : BundlesOfType X (groupMap r) (constantType F)} (m : E ⟶ E'),
    m.right.map (ψ E) = ψ E')
  {b b₀ : BundlesOfType X (groupMap r) (constantType F)} [Algebra.Smooth k (constantType F).algebra]
  [Algebra.Smooth k ((squareRootGerbe L).p.obj
    ((CoefficientDatum.ofRoots j (constantType F) ψ hψ).point.obj b))]

/-- The cohomology of a coefficient at a constant type, by the square roots of the line on the stack
of bundles with fixed torus bundle. -/
theorem nonempty_cohomology_iso_constantType
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b)
    (hb₀ : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b₀) {n : ℕ}
    (σ : b₀.right.algebra ≅ CommAlgCat.of k (MvPolynomial (Fin n) k))
    [Algebra.Smooth k ((squareRootGerbe L).p.obj
      (unipotentRoot i (constantTypePoint hinj hr F b₀)))] (m : ℤ) :
    Nonempty (ofHalfTwisted L ⋙ chartComplex (unipotentRoot i (constantTypePoint hinj hr F b₀)) ⋙
      coefficientHomology ((squareRootGerbe L).p.map
        (𝟙 (unipotentRoot i (constantTypePoint hinj hr F b₀)))).hom (ψ b₀) m ≅
          (CoefficientDatum.ofRoots j (constantType F) ψ hψ).cohomology b m) := by
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots j (constantType F) ψ hψ).point.obj b₀)) :=
    .of_equiv (A := (squareRootGerbe L).p.obj (unipotentRoot i (constantTypePoint hinj hr F b₀)))
      (CommAlgCat.algEquivOfIso ((bunStack X _).p.mapIso (j.app b₀.right)).symm)
  have h := nonempty_chartComplex_iso (X := squareRootGerbe L)
    (𝟙 (unipotentRoot i (constantTypePoint hinj hr F b₀)))
  obtain ⟨l⟩ := h
  have h := (CoefficientDatum.ofRoots j (constantType F) ψ hψ).nonempty_coefficient_iso_joint b₀ σ
    (Q := unipotentRoot i (constantTypePoint hinj hr F b₀)) (j.app b₀.right)
    (f := Algebra.ofId k _) (AlgHom.ext fun t => AlgHom.commutes _ t)
    (hom_map_inv_map (j.app b₀.right) (ψ b₀))
  obtain ⟨m₁⟩ := h
  have h := CoefficientDatum.nonempty_coefficient_iso
    (D := .ofRoots j (constantType F) ψ hψ) hb₀ hb
  obtain ⟨m₂⟩ := h
  let T : DerivedCategory (ModuleCat.{u} (differentialOperators k k)) ⥤ AddCommGrpCat.{u} :=
    DerivedCategory.homologyFunctor _ m ⋙ forget₂ _ AddCommGrpCat.{u}
  let T' := exponentialTwist (k := k) (ψ b₀) ⋙ directImage (Algebra.ofId k _) ⋙ T
  exact ⟨Functor.isoWhiskerLeft (ofHalfTwisted L) (Functor.isoWhiskerRight l T') ≪≫
    Functor.isoWhiskerRight (m₁.symm ≪≫ m₂) T⟩

variable [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k (A := H))
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory}
  {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} {δ : ℤ}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (he : IsExponentialCrystal e)
  (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i)))
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e) (2 * δ) coeff)

include hG he hcoeff in
/-- **The vacuum coefficient is the cohomology of the coefficient at the constant type**, naturally
in the half-twisted crystal. -/
theorem exists_vacuum_cohomology_addEquiv
    (hψ' : ∀ E, ψ E = lineValue χ ((constantTypeFunctor hinj hr F).obj E))
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b) :
    ∃ φ : ∀ N : StableHomotopy (isStableCategory_halfTwisted L), (unitObject (Prestack.point k) ⟶
        (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff).obj
          N) ≃+ ((CoefficientDatum.ofRoots j (constantType F) ψ hψ).cohomology b (2 * δ)).obj N,
      ∀ {N N'} (f : N ⟶ N') (x), φ N' (x ≫ (StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh _) coeff).map f) =
          ((CoefficientDatum.ofRoots j (constantType F) ψ hψ).cohomology b (2 * δ)).map f
            (φ N x) := by
  have h := exists_isFreeAtlas_borel_constant hG P.toBorelTorus hr (V := constantType F)
    Function.bijective_id
  obtain ⟨b₀, n, x, hx, hb₀⟩ := h
  have h := exists_iso_mvPolynomial_of_bijective hx Function.bijective_id
  obtain ⟨σ⟩ := h
  have : Algebra.Smooth k (CommAlgCat.of k (MvPolynomial (Fin n) k)) :=
    (isMonomialBasis_mvPolynomial (Fin n) k).smooth
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj
      (unipotentRoot i (constantTypePoint hinj hr F b₀))) :=
    .of_equiv (CommAlgCat.algEquivOfIso σ.symm)
  exact exists_natural_addEquiv_of_comp (exists_vacuum_addEquiv hG i he hcoeff
    (isFreeAtlas_constantTypePoint hinj hr hb₀)
      (𝟙 (unipotentRoot i (constantTypePoint hinj hr F b₀))) (hψ' b₀).symm)
    (nonempty_cohomology_iso_constantType hinj hr i j hψ hb hb₀ σ (2 * δ))

end SatakeTheory.MainEquivalence
