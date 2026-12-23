import Canon.Lemmas.MainEquivalence.Atlas.Proofs.NaturalVacuum
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ConstantAtlas
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ConstantCoefficient

/-!
# The vacuum coefficient at an atlas of glued bundles

Maps to the vacuum coefficient of a half-twisted crystal are the homology of its coefficient at any
atlas of bundles glued by root elements, naturally in the crystal.

## Main result

* `SatakeTheory.MainEquivalence.exists_vacuum_addEquiv_gluedAtlas`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat
  LanglandsStatement MainEquivalence SSet Simplicial SatakeTheory.CoarseFunctor
  SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k (A := H))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {P : HopfAlgebra.Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {M : ModuleCat.{u} k} [Module.Invertible k M]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory}
  {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} {δ : ℤ}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (he : IsExponentialCrystal e)
  (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i)))
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e) (2 * δ) coeff)
  {w : TorusFrame F} {ι Y : Type u} [AddCommGroup Y] {D : HopfAlgebra.CellDatum k H ι Λ Y}
  (hD : D.torus = P.torus) {n : ℕ} {i' : Fin n → ι} {f : Fin n → w.curve.A}

omit [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] in
/-- The coefficient at the constant root of an atlas of glued bundles. -/
theorem nonempty_pullback_coefficient_iso (A : w.GluedAtlas D i' f L)
    [Algebra.Smooth k ((bunUnipotentStack P.toBorelTorus X F).p.obj A.point)]
    {l : ι → Module.Dual k w.curve.A} {ψ : A.point.borel.algebra} (hl : ψ = A.character l) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _)
      ((halfTwisted L).ι ≫ Prestack.underlyingPullback
        (deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i))) ⋙
      coefficient (X := bunUnipotentStack P.toBorelTorus X F) A.point (Algebra.ofId k _) ψ ≅
        A.coefficient l) := by
  subst hl
  let G := rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (G.obj A.point)) := A.smooth_rootPoint
  have j := nonempty_hoPull_coefficient_iso G (x := A.point) (y := G.obj A.point)
    (𝟙 (G.obj A.point)) (φ := 𝟙 ((squareRootGerbe L).p.obj (G.obj A.point)))
    (hφ := IsHomLift.id rfl) Function.bijective_id (f := Algebra.ofId k _)
    (f' := Algebra.ofId k ((bunUnipotentStack P.toBorelTorus X F).p.obj A.point))
    (Subsingleton.elim _ _) (ψ := A.character l) (ψ' := A.character l) rfl
  have j' := nonempty_coefficient_iso_of_iso (P := G.obj A.point) (Q := A.rootPoint)
    (CommAlgCat.isoMk (AlgEquiv.ofBijective _ A.bijective_aeval).symm) (Iso.refl _)
    (Algebra.ofId k _) (A.character l)
  have e : coefficient (X := squareRootGerbe L) A.rootPoint
      (((bunStack X (hopfGroup k H)).p.map (𝟙 (G.obj A.point).point)).hom.comp (Algebra.ofId k _))
        ((bunStack X (hopfGroup k H)).p.map (𝟙 (G.obj A.point).point) (A.character l)) =
      coefficient (X := squareRootGerbe L) A.rootPoint (Algebra.ofId k _) (A.character l) :=
    congrArg₂ (coefficient (X := squareRootGerbe L) A.rootPoint) (Subsingleton.elim _ _)
      (congrArg (fun f => f.hom (A.character l)) ((bunStack X (hopfGroup k H)).p.map_id
        (G.obj A.point).point))
  have h := eqToIso (StableHomotopy.map_comp (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (squareRootGerbe L).deRham)
    (hE := isStableCategory_qcoh (bunUnipotentStack P.toBorelTorus X F).deRham) (halfTwisted L).ι
    (Prestack.underlyingPullback (deRhamMap G)))
  refine (j.map2 (fun j j' => j ≪≫ j' ≪≫ eqToIso e) j').map fun j => ?_
  exact Functor.isoWhiskerRight h _ ≪≫ Functor.isoWhiskerLeft (ofHalfTwisted L) j

include hG i he hcoeff hD in
/-- **The vacuum coefficient** is the homology of the coefficient at any atlas of glued bundles,
naturally in the crystal. -/
theorem exists_vacuum_addEquiv_gluedAtlas (h : w.IsSpanning D i' f) (A : w.GluedAtlas D i' f L)
    {l : ι → Module.Dual k w.curve.A} (hl : lineValue χ A.point = A.character l) :
    ∃ φ : ∀ N : StableHomotopy (isStableCategory_halfTwisted L), (unitObject (Prestack.point k) ⟶
        (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff).obj
          N) ≃+ (A.coefficient l ⋙ DerivedCategory.homologyFunctor _ (2 * δ) ⋙
            forget₂ _ AddCommGrpCat.{u}).obj N,
      ∀ {N N'} (f : N ⟶ N') (x), φ N' (x ≫ (StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh _) coeff).map f) =
          (A.coefficient l ⋙ DerivedCategory.homologyFunctor _ (2 * δ) ⋙
            forget₂ _ AddCommGrpCat.{u}).map f (φ N x) := by
  have h₀ := bunUnipotent_points_small_contractible hG P.toBorelTorus X F
  have : Algebra.Smooth k ((bunUnipotentStack P.toBorelTorus X F).p.obj A.point) :=
    A.smooth_rootPoint
  exact exists_natural_addEquiv_of_iso (S := StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh _) ((halfTwisted L).ι ≫ Prestack.underlyingPullback
      (deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i))) ⋙
        coefficient (X := bunUnipotentStack P.toBorelTorus X F) A.point (Algebra.ofId k _)
          (lineValue χ A.point) ⋙ DerivedCategory.homologyFunctor _ (2 * δ) ⋙
            forget₂ _ AddCommGrpCat.{u})
    (S' := A.coefficient l ⋙ DerivedCategory.homologyFunctor _ (2 * δ) ⋙
      forget₂ _ AddCommGrpCat.{u})
    (exists_twistedCohomology_equiv (Y := bunUnipotentStack P.toBorelTorus X F) he
      (A.isFreeAtlas hG hD h) h₀.1 h₀.2 (isStableCategory_halfTwisted L) hcoeff)
    ((nonempty_pullback_coefficient_iso i A hl).map fun j => Functor.isoWhiskerRight j
      (DerivedCategory.homologyFunctor _ (2 * δ) ⋙ forget₂ _ AddCommGrpCat.{u}))

end SatakeTheory.MainEquivalence

end
