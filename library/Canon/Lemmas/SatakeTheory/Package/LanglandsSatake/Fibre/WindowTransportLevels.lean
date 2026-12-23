import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyChartData
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyLiftGeneric

/-!
# Roots apart for the transport of a pair

Off the origin of the line the roots of two levels are
apart: there are multipliers, a point for each nonzero constant, and the slice there and the
projection from the jets give exact functors.

## Main results

* `LanglandsSatake.exists_lineRoots`
* `LanglandsSatake.exact_rootSlice`, `LanglandsSatake.exact_jetsProjection`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra ClassicalLanglands.ProperComparison

open scoped Polynomial

open Polynomial (X)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient smooth_latticeAmbient_jets smooth_line

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H]

omit [IsAlgClosed k] [CharZero k] in
/-- **Off the origin the roots of two levels are apart.** -/
theorem exists_lineRoots (N a : ℕ) {t : k} (ht : t ≠ 0) :
    Algebra.Smooth k (Localization.Away (X : k[X])) ∧
    Nontrivial (Localization.Away (X : k[X])) ∧
    IsUnit (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X) ∧
    ∃ (r q : (Localization.Away (X : k[X]))[X]) (ψ : Localization.Away (X : k[X]) →ₐ[k] k),
      IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X) r q ∧
      ψ (IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])) X) = t := by
  let R' := Localization.Away (X : k[X])
  have : Algebra.FinitePresentation k R' := Algebra.FinitePresentation.trans k k[X] R'
  have hu : IsUnit (IsScalarTower.toAlgHom k k[X] R' X) :=
    IsLocalization.Away.algebraMap_isUnit (X : k[X])
  obtain ⟨r, q, hq⟩ := exists_isRootMultiplier N a hu
  refine ⟨Algebra.Smooth.comp k k[X] R', (IsLocalization.injective R'
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Polynomial.X_ne_zero (R := k)))).nontrivial,
    hu, r, q, IsLocalization.liftAlgHom (M := Submonoid.powers (X : k[X]))
      (f := Polynomial.aeval t) ?_, hq,
    (IsLocalization.lift_eq _ (X : k[X])).trans (Polynomial.aeval_X t)⟩
  rintro ⟨_, l, rfl⟩
  simpa using (isUnit_iff_ne_zero.2 ht).pow l

variable (ρ : MatrixRealisation k H) {N a : ℕ} [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]

omit [IsAlgClosed k] in
/-- **The direct image along the slice at roots apart is exact.** -/
theorem exact_rootSlice {R : Type u} [CommRing R] [Algebra k R] {s : R} {r q : R[X]}
    (hs : IsUnit s) (hq : IsRootMultiplier N a s r q) (φ : R →ₐ[k] k) :
    PreservesFiniteLimits (pushforwardDModule (rootSlice ρ hs hq φ)) ∧
      PreservesFiniteColimits (pushforwardDModule (rootSlice ρ hs hq φ)) := by
  let σ : prodVariety (ambientVariety ρ N) (jetVariety k H a) ⟶ graphVariety ρ a (N + a) :=
    ObjectProperty.homMk (rootSlice ρ hs hq φ)
  have : IsClosedImmersion (toSchemeHom σ) := isClosedImmersion_rootSlice ρ hs hq φ
  have := (prodVariety (ambientVariety ρ N) (jetVariety k H a)).property.1
  exact (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion
    σ.hom).preservesFiniteLimits_colimits_embeddingImage (toSchemeHom σ).isClosedEmbedding

omit [IsAlgClosed k]
  [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom] in
/-- **Inverse image to the product with the jets is exact.** -/
theorem exact_jetsProjection :
    PreservesFiniteLimits (modulePullback (prod.fst :
        ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ ρ.latticeAmbient N k)) ∧
      PreservesFiniteColimits (modulePullback (prod.fst :
        ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ ρ.latticeAmbient N k)) := by
  have : Smooth (prod.fst :
      ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ ρ.latticeAmbient N k).left :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (isPullback_prodVariety (ambientVariety ρ N) (jetVariety k H a)).flip
      (jetVariety k H a).property.1
  exact ⟨preservesFiniteLimits_transferPullback _, preservesFiniteColimits_transferPullback _⟩

end SatakePackage.LanglandsSatake

end
