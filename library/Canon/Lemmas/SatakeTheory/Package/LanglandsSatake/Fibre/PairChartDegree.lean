import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyChartDegree
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairTorsorCharts

/-!
# The family of pairs is bounded below

The charts of the pairs of the torsor are smooth over the source and the target, both of the
dimension `d` of the jets, so the direct image of a lift of a module in degree `1` on the source is
in degrees at least `-2 d`.

## Main results

* `LanglandsSatake.smoothOfRelativeDimension_torsorPairChart`
* `LanglandsSatake.isGE_of_torsorPairCharts`
-/

noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry LanglandsStatement ClassicalLanglands
  DerivedGeometry HopfAlgebra ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory

open scoped Polynomial

open Polynomial (X)

open LanglandsStatement.MatrixRealisation (cellColumns cellOpen)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] smooth_line smooth_coordinates smooth_smoothVariety smooth_prodObj
  smooth_prodObj₂

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (a : ℕ)
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)

/-- The charts of pairs are smooth over both ends, of the dimension of the jets. -/
theorem smoothOfRelativeDimension_torsorPairChart {l : Λ →+ ℤ}
    (hl : ρ.IsBounded N (P.loopPoint l)) :
    SmoothOfRelativeDimension (jetsDimension k H (2 * a))
        (toSchemeHom (torsorPairChart hG ρ F a hf hfa hl).point₀) ∧
      SmoothOfRelativeDimension (jetsDimension k H (2 * a))
        (toSchemeHom (torsorPairChart hG ρ F a hf hfa hl).proj') := by
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u}
    (n := jetsDimension k H (2 * a))
  have hj := smoothOfRelativeDimension_jets hG (2 * a)
  let C := parameterVariety k (ChartRing ρ (cellColumns F l N))
  constructor
  · show SmoothOfRelativeDimension _
      (toSchemeHom (prodVarietyMap (chartPointMap (N := N) ρ F (l := l) a) (ambientVariety ρ a)))
    exact MorphismProperty.of_isPullback
      (isPullback_prodVarietyFst _ _ (ambientVariety ρ a) (chartPointMap (N := N) ρ F (l := l) a))
      (smoothOfRelativeDimension_chartPointMap hG ρ F a l)
  · show SmoothOfRelativeDimension _
      (toSchemeHom (prodVarietyMap (prodVarietySnd (jetVariety k H a) C) (ambientVariety ρ a)))
    exact MorphismProperty.of_isPullback
      (isPullback_prodVarietyFst _ _ (ambientVariety ρ a) (prodVarietySnd (jetVariety k H a) C))
      (MorphismProperty.of_isPullback (isPullback_prodVariety (jetVariety k H a) C) hj)

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (Q : HolonomicPreservation.{w} k) (I : HolonomicInputs Q)
  {M : Hol.{w} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  (hM : I.operations.vanishesOn (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
    (toSchemeHom (prodVarietyFst (ambientVariety ρ N) (ambientVariety ρ a)) ⁻¹ᵁ loopFreeOpen ρ N) M)
  (m : ℤ) (hMm : M.obj.IsGE m)
  (hjets : Nonempty ((Q.holPull (ObjectProperty.homMk
      (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M ≅
    (Q.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
      (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M))
  {A : Hol.{w} (familyGraphs (R := k[X]) ρ a (N + a))}
  (α : A ⟶ (Q.holPull (familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) hf hfa)).obj
    ((Q.holPush (familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))).obj
        ((Q.holPull (prodVarietyFst _ _)).obj M)))
  (hA : I.operations.vanishesOn (familyGraphs (R := k[X]) ρ a (N + a))
    (toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
      (parameterVariety k k[X])) ⁻¹ᵁ torsorFreeOpen ρ N a) A)
  (hα : ∀ x : point (k := k) ⟶ familyGraphs (R := k[X]) ρ a (N + a),
    pointImage x ∉ toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
      (parameterVariety k k[X])) ⁻¹ᵁ torsorFreeOpen ρ N a →
      IsIso ((Q.holPull x).map α))

include hG F hM hMm hjets α hA hα in
/-- **The direct image of the family of pairs is in degrees at least `m - 1 - 2 d`.** -/
theorem isGE_of_torsorPairCharts :
    ((Q.holPush (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)).obj
      A).obj.IsGE (m - 1 - 2 * jetsDimension k H (2 * a)) := by
  have := (familySources (R := k[X]) ρ (N + a) (N + a)).property.1
  have : SmoothOfRelativeDimension 1 (toSchemeHom (toPoint (parameterVariety k k[X]))) :=
    smoothOfRelativeDimension_line k
  obtain ⟨s, hs, hcover⟩ := exists_finite_cover_cellOpen hG ρ F N
  have h := isGE_of_familyCharts
    (π := familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
    (base := prodVarietySnd _ _) (c := rootInclusionMap ρ a hf hfa) (l := prodVarietyFst _ _)
    (p := parameterFst (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))
      (parameterVariety k k[X]))
    Q I hM α hA hα (loopFreeOpen ρ N)
    (fun o => mem_parameterFst_torsorFreeOpen_of_mem_familyOpen hG ρ F a hf hfa)
    (fun l : s => cellOpen F l.1 N) (fun v => (hcover v).imp_right fun ⟨l, h, hv⟩ => ⟨⟨l, h⟩, hv⟩)
    (fun l => torsorPairChart hG ρ F a hf hfa (hs _ l.2))
    (fun l => nonempty_torsorPairChart_invariance hG ρ F a hf hfa Q I hjets (hs _ l.2))
    (fun l => isClosedImmersion_chartPairChart_ι ρ F (hs _ l.2) hf hfa _ _) 1
    (jetsDimension k H (2 * a)) (jetsDimension k H (2 * a))
    (fun l => (smoothOfRelativeDimension_torsorPairChart hG ρ F a hf hfa (hs _ l.2)).1)
    (fun l => (smoothOfRelativeDimension_torsorPairChart hG ρ F a hf hfa (hs _ l.2)).2)
    m (m - 1 - 2 * jetsDimension k H (2 * a) : ℤ) (by omega) hMm 0 _
    ((shiftFunctorZero _ ℤ).app _).symm
  rwa [sub_zero] at h

end SatakePackage.LanglandsSatake

end
