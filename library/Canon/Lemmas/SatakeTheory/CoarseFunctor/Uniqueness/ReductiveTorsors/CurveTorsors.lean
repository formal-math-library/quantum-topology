import Canon.LanglandsStatement.Hecke.Stack
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Cohomology
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.LanglandsTheory.Tori.TrivialBundle
import Canon.Lemmas.FurtherProofs.CurveTorsor.FractionSection
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.CurveOpens
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.TrivialCocycles
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Torsors under reductive groups on a curve are generically trivial

A torsor under a connected reductive group on a smooth projective curve over an algebraically closed
field `K` has a point over the function field, so a section over a non-empty open set. The
complement of this set consists of finitely many `K`-points of the curve.

## Main results

* `SatakeTheory.CoarseFunctor.exists_section_away`: torsors on an affine curve.
* `SatakeTheory.CoarseFunctor.exists_trivial_off_points`: torsors on the curve.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra TensorProduct LanglandsStatement
open scoped MonObj

universe u

namespace SatakeTheory.CoarseFunctor

variable {k K H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K]
  [IsAlgClosed K] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]

variable (K) in
include K in
/-- **A torsor on a smooth affine curve** under a connected reductive group has a section over a
non-empty open set. -/
theorem exists_section_away (hH : IsReductive k H) {A : Type u} [CommRing A] [Algebra k A]
    [Algebra K A] [IsScalarTower k K A] [IsDedekindDomain A] [Algebra.FiniteType K A]
    (T : AffineTorsor k H A) : ∃ b : A, b ≠ 0 ∧ Nonempty (T.A →ₐ[A] Localization.Away b) := by
  refine CurveTorsor.exists_section_away_of_fractionRing T K fun hA => ?_
  have := CurveTorsor.isCurveField_of_isDedekindDomain (k := K) (FractionRing A) hA
  have := charZero_of_injective_algebraMap (algebraMap k (FractionRing A)).injective
  have : IsScalarTower k K (FractionRing A) := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k A, IsScalarTower.algebraMap_apply k K A,
      ← IsScalarTower.algebraMap_apply K A]
  exact CurveTorsor.exists_algHom_of_forall_cocycle T.isTorsor fun _ S hS hc h1 =>
    exists_mul_comp_eq K hH S hS hc h1

/-- **Torsors on a curve have generic sections**: a torsor under a connected reductive group on the
curve over an algebraically closed field has a section off finitely many points. -/
theorem exists_section_off_points {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
    (S : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))) :
    ∃ (J : Type u) (_ : Fintype J) (z : J → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X))
      (σ : graphsComplement z ⟶ S.tot), σ ≫ S.proj = graphsComplementι z := by
  have : Algebra.FinitePresentation k H := .of_finiteType.1 ‹_›
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have : IsDedekindDomain (K ⊗[k] C.toTwoChartCurve.A₀) := C.isDedekindDomain₀ K
  have : Algebra.FiniteType k C.toTwoChartCurve.A₀ := C.toTwoChartCurve.finiteType₀
  obtain ⟨T, q, hq⟩ := BunG.exists_isBaseChange_torsor S (C.chart₀ K)
  obtain ⟨b, hb, ⟨s⟩⟩ := exists_section_away K hH T
  -- the section on the open set where `b` is invertible
  have : IsDomain (Localization.Away b) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  let i := algHomEquivSpec (IsScalarTower.toAlgHom k (K ⊗[k] C.toTwoChartCurve.A₀)
    (Localization.Away b))
  let j := i ≫ C.chart₀ K
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion (Spec.map
    (CommRingCat.ofHom (algebraMap (K ⊗[k] C.toTwoChartCurve.A₀) (Localization.Away b)))))
  have hc : IsOpenImmersion (C.chart₀ K).left := (C.isOpenPair_chart K).left
  have hj : IsOpenImmersion j.left := by
    rw [Over.comp_left]
    infer_instance
  obtain ⟨J, _, z, hz⟩ := exists_graphsComplementOpens_le j.left.opensRange
    ⟨j.left (⊥ : PrimeSpectrum (Localization.Away b)), ⟨_, rfl⟩⟩
  have hr : Set.range (graphsComplementι z).left ⊆ Set.range j.left := by
    rintro _ ⟨y, rfl⟩
    exact hz y.2
  let l : graphsComplement z ⟶ (Spec (.of (Localization.Away b))).asOver (Spec (.of k)) :=
    Over.homMk (IsOpenImmersion.lift j.left (graphsComplementι z).left hr) (by
      rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w])
  have hl : l ≫ j = graphsComplementι z := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  let t : (Spec (.of (Localization.Away b))).asOver (Spec (.of k)) ⟶ T.torsor.tot :=
    algHomEquivSpec (s.restrictScalars k)
  have h : t ≫ T.torsor.proj = i :=
    (algHomEquivSpec_comp (s.restrictScalars k)
      (IsScalarTower.toAlgHom k (K ⊗[k] C.toTwoChartCurve.A₀) T.A)).symm.trans
        (congrArg _ (AlgHom.ext s.commutes))
  refine ⟨J, _, z, l ≫ t ≫ q, ?_⟩
  rw [← hl, Category.assoc, Category.assoc, hq.isPullback.w, reassoc_of% h]

/-- **Torsors on a curve are generically trivial**: a torsor under a connected reductive group on
the curve over an algebraically closed field is trivial off finitely many points. -/
theorem exists_trivial_off_points {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] [Flat (hopfGroup k H).hom]
    [LocallyOfFinitePresentation (hopfGroup k H).hom] (hH : IsReductive k H)
    (S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (CommAlgCat.of k K))) :
    ∃ (J : Type u) (_ : Fintype J) (z : J → (testScheme (CommAlgCat.of k K) ⟶ X)),
      Nonempty ((SchemeTorsor.trivial (hopfGroup k H) _).pullback (graphsComplementι z) ≅
        S.pullback (graphsComplementι z)) := by
  obtain ⟨J, _, z, σ, hσ⟩ := exists_section_off_points hH S
  have hw : σ ≫ S.proj = 𝟙 _ ≫ graphsComplementι z := hσ.trans (Category.id_comp _).symm
  obtain ⟨m⟩ := LanglandsTheory.nonempty_mapOver_trivial (𝟙 _)
    ((S.isPullback_pullbackFst (graphsComplementι z)).lift_snd σ (𝟙 _) hw)
  let T := SchemeTorsor.trivial (hopfGroup k H) (X ⊗ testScheme (CommAlgCat.of k K))
  obtain ⟨n⟩ := LanglandsTheory.nonempty_mapOver_trivial (𝟙 _)
    ((T.isPullback_pullbackFst (graphsComplementι z)).lift_snd
      (lift (graphsComplementι z) (toUnit _ ≫ η[hopfGroup k H])) (𝟙 _)
      ((lift_fst _ _).trans (Category.id_comp _).symm))
  exact ⟨J, _, z, ⟨(n.toIso rfl).symm ≪≫ m.toIso rfl⟩⟩

end SatakeTheory.CoarseFunctor
