import Canon.Lemmas.MainEquivalence.Contraction.GerbeParts
import Canon.Lemmas.MainEquivalence.CurveBundle.BundleParts
import Canon.Lemmas.MainEquivalence.Truncation.OpenParts
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.OverOpenParts

/-!
# One twist for a quasi-compact part

An open part is contained in another one if its points over the ground field are. So the bundles of
a quasi-compact open part of the gerbe of square roots have no first cohomology in one twist of the
associated bundle.

## Main results

* `DerivedGeometry.ClassicalPrestack.IsOpenPart.of_forall_point`
* `LanglandsStatement.exists_forall_surjective_cech`
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands ClassicalLanglands.BunG SatakeTheory.MainEquivalence
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

/-- **Open parts are compared on points over the ground field**, at points over algebras of finite
type. -/
theorem DerivedGeometry.ClassicalPrestack.IsOpenPart.of_forall_point {k : Type u} [Field k]
    [IsAlgClosed k] {X : ClassicalPrestack k} {U W : ObjectProperty X.obj} (hU : X.IsOpenPart U)
    (hW : X.IsOpenPart W)
    (h : ∀ z, Function.Bijective (algebraMap k (X.p.obj z)) → U z → W z) {x y : X.obj}
    (hx : Algebra.FiniteType k (X.p.obj x)) (f : x ⟶ y) (hy : U y) : W y := by
  obtain ⟨I, hI⟩ := hU.exists_ideal x
  obtain ⟨J, hJ⟩ := hW.exists_ideal x
  exact (hJ y f).2 (map_eq_top_of_forall_point
    (fun z g hz hIz ↦ (hJ z g).1 (h z hz ((hI z g).2 hIz))) f ((hI y f).1 hy))

namespace LanglandsStatement

/-- **One twist without first cohomology** on a quasi-compact part. -/
theorem exists_forall_surjective_cech {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
    {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
    {U : ObjectProperty (squareRootGerbe L).obj} (hU : (squareRootGerbe L).IsOpenPart U)
    (hU' : (squareRootGerbe L).IsQuasiCompactPart U) : ∃ m : ℤ, ∀ y, U y →
      Function.Surjective ((restriction C (SquareRootPoint.point y)).family.cech c m) := by
  obtain ⟨N, a, -, ha⟩ := hU'
  choose m hm using fun i ↦
    (restriction C (SquareRootPoint.point (a i))).family.exists_surjective_cech hc
  obtain ⟨M, hM⟩ := (Set.finite_range m).bddAbove
  have hO := (MainEquivalence.isOpenPart_cohomologyLE hc M 0 C).squareRootGerbe L
  refine ⟨M, fun y hy ↦ (TwoChartTorsor.cohomologyLE_zero_iff hc _ _).1 ?_⟩
  have h := exists_finiteType_squareRootGerbe hG L y
  refine hU.of_forall_point hO (fun z hz hUz ↦ ?_) h.choose_spec.1 h.choose_spec.2.some hy
  exact (ha z hz hUz).elim fun i h ↦ hO.of_hom h.some
    ((TwoChartTorsor.cohomologyLE_zero_iff hc _ _).2 (hm i M (hM ⟨i, rfl⟩)))

end LanglandsStatement
