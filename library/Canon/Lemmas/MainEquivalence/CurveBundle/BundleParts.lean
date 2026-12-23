import Canon.Lemmas.MainEquivalence.Covectors.PointCharts
import Canon.Lemmas.MainEquivalence.CurveBundle.BoundedCohomology
import Canon.MainEquivalence.ContractingChart

/-!
# Open and quasi-compact parts of the stack of bundles

A bound for the first cohomology of an associated bundle cuts an open part out of the stack of
bundles on a curve. If the representation is faithful and the first cohomology vanishes in one
twist, then one smooth chart reaches all bundles of this part.

## Main results

* `MainEquivalence.isOpenPart_cohomologyLE`: open parts.
* `MainEquivalence.isQuasiCompactPart_cohomologyLE`: quasi-compact parts.
* `MainEquivalence.exists_smooth_chart`: smooth charts through all bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsSpectral (FrameScheme exists_frameScheme)
open SatakeTheory.CoarseFunctor.Joint (exists_isFrameLength exists_isUnit_of_span_eq_top)
open SatakeTheory.CoarseFunctor.Presentation

namespace MainEquivalence

/-- **The first cohomology is bounded on an open part** of the stack of bundles. -/
theorem isOpenPart_cohomologyLE {k H : Type u} [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) (m : ℤ) (q : ℕ) {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) [Algebra.FinitePresentation k H] :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).IsOpenPart
      fun b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) ↦
        (restriction C b).family.CohomologyLE c m q where
  of_hom {x y} f hx := hx.of_hom hc m ((restriction C x).hom (restriction C y) f)
  exists_ideal x _ := by
    obtain ⟨I, hI⟩ := (restriction C x).family.exists_ideal_cohomologyLE hc m q
    exact ⟨I, fun y f ↦ hI ((restriction C x).hom (restriction C y) f)⟩

/-- **A smooth chart** reaches all bundles without first cohomology in a given twist, for a smooth
group with a normalised integral. -/
theorem exists_smooth_chart_of_isNormalizedIntegral {k H : Type u} [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H] [Algebra.Smooth k H]
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) {n : ℕ} {c : Fin n → Fin n → H}
    {σ : Equiv.Perm (Fin n)} (hc : FDComod.IsComatrix (k := k) c) (hσ : IsSelfPairing c σ)
    (hdet : (Matrix.of c).det = 1)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) (m : ℤ) :
    ∃ (w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (W : Restriction C w),
      Algebra.Smooth k w.algebra ∧
      (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting w ∧
      W.family.CohomologyLE c m 0 ∧
      ∀ (x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (R : Restriction C x),
        IsLocalRing x.algebra → R.family.CohomologyLE c m 0 → Nonempty (w ⟶ x) := by
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l - 1 = m := ⟨m + 1, add_sub_cancel_right m 1⟩
  subst hl
  obtain ⟨a, ha⟩ := exists_isFrameLength C.toTwoChartCurve hc hdet hμ htop l
  obtain ⟨Q⟩ := exists_frameScheme hσ hc hμ htop l a
  have hQ := isChartPoint_chartRestriction (C := C) (Q := Q) hc
  have hs : Algebra.Smooth k (ChartRing Q) := smooth_chartRing Q hc hμ
  refine ⟨chartBundle Q, chartRestriction Q, hs, hQ.hasInfinitesimalLifting hc,
    (TwoChartTorsor.cohomologyLE_zero_iff hc _ _).2 hQ.surjective_cech, fun x R _ hT ↦ ?_⟩
  rw [TwoChartTorsor.cohomologyLE_zero_iff hc] at hT
  obtain ⟨s, hs, hfr⟩ := ha R.family hT
  obtain ⟨g, hg, hu⟩ := exists_isUnit_of_span_eq_top hs
  obtain ⟨v, hv⟩ := hfr g hg (TwoChartTorsor.Hom.id R.family) hu
  obtain ⟨z, hz, -⟩ := Q.existsUnique_point hT hv
  have h₁ := (Ideal.eq_top_iff_one _).1 (Q.span_eq_top hT hv hz)
  rw [← range_comp_partFunctions, Ideal.mem_span_range_iff_exists_fun] at h₁
  obtain ⟨y, hy⟩ := h₁
  obtain ⟨f, -, -⟩ := hQ.existsUnique_hom R hT hv hz y
    (isUnit_iff_exists_inv.2 ⟨1, by simpa [mul_comm] using hy⟩)
  exact ⟨f⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

include hH

/-- **A smooth chart** reaches all bundles without first cohomology in a given twist. -/
theorem exists_smooth_chart_cohomologyLE (C : TwoChartCover X.hom) {n : ℕ}
    {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} (hc : FDComod.IsComatrix (k := k) c)
    (hσ : IsSelfPairing c σ) (hdet : (Matrix.of c).det = 1)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) (m : ℤ) :
    ∃ (w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (W : Restriction C w),
      Algebra.Smooth k w.algebra ∧
      (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting w ∧
      W.family.CohomologyLE c m 0 ∧
      ∀ (x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (R : Restriction C x),
        IsLocalRing x.algebra → R.family.CohomologyLE c m 0 → Nonempty (w ⟶ x) := by
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  have := hH.1
  exact exists_smooth_chart_of_isNormalizedIntegral hμ C hc hσ hdet htop m

/-- **Bundles without first cohomology in a given twist are quasi-compact.** -/
theorem isQuasiCompactPart_cohomologyLE (C : TwoChartCover X.hom) {n : ℕ}
    {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} (hc : FDComod.IsComatrix (k := k) c)
    (hσ : IsSelfPairing c σ) (hdet : (Matrix.of c).det = 1)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) (m : ℤ) :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).IsQuasiCompactPart
      fun b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) ↦
        (restriction C b).family.CohomologyLE c m 0 := by
  obtain ⟨w, W, hw, hw', hW, h⟩ := exists_smooth_chart_cohomologyLE hH C hc hσ hdet htop m
  exact ⟨1, fun _ ↦ w, fun _ ↦ ⟨hw, hw', hW.of_hom hc m (W.hom (restriction C w) (𝟙 w))⟩,
    fun x hx hx' ↦ ⟨0, h x _ (RingEquiv.ofBijective _ hx).isLocalRing hx'⟩⟩

/-- **Smooth charts** pass through every bundle. -/
theorem exists_smooth_chart (x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    (hx : Function.Bijective (algebraMap k x.algebra)) :
    ∃ w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))), Algebra.Smooth k w.algebra ∧
      (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting w ∧
      Nonempty (w ⟶ x) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨⟨n, c, σ, hc, hσ, hdet, htop⟩, -⟩ := hH.exists_representation
  obtain ⟨m, hm⟩ := (restriction C x).family.exists_surjective_cech hc
  obtain ⟨w, W, hw, hw', -, h⟩ := exists_smooth_chart_cohomologyLE hH C hc hσ hdet htop m
  exact ⟨w, hw, hw', h x _ (RingEquiv.ofBijective _ hx).isLocalRing
    ((TwoChartTorsor.cohomologyLE_zero_iff hc _ _).2 (hm m le_rfl))⟩

end MainEquivalence

end
