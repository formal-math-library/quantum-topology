import Canon.Lemmas.MainEquivalence.Regular.AdaptedCover
import Canon.Lemmas.MainEquivalence.Regular.FrameDifferentials
import Canon.Lemmas.MainEquivalence.Torsors.AdaptedFrames

/-!
# Covectors in rational frames on two charts

A bundle with a rational frame is glued from trivial bundles on two affine charts of the curve. If
the frame is adapted to a covector, with differentials at the positive roots alone, then the
transition function is in the opposite Borel subgroup, and the covector is the linear form whose
values at the roots are the residues off the first chart.

## Main results

* `SatakeTheory.MainEquivalence.IsAdapted.exists_contractedForm`: the linear form.
* `SatakeTheory.MainEquivalence.IsCovectorAt.exists_contractedForm`: the charts, the transition
  function and the linear form.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField HopfAlgebra
  LanglandsStatement MonoidalCategory Opposite TensorProduct
open ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry.ClassicalPrestack (Covector)
open Multiplicative (ofAdd)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open scoped KaehlerDifferential

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- Each place has a uniformiser. -/
theorem exists_place_eq_isUniformizerAt (y : Place k (FunctionField X)) :
    ∃ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)),
      FunctionField.place x = y ∧ IsUniformizerAt x t := by
  obtain ⟨x, rfl⟩ := FunctionField.exists_place_eq y
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  obtain ⟨t, ht⟩ := exists_isUniformizerAt x
  exact ⟨x, t, rfl, ht⟩

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {ι Λ Y : Type u} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι] [Module.Finite ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b b' : D.P.Base} {μ : H →ₗ[k] k}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}

omit [D.P.IsReduced] in
/-- **The linear form of a covector in an adapted frame.** -/
theorem IsAdapted.exists_contractedForm (hμ : RightComodule.IsNormalizedIntegral μ)
    {C : TwoChartCover X.hom} {B : Restriction C ⟨.of k k, T⟩}
    {q : B.family.RationalPoint (FunctionField.ofOverlap C)}
    {σ : B.family.P →ₐ[k] k ⊗[k] C.toTwoChartCurve.A}
    (hσ : (FunctionField.ofOverlap C).comp σ = q.eval) {U : Subgroup (LoopGroup k H k)}
    {d : Place k (FunctionField X) →₀ (Λ →+ ℤ)} {η : ι → Ω[FunctionField X⁄k]}
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
    {r : DiscFrame ht ⟨.of k k, T⟩} (hr : IsAdapted D U d η ξ (.ofPoint B q) r)
    {ℓ : ι → Module.Dual k C.toTwoChartCurve.A}
    (hℓ : ∀ v, ∑ᶠ (y : Place k (FunctionField X))
      (_ : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring),
        placeResidue y (D.rootDifferential η (tangentBaseChange (FunctionField.ofOverlap C) v)) =
          D.contractedForm b ℓ (1 : k) v) :
    ∃ l : B.family.AdjointForm, l.covector hμ = ξ ∧
      ∀ κ, l.toFun κ = D.contractedForm b ℓ (1 : k) (AffineTorsor.verticalValue σ κ) := by
  have h := AdjointForm.exists_covector_eq (B := B) hμ ξ
  obtain ⟨l, hl⟩ := h
  have h := exists_differential hμ l q
  obtain ⟨Φ, hΦ, hd⟩ := h
  rw [hl] at hd
  refine ⟨l, hl, fun κ ↦ (hΦ κ).trans (Eq.trans ?_ (hℓ _))⟩
  rw [hr.eq_rootDifferential hd, ← AffineTorsor.verticalValue_comp, hσ]

/-- **A covector in a rational frame on two charts.** -/
theorem IsCovectorAt.exists_contractedForm (hμ : RightComodule.IsNormalizedIntegral μ)
    (hsurj : Function.Surjective D.torus) (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {p : RootPair X D b}
    (hp : IsCovectorAt (D.loopUnipotent b') {i | b.IsPos i} p ξ) :
    ∃ (C : TwoChartCover X.hom) (B : Restriction C ⟨.of k k, T⟩)
      (σ : B.family.P →ₐ[k] k ⊗[k] C.toTwoChartCurve.A)
      (m : Points k H (k ⊗[k] C.toTwoChartCurve.A))
      (t : Multiplicative Λ →* k ⊗[k] C.toTwoChartCurve.A) (l : B.family.AdjointForm)
      (ℓ : ι → Module.Dual k C.toTwoChartCurve.A),
      l.covector hμ = ξ ∧ m ∈ D.rootSubgroup {i | ¬ b.IsPos i} ∧
      B.family.IsGluedFrame σ (m * D.tor t) ∧ (∀ i, ¬ b.IsPos i → ℓ i = 0) ∧
      (∀ κ, l.toFun κ = D.contractedForm b ℓ (1 : k) (AffineTorsor.verticalValue σ κ)) ∧
      (∀ y, FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∈ y.ring → p.divisor y = 0) ∧
      (∀ y χ, FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring →
        p.divisor y χ = -ord y (FunctionField.ofOverlap C (t (ofAdd χ)))) ∧
      ∀ (i : b.support) a, ℓ i a = ∑ᶠ (y : Place k (FunctionField X))
        (_ : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring),
          placeResidue y (FunctionField.ofOverlap C (1 ⊗ₜ a) • p.form i) := by
  obtain ⟨s, η, hη, hη', hs⟩ := hp
  have h := exists_isGluedFrame s D b'
  obtain ⟨C, B, q, σ, m, t, hq, hσ, hm, hg⟩ := h
  subst hq
  have hψ := isFunctionField_ofOverlap C
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  have h := D.exists_forall_eq_finsum_placeResidue b (FunctionField.ofOverlap C) η
  obtain ⟨ℓ, hℓ, hℓ'⟩ := h
  have h : ∃ l : B.family.AdjointForm, l.covector hμ = ξ ∧
      ∀ κ, l.toFun κ = D.contractedForm b ℓ (1 : k) (AffineTorsor.verticalValue σ κ) := by
    have h := exists_notMem_ring hψ.transcendental
    obtain ⟨y, -⟩ := h
    have h := exists_place_eq_isUniformizerAt y
    obtain ⟨x, t, -, ht⟩ := h
    have h := hs x t ht
    obtain ⟨r, hr⟩ := h
    exact hr.exists_contractedForm hμ hσ (b := b) (ℓ := ℓ) fun v ↦ hℓ' v
  obtain ⟨l, hξ, hl⟩ := h
  refine ⟨C, B, σ, m, t, l, ℓ, hξ, ?_, hg, fun i hi ↦ ?_, hl, fun y hy ↦ ?_, fun y χ hy ↦ ?_,
    fun i a ↦ ?_⟩
  · convert hm using 2
    ext i
    exact (hb' i).symm
  · exact LinearMap.ext fun a ↦ by simp [hℓ, hη' i hi]
  · obtain ⟨x, t, rfl, ht⟩ := exists_place_eq_isUniformizerAt y
    obtain ⟨r, u, y, -, hu, hy', -, hr, -⟩ := hs x t ht
    obtain ⟨r', hr'⟩ := (isRegularAt_iff_exists_isLoop ht).1 (hg.isRegularAt hψ hσ hy)
    ext χ
    rw [hy', toLinearMap_eq_neg_ord_of_isLoop hsurj hu hr (one_mem _) (τ := 1) (r' := r')]
    · simp
    · simpa [CellDatum.tor, torusPoint_one] using hr'
  · obtain ⟨x, t, rfl, ht⟩ := exists_place_eq_isUniformizerAt y
    obtain ⟨r, u, y, -, hu, hy', -, hr, -⟩ := hs x t ht
    obtain ⟨r', hr'⟩ := (isRegularAt_act_iff ht _).1 (hg.isRegularAt_act hψ hσ
      (((FunctionField.place x).ring.mem_or_inv_mem _).resolve_left hy))
    rw [map_mul, D.map_tor] at hr'
    rw [hy', toLinearMap_eq_neg_ord_of_isLoop hsurj hu hr (D.map_mem_rootSubgroup _ hm) hr']
    rfl
  · rw [hℓ, hη]

end SatakeTheory.MainEquivalence
