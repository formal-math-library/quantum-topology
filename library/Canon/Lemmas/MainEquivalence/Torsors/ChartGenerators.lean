import Canon.Lemmas.MainEquivalence.Torsors.DiscPlaces
import Canon.Lemmas.MainEquivalence.Torsors.RationalPlaces
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TopDeRham.AffineForms
import Canon.MainEquivalence.GluedAtlas

/-!
# Differentials without zeros on a chart

A rational differential without zeros on an affine open of a curve generates the differentials
there. The differentials of a split pair without zeros are of this kind on the second chart, after
multiplication with the values of the roots at the transition of the torus bundle.

## Main results

* `ClassicalLanglands.exists_formGenerator`: generators of the differentials on a chart.
* `LanglandsStatement.TorusFrame.IsPair.formDivisor_smul_eq_zero`: differentials of a pair.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet HopfAlgebra
open ClassicalLanglands CurveField TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)
open ClassicalLanglands.FunctionField (ofOverlap ofChart ofChart_apply fromOverlap)
open KaehlerDifferential (span_range_derivation)
open SatakeTheory.MainEquivalence (RootPair coord_mem_ring_iff isFunctionField_ofOverlap)
open SatakeTheory.RankOne.CurveField (mem_formsOff)
open SatakeTheory.RankOne.LanglandsSpectral (placesOff range_germDifferential
  germDifferential_injective_of_isAffineOpen mem_range_germAlgHom_iff toPlace_mem_placesOff_iff)
open Multiplicative (ofAdd)

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

section

attribute [local instance] DerivedGeometry.sectionsAlgebra

/-- A differential without zeros on an affine open generates the differentials there. -/
theorem exists_generator_of_isAffineOpen [CharZero k] [AlgebraicGeometry.IsIntegral X.left]
    {U : X.left.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    letI := functionFieldAlgebra X.hom
    haveI := CurveBridge.isCurveField X.hom
    ∀ {ω : Ω[X.left.functionField⁄k]} (_ : ω ≠ 0) (_ : ∀ y ∉ placesOff U, formDivisor ω y = 0),
    ∃ (s : Finset Γ(X.left, U)) (u : Γ(X.left, U) → Γ(X.left, U)), Submodule.span Γ(X.left, U)
        {∑ v ∈ s, u v • KaehlerDifferential.D k Γ(X.left, U) v} = ⊤ ∧
      ∑ v ∈ s, germAlgHom U (u v) •
        KaehlerDifferential.D k X.left.functionField (germAlgHom U v) = ω := by
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  intro ω hω h
  have hr (f : X.left.functionField) (y) (hy : y ∉ placesOff U) :
      f • ω ∈ regularForms y ↔ f ∈ y.ring := by
    have h := h y hy
    rw [formDivisor_apply] at h
    rw [smul_mem_regularForms_iff y hω, h, neg_zero, mem_ordGE]
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    · rw [mem_ring_iff y hf, or_iff_right hf]
  obtain ⟨η, hη⟩ := (range_germDifferential U hU).ge (mem_formsOff.2
    fun y hy => one_smul X.left.functionField ω ▸ (hr 1 y hy).2 (one_mem _))
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    ((span_range_derivation k Γ(X.left, U)).ge (Submodule.mem_top (x := η)))
  refine ⟨c.support, c, ?_, ?_⟩
  · refine eq_top_iff.2 fun ξ _ => Submodule.mem_span_singleton.2 ?_
    obtain ⟨f, hf⟩ := exists_smul_eq_of_ne_zero (k := k) hω (germDifferential U ξ)
    obtain ⟨a, rfl⟩ := (mem_range_germAlgHom_iff U f).2 fun y hy => (hr f y hy).1 (hf ▸
      mem_formsOff.1 ((range_germDifferential U hU).le ⟨ξ, rfl⟩) y hy)
    refine ⟨a, germDifferential_injective_of_isAffineOpen U hU ?_⟩
    rw [germDifferential_smul, ← hf]
    exact congrArg _ hη
  · refine Eq.trans ?_ hη
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [germDifferential_smul, germDifferential_D]

end

theorem notMem_placesOff_iff [AlgebraicGeometry.IsIntegral X.left] [Nonempty C.U₁]
    (y : Place k (FunctionField X)) :
    y ∉ placesOff C.U₁ ↔ (ofOverlap C (C.toTwoChartCurve.coord k))⁻¹ ∈ y.ring := by
  obtain ⟨x, rfl⟩ := FunctionField.exists_place_eq y
  exact (not_iff_comm.1 (toPlace_mem_placesOff_iff C.U₁
    ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩).symm).trans
      (coord_mem_ring_iff C x).2.symm

/-- **A differential without zeros on a chart** generates the differentials there. -/
theorem exists_formGenerator [CharZero k] {ω : Ω[FunctionField X⁄k]} (hω : ω ≠ 0)
    (h : ∀ y, (ofOverlap C (C.toTwoChartCurve.coord k))⁻¹ ∈ y.ring → formDivisor ω y = 0) :
    ∃ (s : Finset C.toTwoChartCurve.A₁) (u : C.toTwoChartCurve.A₁ → C.toTwoChartCurve.A₁),
      Submodule.span C.toTwoChartCurve.A₁ {∑ v ∈ s, u v • KaehlerDifferential.D k _ v} = ⊤ ∧
        ∑ v ∈ s, ofChart C (u v) • KaehlerDifferential.D k _ (ofChart C v) = ω := by
  have := CurveBridge.isIntegral X.hom
  have := C.nonempty_inf
  have : Nonempty C.U₁ := C.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
  obtain ⟨s, u, hs, hu⟩ := exists_generator_of_isAffineOpen C.isAffineOpen₁ hω fun y hy =>
    h y ((notMem_placesOff_iff C y).1 hy)
  refine ⟨s, u, hs, Eq.trans ?_ hu⟩
  simp only [ofChart_apply]
  rfl

end ClassicalLanglands

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {P : BorelTorus k H Λ}
  {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F)

/-- The transition of a torus bundle is invertible. -/
theorem fromOverlap_point_ne_zero (α : Λ) : fromOverlap w.cover (w.point (ofAdd α)) ≠ 0 :=
  (((Group.isUnit (ofAdd α)).map w.point).map (fromOverlap w.cover)).ne_zero

variable {w} [CharZero k] [Algebra.FiniteType k H] {ι Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} {l : ι → Module.Dual k w.curve.A} {p : RootPair X D b}

/-- **The differentials of a pair without zeros** have no zeros on the second chart, after
multiplication with the values of the roots at the transition. -/
theorem IsPair.formDivisor_smul_eq_zero (hp : w.IsPair l p) (hz : ∀ i y, p.zeros i y = 0)
    (i : b.support) {c : k} (hc : c ≠ 0) {y : Place k (FunctionField X)}
    (hy : (ofOverlap w.cover (w.curve.coord k))⁻¹ ∈ y.ring) :
    formDivisor (c • fromOverlap w.cover (w.point (ofAdd (D.P.root i))) • p.form i) y = 0 := by
  have := w.cover.isDedekindDomain₀ k
  have := w.cover.isDedekindDomain₁ k
  have hγ := w.fromOverlap_point_ne_zero (D.P.root i)
  have hc' : algebraMap k (FunctionField X) c ≠ 0 := (map_ne_zero _).2 hc
  rw [← algebraMap_smul (FunctionField X) c,
    formDivisor_smul hc' (smul_ne_zero hγ (p.form_ne_zero i)),
    formDivisor_smul hγ (p.form_ne_zero i), Finsupp.add_apply, Finsupp.add_apply, principal_apply,
    principal_apply, ord_algebraMap, zero_add]
  have h := hz i y
  by_cases hy' : ofOverlap w.cover (w.curve.coord k) ∈ y.ring
  · rw [SplitPair.zeros, hp.divisor_eq_zero hy', AddMonoidHom.zero_apply, add_zero] at h
    have hm (α : Λ) : 0 ≤ ord y (fromOverlap w.cover (w.point (ofAdd α))) :=
      (mem_ring_iff y (w.fromOverlap_point_ne_zero α)).1
        (((isFunctionField_ofOverlap w.cover).mem_range_iff _).1 ⟨_, rfl⟩ _ hy' hy)
    have hi : fromOverlap w.cover (w.point (ofAdd (D.P.root i))) *
        fromOverlap w.cover (w.point (ofAdd (-D.P.root i))) = 1 := by
      rw [← map_mul, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one, map_one]
    have h₁ := ord_mul y hγ (w.fromOverlap_point_ne_zero (-D.P.root i))
    rw [hi, ord_one] at h₁
    have h₂ := hm (D.P.root i)
    have h₃ := hm (-D.P.root i)
    omega
  · rw [SplitPair.zeros, map_neg, hp.divisor_eq hy', neg_neg] at h
    exact (add_comm _ _).trans h

end LanglandsStatement.TorusFrame

end
