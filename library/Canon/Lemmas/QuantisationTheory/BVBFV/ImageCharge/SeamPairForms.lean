/-
Forms in coordinates of two points near the seam, and the joined propagator there.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CrossSides
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.PieceDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamPointData

/-!
# Forms at two points near the seam

A cut-off propagator of a piece in coordinates of two separated points is a smooth form whose
differential is that of the propagator.  Off the seam the joined propagator is read from the pieces
by the inverse differentials of the folding map.

## Main definitions

* `QuantisationTheory.BVBFV.pairParameters`: a seam coordinate, and the other with a height.

## Main results

* `QuantisationTheory.BVBFV.exists_pairExtension`: the smooth form.
* `QuantisationTheory.BVBFV.IsJoinedForms.eta_inl_inl`, `eta_inr_inr`, `eta_inr_inl`: the readings.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

/-- A seam vector and a height as a vector of the model space. -/
def seamHeightEquiv : (SeamVector n × ℝ) ≃L[ℝ] PointVector n :=
  ContinuousLinearEquiv.equivOfInverse
    (collarPointMap.comp ((ContinuousLinearMap.fst ℝ (SeamVector n) ℝ).prod
      (ContinuousLinearMap.pi fun _ : Unit => ContinuousLinearMap.snd ℝ (SeamVector n) ℝ)))
    (horizontal.prod (EuclideanSpace.proj (0 : Fin (n + 1))))
    (fun z => Prod.ext (by simp) (by simp))
    (fun u => PiLp.ext fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp [polarPoint])

/-- Its value. -/
@[simp] theorem seamHeightEquiv_apply (z : SeamVector n × ℝ) :
    seamHeightEquiv z = polarPoint z.2 z.1 :=
  rfl

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The first seam coordinate, and the second with a height. -/
def pairParameters (e : X ≃L[ℝ] SeamVector n × SeamVector n) :
    (X × ℝ) ≃L[ℝ] SeamVector n × PointVector n :=
  ((e.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (SeamVector n) (SeamVector n) ℝ)).trans
      ((ContinuousLinearEquiv.refl ℝ (SeamVector n)).prodCongr seamHeightEquiv)

/-- Their values. -/
@[simp] theorem pairParameters_apply (e : X ≃L[ℝ] SeamVector n × SeamVector n) (z : X × ℝ) :
    pairParameters e z = ((e z.1).1, polarPoint z.2 (e z.1).2) :=
  rfl

/-- The point of a leg and its parameters. -/
@[simp] theorem legPointMap_apply {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : X ≃L[ℝ] SeamVector n × Z) (z : X × (Unit → ℝ)) :
    legPointMap e z = (polarPoint (z.2 ()) (e z.1).1, (e z.1).2) :=
  rfl

/-- **A cut-off propagator extends smoothly** with its differential. -/
theorem exists_pairExtension {Q : PolarisedManifold n} {η : Q.PairForm n}
    (hη : IsSmoothOnTwoPoints Q η) {x₀ y₀ : Q.M} {Φ Ψ : PointVector n → PointVector n}
    {T T' : Set (PointVector n)} (hT : IsOpen T) (hT' : IsOpen T') (hΦ : ContDiffOn ℝ ∞ Φ T)
    (hΨ : ContDiffOn ℝ ∞ Ψ T')
    (hmem : ∀ u ∈ T, 0 ≤ u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hmem' : ∀ u ∈ T', 0 ≤ u 0 → Ψ u ∈ (extChartAt (𝓡∂ (n + 1)) y₀).target)
    {κ κ' : PointVector n → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ' : ContDiff ℝ ∞ κ')
    (hκT : tsupport κ ⊆ T) (hκT' : tsupport κ' ⊆ T')
    (hsep : ∀ u ∈ tsupport κ, ∀ w ∈ tsupport κ', 0 ≤ u 0 → 0 ≤ w 0 →
      (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u) ≠ (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ w)) :
    ∃ g : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ,
      ContDiff ℝ ∞ g ∧
      (∀ q ∈ pairQuadrant, g q = (κ q.1 * κ' q.2) • piecePairForm η x₀ Φ y₀ Ψ q) ∧
      ∀ q ∈ pairQuadrant, (∀ᶠ r in 𝓝[pairQuadrant] q, κ r.1 = 1 ∧ κ' r.2 = 1) →
        extDeriv g q = piecePairForm
          (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η) x₀ Φ y₀ Ψ q := by
  obtain ⟨g, hg, he⟩ := exists_contDiff_piecePairForm (η := η) (O := {z | z.1 ≠ z.2})
    (fun z hz a b hs => by
      have hz' := ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (a, b)).left_inv hs)
      exact Manifold.contDiffWithinAt_formInChart (a, b)
        ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (a, b)).map_source hs)
        (by rw [hz']; exact hη.contDiffWithinAt z hz))
    hT hT' hΦ hΨ hmem hmem' hκ hκ' hκT hκT' hsep
  refine ⟨g, hg, he, fun q hq h1 => ?_⟩
  obtain ⟨hk, hk'⟩ := h1.self_of_nhdsWithin hq
  have hu : q.1 ∈ tsupport κ := subset_tsupport _ (by rw [mem_support, hk]; norm_num)
  have hw : q.2 ∈ tsupport κ' := subset_tsupport _ (by rw [mem_support, hk']; norm_num)
  refine extDeriv_eq_piecePairForm hT hT' hΦ hΨ hmem hmem' hq (hκT hu) (hκT' hw)
    (hg.differentiable (by simp) q) ?_ (hη.contDiffWithinAt _ (hsep _ hu _ hw hq.1 hq.2))
  filter_upwards [h1, self_mem_nhdsWithin] with r hr hrq
  rw [he r hrq, hr.1, hr.2, mul_one, one_smul]

variable {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {gf₁ : GaugeFixing P₁}
  {gf₂ : GaugeFixing P₂} {B : G.S × ℝ → P.M} {s₀ : G.S} {N : Set P.M}

/-- The cut-off is one near its coordinates. -/
theorem SeamPointData.eventually_cut_eq_one (D : SeamPointData G gf₁ gf₂ B s₀ N)
    {u : PointVector n} (hu : horizontal u ∈ D.near) (hu' : |u 0| < D.width) :
    ∀ᶠ r in 𝓝[{r : PointVector n | 0 ≤ r 0}] u, D.cut r = 1 := by
  have ho : IsOpen {r : PointVector n | horizontal r ∈ D.near ∧ |r 0| < D.width} :=
    (D.isOpen_near.preimage horizontal.continuous).inter
      (isOpen_lt (f := fun r : PointVector n => |r 0|) (by fun_prop) continuous_const)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (ho.mem_nhds (show u ∈ {r : PointVector n | horizontal r ∈ D.near ∧ |r 0| < D.width} from
      ⟨hu, hu'⟩)), self_mem_nhdsWithin] with r hr h0
  exact D.cut_eq_one r hr.1 hr.2 h0

/-- Two cut-offs which are one near their coordinates. -/
theorem eventually_pair_eq_one {κ κ' : PointVector n → ℝ} {q : PointVector n × PointVector n}
    (h : ∀ᶠ r in 𝓝[{r : PointVector n | 0 ≤ r 0}] q.1, κ r = 1)
    (h' : ∀ᶠ r in 𝓝[{r : PointVector n | 0 ≤ r 0}] q.2, κ' r = 1) :
    ∀ᶠ r in 𝓝[pairQuadrant] q, κ r.1 = 1 ∧ κ' r.2 = 1 := by
  rw [show (pairQuadrant : Set (PointVector n × PointVector n)) =
    {r | 0 ≤ r 0} ×ˢ {r | 0 ≤ r 0} from rfl, nhdsWithin_prod_eq]
  exact h.prod_mk h'

variable {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm n} (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
include hJ

/-- Two points of the first piece. -/
theorem IsJoinedForms.eta_inl_inl {x y : P₁.M} (hx : x ∉ range (seamPointFst G))
    (hy : y ∉ range (seamPointFst G)) :
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        eta (G.fold (Sum.inl x), G.fold (Sum.inl y))) =
      (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        c₁.gaugeData.eta (x, y)).compContinuousLinearMap
        ((foldTangentFst G x).inverse.prodMap (foldTangentFst G y).inverse) :=
  eq_comp_prodMap_of_comp_eq (bijective_foldTangentFst G x) (bijective_foldTangentFst G y)
    (inverse_apply_of_bijective (bijective_foldTangentFst G x))
    (inverse_apply_of_bijective (bijective_foldTangentFst G y)) (hJ.eta_fst x y hx hy)

/-- Two points of the second piece. -/
theorem IsJoinedForms.eta_inr_inr {x y : P₂.M} (hx : x ∉ range (seamPointSnd G))
    (hy : y ∉ range (seamPointSnd G)) :
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        eta (G.fold (Sum.inr x), G.fold (Sum.inr y))) =
      (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        c₂.gaugeData.eta (x, y)).compContinuousLinearMap
        ((foldTangentSnd G x).inverse.prodMap (foldTangentSnd G y).inverse) :=
  eq_comp_prodMap_of_comp_eq (bijective_foldTangentSnd G x) (bijective_foldTangentSnd G y)
    (inverse_apply_of_bijective (bijective_foldTangentSnd G x))
    (inverse_apply_of_bijective (bijective_foldTangentSnd G y)) (hJ.eta_snd x y hx hy)

/-- A point of the second piece and one of the first. -/
theorem IsJoinedForms.eta_inr_inl {x : P₂.M} {y : P₁.M} (hx : x ∉ range (seamPointSnd G))
    (hy : y ∉ range (seamPointFst G)) :
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        eta (G.fold (Sum.inr x), G.fold (Sum.inl y))) =
      (seamFibre G.seamOrientation n (crossEdges G c₁ c₂ x y)).compContinuousLinearMap
        ((foldTangentSnd G x).inverse.prodMap (foldTangentFst G y).inverse) :=
  eq_comp_prodMap_of_comp_eq (bijective_foldTangentSnd G x) (bijective_foldTangentFst G y)
    (inverse_apply_of_bijective (bijective_foldTangentSnd G x))
    (inverse_apply_of_bijective (bijective_foldTangentFst G y)) (hJ.eta_cross x y hx hy)

end QuantisationTheory.BVBFV

end
