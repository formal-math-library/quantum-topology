/-
The sides of the joined propagator between the pieces near a seam point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CrossCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SideLeg

/-!
# Sides of the propagator between the pieces

The two propagators joined at a seam point split, by a cut-off on the seam, into a leg at each of
the two points, each joined to a smooth family.  Such a leg is one side of a face; when the smooth
family is a propagator at a seam point, its limit is that propagator at the seam coordinates, and
on vectors of two seam points it vanishes.

## Main results

* `QuantisationTheory.BVBFV.IsSideLeg.hasSideLimit_leg`: a leg is a side.
* `QuantisationTheory.BVBFV.fibrePairing_split_swap`: the split.
* `QuantisationTheory.BVBFV.familyReading_eq_piecePairForm`: the limit.
* `QuantisationTheory.BVBFV.fibrePairing_comp_seam_eq_zero`: the vanishing.
* `QuantisationTheory.BVBFV.eta_apply_seamPointFst`, `eta_apply_seamPointSnd`: the boundary
  conditions at the seam.
-/

open MeasureTheory Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm transposeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A point and the parameters exchanged. -/
abbrev pairSwap (Y Z : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] : Y × Z →L[ℝ] Z × Y :=
  (ContinuousLinearMap.snd ℝ Y Z).prod (ContinuousLinearMap.fst ℝ Y Z)

variable {n : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (SeamVector n) S]
  [IsManifold (𝓡 n) ∞ S] {P Q : PolarisedManifold n} {s₀ : S}

section Fibre

variable [T2Space S] [CompactSpace S] {oS : Manifold.Orientation (𝓡 n) S}
  {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : Y → S → (Y × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
  {θ : Z → S → (Z × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}

/-- Joined families depend only on the values at the two points. -/
theorem fibrePairing_congr {α' : Y → S → (Y × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    {θ' : Z → S → (Z × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ} {q : Y × Z} (h₁ : α q.1 = α' q.1)
    (h₂ : θ q.2 = θ' q.2) : fibrePairing oS α θ q = fibrePairing oS α' θ' q := by
  unfold fibrePairing
  refine congrArg (seamFibre oS n) (funext fun s => ?_)
  simp only [pairEdges, h₁, h₂]

/-- **The split by a cut-off**, the part at the second point with the families exchanged. -/
theorem fibrePairing_split_swap (q : Y × Z) {χ : S → ℝ} (hχ : Continuous χ)
    (hα : ∀ c, ContinuousOn (fun z => familyReading α c (q.1, z)) (extChartAt (𝓡 n) c).target)
    (hθ : ∀ c, ContinuousOn (fun z => familyReading θ c (q.2, z)) (extChartAt (𝓡 n) c).target)
    {α' : Y → S → (Y × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    {θ' : Z → S → (Z × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    (hα' : α' q.1 = fun s => χ s • α q.1 s) (hθ' : θ' q.2 = fun s => (1 - χ s) • θ q.2 s) :
    fibrePairing oS α θ q = fibrePairing oS α θ' q + (-1 : ℝ) ^ (n * n) •
      (fibrePairing oS θ α' q.swap).compContinuousLinearMap (pairSwap Y Z) := by
  have hαc : ∀ c, ContinuousOn (fun z => familyReading (fun u s => χ s • α u s) c (q.1, z))
      (extChartAt (𝓡 n) c).target := fun c =>
    ((hχ.comp_continuousOn (continuousOn_extChartAt_symm c)).smul (hα c)).congr fun z _ =>
      ContinuousAlternatingMap.ext fun v => rfl
  rw [fibrePairing_split q hχ hα hθ, fibrePairing_swap q hαc hθ, add_comm,
    fibrePairing_congr (α := α) (α' := α) (θ := fun w s => (1 - χ s) • θ w s) (θ' := θ') rfl
      hθ'.symm,
    fibrePairing_congr (α := θ) (α' := θ) (θ := fun u s => χ s • α u s) (θ' := α')
      (q := q.swap) rfl hα'.symm]

end Fibre

/-- **A family of a propagator at a seam point at seam coordinates** is that propagator in
coordinates of the points. -/
theorem familyReading_eq_piecePairForm (η : Q.PairForm n) {j : S → Q.M}
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) {x₀ y₀ : Q.M} {Φ Ψ : PointVector n → PointVector n}
    {T : Set (PointVector n)} (hT : IsOpen T) (hΦ : ContDiffOn ℝ ∞ Φ T)
    (hmem : ∀ u ∈ T, 0 ≤ u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hseam : ∀ a, seamInclusion a ∈ T → a ∈ (extChartAt (𝓡 n) s₀).target ∧
      (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ (seamInclusion a)) =
        j ((extChartAt (𝓡 n) s₀).symm a))
    {a : SeamVector n} (ha : seamInclusion a ∈ T) (w : PointVector n) :
    familyReading (seamPairForm η j y₀ Ψ) s₀ (w, a) =
      (piecePairForm η y₀ Ψ x₀ Φ (w, seamInclusion a)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ (PointVector n)).prodMap seamInclusion) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [familyReading, seamPairForm, piecePairForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [(hseam a ha).2]
  refine congrArg (η _) (funext fun i => ?_)
  refine Prod.ext rfl ?_
  exact (collarTangent_seamInclusion_coordinates hj hT hΦ hmem hseam ha (v i).2).symm

/-- Transposed forms in coordinates. -/
theorem piecePairForm_transposeForm (η : Q.PairForm n) (x₀ y₀ : Q.M)
    (Φ Ψ : PointVector n → PointVector n) (q : PointVector n × PointVector n) :
    piecePairForm (transposeForm η) x₀ Φ y₀ Ψ q =
      (piecePairForm η y₀ Ψ x₀ Φ q.swap).compContinuousLinearMap
        (pairSwap (PointVector n) (PointVector n)) :=
  ContinuousAlternatingMap.ext fun _ => transposeForm_apply η _ _

variable [T2Space S] [CompactSpace S] {oS : Manifold.Orientation (𝓡 n) S}
  {B : S × ℝ → P.M} {f : Q.M → P.M} {c : ℝ} {j : S → Q.M} {η : Q.PairForm n}
  {Φ : PointVector n → PointVector n} {O : Set (PointVector n)} {W : Set (SeamVector n)}
  {T : Set (PointVector n)}
  {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}

/-- **A leg joined to a smooth family is a side.** -/
theorem IsSideLeg.hasSideLimit_leg (hL : IsSideLeg f B s₀ c j η Φ O W T A)
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (e : X ≃L[ℝ] SeamVector n × Z)
    {θ : Z → S → (Z × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    (hθ : ∀ c, ContDiffOn ℝ ∞ (familyReading θ c) (univ ×ˢ (extChartAt (𝓡 n) c).target))
    {κ : PointVector n → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hκT : tsupport κ ⊆ T) {σ δ : ℝ}
    (hσ : ∀ a ∈ W, seamParameterSign oS s₀ id a * ((-1) ^ (n * n) *
      ∫ b : EuclideanSpace ℝ (Fin n), (‖polarPoint 1 b‖ ^ n)⁻¹ *
        A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
          fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) = σ)
    (hδ : 0 < δ) {κ' : Type*} {b : Basis κ' ℝ X} :
    HasSideLimit b univ δ
      (linearPullback (legPointMap e) fun q =>
        κ q.1 • fibrePairing oS (seamPairForm η j (j s₀) Φ) θ q)
      fun x => σ • (κ (seamInclusion (e x).1) • familyReading θ s₀ ((e x).2, (e x).1)
        ).compContinuousLinearMap ((pairSwap (SeamVector n) Z).comp
          (e : X →L[ℝ] SeamVector n × Z)) := by
  have h := hL.isPolarLeg.hasSideLimit_fibrePairing (oS := oS) (b := b) e
    (α := seamPairForm η j (j s₀) Φ) (fun u hu hu0 c z hz =>
      familyReading_seamPairForm η hj (hL.mem_target u hu hu0.le) hz) hθ hκ hκc hκT hσ hδ
  have he : ∀ x, σ • (κ (seamInclusion (e x).1) • familyReading θ s₀ ((e x).2, (e x).1)
      ).compContinuousLinearMap ((pairSwap (SeamVector n) Z).comp
        (e : X →L[ℝ] SeamVector n × Z)) =
      (σ * κ (seamInclusion (e x).1)) • (familyReading θ s₀ ((e x).2, (e x).1)
        ).compContinuousLinearMap ((pairSwap (SeamVector n) Z).comp
          (e : X →L[ℝ] SeamVector n × Z)) := fun x =>
    ContinuousAlternatingMap.ext fun v => by simp [mul_assoc]
  simp only [he]
  exact h

omit [T2Space S] [CompactSpace S] in
/-- The limit of a leg is smooth. -/
theorem IsSideLeg.contDiff_legLimit (hL : IsSideLeg f B s₀ c j η Φ O W T A)
    {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : X ≃L[ℝ] SeamVector n × Z) {θ : Z → S → (Z × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    (hθ : ∀ c, ContDiffOn ℝ ∞ (familyReading θ c) (univ ×ˢ (extChartAt (𝓡 n) c).target))
    {κ : PointVector n → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκT : tsupport κ ⊆ T) (σ : ℝ) :
    ContDiff ℝ ∞ fun x => σ • (κ (seamInclusion (e x).1) • familyReading θ s₀ ((e x).2, (e x).1)
      ).compContinuousLinearMap ((pairSwap (SeamVector n) Z).comp
        (e : X →L[ℝ] SeamVector n × Z)) :=
  (contDiff_const (c := σ)).smul ((ContinuousAlternatingMap.compContinuousLinearMapCLM
    ((pairSwap (SeamVector n) Z).comp (e : X →L[ℝ] SeamVector n × Z)) :
      ((Z × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] X [⋀^Fin n]→L[ℝ] ℝ).contDiff.comp
    ((contDiff_smul_familyReading (W := (extChartAt (𝓡 n) s₀).target) hκ hκT
      (fun u hu => hL.isPolarLeg.param_mapsTo (hL.isPolarLeg.horizontal_mem u hu))
      subset_rfl hθ).comp (e : X →L[ℝ] SeamVector n × Z).contDiff))

/-- **A leg is zero on seam vectors at the second point**, where the family is a propagator which
vanishes on pairs of seam points. -/
theorem fibrePairing_comp_seam_eq_zero {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : Y → S → (Y × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    (hvan : ∀ s s', s ≠ s' → Manifold.pullback ((𝓡 n).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map j j : S × S → Q.M × Q.M) η (s, s') = 0)
    {x₀ : Q.M} (hT : IsOpen T) (hΦ : ContDiffOn ℝ ∞ Φ T)
    (hmem : ∀ u ∈ T, 0 ≤ u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hseam : ∀ a, seamInclusion a ∈ T → a ∈ (extChartAt (𝓡 n) s₀).target ∧
      (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ (seamInclusion a)) =
        j ((extChartAt (𝓡 n) s₀).symm a))
    {θ : PointVector n → S → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    (hθ : ∀ c, ContDiffOn ℝ ∞ (familyReading θ c) (univ ×ˢ (extChartAt (𝓡 n) c).target))
    {a : SeamVector n} (ha : seamInclusion a ∈ T) {ρ : S → ℝ}
    (hρ : ρ ((extChartAt (𝓡 n) s₀).symm a) = 0) {r : ℝ}
    (he : θ (seamInclusion a) = fun s => (r * ρ s) • seamPairForm η j x₀ Φ (seamInclusion a) s)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : Y) (F : E →L[ℝ] Y)
    (G : E →L[ℝ] SeamVector n)
    (hα : ∀ c, ContinuousOn (fun z => familyReading α c (q, z)) (extChartAt (𝓡 n) c).target) :
    (fibrePairing oS α θ (q, seamInclusion a)).compContinuousLinearMap
      (F.prod (seamInclusion.comp G)) = 0 := by
  refine fibrePairing_comp_eq_zero _ _ hα (fun c => ((hθ c).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn fun z hz =>
      mk_mem_prod (mem_univ _) hz)) fun s => ?_
  rw [he]
  by_cases hs : (extChartAt (𝓡 n) s₀).symm a = s
  · subst hs
    simp only [hρ, mul_zero, zero_smul]
    exact ContinuousAlternatingMap.ext fun v => rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : (seamPairForm η j x₀ Φ (seamInclusion a) s)
      (fun i => (seamInclusion (G (v i).1), (v i).2)) = 0 := by
    have h0 := congrArg (fun T : (SeamVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ => T fun i =>
      (tangentCoordChange (𝓡 n) s₀ ((extChartAt (𝓡 n) s₀).symm a)
        ((extChartAt (𝓡 n) s₀).symm a) (G (v i).1), (v i).2)) (hvan _ s hs)
    refine Eq.trans ?_ h0
    refine Eq.trans ?_ (Manifold.pullback_apply _ _ _ _).symm
    rw [mfderiv_prodMap (p := ((extChartAt (𝓡 n) s₀).symm a, s))
      (hj.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
    simp only [seamPairForm]
    rw [(hseam a ha).2]
    refine congrArg (η _) (funext fun i => ?_)
    exact Prod.ext (collarTangent_seamInclusion_coordinates hj hT hΦ hmem hseam ha _) rfl
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, comp_def, smul_eq_mul]
  exact mul_eq_zero_of_right _ hv

omit [T2Space S] [CompactSpace S] [TopologicalSpace S] [ChartedSpace (SeamVector n) S]
  [IsManifold (𝓡 n) ∞ S] in
/-- The propagator of the first piece vanishes on seam vectors at its second point. -/
theorem eta_apply_seamPointFst {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
    {gf₁ : GaugeFixing P₁} (c₁ : ResidualBases gf₁) {x : P₁.M} {s : G.S}
    (hne : x ≠ seamPointFst G s) (w : Fin n → PointVector n) (u : Fin n → SeamVector n) :
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
      c₁.gaugeData.eta (x, seamPointFst G s)) (fun i => (w i, seamTangentFst G s (u i))) = 0 := by
  rw [seamTangentFst, show seamPointFst G = P₁.incl ∘ G.seam₁ from rfl,
    mfderiv_comp s ((P₁.smooth_incl _).mdifferentiableAt (by simp))
      ((G.seam₁_spec.1 s).mdifferentiableAt (by simp))]
  exact gf₁.isPropagator.2.2.1 (G.seam₁ s) (G.seam₁_spec.2.2.2.2 (mem_range_self s)) x hne _ _

omit [T2Space S] [CompactSpace S] [TopologicalSpace S] [ChartedSpace (SeamVector n) S]
  [IsManifold (𝓡 n) ∞ S] in
/-- The propagator of the second piece vanishes on seam vectors at its first point. -/
theorem eta_apply_seamPointSnd {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
    {gf₂ : GaugeFixing P₂} (c₂ : ResidualBases gf₂) {y : P₂.M} {s : G.S}
    (hne : seamPointSnd G s ≠ y) (u : Fin n → SeamVector n) (w : Fin n → PointVector n) :
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
      c₂.gaugeData.eta (seamPointSnd G s, y)) (fun i => (seamTangentSnd G s (u i), w i)) = 0 := by
  rw [seamTangentSnd, show seamPointSnd G = P₂.incl ∘ G.seam₂ from rfl,
    mfderiv_comp s ((P₂.smooth_incl _).mdifferentiableAt (by simp))
      ((G.seam₂_spec.1 s).mdifferentiableAt (by simp))]
  exact gf₂.isPropagator.2.1 (G.seam₂ s) (G.seam₂_spec.2.2.2.2 (mem_range_self s)) y hne _ _

end QuantisationTheory.BVBFV

end
