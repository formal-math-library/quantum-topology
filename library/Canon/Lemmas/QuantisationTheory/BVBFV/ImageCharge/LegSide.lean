/-
The seam integral of a polar leg and a family, as one side of a face.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossPullback
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PolarLegFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamExtension
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarForm
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SharpStrata

/-!
# Two families joined at a seam point

Two families of forms at seam points are joined by their product integrated over the seam point.
This is bilinear, changes by a sign when they are exchanged and vanishes where one of them does.
When one family is a polar leg and the other is smooth, the joined form in collar coordinates of the
leg is one side of a face, with the flux times the smooth family at the seam as limit.

## Main definitions

* `QuantisationTheory.BVBFV.fibrePairing`: two families joined.
* `QuantisationTheory.BVBFV.legPointMap`: the point of the leg and the parameters.

## Main results

* `QuantisationTheory.BVBFV.fibrePairing_split`, `QuantisationTheory.BVBFV.fibrePairing_swap`
* `QuantisationTheory.BVBFV.hasSideLimit_linearPullback_smooth`: smooth forms are sides.
* `QuantisationTheory.BVBFV.IsPolarLeg.hasSideLimit_fibrePairing`: a polar leg gives a side.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm wedgeForm wedgeForm_apply wedgeValue wedgeValue_map_comp wedgeValue_smul
  wedgeValue_swap contDiffOn_wedgeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (SeamVector n) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] (oS : Manifold.Orientation (𝓡 n) S)
  {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The forms of two families at a seam point. -/
def pairEdges (α : Y → S → (Y × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ)
    (θ : Z → S → (Z × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ) (q : Y × Z) (s : S) :
    List (HomForm ((Y × Z) × SeamVector n)) :=
  [⟨n, (α q.1 s).compContinuousLinearMap
      ((ContinuousLinearMap.fst ℝ Y Z).prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))⟩,
    ⟨n, (θ q.2 s).compContinuousLinearMap
      ((ContinuousLinearMap.snd ℝ Y Z).prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))⟩]

/-- **Two families joined** at a seam point. -/
def fibrePairing (α : Y → S → (Y × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ)
    (θ : Z → S → (Z × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ) (q : Y × Z) :
    (Y × Z) [⋀^Fin n]→L[ℝ] ℝ :=
  seamFibre oS n (pairEdges α θ q)

variable {oS} {α : Y → S → (Y × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
  {θ : Z → S → (Z × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}

omit [T2Space S] [CompactSpace S] in
/-- Its product in a chart. -/
theorem seamReading_pairEdges (q : Y × Z) (c : S) (z : SeamVector n) :
    seamReading n (pairEdges α θ q) c z = wedgeForm (n + n)
      [(⟨n, (familyReading α c (q.1, z)).compContinuousLinearMap
          ((ContinuousLinearMap.fst ℝ Y Z).prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))⟩ :
        HomForm ((Y × Z) × SeamVector n)),
      ⟨n, (familyReading θ c (q.2, z)).compContinuousLinearMap
        ((ContinuousLinearMap.snd ℝ Y Z).prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))⟩] := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeForm_apply, ← wedgeValue_map_comp]
  rfl

omit [T2Space S] [CompactSpace S] in
/-- It is continuous where the two families are. -/
theorem continuousOn_seamReading_pairEdges (q : Y × Z) {c : S}
    (hα : ContinuousOn (fun z => familyReading α c (q.1, z)) (extChartAt (𝓡 n) c).target)
    (hθ : ContinuousOn (fun z => familyReading θ c (q.2, z)) (extChartAt (𝓡 n) c).target) :
    ContinuousOn (seamReading n (pairEdges α θ q) c) (extChartAt (𝓡 n) c).target := by
  let a : Bool → SeamVector n → ((Y × Z) × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ := fun b z =>
    bif b then (familyReading α c (q.1, z)).compContinuousLinearMap
      ((ContinuousLinearMap.fst ℝ Y Z).prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))
    else (familyReading θ c (q.2, z)).compContinuousLinearMap
      ((ContinuousLinearMap.snd ℝ Y Z).prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))
  have ha : ∀ b ∈ [true, false], ContDiffOn ℝ 0 (a b) (extChartAt (𝓡 n) c).target := fun b _ => by
    cases b
    · exact contDiffOn_zero.2
        ((ContinuousAlternatingMap.compContinuousLinearMapCLM _).continuous.comp_continuousOn hθ)
    · exact contDiffOn_zero.2
        ((ContinuousAlternatingMap.compContinuousLinearMapCLM _).continuous.comp_continuousOn hα)
  exact (contDiffOn_wedgeForm (fun _ : Bool => n) a (N := n + n) [true, false] ha).continuousOn
    |>.congr fun z _ => seamReading_pairEdges q c z

omit [TopologicalSpace S] [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S] [T2Space S]
  [CompactSpace S] in
/-- Multiples of one family at a point come out of the product. -/
theorem wedgeValue_pairEdges_smul (q : Y × Z) (s : S) (r : S → ℝ) {N : ℕ}
    (w : Fin N → (Y × Z) × SeamVector n) :
    wedgeValue (pairEdges (fun u s => r s • α u s) θ q s) w =
        r s * wedgeValue (pairEdges α θ q s) w ∧
      wedgeValue (pairEdges α (fun u s => r s • θ u s) q s) w =
        r s * wedgeValue (pairEdges α θ q s) w := by
  have h : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] (a : ℝ) (f : F [⋀^Fin n]→L[ℝ] ℝ) (A : E →L[ℝ] F),
      (a • f).compContinuousLinearMap A = a • f.compContinuousLinearMap A := fun a f A =>
    ContinuousAlternatingMap.ext fun v => by simp
  simp only [pairEdges, h]
  exact ⟨wedgeValue_smul [] [_] (r s) _ w, wedgeValue_smul [_] [] (r s) _ w⟩

/-- **It splits by a cut-off** on the seam. -/
theorem fibrePairing_split (q : Y × Z) {χ : S → ℝ} (hχ : Continuous χ)
    (hα : ∀ c, ContinuousOn (fun z => familyReading α c (q.1, z)) (extChartAt (𝓡 n) c).target)
    (hθ : ∀ c, ContinuousOn (fun z => familyReading θ c (q.2, z)) (extChartAt (𝓡 n) c).target) :
    fibrePairing oS α θ q = fibrePairing oS (fun u s => χ s • α u s) θ q +
      fibrePairing oS α (fun w s => (1 - χ s) • θ w s) q := by
  have hc : ∀ c, ContinuousOn (fun z => χ ((extChartAt (𝓡 n) c).symm z))
      (extChartAt (𝓡 n) c).target := fun c =>
    hχ.comp_continuousOn (continuousOn_extChartAt_symm c)
  have h1 : ∀ c, Integrable (seamDensity oS n (pairEdges (fun u s => χ s • α u s) θ q) c) :=
    fun c => integrable_seamDensity (continuousOn_seamReading_pairEdges q
      (((hc c).smul (hα c)).congr fun z _ => ContinuousAlternatingMap.ext fun v => rfl) (hθ c))
  have h2 : ∀ c, Integrable
      (seamDensity oS n (pairEdges α (fun w s => (1 - χ s) • θ w s) q) c) :=
    fun c => integrable_seamDensity (continuousOn_seamReading_pairEdges q (hα c)
      (((continuousOn_const.sub (hc c)).smul (hθ c)).congr fun z _ =>
        ContinuousAlternatingMap.ext fun v => rfl))
  simp only [fibrePairing, seamFibre_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← integral_add (h1 c) (h2 c)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  set s := (extChartAt (𝓡 n) c).symm z
  have e1 : seamReading n (pairEdges (fun u s => χ s • α u s) θ q) c z =
      χ s • seamReading n (pairEdges α θ q) c z := ContinuousAlternatingMap.ext fun v => by
    simp only [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact (wedgeValue_pairEdges_smul q s χ _).1
  have e2 : seamReading n (pairEdges α (fun w s => (1 - χ s) • θ w s) q) c z =
      (1 - χ s) • seamReading n (pairEdges α θ q) c z := ContinuousAlternatingMap.ext fun v => by
    simp only [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact (wedgeValue_pairEdges_smul q s (fun p => 1 - χ p) _).2
  by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
  · simp only [seamDensity, indicator_of_mem hz, ← standardSlot_apply, e1, e2, map_smul,
      ← smul_add, ← add_smul, add_sub_cancel, one_smul]
  · simp only [seamDensity, indicator_of_notMem hz, add_zero]

/-- Multiples come out. -/
theorem fibrePairing_smul (q : Y × Z) (r : ℝ) :
    fibrePairing oS (fun u s => r • α u s) θ q = r • fibrePairing oS α θ q ∧
      fibrePairing oS α (fun w s => r • θ w s) q = r • fibrePairing oS α θ q :=
  ⟨seamFibre_eq_smul r fun s _ w => (wedgeValue_pairEdges_smul q s (fun _ => r) w).1,
    seamFibre_eq_smul r fun s _ w => (wedgeValue_pairEdges_smul q s (fun _ => r) w).2⟩

/-- It is zero where the second family is zero on the vectors. -/
theorem fibrePairing_comp_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : Y × Z)
    (A : E →L[ℝ] Y × Z)
    (hα : ∀ c, ContinuousOn (fun z => familyReading α c (q.1, z)) (extChartAt (𝓡 n) c).target)
    (hθ : ∀ c, ContinuousOn (fun z => familyReading θ c (q.2, z)) (extChartAt (𝓡 n) c).target)
    (h0 : ∀ s, (θ q.2 s).compContinuousLinearMap (((ContinuousLinearMap.snd ℝ Y Z).comp A).prodMap
      (ContinuousLinearMap.id ℝ (SeamVector n))) = 0) :
    (fibrePairing oS α θ q).compContinuousLinearMap A = 0 := by
  refine (seamFibre_comp (oS := oS) (F := pairEdges α θ q)
    (fun c => continuousOn_seamReading_pairEdges q (hα c) (hθ c)) A).symm.trans ?_
  have hw : ∀ (s : S) (N : ℕ) (w : Fin N → E × SeamVector n), wedgeValue ((pairEdges α θ q s).map
      (·.comp (A.prodMap (ContinuousLinearMap.id ℝ (SeamVector n))))) w = 0 := fun s N w => by
    have hz : ((θ q.2 s).compContinuousLinearMap ((ContinuousLinearMap.snd ℝ Y Z).prodMap
        (ContinuousLinearMap.id ℝ (SeamVector n)))).compContinuousLinearMap
          (A.prodMap (ContinuousLinearMap.id ℝ (SeamVector n))) =
        (0 : ℝ) • (0 : (E × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ) := by
      rw [zero_smul, ← h0 s]
      exact ContinuousAlternatingMap.ext fun v => by
        simp [comp_def, Prod.map]
    simp only [pairEdges, List.map_cons, List.map_nil, HomForm.comp, hz]
    exact (wedgeValue_smul [_] [] (0 : ℝ) _ w).trans (zero_mul _)
  rw [seamFibre_eq_sum]
  refine Finset.sum_eq_zero fun c _ => integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
  · rw [seamDensity, indicator_of_mem hz]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [seamReading, secondSlot_apply, wedgeForm_apply, hw]
  · rw [seamDensity, indicator_of_notMem hz]
    rfl

/-- **The exchange of the two families.** -/
theorem fibrePairing_swap (q : Y × Z)
    (hα : ∀ c, ContinuousOn (fun z => familyReading α c (q.1, z)) (extChartAt (𝓡 n) c).target)
    (hθ : ∀ c, ContinuousOn (fun z => familyReading θ c (q.2, z)) (extChartAt (𝓡 n) c).target) :
    fibrePairing oS α θ q = (-1 : ℝ) ^ (n * n) •
      (fibrePairing oS θ α q.swap).compContinuousLinearMap
        ((ContinuousLinearMap.snd ℝ Y Z).prod (ContinuousLinearMap.fst ℝ Y Z)) := by
  rw [fibrePairing, fibrePairing,
    ← seamFibre_comp (fun c => continuousOn_seamReading_pairEdges q.swap (hθ c) (hα c))]
  refine seamFibre_eq_smul _ fun s N w => ?_
  exact (wedgeValue_swap _ _ [] w).trans rfl

section Side

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {δ : ℝ}
  {κ' : Type*} {b : Basis κ' ℝ X}

/-- **Smooth forms are sides.** -/
theorem hasSideLimit_linearPullback_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} {g : E → E [⋀^Fin p]→L[ℝ] ℝ} (hg : ContDiff ℝ ∞ g) (π : X × (Unit → ℝ) →L[ℝ] E)
    (hδ : 0 ≤ δ) :
    HasSideLimit b U δ (linearPullback π g)
      (linearPullback (π.comp (ContinuousLinearMap.inl ℝ X (Unit → ℝ))) g) := by
  have hs : ContDiff ℝ ∞ (linearPullback π g) := contDiffOn_univ.1
    (contDiffOn_linearPullback π (contDiffOn_univ.2 hg) (mapsTo_univ _ _))
  have hv : ∀ v, ContDiff ℝ ∞ fun z => linearPullback π g z v := fun v =>
    (ContinuousAlternatingMap.apply ℝ (X × (Unit → ℝ)) ℝ v).contDiff.comp hs
  refine ⟨hs.contDiffOn, fun w r => hasOrder_of_contDiff (fun _ => hδ) (hv _),
    fun w r => hasOrder_of_contDiff (fun _ => hδ) (((hv _).fderiv_right le_rfl).clm_apply
      contDiff_const), fun w u _ => ?_⟩
  have hcont : Continuous fun a : ℝ =>
      linearPullback π g (u, fun _ => a) fun s => ((b (w s) : X), (0 : Unit → ℝ)) :=
    (hv _).continuous.comp (by fun_prop)
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine (Eq.subst (motive := fun x => Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 x)) ?_ hlim)
  simp [linearPullback, comp_def]
  rfl

variable (e : X ≃L[ℝ] SeamVector n × Z)

/-- The point of the leg at a height, and the parameters. -/
def legPointMap : X × (Unit → ℝ) →L[ℝ] PointVector n × Z :=
  (collarPointMap.comp (((ContinuousLinearMap.fst ℝ (SeamVector n) Z).comp
    (e : X →L[ℝ] SeamVector n × Z)).prodMap (ContinuousLinearMap.id ℝ (Unit → ℝ)))).prod
    (((ContinuousLinearMap.snd ℝ (SeamVector n) Z).comp (e : X →L[ℝ] SeamVector n × Z)).comp
      (ContinuousLinearMap.fst ℝ X (Unit → ℝ)))

omit [T2Space S] [CompactSpace S] in
/-- A family read at the seam and cut off on a set which a second one is supported in is smooth. -/
theorem contDiff_smul_familyReading {κ : PointVector n → ℝ} {s₀ : S} {W : Set (SeamVector n)}
    {T : Set (PointVector n)} (hκ : ContDiff ℝ ∞ κ) (hκT : tsupport κ ⊆ T)
    (hW : ∀ u ∈ T, horizontal u ∈ W) (hWs : W ⊆ (extChartAt (𝓡 n) s₀).target)
    (hθ : ∀ c, ContDiffOn ℝ ∞ (familyReading θ c) (univ ×ˢ (extChartAt (𝓡 n) c).target)) :
    ContDiff ℝ ∞ fun x : SeamVector n × Z =>
      κ (seamInclusion x.1) • familyReading θ s₀ (x.2, x.1) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : seamInclusion x.1 ∈ tsupport κ
  · have ha : x.1 ∈ (extChartAt (𝓡 n) s₀).target := hWs (by
      simpa [horizontal_seamInclusion] using hW _ (hκT hx))
    exact ((hκ.comp (seamInclusion.contDiff.comp contDiff_fst)).contDiffAt).smul
      (((hθ s₀).contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target s₀)).mem_nhds
        (show (x.2, x.1) ∈ _ from ⟨mem_univ _, ha⟩))).comp x
          (contDiffAt_snd.prodMk contDiffAt_fst))
  · refine (contDiffAt_const (c := (0 : (Z × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ))
      ).congr_of_eventuallyEq ?_
    filter_upwards [(seamInclusion.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
      ((isClosed_tsupport κ).isOpen_compl.mem_nhds hx)] with y hy
    rw [image_eq_zero_of_notMem_tsupport (show seamInclusion y.1 ∉ tsupport κ from hy), zero_smul]

variable {α : PointVector n → S → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ} {s₀ : S}
  {W : Set (SeamVector n)} {T : Set (PointVector n)}
  {L : S → PointVector n × SeamVector n → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
  {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
  {κ : PointVector n → ℝ} {σ : ℝ}

/-- **A polar leg joined to a smooth family is one side of a face.** -/
theorem IsPolarLeg.hasSideLimit_fibrePairing [FiniteDimensional ℝ X]
    (hL : IsPolarLeg s₀ id W T L A)
    (hα : ∀ u ∈ T, 0 < u 0 → ∀ c, ∀ z ∈ (extChartAt (𝓡 n) c).target,
      familyReading α c (u, z) = L c (u, z))
    (hθ : ∀ c, ContDiffOn ℝ ∞ (familyReading θ c) (univ ×ˢ (extChartAt (𝓡 n) c).target))
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hκT : tsupport κ ⊆ T)
    (hσ : ∀ a ∈ W, seamParameterSign oS s₀ id a * ((-1) ^ (n * n) *
      ∫ b : EuclideanSpace ℝ (Fin n), (‖polarPoint 1 b‖ ^ n)⁻¹ *
        A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
          fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) = σ)
    (hδ : 0 < δ) :
    HasSideLimit b univ δ
      (linearPullback (legPointMap e) fun q => κ q.1 • fibrePairing oS α θ q)
      fun x => (σ * κ (seamInclusion (e x).1)) • (familyReading θ s₀ ((e x).2, (e x).1)
        ).compContinuousLinearMap (((ContinuousLinearMap.snd ℝ (SeamVector n) Z).prod
          (ContinuousLinearMap.fst ℝ (SeamVector n) Z)).comp (e : X →L[ℝ] SeamVector n × Z)) := by
  set B : S → Z × SeamVector n → ((PointVector n × Z) × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ :=
    fun c p => (familyReading θ c p).compContinuousLinearMap
      ((ContinuousLinearMap.snd ℝ (PointVector n) Z).prodMap
        (ContinuousLinearMap.id ℝ (SeamVector n)))
  set F : PointVector n → Z → S → List (HomForm ((PointVector n × Z) × SeamVector n)) :=
    fun u w => pairEdges α θ (u, w)
  have hB : ∀ c, ContDiffOn ℝ ∞ (B c) (univ ×ˢ (extChartAt (𝓡 n) c).target) := fun c =>
    (ContinuousAlternatingMap.compContinuousLinearMapCLM
      ((ContinuousLinearMap.snd ℝ (PointVector n) Z).prodMap
        (ContinuousLinearMap.id ℝ (SeamVector n))) : ((Z × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ]
          ((PointVector n × Z) × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ).contDiff.comp_contDiffOn (hθ c)
  have hF : ∀ u ∈ T, 0 < u 0 → ∀ w ∈ (univ : Set Z), ∀ c, ∀ z ∈ (extChartAt (𝓡 n) c).target,
      seamReading n (F u w) c z = wedgeForm (n + n)
        [(⟨n, (L c (u, z)).compContinuousLinearMap ((ContinuousLinearMap.fst ℝ (PointVector n)
            Z).prodMap (ContinuousLinearMap.id ℝ (SeamVector n)))⟩ :
          HomForm ((PointVector n × Z) × SeamVector n)), ⟨n, B c (w, z)⟩] :=
    fun u hu hu0 w _ c z hz => by rw [seamReading_pairEdges, hα u hu hu0 c z hz]
  set E' := e.prodCongr (ContinuousLinearEquiv.refl ℝ (Unit → ℝ))
  set G := linearPullback (legPointMap e) fun q => κ q.1 • fibrePairing oS α θ q
  have hG : ∀ (v : Fin n → X × (Unit → ℝ)), (fun z => G z v) =
      legFibre oS κ F (fun i => legPointMap e (v i)) ∘ E' := fun v => funext fun z => by
    simp [G, linearPullback, legFibre, legPointMap, fibrePairing, F, E', comp_def]
  have hU : e ⁻¹' ((univ : Set (SeamVector n)) ×ˢ (univ : Set Z)) = univ := by simp
  have hE' : MapsTo E' (univ ×ˢ univ.pi fun _ => Ioi (0 : ℝ))
      (((univ : Set (SeamVector n)) ×ˢ (univ : Set Z)) ×ˢ univ.pi fun _ => Ioi (0 : ℝ)) :=
    fun z hz => ⟨⟨mem_univ _, mem_univ _⟩, hz.2⟩
  have hhor : ∀ x : X,
      (ContinuousLinearMap.fst ℝ (PointVector n) Z) (legPointMap e (x, 0)) 0 = 0 := fun x => by
    simp [legPointMap]
  refine ⟨contDiffOn_forms_of_apply fun v => ?_, fun w r => ?_, fun w r => ?_,
    fun w x _ => ?_⟩
  · rw [hG v]
    exact (hL.contDiffOn_legFibre isOpen_univ hB hκ hκc hκT hF _).comp
      E'.contDiff.contDiffOn hE'
  · rw [hG]
    have h := (hL.hasOrder_legFibre (oS := oS) (r := r) isOpen_univ hB hκ hκc hκT hF hδ
      fun i => legPointMap e (heightVector b (w i))).comp_parameter e
    rwa [hU] at h
  · rw [hG]
    have h := (hL.hasOrder_heightDeriv_legFibre (oS := oS) (r := r) isOpen_univ hB hκ hκc hκT hF hδ
      (v := fun i => legPointMap e (b (w i), 0)) fun i => hhor _).comp_parameter e
    rw [hU] at h
    refine h.congr isOpen_univ fun z _ => ?_
    simp only [heightDeriv, comp_apply, ContinuousLinearEquiv.comp_right_fderiv, E']
    simp
  · have hlim := hL.tendsto_legFibre (oS := oS) isOpen_univ hB hκ hκc hκT hF
      (v := fun i => legPointMap e (b (w i), 0)) (fun i => hhor _) (e x).1 (mem_univ (e x).2)
    refine (Eq.subst (motive := fun y => Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 y)) ?_ hlim).congr fun s =>
      (congrFun (hG _) (x, fun _ => s)).symm
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, B]
    by_cases hk : κ (seamInclusion (e x).1) = 0
    · simp [hk]
    have ha : (e x).1 ∈ W := by
      simpa [horizontal_seamInclusion] using
        hL.horizontal_mem _ (hκT (subset_tsupport _ hk))
    rw [← hσ _ ha]
    simp only [comp_def, id_eq]
    refine Eq.trans (congrArg (fun r => κ _ * (_ * (_ * (_ * r)))) (congrArg
      (familyReading θ s₀ ((e x).2, (e x).1)) (funext fun i => ?_))) (by ring)
    simp [legPointMap]

end Side

end QuantisationTheory.BVBFV

end
