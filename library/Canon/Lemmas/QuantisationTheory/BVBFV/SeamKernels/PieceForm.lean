/-
The fibre integral of a product of a piece, pulled back to seam points, in coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceChart
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.JointBound
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.PieceContinuity

/-!
# The fibre form of a piece in coordinates

A product of factors of one piece, which sees some of `k` seam points, gives by integration over
its other points a form on tuples of seam points.  In a product of charts this form is a finite sum
of integrals of forms that are continuous at distinct points, hence it is measurable.

## Main definitions

* `QuantisationTheory.BVBFV.pieceFibre`: the form on tuples of seam points.
* `QuantisationTheory.BVBFV.pieceForm`: its integrand in coordinates.

## Main results

* `QuantisationTheory.BVBFV.pieceFibre_eq_sum`
* `QuantisationTheory.BVBFV.stronglyMeasurable_sliceIntegral`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV (PolarisedManifold GaugeData PointFactor IsSmoothOnTwoPoints HomForm wedgeValue
  wedgeForm PowerVector ConfigurationVector configurationBulkPoint configurationBoundaryPoint
  configurationSign configurationBasis configurationFrame configurationTarget partitionWeight
  powerTangent chartTangent)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k k₁ K m : ℕ} {P : PolarisedManifold n}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] {oS : Manifold.Orientation (𝓡 n) S} {ε : ℝ}

/-- A list of factors as forms on configurations. -/
def factorForms {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (G : GaugeData n M N) (L : List (PointFactor n K m M N)) (x : Fin K → M)
    (y : Fin m → N) : List (HomForm (ConfigurationVector n K m)) :=
  L.map fun j => ⟨j.degree, j.value G x y⟩

/-- Forms at seam points as forms on tuples. -/
def seamFormFactors (L₀ : List (SeamForm n k S)) (y : Fin k → S) : List (HomForm (PowerVector n k)) :=
  L₀.map fun j => ⟨j.2.1, (show EuclideanSpace ℝ (Fin n) [⋀^Fin j.2.1]→L[ℝ] ℝ from
    j.2.2 (y j.1)).compContinuousLinearMap (ContinuousLinearMap.proj j.1)⟩

variable (σ : S → P.N) (ρ : Fin k₁ → Fin k) (G : GaugeData n P.M P.N) (c : Fin K → P.M)
  (e : Fin k → S) (e' : Fin m → P.N) (L : List (PointFactor n K (k₁ + m) P.M P.N)) (D : ℕ)

/-- **The form of a piece on tuples of seam points**: the fibre integral of a product of factors,
pulled back. -/
def pieceFibre (y : Fin k → S) : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ :=
  (fibreForm P.orientation P.boundaryOrientation (factorForms G L) D
    (σ ∘ y ∘ ρ)).compContinuousLinearMap ((powerDeriv σ (y ∘ ρ)).comp (seamSelection ρ))

/-- The coordinates of the piece. -/
def pieceSelection : PowerVector n k × ConfigurationVector n K m →L[ℝ]
    PowerVector n k₁ × ConfigurationVector n K m :=
  (seamSelection ρ).prodMap (ContinuousLinearMap.id ℝ _)

/-- The factors of the piece in coordinates. -/
def pieceFactors (z : PowerVector n k × ConfigurationVector n K m) :
    List (HomForm (PowerVector n k × ConfigurationVector n K m)) :=
  L.map fun j => ⟨j.degree, (j.value G (configurationBulkPoint c z.2)
    (seamPoints σ (e ∘ ρ) e' (pieceSelection ρ z))).compContinuousLinearMap
      ((seamFrame σ c (e ∘ ρ) e' (pieceSelection ρ z)).comp (pieceSelection ρ))⟩

/-- The integrand of the form of a piece in coordinates, without its weight. -/
def pieceForm (z : PowerVector n k × ConfigurationVector n K m) :
    PowerVector n k [⋀^Fin D]→L[ℝ] ℝ :=
  secondSlot (wedgeForm (D + (K * (n + 1) + m * n)) (pieceFactors σ ρ G c e e' L z))
    (configurationBasis n K m)

/-- The weight and sign of the charts of the other points. -/
def pieceWeight (u : ConfigurationVector n K m) : ℝ :=
  partitionWeight (n := n) (c, e') (configurationBulkPoint c u) (configurationBoundaryPoint e' u) *
    configurationSign P.orientation P.boundaryOrientation c (configurationBulkPoint c u) e'
      (configurationBoundaryPoint e' u)

/-- The coordinates of distinct points of the piece. -/
def pieceSeparated : Set (PowerVector n k × ConfigurationVector n K m) :=
  pieceSelection ρ ⁻¹' seamSeparated σ c (e ∘ ρ) e'

variable {σ ρ G c e e' L D}

/-- The product of forms pulled back is the product pulled back. -/
theorem wedgeForm_map_compContinuousLinearMap {V V' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] (T : V →L[ℝ] V') (N : ℕ)
    (l : List (HomForm V')) :
    wedgeForm N (l.map (·.comp T)) = (wedgeForm N l).compContinuousLinearMap T :=
  ContinuousAlternatingMap.ext fun x => by
    rw [_root_.BVBFV.wedgeForm_apply, _root_.BVBFV.wedgeValue_map_comp,
      ← _root_.BVBFV.wedgeForm_apply]
    rfl

/-- **The integrand of the fibre integral, pulled back to coordinates.** -/
theorem fibreValue_comp_seam (v : PowerVector n k) (u : ConfigurationVector n K m) :
    ((fibreValue P.orientation P.boundaryOrientation (factorForms G L) D c e'
        (σ ∘ (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) ∘ ρ) u).compContinuousLinearMap
      ((powerDeriv σ ((fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) ∘ ρ)).comp
        (seamSelection ρ))).compContinuousLinearMap (powerTangent e v) =
      pieceWeight c e' u • pieceForm σ ρ G c e e' L D (v, u) := by
  set y : Fin k → S := fun r => (extChartAt (𝓡 n) (e r)).symm (v r)
  set A := ((powerDeriv σ (y ∘ ρ)).comp (seamSelection ρ)).comp (powerTangent e v)
  set Ω := wedgeForm (D + (K * (n + 1) + m * n))
    ((factorForms G L (configurationBulkPoint c u) (Fin.append (σ ∘ y ∘ ρ)
      (configurationBoundaryPoint e' u))).map (·.comp seamJoin))
  have hframe : configurationFrame c (configurationBulkPoint c u) e'
      (configurationBoundaryPoint e' u) =
      ⇑(chartTangent c e' u) ∘ ⇑(configurationBasis n K m) := funext fun i =>
    (_root_.BVBFV.configurationFrame_eq_chartTangent c e' u i).trans
      (congrArg (chartTangent c e' u) (_root_.BVBFV.configurationBasis_apply i).symm)
  have hlist : (factorForms G L (configurationBulkPoint c u) (Fin.append (σ ∘ y ∘ ρ)
      (configurationBoundaryPoint e' u))).map (·.comp (seamJoin.comp
        (A.prodMap (chartTangent c e' u)))) = pieceFactors σ ρ G c e e' L (v, u) := by
    rw [factorForms, List.map_map]
    rfl
  have hΩ : Ω.compContinuousLinearMap (A.prodMap (chartTangent c e' u)) =
      wedgeForm (D + (K * (n + 1) + m * n)) (pieceFactors σ ρ G c e e' L (v, u)) := by
    rw [← hlist, ← wedgeForm_map_compContinuousLinearMap, List.map_map]
    rfl
  have hslot := secondSlot_compContinuousLinearMap Ω A (chartTangent c e' u)
    (configurationBasis n K m)
  rw [hΩ, ← hframe] at hslot
  rw [pieceForm, hslot]
  ext x
  rfl

/-- **The integrand is continuous** at distinct points. -/
theorem continuousOn_pieceForm (h : IsSeamMap oS P.boundaryOrientation σ ε)
    (hi : G.incl = P.incl) (hη : IsSmoothOnTwoPoints P G.eta) (hL : ∀ j ∈ L, j.IsRegular) :
    ContinuousOn (pieceForm σ ρ G c e e' L D) (pieceSeparated σ ρ c e e') := by
  have := finiteDimensional_blockForms (n := n) (k := k) (D := D)
  have hw : ContinuousOn (fun z => wedgeForm (D + (K * (n + 1) + m * n))
      (pieceFactors σ ρ G c e e' L z)) (pieceSeparated σ ρ c e e') := by
    refine _root_.BVBFV.continuousOn_wedgeForm PointFactor.degree _ L fun j hj => ?_
    refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (pieceSelection (n := n) (K := K) (m := m) ρ) :
        (PowerVector n k₁ × ConfigurationVector n K m) [⋀^Fin j.degree]→L[ℝ] ℝ →L[ℝ]
          (PowerVector n k × ConfigurationVector n K m) [⋀^Fin j.degree]→L[ℝ] ℝ
        ).continuous.comp_continuousOn
        ((continuousOn_value_seamFrame h hi hη (hL j hj) c (e ∘ ρ) e').comp
          (pieceSelection ρ).continuous.continuousOn fun z hz => hz)).congr fun z _ => ?_
    exact ContinuousAlternatingMap.ext fun x => rfl
  exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.inl ℝ (PowerVector n k) (ConfigurationVector n K m)) :
      (PowerVector n k × ConfigurationVector n K m) [⋀^Fin D]→L[ℝ] ℝ →L[ℝ]
        PowerVector n k [⋀^Fin D]→L[ℝ] ℝ).continuous.comp
      (_root_.BVBFV.frameContraction (q := D)
        fun i => ((0 : PowerVector n k), configurationBasis n K m i)).continuous).comp_continuousOn hw

omit [IsManifold (𝓡 n) ∞ S] in
/-- The coordinates of distinct points of the piece form a measurable set. -/
theorem measurableSet_pieceSeparated (hσ : Continuous σ) :
    MeasurableSet (pieceSeparated σ ρ c e e') :=
  (measurableSet_seamSeparated hσ c (e ∘ ρ) e').preimage (pieceSelection ρ).continuous.measurable

/-- **The integrals over the slices are measurable.** -/
theorem stronglyMeasurable_sliceIntegral (h : IsSeamMap oS P.boundaryOrientation σ ε)
    (hi : G.incl = P.incl) (hη : IsSmoothOnTwoPoints P G.eta) (hL : ∀ j ∈ L, j.IsRegular) :
    StronglyMeasurable fun v : PowerVector n k => ∫ u, (pieceSeparated σ ρ c e e').indicator
      (fun z => pieceWeight c e' z.2 • pieceForm σ ρ G c e e' L D z) (v, u) := by
  have := sigmaFinite_volume_configuration (n := n) (K := K) (m := m)
  have := finiteDimensional_blockForms (n := n) (k := k) (D := D)
  refine StronglyMeasurable.integral_prod_right' (f := (pieceSeparated σ ρ c e e').indicator
    fun z => pieceWeight c e' z.2 • pieceForm σ ρ G c e e' L D z) ?_
  set A := pieceSeparated (K := K) (m := m) σ ρ c e e'
  have hA : MeasurableSet A := measurableSet_pieceSeparated h.smooth.continuous
  have hc : ContinuousOn (fun z => pieceWeight c e' z.2 • pieceForm σ ρ G c e e' L D z) A :=
    ((continuousOn_pieceWeight c e').comp continuous_snd.continuousOn fun z hz =>
      ⟨hz.2.1, hz.2.2.1⟩).smul (continuousOn_pieceForm h hi hη hL)
  refine (congrArg StronglyMeasurable ?_).mp
    ((MeasurableEmbedding.subtype_coe hA).stronglyMeasurable_extend hc.domRestrict.stronglyMeasurable
      (stronglyMeasurable_zero (β := PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)))
  funext z
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    exact Subtype.val_injective.extend_apply _ _ (⟨z, hz⟩ : A)
  · rw [indicator_of_notMem hz]
    exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hz (ha ▸ a.2)

/-- **The form of a piece in a product of charts is a sum of integrals over slices.** -/
theorem pieceFibre_eq_sum (h : IsSeamMap oS P.boundaryOrientation σ ε) (hρ : Injective ρ)
    {SA : Finset ((Fin K → P.M) × (Fin m → P.N))}
    (hSA : ∀ ce ∉ SA, ∀ x y, partitionWeight (n := n) ce x y = 0)
    {v : PowerVector n k} (hv : ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target) :
    (pieceFibre σ ρ G L D fun r => (extChartAt (𝓡 n) (e r)).symm (v r)).compContinuousLinearMap
        (powerTangent e v) =
      ∑ ce ∈ SA, ∫ u, (pieceSeparated σ ρ ce.1 e ce.2).indicator
        (fun z => pieceWeight ce.1 ce.2 z.2 • pieceForm σ ρ G ce.1 e ce.2 L D z) (v, u) := by
  have := finiteDimensional_blockForms (n := n) (k := k) (D := D)
  have := finiteDimensional_blockForms (n := n) (k := k₁) (D := D)
  set y : Fin k → S := fun r => (extChartAt (𝓡 n) (e r)).symm (v r)
  set A := ((powerDeriv σ (y ∘ ρ)).comp (seamSelection ρ)).comp (powerTangent e v)
  have hpow : Surjective (powerDeriv (n := n) σ (y ∘ ρ)) := fun a => by
    choose x hx using fun r => (h.bijective (y (ρ r))).2 (a r)
    exact ⟨x, funext hx⟩
  have hsel : Surjective (seamSelection (n := n) ρ) := fun a =>
    ⟨Function.extend ρ a 0, funext fun r => hρ.extend_apply a 0 r⟩
  have hsurj : Surjective A := fun a => by
    obtain ⟨b, rfl⟩ := hpow a
    obtain ⟨b, rfl⟩ := hsel b
    obtain ⟨b, rfl⟩ := _root_.BVBFV.surjective_powerTangent hv b
    exact ⟨b, rfl⟩
  set T : PowerVector n k₁ [⋀^Fin D]→L[ℝ] ℝ →L[ℝ] PowerVector n k [⋀^Fin D]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM A
  obtain ⟨κ, -, hT⟩ := T.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 fun a b hab =>
    ContinuousAlternatingMap.ext fun x => by
      choose z hz using fun i => hsurj (x i)
      have h' := congrArg (fun f : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ => f z) hab
      obtain rfl : (fun i => A (z i)) = x := funext hz
      exact h')
  have hT' : ∀ a : PowerVector n k₁ [⋀^Fin D]→L[ℝ] ℝ, T a =
      (a.compContinuousLinearMap ((powerDeriv σ (y ∘ ρ)).comp
        (seamSelection ρ))).compContinuousLinearMap (powerTangent e v) := fun a =>
    ContinuousAlternatingMap.ext fun x => rfl
  rw [pieceFibre, ← hT', fibreForm_eq_sum hSA, map_sum]
  refine Finset.sum_congr rfl fun ce _ => ?_
  let _ : CompleteSpace (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) := FiniteDimensional.complete ℝ _
  let _ : CompleteSpace (PowerVector n k₁ [⋀^Fin D]→L[ℝ] ℝ) := FiniteDimensional.complete ℝ _
  rw [← ContinuousLinearMap.integral_comp_comm' T hT]
  set B := Prod.mk v ⁻¹' pieceSeparated σ ρ ce.1 e ce.2
  have hB : MeasurableSet B :=
    (measurableSet_pieceSeparated h.smooth.continuous).preimage measurable_prodMk_left
  have hset : fibreTarget (n := n) ce.1 ce.2 (σ ∘ y ∘ ρ) =ᵐ[volume] B := by
    have hnull : volume (⋃ w : Fin K, {u : ConfigurationVector n K m | u.1 w 0 = 0}) = 0 :=
      measure_iUnion_null fun w => _root_.BVBFV.volume_height_eq_zero w
    refine eventuallyEq_set.2 ((measure_eq_zero_iff_ae_notMem.1 hnull).mono fun u hu => ?_)
    constructor
    · intro hu'
      exact ⟨fun r => hv (ρ r), hu'.1.1, hu'.1.2.1, hu'.1.2.2.1, hu'.2,
        fun w hw => hu (mem_iUnion.2 ⟨w, hw⟩)⟩
    · intro hu'
      exact ⟨⟨hu'.2.1, hu'.2.2.1, hu'.2.2.2.1, fun b b' hb => Fin.natAdd_injective m k₁
        (hu'.2.2.2.2.1 (by simp only [seamPoints, Fin.append_right]; exact hb))⟩, hu'.2.2.2.2.1⟩
  rw [setIntegral_congr_set hset, ← integral_indicator hB]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show B.indicator (fun u => T _) u = _
  rw [show (fun u => T (fibreValue P.orientation P.boundaryOrientation (factorForms G L) D ce.1
      ce.2 (σ ∘ y ∘ ρ) u)) = fun u => pieceWeight ce.1 ce.2 u • pieceForm σ ρ G ce.1 e ce.2 L D
        (v, u) from funext fun u => (hT' _).trans (fibreValue_comp_seam v u)]
  exact Set.indicator_comp_right (f := Prod.mk v) (s := pieceSeparated σ ρ ce.1 e ce.2)
    (g := fun z => pieceWeight ce.1 ce.2 z.2 • pieceForm σ ρ G ce.1 e ce.2 L D z)

end QuantisationTheory.BVBFV
