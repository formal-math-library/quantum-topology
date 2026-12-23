/-
Products of forms on two pieces joined at seam points are bounded by integrable functions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.FibreIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.PieceCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.ScaleDomination
import Canon.Manifold.DifferentialForm

/-!
# The product of two pieces along seam points is absolutely integrable

The coordinates are those of `k` points of the seam and of the other points of two pieces, each
piece seeing some of the seam points.  A product of regular factors of both pieces and of smooth
forms at seam points, on the frame of the product of charts, is dominated on compact sets by an
integrable function: near every configuration the scales of both pieces are linear in common
coordinates.

## Main definitions

* `QuantisationTheory.BVBFV.firstPiece`, `QuantisationTheory.BVBFV.secondPiece`: the coordinates of
  one piece.
* `QuantisationTheory.BVBFV.jointIntegrand`: the product on the frame.

## Main results

* `QuantisationTheory.BVBFV.exists_jointDomination`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV (PolarisedManifold GaugeData PointFactor IsSmoothOnTwoPoints HomForm wedgeValue
  PowerVector ConfigurationVector configurationPosition configurationBulkPoint powerTangent
  bulkHeight clusterSeparation ClusterPair IsLinearScaleTame IsSeparated)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k k₁ k₂ K₁ K₂ m₁ m₂ : ℕ}

/-- The coordinates of seam points and of the other points of two pieces. -/
abbrev JointVector (n k K₁ m₁ K₂ m₂ : ℕ) : Type :=
  (PowerVector n k × ConfigurationVector n K₁ m₁) × ConfigurationVector n K₂ m₂

/-- Lebesgue measure on these coordinates. -/
def jointVolume (n k K₁ m₁ K₂ m₂ : ℕ) : Measure (JointVector n k K₁ m₁ K₂ m₂) :=
  ((volume : Measure (PowerVector n k)).prod (volume : Measure (ConfigurationVector n K₁ m₁))).prod
    (volume : Measure (ConfigurationVector n K₂ m₂))

/-- Lebesgue measure on these coordinates is a Haar measure. -/
theorem isAddHaarMeasure_jointVolume (n k K₁ m₁ K₂ m₂ : ℕ) :
    (jointVolume n k K₁ m₁ K₂ m₂).IsAddHaarMeasure := by
  have := sigmaFinite_volume_configuration (n := n) (K := K₁) (m := m₁)
  have := sigmaFinite_volume_configuration (n := n) (K := K₂) (m := m₂)
  have := _root_.BVBFV.isAddHaarMeasure_volume_configurationVector (n := n) (k := K₁) (m := m₁)
  have := _root_.BVBFV.isAddHaarMeasure_volume_configurationVector (n := n) (k := K₂) (m := m₂)
  have : ((volume : Measure (PowerVector n k)).prod
      (volume : Measure (ConfigurationVector n K₁ m₁))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- Some of the seam points of a tuple. -/
def seamSelection (ρ : Fin k₁ → Fin k) : PowerVector n k →L[ℝ] PowerVector n k₁ :=
  ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (ρ r)

/-- The coordinates of the first piece. -/
def firstPiece (ρ : Fin k₁ → Fin k) :
    JointVector n k K₁ m₁ K₂ m₂ →L[ℝ] PowerVector n k₁ × ConfigurationVector n K₁ m₁ :=
  ((seamSelection ρ).prodMap (ContinuousLinearMap.id ℝ _)).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The coordinates of the second piece. -/
def secondPiece (ρ : Fin k₂ → Fin k) :
    JointVector n k K₁ m₁ K₂ m₂ →L[ℝ] PowerVector n k₂ × ConfigurationVector n K₂ m₂ :=
  ((seamSelection ρ).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    (ContinuousLinearMap.fst ℝ _ _))).prod (ContinuousLinearMap.snd ℝ _ _)

variable {P₁ P₂ : PolarisedManifold n}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S]

/-- A smooth form at one of the seam points. -/
def SeamForm (n k : ℕ) (S : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] :=
  Fin k × Σ q : ℕ, (s : S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ

variable (σ₁ : S → P₁.N) (σ₂ : S → P₂.N) (G₁ : GaugeData n P₁.M P₁.N) (G₂ : GaugeData n P₂.M P₂.N)
  (c₁ : Fin K₁ → P₁.M) (c₂ : Fin K₂ → P₂.M) (e : Fin k → S) (e₁ : Fin m₁ → P₁.N)
  (e₂ : Fin m₂ → P₂.N) (ρ₁ : Fin k₁ → Fin k) (ρ₂ : Fin k₂ → Fin k)

/-- The forms of both pieces and at seam points, pulled back to the common coordinates. -/
def jointFactors (L₀ : List (SeamForm n k S)) (L₁ : List (PointFactor n K₁ (k₁ + m₁) P₁.M P₁.N))
    (L₂ : List (PointFactor n K₂ (k₂ + m₂) P₂.M P₂.N)) (z : JointVector n k K₁ m₁ K₂ m₂) :
    List (HomForm (JointVector n k K₁ m₁ K₂ m₂)) :=
  L₀.map (fun j => (⟨j.2.1, (show EuclideanSpace ℝ (Fin n) [⋀^Fin j.2.1]→L[ℝ] ℝ from
      j.2.2 ((extChartAt (𝓡 n) (e j.1)).symm (z.1.1 j.1))).compContinuousLinearMap
    ((ContinuousLinearMap.proj j.1).comp ((powerTangent e z.1.1).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))))⟩ :
        HomForm (JointVector n k K₁ m₁ K₂ m₂))) ++
  (L₁.map (fun j => (⟨j.degree, (j.value G₁ (configurationBulkPoint c₁ z.1.2)
      (seamPoints σ₁ (e ∘ ρ₁) e₁ (firstPiece ρ₁ z))).compContinuousLinearMap
        ((seamFrame σ₁ c₁ (e ∘ ρ₁) e₁ (firstPiece ρ₁ z)).comp (firstPiece ρ₁))⟩ :
          HomForm (JointVector n k K₁ m₁ K₂ m₂))) ++
  L₂.map (fun j => (⟨j.degree, (j.value G₂ (configurationBulkPoint c₂ z.2)
      (seamPoints σ₂ (e ∘ ρ₂) e₂ (secondPiece ρ₂ z))).compContinuousLinearMap
        ((seamFrame σ₂ c₂ (e ∘ ρ₂) e₂ (secondPiece ρ₂ z)).comp (secondPiece ρ₂))⟩ :
          HomForm (JointVector n k K₁ m₁ K₂ m₂))))

/-- The degree of a form of a product of both pieces. -/
def jointDegree : SeamForm n k S ⊕ PointFactor n K₁ (k₁ + m₁) P₁.M P₁.N ⊕
    PointFactor n K₂ (k₂ + m₂) P₂.M P₂.N → ℕ :=
  Sum.elim (fun j => j.2.1) (Sum.elim (·.degree) (·.degree))

/-- A form of a product of both pieces in the common coordinates. -/
def jointForm (z : JointVector n k K₁ m₁ K₂ m₂) :
    ∀ j : SeamForm n k S ⊕ PointFactor n K₁ (k₁ + m₁) P₁.M P₁.N ⊕
      PointFactor n K₂ (k₂ + m₂) P₂.M P₂.N,
      JointVector n k K₁ m₁ K₂ m₂ [⋀^Fin (jointDegree j)]→L[ℝ] ℝ
  | Sum.inl j => (show EuclideanSpace ℝ (Fin n) [⋀^Fin j.2.1]→L[ℝ] ℝ from
      j.2.2 ((extChartAt (𝓡 n) (e j.1)).symm (z.1.1 j.1))).compContinuousLinearMap
    ((ContinuousLinearMap.proj j.1).comp ((powerTangent e z.1.1).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))))
  | Sum.inr (Sum.inl j) => (j.value G₁ (configurationBulkPoint c₁ z.1.2)
      (seamPoints σ₁ (e ∘ ρ₁) e₁ (firstPiece ρ₁ z))).compContinuousLinearMap
        ((seamFrame σ₁ c₁ (e ∘ ρ₁) e₁ (firstPiece ρ₁ z)).comp (firstPiece ρ₁))
  | Sum.inr (Sum.inr j) => (j.value G₂ (configurationBulkPoint c₂ z.2)
      (seamPoints σ₂ (e ∘ ρ₂) e₂ (secondPiece ρ₂ z))).compContinuousLinearMap
        ((seamFrame σ₂ c₂ (e ∘ ρ₂) e₂ (secondPiece ρ₂ z)).comp (secondPiece ρ₂))

/-- The product on the frame of the product of charts. -/
def jointIntegrand {N : ℕ} (L₀ : List (SeamForm n k S))
    (L₁ : List (PointFactor n K₁ (k₁ + m₁) P₁.M P₁.N))
    (L₂ : List (PointFactor n K₂ (k₂ + m₂) P₂.M P₂.N))
    (B : Basis (Fin N) ℝ (JointVector n k K₁ m₁ K₂ m₂)) (z : JointVector n k K₁ m₁ K₂ m₂) : ℝ :=
  wedgeValue (jointFactors σ₁ σ₂ G₁ G₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂ L₀ L₁ L₂ z) B

/-- The coordinates of distinct points in both pieces. -/
def jointSeparated : Set (JointVector n k K₁ m₁ K₂ m₂) :=
  {z | (∀ r, z.1.1 r ∈ (extChartAt (𝓡 n) (e r)).target) ∧
    firstPiece ρ₁ z ∈ seamSeparated σ₁ c₁ (e ∘ ρ₁) e₁ ∧
    secondPiece ρ₂ z ∈ seamSeparated σ₂ c₂ (e ∘ ρ₂) e₂}

/-- The coordinates in the targets of the charts. -/
def jointDomain : Set (JointVector n k K₁ m₁ K₂ m₂) :=
  {z | (∀ r, z.1.1 r ∈ (extChartAt (𝓡 n) (e r)).target) ∧
    (∀ v, z.1.2.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c₁ v)).target) ∧
    (∀ b, z.1.2.2 b ∈ (extChartAt (𝓡 n) (e₁ b)).target) ∧
    (∀ v, z.2.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c₂ v)).target) ∧
    ∀ b, z.2.2 b ∈ (extChartAt (𝓡 n) (e₂ b)).target}

variable {σ₁ σ₂ G₁ G₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂} {oS : Manifold.Orientation (𝓡 n) S} {ε₁ ε₂ : ℝ}

omit [IsManifold (𝓡 n) ∞ S] in
/-- The coordinates of distinct points of a piece form a measurable set. -/
theorem measurableSet_seamSeparated {K m : ℕ} {P : PolarisedManifold n} {σ : S → P.N}
    (hσ : Continuous σ) (c : Fin K → P.M) (e : Fin k → S) (e' : Fin m → P.N) :
    MeasurableSet (seamSeparated σ c e e') := by
  let A : Set (PowerVector n k × ConfigurationVector n K m) :=
    (univ.pi fun r => (extChartAt (𝓡 n) (e r)).target) ×ˢ
      ((univ.pi fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).target) ×ˢ
        univ.pi fun b => (extChartAt (𝓡 n) (e' b)).target)
  have hA : MeasurableSet A :=
    (MeasurableSet.univ_pi fun r => Manifold.measurableSet_extChartAt_target _ (e r)).prod
      ((MeasurableSet.univ_pi fun v => Manifold.measurableSet_extChartAt_target _ (c v)).prod
        (MeasurableSet.univ_pi fun b => Manifold.measurableSet_extChartAt_target _ (e' b)))
  have h : seamSeparated σ c e e' =
      ({z | z ∈ A ∧ Injective (configurationBulkPoint c z.2)} ∩
        {z | z ∈ A ∧ Injective (seamPoints σ e e' z)}) ∩
        ⋂ v : Fin K, {z : PowerVector n k × ConfigurationVector n K m | z.2.1 v 0 = 0}ᶜ := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      have hz : z ∈ A := ⟨fun r _ => h1 r, fun v _ => h2 v, fun b _ => h3 b⟩
      exact ⟨⟨⟨hz, h4⟩, hz, h5⟩, mem_iInter.2 h6⟩
    · rintro ⟨⟨⟨hz, h4⟩, -, h5⟩, h6⟩
      exact ⟨fun r => hz.1 r (mem_univ r), fun v => hz.2.1 v (mem_univ v),
        fun b => hz.2.2 b (mem_univ b), h4, h5, fun v => mem_iInter.1 h6 v⟩
  rw [h]
  refine ((_root_.BVBFV.measurableSet_injective hA _ fun v => ?_).inter
    (_root_.BVBFV.measurableSet_injective hA _ fun i => ?_)).inter
    (MeasurableSet.iInter fun v => (isClosed_eq ((PiLp.continuous_apply 2 _ 0).comp
      ((continuous_apply v).comp (continuous_fst.comp continuous_snd)))
        continuous_const).measurableSet.compl)
  · exact (continuousOn_extChartAt_symm (c v)).comp
      ((continuous_apply v).comp (continuous_fst.comp continuous_snd)).continuousOn
        fun z hz => hz.2.1 v (mem_univ v)
  · induction i using Fin.addCases with
    | left r =>
      simp only [seamPoints, Fin.append_left]
      exact hσ.comp_continuousOn ((continuousOn_extChartAt_symm (e r)).comp
        ((continuous_apply r).comp continuous_fst).continuousOn fun z hz => hz.1 r (mem_univ r))
    | right r =>
      simp only [seamPoints, Fin.append_right, _root_.BVBFV.configurationBoundaryPoint]
      exact (continuousOn_extChartAt_symm (e' r)).comp
        ((continuous_apply r).comp (continuous_snd.comp continuous_snd)).continuousOn
          fun z hz => hz.2.2 r (mem_univ r)

omit [IsManifold (𝓡 n) ∞ S] in
/-- The coordinates of distinct points of both pieces form a measurable set. -/
theorem measurableSet_jointSeparated (h₁ : Continuous σ₁) (h₂ : Continuous σ₂) :
    MeasurableSet (jointSeparated (K₁ := K₁) (K₂ := K₂) (m₁ := m₁) (m₂ := m₂)
      σ₁ σ₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂) := by
  simp only [jointSeparated, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun r => (Manifold.measurableSet_extChartAt_target _ (e r)).preimage
      (show Measurable fun z : JointVector n k K₁ m₁ K₂ m₂ => z.1.1 r from
        (measurable_pi_apply r).comp (measurable_fst.comp measurable_fst))).inter
    (((measurableSet_seamSeparated h₁ c₁ (e ∘ ρ₁) e₁).preimage
      (firstPiece ρ₁).continuous.measurable).inter
    ((measurableSet_seamSeparated h₂ c₂ (e ∘ ρ₂) e₂).preimage
      (secondPiece ρ₂).continuous.measurable))

/-- A vector respecting linear scales respects those of any of its parts. -/
theorem isLinearScaleTame_comp {X Y J J' A A' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ι : X →L[ℝ] Y) {H : J → Y →L[ℝ] ℝ}
    {D : A → Y →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {H' : J' → X →L[ℝ] ℝ}
    {D' : A' → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))} (f : J → J') (g : A → A')
    (hf : ∀ j, H' (f j) = (H j).comp ι) (hg : ∀ a, D' (g a) = (D a).comp ι) {C : ℝ} {z x : X}
    (hz : ∀ j, 0 < H' j z) (hx : IsLinearScaleTame H' D' C z x) :
    IsLinearScaleTame H D ((‖ι‖ + 1) * C) (ι z) (ι x) := by
  obtain ⟨hn, s, lam, hlam, hls, hH, hD⟩ := hx
  have hC : 0 ≤ C := (norm_nonneg _).trans hn
  have hCC : C ≤ (‖ι‖ + 1) * C :=
    le_mul_of_one_le_left hC (le_add_of_nonneg_left (norm_nonneg _))
  refine ⟨(ι.le_opNorm x).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hn
    (norm_nonneg _) (by positivity)), s, lam, hlam, hls.trans hCC, fun j => ?_, fun a => ?_⟩
  · have h := hH (f j)
    have hp := hz (f j)
    rw [hf] at h hp
    refine ⟨h.1, fun hs => ⟨(h.2 hs).1.trans ?_, (h.2 hs).2.trans ?_⟩⟩ <;>
      exact mul_le_mul_of_nonneg_right hCC hp.le
  · have h := hD (g a)
    rw [hg] at h
    refine ⟨h.1, fun hs => ⟨(h.2 hs).1.trans ?_, (h.2 hs).2.trans ?_⟩⟩ <;>
      exact mul_le_mul_of_nonneg_right hCC (norm_nonneg _)

/-- A smooth form at a seam point is, in common coordinates, bounded on bounded velocities. -/
theorem exists_seamForm_bound {y₀ : S} (r : Fin k) {q : ℕ}
    {θ : (s : S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 n) θ)
    {T : Set (JointVector n k K₁ m₁ K₂ m₂)} (hT : IsCompact T)
    (hTy : ∀ w ∈ T, w.1.1 r ∈ (extChartAt (𝓡 n) y₀).target) (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ T, ∀ x : Fin q → JointVector n k K₁ m₁ K₂ m₂, (∀ i, ‖x i‖ ≤ C) →
      |formInChartB (𝓡 n) y₀ θ (w.1.1 r) fun i => (x i).1.1 r| ≤ R := by
  have ha : ContinuousOn (fun w : JointVector n k K₁ m₁ K₂ m₂ =>
      formInChartB (𝓡 n) y₀ θ (w.1.1 r)) T :=
    (hθ y₀).continuousOn.comp
      ((continuous_apply r).comp (continuous_fst.comp continuous_fst)).continuousOn hTy
  obtain ⟨R, hR0, hR⟩ := _root_.BVBFV.exists_bound_apply hT ha C
  exact ⟨R, hR0, fun w hw x hx => hR w hw _ fun i =>
    ((norm_le_pi_norm (x i).1.1 r).trans ((norm_fst_le _).trans (norm_fst_le _))).trans (hx i)⟩

/-- A form at a point of the seam read in the chart at another point. -/
theorem seamForm_eq_chart {a y : S} {v w : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ (extChartAt (𝓡 n) a).target)
    (hy : (extChartAt (𝓡 n) a).symm v ∈ (extChartAt (𝓡 n) y).source) (hw : w = seamChange a y v)
    {q : ℕ} (θ : (s : S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ)
    (u u' : Fin q → EuclideanSpace ℝ (Fin n))
    (hu : ∀ i, u' i = tangentCoordChange (𝓡 n) a y ((extChartAt (𝓡 n) a).symm v) (u i)) :
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from θ ((extChartAt (𝓡 n) a).symm v))
        (fun i => tangentCoordChange (𝓡 n) a ((extChartAt (𝓡 n) a).symm v)
          ((extChartAt (𝓡 n) a).symm v) (u i)) =
      formInChartB (𝓡 n) y θ w u' := by
  subst hw
  simp only [formInChartB, seamChange]
  rw [(extChartAt (𝓡 n) y).left_inv hy]
  refine congrArg (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
    θ ((extChartAt (𝓡 n) a).symm v)) (funext fun i => ?_)
  show _ = tangentCoordChange (𝓡 n) y _ _ (u' i)
  rw [hu]
  exact (tangentCoordChange_comp (I := 𝓡 n)
    ⟨⟨(extChartAt (𝓡 n) a).map_target hv, hy⟩, mem_extChartAt_source _⟩).symm

/-- **Near every configuration both pieces have scales linear in common coordinates.** -/
theorem exists_commonCoordinates (h₁ : IsSeamMap oS P₁.boundaryOrientation σ₁ ε₁)
    (h₂ : IsSeamMap oS P₂.boundaryOrientation σ₂ ε₂)
    (hi₁ : G₁.incl = P₁.incl) (hη₁ : IsSmoothOnTwoPoints P₁ G₁.eta)
    (hi₂ : G₂.incl = P₂.incl) (hη₂ : IsSmoothOnTwoPoints P₂ G₂.eta)
    {z₀ : JointVector n k K₁ m₁ K₂ m₂} (hz₀ : z₀ ∈ jointDomain c₁ c₂ e e₁ e₂) :
    ∃ (V T : Set (JointVector n k K₁ m₁ K₂ m₂)) (y₀ : Fin k → S)
      (Z : JointVector n k K₁ m₁ K₂ m₂ → JointVector n k K₁ m₁ K₂ m₂)
      (cl₁ : Fin K₁ ⊕ Fin (k₁ + m₁) → P₁.M) (cl₂ : Fin K₂ ⊕ Fin (k₂ + m₂) → P₂.M),
      IsOpen V ∧ z₀ ∈ V ∧ IsCompact T ∧
      (∀ w ∈ T, ∀ r, w.1.1 r ∈ (extChartAt (𝓡 n) (y₀ r)).target) ∧
      InjOn Z (V ∩ jointSeparated σ₁ σ₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂) ∧
      (∀ z ∈ V ∩ jointSeparated σ₁ σ₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂,
        Z z ∈ T ∧ HasFDerivAt Z (fderiv ℝ Z z) z ∧
        (∀ r, (extChartAt (𝓡 n) (e r)).symm (z.1.1 r) ∈ (extChartAt (𝓡 n) (y₀ r)).source ∧
          (Z z).1.1 r = seamChange (e r) (y₀ r) (z.1.1 r) ∧
          ∀ x, (fderiv ℝ Z z x).1.1 r = tangentCoordChange (𝓡 n) (e r) (y₀ r)
            ((extChartAt (𝓡 n) (e r)).symm (z.1.1 r)) (x.1.1 r)) ∧
        IsSeparated cl₁ (seamJoin (firstPiece ρ₁ (Z z))) ∧
        IsSeparated cl₂ (seamJoin (secondPiece ρ₂ (Z z)))) ∧
      (∀ L : List (PointFactor n K₁ (k₁ + m₁) P₁.M P₁.N), (∀ j ∈ L, j.IsRegular) → ∀ C : ℝ,
        ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ V ∩ jointSeparated σ₁ σ₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂, ∀ j ∈ L,
          ∃ F : ConfigurationVector n K₁ (k₁ + m₁) [⋀^Fin j.degree]→L[ℝ] ℝ,
            (∀ u : Fin j.degree → JointVector n k K₁ m₁ K₂ m₂,
              j.value G₁ (configurationBulkPoint c₁ z.1.2)
                  (seamPoints σ₁ (e ∘ ρ₁) e₁ (firstPiece ρ₁ z))
                  (fun i => seamFrame σ₁ c₁ (e ∘ ρ₁) e₁ (firstPiece ρ₁ z) (firstPiece ρ₁ (u i))) =
                F fun i => seamJoin (firstPiece ρ₁ (fderiv ℝ Z z (u i)))) ∧
            ∀ x, (∀ i, IsClusterTame cl₁ C (seamJoin (firstPiece ρ₁ (Z z))) (x i)) → |F x| ≤ R) ∧
      ∀ L : List (PointFactor n K₂ (k₂ + m₂) P₂.M P₂.N), (∀ j ∈ L, j.IsRegular) → ∀ C : ℝ,
        ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ V ∩ jointSeparated σ₁ σ₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂, ∀ j ∈ L,
          ∃ F : ConfigurationVector n K₂ (k₂ + m₂) [⋀^Fin j.degree]→L[ℝ] ℝ,
            (∀ u : Fin j.degree → JointVector n k K₁ m₁ K₂ m₂,
              j.value G₂ (configurationBulkPoint c₂ z.2)
                  (seamPoints σ₂ (e ∘ ρ₂) e₂ (secondPiece ρ₂ z))
                  (fun i => seamFrame σ₂ c₂ (e ∘ ρ₂) e₂ (secondPiece ρ₂ z) (secondPiece ρ₂ (u i))) =
                F fun i => seamJoin (secondPiece ρ₂ (fderiv ℝ Z z (u i)))) ∧
            ∀ x, (∀ i, IsClusterTame cl₂ C (seamJoin (secondPiece ρ₂ (Z z))) (x i)) → |F x| ≤ R := by
  classical
  obtain ⟨he, hc₁, he₁, hc₂, he₂⟩ := hz₀
  obtain ⟨s₁, U₁, cl₁, co₁, hs₁, hU₁, hz₁, hco₁, hin₁, hη₁', hd₁, hb₁⟩ :=
    exists_pieceCoordinates h₁ hi₁ hη₁ (z₀ := firstPiece ρ₁ z₀) (c := c₁) (e := e ∘ ρ₁) (e' := e₁)
      (fun r => he (ρ₁ r)) hc₁ he₁
  obtain ⟨s₂, U₂, cl₂, co₂, hs₂, hU₂, hz₂, hco₂, hin₂, hη₂', hd₂, hb₂⟩ :=
    exists_pieceCoordinates h₂ hi₂ hη₂ (z₀ := secondPiece ρ₂ z₀) (c := c₂) (e := e ∘ ρ₂) (e' := e₂)
      (fun r => he (ρ₂ r)) hc₂ he₂
  set y₀ : Fin k → S := fun r => (extChartAt (𝓡 n) (e r)).symm (z₀.1.1 r)
  set Vs : Set (PowerVector n k) := {v | ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target ∩
    (extChartAt (𝓡 n) (e r)).symm ⁻¹' (extChartAt (𝓡 n) (y₀ r)).source}
  have hVs : IsOpen Vs := by
    simp only [Vs, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun r => ((continuousOn_extChartAt_symm (e r)).isOpen_inter_preimage
      (isOpen_extChartAt_target (e r)) (isOpen_extChartAt_source (y₀ r))).preimage
        (continuous_apply r)
  obtain ⟨δ, hδ, hδVs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hVs.mem_nhds (show z₀.1.1 ∈ Vs from fun r => ⟨he r, mem_extChartAt_source _⟩))
  set s : Set (JointVector n k K₁ m₁ K₂ m₂) :=
    {z | z.1.1 ∈ Metric.closedBall z₀.1.1 δ ∧ firstPiece ρ₁ z ∈ s₁ ∧ secondPiece ρ₂ z ∈ s₂}
  set V : Set (JointVector n k K₁ m₁ K₂ m₂) :=
    {z | z.1.1 ∈ Metric.ball z₀.1.1 δ ∧ firstPiece ρ₁ z ∈ U₁ ∧ secondPiece ρ₂ z ∈ U₂}
  set Z : JointVector n k K₁ m₁ K₂ m₂ → JointVector n k K₁ m₁ K₂ m₂ := fun z =>
    ((fun r => seamChange (e r) (y₀ r) (z.1.1 r),
      ((seamJoinEquiv n k₁ K₁ m₁).symm (co₁ (firstPiece ρ₁ z))).2),
      ((seamJoinEquiv n k₂ K₂ m₂).symm (co₂ (secondPiece ρ₂ z))).2)
  have hV : IsOpen V := (Metric.isOpen_ball.preimage (continuous_fst.comp continuous_fst)).inter
    ((hU₁.preimage (firstPiece ρ₁).continuous).inter (hU₂.preimage (secondPiece ρ₂).continuous))
  have hz₀V : z₀ ∈ V := ⟨Metric.mem_ball_self hδ, hz₁, hz₂⟩
  set J := jointSeparated σ₁ σ₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂
  have hJs : ∀ z ∈ V ∩ J, z ∈ s := fun z hz => ⟨Metric.ball_subset_closedBall hz.1.1,
    (hd₁ _ ⟨hz.1.2.1, hz.2.2.1⟩).1, (hd₂ _ ⟨hz.1.2.2, hz.2.2.2⟩).1⟩
  have hsn : ∀ z ∈ V ∩ J, s ∈ 𝓝 z := fun z hz => inter_mem
    (mem_of_superset ((Metric.isOpen_ball.preimage (continuous_fst.comp continuous_fst)).mem_nhds
      hz.1.1) fun w hw => Metric.ball_subset_closedBall hw)
    (inter_mem ((firstPiece ρ₁).continuous.continuousAt.preimage_mem_nhds
        (hd₁ _ ⟨hz.1.2.1, hz.2.2.1⟩).2.1)
      ((secondPiece ρ₂).continuous.continuousAt.preimage_mem_nhds
        (hd₂ _ ⟨hz.1.2.2, hz.2.2.2⟩).2.1))
  set ι₁ : JointVector n k K₁ m₁ K₂ m₂ →L[ℝ] ConfigurationVector n K₁ (k₁ + m₁) :=
    seamJoin.comp (firstPiece ρ₁)
  set ι₂ : JointVector n k K₁ m₁ K₂ m₂ →L[ℝ] ConfigurationVector n K₂ (k₂ + m₂) :=
    seamJoin.comp (secondPiece ρ₂)
  have hZ₁ : ∀ z ∈ s, ι₁ (Z z) = co₁ (firstPiece ρ₁ z) := fun z hz => by
    conv_rhs => rw [← (seamJoinEquiv n k₁ K₁ m₁).apply_symm_apply (co₁ (firstPiece ρ₁ z))]
    refine congrArg (seamJoinEquiv n k₁ K₁ m₁) (Prod.ext (funext fun r => ?_) rfl)
    exact (hη₁' _ hz.2.1 r).symm
  have hZ₂ : ∀ z ∈ s, ι₂ (Z z) = co₂ (secondPiece ρ₂ z) := fun z hz => by
    conv_rhs => rw [← (seamJoinEquiv n k₂ K₂ m₂).apply_symm_apply (co₂ (secondPiece ρ₂ z))]
    refine congrArg (seamJoinEquiv n k₂ K₂ m₂) (Prod.ext (funext fun r => ?_) rfl)
    exact (hη₂' _ hz.2.2 r).symm
  have hvs : ∀ z ∈ s, z.1.1 ∈ Vs := fun z hz => hδVs hz.1
  have hsc : IsCompact s := by
    refine ((isCompact_closedBall z₀.1.1 δ).prod (hs₁.image continuous_snd)).prod
      (hs₂.image continuous_snd) |>.of_isClosed_subset ?_ fun z hz =>
        ⟨⟨hz.1, ⟨_, hz.2.1, rfl⟩⟩, ⟨_, hz.2.2, rfl⟩⟩
    exact (Metric.isClosed_closedBall.preimage (continuous_fst.comp continuous_fst)).inter
      ((hs₁.isClosed.preimage (firstPiece ρ₁).continuous).inter
        (hs₂.isClosed.preimage (secondPiece ρ₂).continuous))
  have hη : ∀ v ∈ Vs, ∀ r, HasFDerivAt (seamChange (e r) (y₀ r))
      (tangentCoordChange (𝓡 n) (e r) (y₀ r) ((extChartAt (𝓡 n) (e r)).symm (v r))) (v r) := by
    intro v hv r
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 n) (x := e r) (y := y₀ r)
      (z := (extChartAt (𝓡 n) (e r)).symm (v r)) ⟨(extChartAt (𝓡 n) (e r)).map_target (hv r).1,
        (hv r).2⟩
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ,
      (extChartAt (𝓡 n) (e r)).right_inv (hv r).1] at h
    exact h
  set Dη : JointVector n k K₁ m₁ K₂ m₂ → (JointVector n k K₁ m₁ K₂ m₂ →L[ℝ] PowerVector n k) :=
    fun z => ContinuousLinearMap.pi fun r => (tangentCoordChange (𝓡 n) (e r) (y₀ r)
      ((extChartAt (𝓡 n) (e r)).symm (z.1.1 r))).comp ((ContinuousLinearMap.proj r).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))
  have hηd : ∀ z ∈ s, HasFDerivAt
      (fun z : JointVector n k K₁ m₁ K₂ m₂ => fun r => seamChange (e r) (y₀ r) (z.1.1 r))
      (Dη z) z := fun z hz => hasFDerivAt_pi.2 fun r => by
    let L : JointVector n k K₁ m₁ K₂ m₂ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearMap.proj r).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
    exact HasFDerivAt.comp (g := seamChange (e r) (y₀ r)) (f := ⇑L) z (hη _ (hvs z hz) r)
      L.hasFDerivAt
  have hZd : ∀ z ∈ V ∩ J, HasFDerivAt Z (fderiv ℝ Z z) z ∧
      (∀ x, (fderiv ℝ Z z x).1.1 = Dη z x) ∧
      ι₁.comp (fderiv ℝ Z z) = (fderiv ℝ co₁ (firstPiece ρ₁ z)).comp (firstPiece ρ₁) ∧
      ι₂.comp (fderiv ℝ Z z) = (fderiv ℝ co₂ (secondPiece ρ₂ z)).comp (secondPiece ρ₂) := by
    intro z hz
    have hzs := hJs z hz
    have g₁ := (hd₁ _ ⟨hz.1.2.1, hz.2.2.1⟩).2.2.1.hasFDerivAt.comp z (firstPiece ρ₁).hasFDerivAt
    have g₂ := (hd₂ _ ⟨hz.1.2.2, hz.2.2.2⟩).2.2.1.hasFDerivAt.comp z (secondPiece ρ₂).hasFDerivAt
    have f₁ := ((ContinuousLinearMap.snd ℝ _ _).comp
      ((seamJoinEquiv n k₁ K₁ m₁).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        ).hasFDerivAt.comp z g₁
    have f₂ := ((ContinuousLinearMap.snd ℝ _ _).comp
      ((seamJoinEquiv n k₂ K₂ m₂).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        ).hasFDerivAt.comp z g₂
    have hZ : HasFDerivAt Z _ z := ((hηd z hzs).prodMk f₁).prodMk f₂
    have hd : HasFDerivAt Z (fderiv ℝ Z z) z := hZ.differentiableAt.hasFDerivAt
    refine ⟨hd, fun x => ?_, ?_, ?_⟩
    · rw [hd.unique hZ]
      rfl
    · exact ((ι₁.hasFDerivAt.comp z hd).congr_of_eventuallyEq
        (eventually_of_mem (hsn z hz) fun w hw => (hZ₁ w hw).symm)).unique g₁
    · exact ((ι₂.hasFDerivAt.comp z hd).congr_of_eventuallyEq
        (eventually_of_mem (hsn z hz) fun w hw => (hZ₂ w hw).symm)).unique g₂
  have hZc : ContinuousOn Z s := by
    refine ((continuousOn_pi.2 fun r => ?_).prodMk ?_).prodMk ?_
    · exact fun z hz => ((continuous_apply r).continuousAt.comp
        (hηd z hz).continuousAt).continuousWithinAt
    · exact (continuous_snd.comp (seamJoinEquiv n k₁ K₁ m₁).symm.toContinuousLinearEquiv.continuous
        ).comp_continuousOn (hco₁.comp (firstPiece ρ₁).continuous.continuousOn fun z hz => hz.2.1)
    · exact (continuous_snd.comp (seamJoinEquiv n k₂ K₂ m₂).symm.toContinuousLinearEquiv.continuous
        ).comp_continuousOn (hco₂.comp (secondPiece ρ₂).continuous.continuousOn fun z hz => hz.2.2)
  have hTy : ∀ w ∈ Z '' s, ∀ r, w.1.1 r ∈ (extChartAt (𝓡 n) (y₀ r)).target := by
    rintro _ ⟨z, hz, rfl⟩ r
    exact (extChartAt (𝓡 n) (y₀ r)).map_source (hvs z hz r).2
  have hZi : InjOn Z s := by
    intro z hz w hw h
    have hv : z.1.1 = w.1.1 := funext fun r => (extChartAt (𝓡 n) (e r)).symm.injOn (hvs z hz r).1
      (hvs w hw r).1 ((extChartAt (𝓡 n) (y₀ r)).injOn (hvs z hz r).2 (hvs w hw r).2
        (congrFun (congrArg (fun x : JointVector n k K₁ m₁ K₂ m₂ => x.1.1) h) r))
    have q₁ := hin₁ hz.2.1 hw.2.1 (by rw [← hZ₁ z hz, ← hZ₁ w hw, h])
    have q₂ := hin₂ hz.2.2 hw.2.2 (by rw [← hZ₂ z hz, ← hZ₂ w hw, h])
    exact Prod.ext (Prod.ext hv (congrArg (fun x => x.2) q₁)) (congrArg (fun x => x.2) q₂)
  refine ⟨V, Z '' s, y₀, Z, cl₁, cl₂, hV, hz₀V, hsc.image_of_continuousOn hZc, hTy,
    hZi.mono hJs, fun z hz => ?_, fun L hL C => ?_, fun L hL C => ?_⟩
  · have hzs := hJs z hz
    refine ⟨⟨z, hzs, rfl⟩, (hZd z hz).1, fun r => ⟨(hvs z hzs r).2, rfl, fun x =>
      congrFun ((hZd z hz).2.1 x) r⟩, ?_, ?_⟩
    · show IsSeparated cl₁ (ι₁ (Z z))
      rw [hZ₁ z hzs]
      exact (hd₁ _ ⟨hz.1.2.1, hz.2.2.1⟩).2.2.2
    · show IsSeparated cl₂ (ι₂ (Z z))
      rw [hZ₂ z hzs]
      exact (hd₂ _ ⟨hz.1.2.2, hz.2.2.2⟩).2.2.2
  · obtain ⟨R, hR0, hR⟩ := hb₁ L hL C
    refine ⟨R, hR0, fun z hz j hj => ?_⟩
    obtain ⟨F, hF, hF'⟩ := hR _ ⟨hz.1.2.1, hz.2.2.1⟩ j hj
    refine ⟨F, fun u => (hF (⇑(firstPiece ρ₁) ∘ u)).trans (congrArg F (funext fun i =>
      (congrArg (fun T => T (u i)) (hZd z hz).2.2.1).symm)), fun x hx => hF' x fun i => ?_⟩
    rw [← hZ₁ z (hJs z hz)]
    exact hx i
  · obtain ⟨R, hR0, hR⟩ := hb₂ L hL C
    refine ⟨R, hR0, fun z hz j hj => ?_⟩
    obtain ⟨F, hF, hF'⟩ := hR _ ⟨hz.1.2.2, hz.2.2.2⟩ j hj
    refine ⟨F, fun u => (hF (⇑(secondPiece ρ₂) ∘ u)).trans (congrArg F (funext fun i =>
      (congrArg (fun T => T (u i)) (hZd z hz).2.2.2).symm)), fun x hx => hF' x fun i => ?_⟩
    rw [← hZ₂ z (hJs z hz)]
    exact hx i

/-- The forms of a product, as a list of one kind. -/
theorem jointFactors_eq_map (L₀ : List (SeamForm n k S))
    (L₁ : List (PointFactor n K₁ (k₁ + m₁) P₁.M P₁.N))
    (L₂ : List (PointFactor n K₂ (k₂ + m₂) P₂.M P₂.N)) (z : JointVector n k K₁ m₁ K₂ m₂) :
    jointFactors σ₁ σ₂ G₁ G₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂ L₀ L₁ L₂ z =
      (L₀.map Sum.inl ++ (L₁.map (Sum.inr ∘ Sum.inl) ++ L₂.map (Sum.inr ∘ Sum.inr))).map
        fun j => (⟨jointDegree j, jointForm σ₁ σ₂ G₁ G₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂ z j⟩ :
          HomForm (JointVector n k K₁ m₁ K₂ m₂)) := by
  simp only [jointFactors, List.map_append, List.map_map]
  rfl

/-- **Near every configuration the product is dominated by an integrable function.** -/
theorem exists_local_jointDomination (h₁ : IsSeamMap oS P₁.boundaryOrientation σ₁ ε₁)
    (h₂ : IsSeamMap oS P₂.boundaryOrientation σ₂ ε₂)
    (hi₁ : G₁.incl = P₁.incl) (hη₁ : IsSmoothOnTwoPoints P₁ G₁.eta)
    (hi₂ : G₂.incl = P₂.incl) (hη₂ : IsSmoothOnTwoPoints P₂ G₂.eta)
    {L₀ : List (SeamForm n k S)} (hL₀ : ∀ j ∈ L₀, IsSmoothForm (𝓡 n) j.2.2)
    {L₁ : List (PointFactor n K₁ (k₁ + m₁) P₁.M P₁.N)} (hL₁ : ∀ j ∈ L₁, j.IsRegular)
    {L₂ : List (PointFactor n K₂ (k₂ + m₂) P₂.M P₂.N)} (hL₂ : ∀ j ∈ L₂, j.IsRegular) {N : ℕ}
    (B : Basis (Fin N) ℝ (JointVector n k K₁ m₁ K₂ m₂))
    {z₀ : JointVector n k K₁ m₁ K₂ m₂} (hz₀ : z₀ ∈ jointDomain c₁ c₂ e e₁ e₂) :
    ∃ V ∈ 𝓝 z₀, ∃ g : JointVector n k K₁ m₁ K₂ m₂ → ℝ,
      Integrable g (jointVolume n k K₁ m₁ K₂ m₂) ∧
      ∀ z ∈ V ∩ jointSeparated σ₁ σ₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂,
        |jointIntegrand σ₁ σ₂ G₁ G₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂ L₀ L₁ L₂ B z| ≤ g z := by
  classical
  have := isAddHaarMeasure_jointVolume n k K₁ m₁ K₂ m₂
  obtain ⟨V, T, y₀, Z, cl₁, cl₂, hV, hz₀V, hT, hTy, hinj, hZ, hb₁, hb₂⟩ :=
    exists_commonCoordinates (ρ₁ := ρ₁) (ρ₂ := ρ₂) h₁ h₂ hi₁ hη₁ hi₂ hη₂ hz₀
  set ι₁ : JointVector n k K₁ m₁ K₂ m₂ →L[ℝ] ConfigurationVector n K₁ (k₁ + m₁) :=
    seamJoin.comp (firstPiece ρ₁)
  set ι₂ : JointVector n k K₁ m₁ K₂ m₂ →L[ℝ] ConfigurationVector n K₂ (k₂ + m₂) :=
    seamJoin.comp (secondPiece ρ₂)
  let H : Fin K₁ ⊕ Fin K₂ → JointVector n k K₁ m₁ K₂ m₂ →L[ℝ] ℝ :=
    Sum.elim (fun v => (bulkHeight v).comp ι₁) fun v => (bulkHeight v).comp ι₂
  let D : ClusterPair cl₁ ⊕ ClusterPair cl₂ →
      JointVector n k K₁ m₁ K₂ m₂ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    Sum.elim (fun a => (clusterSeparation cl₁ a).comp ι₁) fun a => (clusterSeparation cl₂ a).comp ι₂
  have hJ := hV.measurableSet.inter (measurableSet_jointSeparated (c₁ := c₁) (c₂ := c₂) (e := e)
    (e₁ := e₁) (e₂ := e₂) (ρ₁ := ρ₁) (ρ₂ := ρ₂) h₁.smooth.continuous h₂.smooth.continuous)
  have hH : ∀ z ∈ V ∩ jointSeparated σ₁ σ₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂, ∀ j, 0 < H j (Z z) := by
    rintro z hz (v | v)
    · exact (hZ z hz).2.2.2.1.1 v
    · exact (hZ z hz).2.2.2.2.1 v
  have hDz : ∀ z ∈ V ∩ jointSeparated σ₁ σ₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂, ∀ a, D a (Z z) ≠ 0 := by
    rintro z hz (q | q)
    · exact sub_ne_zero.2 ((hZ z hz).2.2.2.1.2 _ _ q.2.1 q.2.2).symm
    · exact sub_ne_zero.2 ((hZ z hz).2.2.2.2.2 _ _ q.2.1 q.2.2).symm
  suffices hb : ∀ C : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ V ∩ jointSeparated σ₁ σ₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂,
      ∀ j ∈ L₀.map Sum.inl ++ (L₁.map (Sum.inr ∘ Sum.inl) ++ L₂.map (Sum.inr ∘ Sum.inr)),
      ∃ a : JointVector n k K₁ m₁ K₂ m₂ [⋀^Fin (jointDegree j)]→L[ℝ] ℝ,
        (∀ u : Fin (jointDegree j) → JointVector n k K₁ m₁ K₂ m₂,
          jointForm σ₁ σ₂ G₁ G₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂ z j u = a (⇑(fderiv ℝ Z z) ∘ u)) ∧
        ∀ x, (∀ i, IsLinearScaleTame H D C (Z z) (x i)) → |a x| ≤ R by
    obtain ⟨g, hg, hgb⟩ := exists_domination_of_linearScales H D (jointVolume n k K₁ m₁ K₂ m₂) B
      (L₀.map Sum.inl ++ (L₁.map (Sum.inr ∘ Sum.inl) ++ L₂.map (Sum.inr ∘ Sum.inr))) jointDegree
      (jointForm σ₁ σ₂ G₁ G₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂) hJ (fun z hz => (hZ z hz).2.1) hinj
      (hT.isBounded.subset (image_subset_iff.2 fun z hz => (hZ z hz).1)) hH hDz hb
    exact ⟨V, hV.mem_nhds hz₀V, g, hg, fun z hz => by
      rw [jointIntegrand, jointFactors_eq_map]
      exact hgb z hz⟩
  intro C
  obtain ⟨C₁, hC₁⟩ := _root_.BVBFV.exists_tame_of_isLinearScaleTame (n := n) (cl := cl₁)
    ((‖ι₁‖ + 1) * C)
  obtain ⟨C₂, hC₂⟩ := _root_.BVBFV.exists_tame_of_isLinearScaleTame (n := n) (cl := cl₂)
    ((‖ι₂‖ + 1) * C)
  obtain ⟨R₁, hR₁0, hR₁⟩ := hb₁ L₁ hL₁ C₁
  obtain ⟨R₂, hR₂0, hR₂⟩ := hb₂ L₂ hL₂ C₂
  choose R₀ hR₀0 hR₀ using fun j : {j // j ∈ L₀} => exists_seamForm_bound (y₀ := y₀ j.1.1) j.1.1
    (hL₀ j.1 j.2) hT (fun w hw => hTy w hw j.1.1) C
  have hpos : ∀ x ∈ L₀.attach.map R₀, 0 ≤ x := fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact hR₀0 i
  refine ⟨R₁ + R₂ + (L₀.attach.map R₀).sum,
    add_nonneg (add_nonneg hR₁0 hR₂0) (List.sum_nonneg hpos), fun z hz j hj => ?_⟩
  simp only [List.mem_append, List.mem_map, Function.comp_apply] at hj
  have hsum := List.sum_nonneg hpos
  obtain ⟨-, -, hseam, hs₁, hs₂⟩ := hZ z hz
  rcases hj with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · obtain ⟨hsrc, hval, hder⟩ := hseam i.1
    refine ⟨(formInChartB (𝓡 n) (y₀ i.1) i.2.2 ((Z z).1.1 i.1)).compContinuousLinearMap
      ((ContinuousLinearMap.proj i.1).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))),
      fun u => ?_, fun x hx => ?_⟩
    · exact seamForm_eq_chart ((hz.2.1) i.1) hsrc hval i.2.2 _ _ fun l => hder (u l)
    · refine le_trans (hR₀ ⟨i, hi⟩ _ (hZ z hz).1 x fun l => (hx l).1) ?_
      have hle : R₀ ⟨i, hi⟩ ≤ (L₀.attach.map R₀).sum :=
        List.single_le_sum hpos _ (List.mem_map_of_mem (List.mem_attach L₀ ⟨i, hi⟩))
      linarith
  · obtain ⟨F, hF, hF'⟩ := hR₁ z hz i hi
    refine ⟨F.compContinuousLinearMap ι₁, hF, fun x hx =>
      le_trans (hF' (⇑ι₁ ∘ x) fun l => ?_) (by linarith)⟩
    exact hC₁ (ι₁ (Z z)) hs₁ _ (isLinearScaleTame_comp ι₁ Sum.inl Sum.inl
      (fun _ => rfl) (fun _ => rfl) (hH z hz) (hx l))
  · obtain ⟨F, hF, hF'⟩ := hR₂ z hz i hi
    refine ⟨F.compContinuousLinearMap ι₂, hF, fun x hx =>
      le_trans (hF' (⇑ι₂ ∘ x) fun l => ?_) (by linarith)⟩
    exact hC₂ (ι₂ (Z z)) hs₂ _ (isLinearScaleTame_comp ι₂ Sum.inr Sum.inr
      (fun _ => rfl) (fun _ => rfl) (hH z hz) (hx l))

/-- **On a compact set of coordinates the product is dominated by an integrable function.** -/
theorem exists_jointDomination (h₁ : IsSeamMap oS P₁.boundaryOrientation σ₁ ε₁)
    (h₂ : IsSeamMap oS P₂.boundaryOrientation σ₂ ε₂)
    (hi₁ : G₁.incl = P₁.incl) (hη₁ : IsSmoothOnTwoPoints P₁ G₁.eta)
    (hi₂ : G₂.incl = P₂.incl) (hη₂ : IsSmoothOnTwoPoints P₂ G₂.eta)
    {L₀ : List (SeamForm n k S)} (hL₀ : ∀ j ∈ L₀, IsSmoothForm (𝓡 n) j.2.2)
    {L₁ : List (PointFactor n K₁ (k₁ + m₁) P₁.M P₁.N)} (hL₁ : ∀ j ∈ L₁, j.IsRegular)
    {L₂ : List (PointFactor n K₂ (k₂ + m₂) P₂.M P₂.N)} (hL₂ : ∀ j ∈ L₂, j.IsRegular) {N : ℕ}
    (B : Basis (Fin N) ℝ (JointVector n k K₁ m₁ K₂ m₂))
    {Q : Set (JointVector n k K₁ m₁ K₂ m₂)} (hQ : IsCompact Q)
    (hQd : Q ⊆ jointDomain c₁ c₂ e e₁ e₂) :
    ∃ g : JointVector n k K₁ m₁ K₂ m₂ → ℝ, Integrable g (jointVolume n k K₁ m₁ K₂ m₂) ∧ (∀ z, 0 ≤ g z) ∧
      ∀ z ∈ Q ∩ jointSeparated σ₁ σ₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂,
        |jointIntegrand σ₁ σ₂ G₁ G₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂ L₀ L₁ L₂ B z| ≤ g z := by
  refine hQ.induction_on (p := fun t => ∃ g : JointVector n k K₁ m₁ K₂ m₂ → ℝ, Integrable g (jointVolume n k K₁ m₁ K₂ m₂) ∧
    (∀ z, 0 ≤ g z) ∧ ∀ z ∈ t ∩ jointSeparated σ₁ σ₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂,
      |jointIntegrand σ₁ σ₂ G₁ G₂ c₁ c₂ e e₁ e₂ ρ₁ ρ₂ L₀ L₁ L₂ B z| ≤ g z)
    ⟨0, integrable_zero _ _ _, fun _ => le_rfl, by simp⟩
    (fun t t' htt' ⟨g, hg, hg0, h⟩ => ⟨g, hg, hg0, fun z hz => h z ⟨htt' hz.1, hz.2⟩⟩) ?_
    fun z₀ hz₀ => ?_
  · rintro t t' ⟨g, hg, hg0, h⟩ ⟨g', hg', hg0', h'⟩
    refine ⟨g + g', hg.add hg', fun z => add_nonneg (hg0 z) (hg0' z), fun z hz => ?_⟩
    rcases hz.1 with h1 | h1
    · exact (h z ⟨h1, hz.2⟩).trans (le_add_of_nonneg_right (hg0' z))
    · exact (h' z ⟨h1, hz.2⟩).trans (le_add_of_nonneg_left (hg0 z))
  · obtain ⟨V, hV, g, hg, h⟩ := exists_local_jointDomination (c₁ := c₁) (c₂ := c₂) (e := e)
      (e₁ := e₁) (e₂ := e₂) (ρ₁ := ρ₁) (ρ₂ := ρ₂) h₁ h₂ hi₁ hη₁ hi₂ hη₂ hL₀ hL₁ hL₂ B (hQd hz₀)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, fun z => |g z|, hg.abs, fun z => abs_nonneg _,
      fun z hz => (h z hz).trans (le_abs_self _)⟩

end QuantisationTheory.BVBFV
