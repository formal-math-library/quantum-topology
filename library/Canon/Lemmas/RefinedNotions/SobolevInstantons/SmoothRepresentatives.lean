/-
Instantons of Sobolev class on a cobordism are gauge equivalent to smooth ones.
-/
import Canon.Lemmas.RefinedNotions.SobolevInstantons.GaugeInCharts
import Canon.Lemmas.RefinedNotions.SobolevInstantons.GaugeRelation
import Canon.Lemmas.RefinedNotions.SobolevInstantons.OverOrbifold
import Canon.Lemmas.RefinedNotions.SobolevInstantons.RoughForms
import Canon.Lemmas.RefinedNotions.SobolevInstantons.UnitLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.RoughTransform

/-!
# Smooth representatives

A gauge transformation of class `C¹` and of determinant one carries an instanton of Sobolev class on
a cobordism without closed components to a smooth instanton with exponential decay.

## Main results

* `RefinedNotions.IsSobolevInstanton.exists_isGaugeBetween`: weak gauge transformations over the
  orbifold are gauge transformations of class `C¹`.
* `RefinedNotions.IsSobolevInstanton.exists_isInstanton`: **smooth representatives**.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis FarTopology.Excision
open FarTopology.Excision.ParallelFrame (liftsRotation_conjTurn)
open FurtherProofs.InstantonKnot.Official (isRotation_of_lifts)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

namespace RefinedNotions

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {X : CobordismData a b left right S₄ w₄ φ₄} [Nonempty L.Y] [Nonempty L'.Y]
  {α : MarkedConnection a.atlas univ L.curve} {β : MarkedConnection b.atlas univ L'.curve}
  {c : MarkedConnection X.atlas univ w₄} {B : FrameOneForm X.atlas}

/-- **Weak gauge transformations** over the orbifold from an instanton of Sobolev class to a smooth
connection are gauge transformations of class `C¹`. -/
theorem IsSobolevInstanton.exists_isGaugeBetween [MeasurableSpace W] [BorelSpace W]
    [LindelofSpace W] {hα : X.leftEnd.IsAsymptotic c α (Iic (-2))}
    {hβ : X.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (X.slices α β e).quaternions}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (m : (X.bifoldEnds hα hβ).Model X.isOriented X.isConvex S δ)
    (hB : IsSobolevInstanton X α β c B) {C : FrameOneForm X.atlas} (hC : c.bundle.IsConnection C)
    {g : Bifold X.atlas → ℍ[ℝ]}
    (hg : m.bundle.IsWeakGauge (m.read (B - m.form)) (m.read (C - m.form)) g) :
    ∃ τ, IsGaugeBetween c B C τ := by
  obtain ⟨ψ, hψ, h1, -⟩ := hB.2
  have h2 {K : FrameOneForm X.atlas} (hK : c.bundle.IsConnection K) :
      ∃ φ : ℕ → FrameOneForm X.atlas, (∀ n, c.bundle.IsOneForm (φ n)) ∧
        ∀ i, ∀ Z ⊆ X.atlas.domain i, IsCompact Z →
          TendstoUniformlyOn (fun n => φ n i) ((B - K) i) atTop Z :=
    ⟨fun n => ψ n + (c.form - K), fun n => isOneForm_add (hψ n) (isOneForm_sub c.isConnection hK),
      fun i Z hZ hZc => Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
        (Metric.tendstoUniformlyOn_iff.1 (h1 i Z hZ hZc).1 ε hε).mono fun n hn x hx =>
          (congrArg₂ dist (sub_add_sub_cancel (B i x) (c.form i x) (K i x)).symm rfl).trans_lt
            ((dist_add_right _ _ _).trans_lt (hn x hx))⟩
  obtain ⟨φ, hφ, hφB⟩ := h2 hC
  obtain ⟨θ, hθ, hθB⟩ := h2 m.isConnection
  have hx {i : X.atlas.Index} {K : FrameOneForm X.atlas} {φ : ℕ → FrameOneForm X.atlas}
      (h : ∀ i, ∀ Z ⊆ X.atlas.domain i, IsCompact Z →
        TendstoUniformlyOn (fun n => φ n i) (K i) atTop Z) (x) (hx : x ∈ X.atlas.domain i) :
      Tendsto (fun n => φ n i x) atTop (𝓝 (K i x)) :=
    (h i {x} (singleton_subset_iff.2 hx) isCompact_singleton).tendsto_at rfl
  have hBc (i) (μ) : ContinuousOn (B i · μ) (X.atlas.domain i) := by
    have h3 := (((tendstoLocallyUniformlyOn_iff_forall_isCompact (X.atlas.isOpen_domain i)).2
      (hφB i)).continuousOn (Frequently.of_forall fun n =>
        continuousOn_pi.2 fun μ => ((hφ n).1 i μ).continuousOn))
    exact ((continuousOn_pi.1 h3 μ).add (hC.1 i μ).continuousOn).congr fun x _ =>
      (sub_add_cancel (B i x μ) (C i x μ)).symm
  have hCc (i) (μ) : ContinuousOn (C i · μ) (X.atlas.domain i) := (hC.1 i μ).continuousOn
  -- the connection `B` over the orbifold
  have hA : m.bundle.forms.MemLoc 4 (m.read (B - m.form)) := by
    have h3 := ((memLoc_read hδ m hB.1).of_le (l := 4) (by norm_num)).sub
      ((m.isConnection_read (isOneForm_sub m.isConnection c.isConnection)).1.memLoc 4)
    have h4 := m.read_sub (B - c.form) (m.form - c.form)
    rw [sub_sub_sub_cancel_right] at h4
    exact h4 ▸ h3
  have hA0 (x i) : (m.read (B - m.form) x i).re = 0 := by
    have h3 := ((Quaternion.continuous_re.comp (PiLp.continuous_apply 2 _ i)).tendsto _).comp
      (tendsto_read m (fun i => hx hθB (i := i)) x)
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun n => ?_)
    exact ((m.isConnection_read (hθ n)).2 x i).symm
  have hs := m.isConnection_read (isOneForm_sub hC m.isConnection)
  obtain ⟨v, hv⟩ := exists_gauge_tendsto (by simp) hs hA hA0 (isContinuousSection_read m hθ hθB)
    (hg.symm hA0 hs.2)
  obtain ⟨q, hq⟩ := exists_isLimitSectionAt m hC hφ (fun i => hx hφB) hv
  exact equivalence_isGaugeBetween.symm ⟨_, contDiffOn_limitSection hq hCc hBc,
    fun i x hx => isRotation_of_lifts (liftsRotation_conjTurn (norm_limitSection hq hx)),
    fun i j x y => transition_mul_limitSection hq, carries_limitSection hq hCc hBc,
    isCompatible_limitSection hq _ _⟩

/-- **Smooth representatives.**  On a cobordism without closed components an instanton of Sobolev
class is gauge equivalent to a smooth instanton with exponential decay. -/
theorem IsSobolevInstanton.exists_isInstanton (hW : ∀ x : W, ¬ IsCompact (connectedComponent x))
    (hα : α.form ∈ criticalForms a.metric a.perturbation α.spin)
    (hβ : β.form ∈ criticalForms b.metric b.perturbation β.spin)
    (hc : Supplements.IsBetween X.leftEnd X.rightEnd α β c)
    (hB : IsSobolevInstanton X α β c B) :
    ∃ C : {C // c.bundle.IsConnection C}, X.IsInstanton α β (c.withForm C) ∧
      ∃ τ, IsGaugeBetween c B C τ := by
  borelize W
  have := (X.bifoldEnds hc.1 hc.2).sigmaCompactSpace
  obtain ⟨S, hS⟩ := X.exists_sliceTerms α β
  obtain ⟨m, -⟩ := (X.bifoldEnds hc.1 hc.2).exists_isStandard (ho := X.isOriented)
    (hA := X.isConvex) (S := S) c.isConnection one_half_pos
  obtain ⟨C, hC, g, hg⟩ := hB.exists_isWeakGauge hW one_half_pos.le one_half_lt_one hS m hα hβ
  exact ⟨C, hC, hB.exists_isGaugeBetween one_half_pos.le m C.2 hg⟩

end RefinedNotions
