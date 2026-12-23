/-
Smooth instantons with exponential decay lie in the Sobolev space.
-/
import Canon.Lemmas.GaugeAnalysis.ExcisionWeights
import Canon.Lemmas.GaugeAnalysis.WebCobordismIndex.Unique
import Canon.Lemmas.GaugeAnalysis.WebConnection
import Canon.Lemmas.RefinedNotions.SobolevInstantons.Basic

/-!
# Smooth instantons are instantons of Sobolev class

Two connections that tend exponentially to one limit on each end differ by a form that decays with
all derivatives, so the difference lies in every Sobolev space.

## Main result

* `RefinedNotions.isSobolevInstanton_of_isInstanton`
-/

open scoped Manifold ContDiff
open Set Filter InstantonWeb FarTopology.Excision GaugeAnalysis.ExcisionWeights

namespace RefinedNotions

section End

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T T' : Set ℝ} {P : BifoldBundle A}
  {P₃ : BifoldBundle A₃}

/-- Two connections with one limit on an end differ by a form that decays. -/
private theorem decays_sub (e : CylindricalEnd g g₃ collar T) (hT : IsOpen T) (hT' : T' ⊆ T)
    {B C : FrameOneForm A} (hB : P.IsConnection B) (hC : P.IsConnection C) {α : FrameOneForm A₃}
    (hα : P₃.IsConnection α) (h : IsExpSmall T' fun t => e.oneFormPath B t - (0, α))
    (h' : IsExpSmall T' fun t => e.oneFormPath C t - (0, α)) : e.Decays T' 0 (B - C) := by
  have hs {B : FrameOneForm A} (hB : P.IsConnection B) :
      GaugeAnalysis.WebProductCylinder.IsSmoothPath T fun t => e.oneFormPath B t - (0, α) := fun i =>
    ⟨((hB.1 (e.index i) 0).comp contDiff_timeCons.contDiffOn (mapsTo_timeCons e i)).sub
      contDiffOn_const,
    fun μ => ((hB.1 (e.index i) μ.succ).comp contDiff_timeCons.contDiffOn
      (mapsTo_timeCons e i)).sub ((hα.1 i μ).comp contDiff_snd.contDiffOn fun p hp => hp.2)⟩
  refine decays_of_oneFormPath e hT' (GaugeAnalysis.isOneForm_sub hB hC) ?_
  have h1 := GaugeAnalysis.WebCobordismIndex.isExpSmall_add_smul hT hT' (hs hB) (hs hC) h h' (-1)
  refine (congrArg (IsExpSmall T') (funext fun t => ?_)).mpr h1
  show Real.exp (0 * t) • e.oneFormPath (B - C) t =
    e.oneFormPath B t - (0, α) + (-1 : ℝ) • (e.oneFormPath C t - (0, α))
  rw [zero_mul, Real.exp_zero, one_smul,
    show (-1 : ℝ) • (e.oneFormPath C t - (0, α)) = -(e.oneFormPath C t - (0, α)) from
      neg_one_smul ℝ (e.oneFormPath C t - (0, α)), ← sub_eq_add_neg, sub_sub_sub_cancel_right]
  rfl

end End

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {X : CobordismData a b left right S₄ w₄ φ₄}
  {α : MarkedConnection a.atlas univ L.curve} {β : MarkedConnection b.atlas univ L'.curve}
  {c : MarkedConnection X.atlas univ w₄}

/-- **Smooth instantons** with exponential decay are instantons of Sobolev class. -/
theorem isSobolevInstanton_of_isInstanton
    (hc : Supplements.IsBetween X.leftEnd X.rightEnd α β c) {B : {B // c.bundle.IsConnection B}}
    (hB : X.IsInstanton α β (c.withForm B)) : IsSobolevInstanton X α β c B := by
  have hu : c.bundle.IsOneForm (B.1 - c.form) := GaugeAnalysis.isOneForm_sub B.2 c.isConnection
  have hp : X.perturb α β (c.withForm B) = X.perturb α β c := by
    funext _
    unfold CobordismData.perturb
    rw [if_pos hc, if_pos (show Supplements.IsBetween X.leftEnd X.rightEnd α β (c.withForm B) from
      ⟨hB.1, hB.2.1⟩)]
    rfl
  refine ⟨mem_weightedForms_of_decays X.leftEnd X.rightEnd X.isEndPair hu
    (decays_sub X.leftEnd isOpen_Iio (Iic_subset_Iio.2 (by norm_num)) B.2 c.isConnection
      α.isConnection hB.1.2.2.2 hc.1.2.2.2)
    (decays_sub X.rightEnd isOpen_Ioi (Ici_subset_Ioi.2 (by norm_num)) B.2 c.isConnection
      β.isConnection hB.2.1.2.2.2 hc.2.2.2.2), fun _ => B.1 - c.form, fun _ => hu,
    fun i C _ _ => ⟨fun v hv => .of_forall fun _ _ _ => refl_mem_uniformity hv,
      fun v hv => .of_forall fun _ _ _ => refl_mem_uniformity hv⟩, fun i z => ?_⟩
  refine tendsto_const_nhds.congr fun _ => ?_
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  by_cases hz : z ∈ X.atlas.domain i
  · have h := hB.2.2 i z hz μ ν
    rw [hp, show (c.withForm B).form = c.form + (B.1 - c.form) from (add_sub_cancel _ _).symm] at h
    exact h.symm.trans (if_pos hz).symm
  · exact (if_neg hz).symm

end RefinedNotions
