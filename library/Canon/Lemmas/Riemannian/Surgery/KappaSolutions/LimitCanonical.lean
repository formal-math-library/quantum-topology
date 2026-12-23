/-
Canonical neighbourhoods along sequences that converge to kappa solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.TwoCaps
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Trichotomy

/-!
# Canonical neighbourhoods along limits that are kappa solutions

If pointed manifolds converge to the last slice of a kappa solution, normalised to scalar
curvature one at the base point, then their base points eventually have canonical neighbourhoods,
with one constant for all such sequences.  The constant of the kappa solutions serves, up to a
factor, since necks, caps, compact components and both derivative bounds pass to the approximants.

* `Riemannian.IsPointedLimit.eventually_isCanonicalAt`: they pass to the approximants.
* `Riemannian.KappaSolutions.exists_eventually_isCanonicalAt`: one constant for the kappa solutions.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u v w

namespace Riemannian

open Coord (Space)
open Surgery (IsCanonicalAt)

/-- **Canonical neighbourhoods pass to the approximants** of a complete connected pointed limit:
at a base point of positive scalar curvature with every larger `ε` and four times the constant. -/
theorem IsPointedLimit.eventually_isCanonicalAt {ι : Type v} {l : Filter ι} {M : ι → Type u}
    [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M i)] [∀ i, IsManifold (𝓡 3) ∞ (M i)]
    {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M i => TangentSpace (𝓡 3) x)} {x : ∀ i, M i}
    {H : Type w} [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H]
    {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : H => TangentSpace (𝓡 3) x)} {p : H} {F : ∀ i, H → M i}
    (hF : IsPointedLimit l g x h p F) (hc : IsComplete h) {ε ε' C : ℝ} (hε : ε < ε') (hC : 0 < C)
    (hR₀ : 0 < Global.scal h p) (hcan : IsCanonicalAt h ε C p) :
    ∀ᶠ i in l, IsCanonicalAt (g i) ε' (4 * C) (x i) := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace h
  let _ : MetricSpace H := m.replaceTopology hm.symm
  have : ProperSpace H := properSpace_of_isComplete h hc hd
  obtain ⟨hshape, hgrad, htime⟩ := hcan
  have hR := hF.tendsto_scal p
  have h3 : ∀ᶠ i in l, Global.gradInner (g i) (Global.scal (g i)) (Global.scal (g i)) (F i p) ≤
      4 * C * Global.scal (g i) (F i p) ^ 3 :=
    ((hF.tendsto_gradInner_scal p).eventually_lt ((hR.pow 3).const_mul (4 * C))
      (by nlinarith [mul_pos hC (pow_pos hR₀ 3)])).mono fun _ => le_of_lt
  have h2 : ∀ᶠ i in l, |Global.lap (g i) (Global.scal (g i)) (F i p) +
      2 * Global.ricNormSq (g i) (F i p)| ≤ 4 * C * Global.scal (g i) (F i p) ^ 2 :=
    ((hF.tendsto_lap_scal_add p).abs.eventually_lt ((hR.pow 2).const_mul (4 * C))
      (by nlinarith [mul_pos hC (pow_pos hR₀ 2)])).mono fun _ => le_of_lt
  rcases hshape with ⟨Q, φ, hφ, y, hy, hyp⟩ | ⟨K, Q, φ, hφ, hpK, htop, hin, hout, hK⟩ | hcomp
  · filter_upwards [hφ.eventually_comp hF hε, hF.base, h3, h2] with i hi hb hi3 hi2
    rw [hb] at hi3 hi2
    exact ⟨Or.inl ⟨Q, fun z => F i (φ z), hi, y, hy, (congrArg (F i) hyp).trans hb⟩, hi3, hi2⟩
  · filter_upwards [hF.eventually_isCapPoint_of_bounds hd
      (Surgery.isCap_topology hφ htop hin).1 hφ hε hpK htop hin hout hC
      (fun z hz => ⟨(hK z hz).1, (hK z hz).2.1, by
        have h4 := (hK z hz).2.2
        change _ < ENNReal.ofReal _ at h4
        rw [hd] at h4
        exact (ENNReal.ofReal_lt_ofReal_iff'.1 h4).1⟩), hF.base, h3, h2] with i hi hb hi3 hi2
    rw [hb] at hi3 hi2
    exact ⟨Or.inr (Or.inl hi), hi3, hi2⟩
  · have hz : ∀ z : H, z ∈ connectedComponent p := fun z =>
      PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ z
    have hdist : ∀ z, dist p z < C / √(Global.scal h p) := fun z => by
      have h4 := (hcomp z (hz z)).2.2.2
      change _ < ENNReal.ofReal _ at h4
      rw [hd] at h4
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 h4).1
    have : CompactSpace H :=
      ⟨(isCompact_closedBall p _).of_isClosed_subset isClosed_univ fun z _ =>
        mem_closedBall'.2 (hdist z).le⟩
    filter_upwards [hF.eventually_isPositiveComponentPoint hd hC hR₀
      (fun z => ⟨(hcomp z (hz z)).1, (hcomp z (hz z)).2.1, (hcomp z (hz z)).2.2.1, hdist z⟩),
      hF.base, h3, h2] with i hi hb hi3 hi2
    rw [hb] at hi3 hi2
    exact ⟨Or.inr (Or.inr hi), hi3, hi2⟩

namespace KappaSolutions

variable {κ : ℝ}

/-- **Canonical neighbourhoods along limits.** For each `ε` one constant serves for the base
points of every sequence converging to a kappa solution with `R = 1` at the base point. -/
theorem exists_eventually_isCanonicalAt (hpre : HasPrecompactness.{0} κ)
    (hK2 : HasCylinderRigidity κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type v} {l : Filter ι} [l.NeBot] {M : ι → Type u}
      [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
      [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M i)] [∀ i, IsManifold (𝓡 3) ∞ (M i)]
      {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M i => TangentSpace (𝓡 3) x)} {x : ∀ i, M i},
      (∀ i, Manifold.IsOrientableB (𝓡 3) (M i)) → ∀ {H : Type} [MetricSpace H] [ConnectedSpace H]
      [ProperSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H]
      [MeasurableSpace H] [BorelSpace H]
      {h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : H => TangentSpace (𝓡 3) x)}, IsKappaSolution κ h →
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) :=
          ⟨(h 0).toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) →
      ∀ {p : H} {F : ∀ i, H → M i}, IsPointedLimit l g x (h 0) p F → Global.scal (h 0) p = 1 →
        ∀ᶠ i in l, IsCanonicalAt (g i) ε C (x i) := by
  obtain ⟨C₀, hC₀, hcan⟩ := exists_isCanonicalAt.{0} hpre hpre hK2 (half_pos hε)
  refine ⟨4 * C₀, by linarith, ?_⟩
  intro ι l _ M _ _ _ _ g x hM H _ _ _ _ _ _ _ h hh hd p F hF hp
  exact hF.eventually_isCanonicalAt (hh.isComplete 0 le_rfl) (half_lt_self hε) (by linarith)
    (by rw [hp]; exact one_pos) (hcan H h hh (hF.isOrientableB hM) 0 le_rfl p)

end KappaSolutions

end Riemannian

end
