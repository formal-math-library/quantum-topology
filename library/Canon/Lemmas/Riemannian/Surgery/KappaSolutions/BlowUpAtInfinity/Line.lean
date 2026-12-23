/-
Blow-ups at points tending to infinity contain lines.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedDistance
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.AsymptoticCone.Lines
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.PointPicking
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry

/-!
# Lines in blow-ups at infinity

* `Riemannian.KappaSolutions.HasNonnegSectionalCurvature.exists_line_of_isPointedLimit`: a pointed
  limit of multiples of one metric of nonnegative curvature, at points that tend to infinity also
  on the scale of the limit, contains a line through its base point.
* `Riemannian.KappaSolutions.exists_picking_sequence`: where `R d(o, ·)²` is unbounded there are
  such points and multiples with curvature at most four on balls of growing radius.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian.KappaSolutions

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- **Lines in blow-ups at infinity.** -/
theorem HasNonnegSectionalCurvature.exists_line_of_isPointedLimit
    (hK : HasNonnegSectionalCurvature g) (hg : IsComplete g)
    (hdM : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    {H : Type*} [MetricSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
    [IsManifold (𝓡 n) ∞ H] [ProperSpace H]
    {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x)}
    (hdH : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      ∀ x y : H, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    {ι : Type*} {l : Filter ι} [l.NeBot] {c : ι → ℝ} (hc : ∀ i, 0 < c i) {x : ι → M} {p : H}
    {F : ι → H → M} (hF : IsPointedLimit l (fun i => Riemannian.scaleMetric g (c i)) x h p F) (o : M)
    (hfar : Tendsto (fun i => dist o (x i)) l atTop)
    (hscale : Tendsto (fun i => √(c i) * dist o (x i)) l atTop) :
    ∃ σ : ℝ → H, Isometry σ ∧ σ 0 = p := by
  have := properSpace_of_isComplete g hg hdM
  set D : ι → M → M → ℝ := fun i a b => √(c i) * dist a b
  have hD : ∀ i, letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
      ⟨(Riemannian.scaleMetric g (c i)).toRiemannianMetric⟩
      ∀ a b : M, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (D i a b) :=
    fun i a b => edist_scaleMetric (hc i) dist_nonneg (hdM a b)
  have hD0 : ∀ i a b, 0 ≤ D i a b := fun i a b => by positivity
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l := Ultrafilter.exists_le l
  have hp : ∀ᶠ i in (U : Filter ι), x i = F i p := hU (hF.base.mono fun i hi => hi.symm)
  refine (hK.isNonnegCurved hg hdM).exists_line_at_infinity o U
    (c := fun i => √(c i)) (fun i => Real.sqrt_pos.2 (hc i)) F
    (fun y z => (hF.tendsto_dist hdH hD hD0 y z).mono_left hU) p ?_
    ((hfar.mono_left hU).congr' (hp.mono fun i hi => congrArg (dist o) hi))
    ((hscale.mono_left hU).congr' (hp.mono fun i hi => congrArg (fun z => √(c i) * dist o z) hi))
  rintro a ⟨R, hR⟩
  refine hF.exists_tendsto_dist_zero hdH hD hD0 hU a (R := R) ?_
  filter_upwards [hR, hp] with i hi hi'
  rwa [hi']

omit [IsManifold (𝓡 n) ∞ M] in
/-- **Points to blow up at.** Where `f d(o, ·)²` is unbounded there are points `y k` tending to
infinity, also on the scale of `f (y k)`, with `f ≤ 4 f (y k)` at distance `k` from them on that
scale. -/
theorem exists_picking_sequence [ProperSpace M] {f : M → ℝ} (hf : Continuous f) (o : M)
    (hunb : ∀ L : ℝ, ∃ x, L ≤ f x * dist x o ^ 2) :
    ∃ y : ℕ → M, (∀ k, 0 < f (y k)) ∧ Tendsto (fun k => dist o (y k)) atTop atTop ∧
      Tendsto (fun k => √(f (y k)) * dist o (y k)) atTop atTop ∧
      ∀ (k : ℕ) z, √(f (y k)) * dist z (y k) ≤ k → f z ≤ 4 * f (y k) := by
  choose y hpos hfar hrad hle using fun k : ℕ =>
    PointPicking.exists_of_bound_le_mul_sq hf o hunb (le_add_of_nonneg_left (Nat.cast_nonneg k)
      : (1 : ℝ) ≤ k + 1)
  have hk : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨y, hpos, tendsto_atTop_mono (fun k => (dist_comm o (y k)).symm ▸ hfar k) hk,
    tendsto_atTop_mono (fun k => ?_) hk, fun k z hz => hle k z ?_⟩
  · have hA : (0 : ℝ) < k + 1 := by positivity
    have hs : 0 < √(f (y k)) := Real.sqrt_pos.2 (hpos k)
    have h1 := hrad k
    rw [div_le_div_iff₀ hs hA, dist_comm (y k) o, mul_comm (dist o (y k))] at h1
    nlinarith
  · rw [le_div_iff₀ (Real.sqrt_pos.2 (hpos k)), mul_comm]
    linarith

end Riemannian.KappaSolutions
