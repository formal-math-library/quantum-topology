/-
Blow-up limits of kappa solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedDistance
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedNoncollapsed
import Canon.Lemmas.Riemannian.Surgery.Harnack.KappaSolution
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.AncientLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.VolumeBound
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSlices.Harnack

/-!
# Limits of pointed kappa solutions

In dimension three pointed kappa solutions with curvature bounded at bounded distance at the time
zero have a subsequence converging at every time to an ancient flow, complete, of nonnegative
curvature and non-collapsed on all scales.  With `R = 1` at the base points and `R ≤ 4` on larger
and larger balls the limit is a kappa solution.

* `Riemannian.KappaSolutions.exists_limitFlow_of_ancient`, `IsKappaSolution.exists_limitFlow`:
  the limit flow.
* `Riemannian.KappaSolutions.exists_blowUpLimit_of_ancient`: blow-up limits of ancient flows.
* `Riemannian.KappaSolutions.hasBlowUpLimits_three`: blow-up limits exist in dimension three.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Riemannian

namespace KappaSolutions

/-- **Limits of pointed ancient flows.** Three-dimensional ancient flows, complete at the time
zero, of nonnegative curvature with `R` largest there at each point, noncollapsed on all scales and
with scalar curvature bounded at bounded distance at that time have a subsequence converging at
every time to a flow with the same properties. -/
theorem exists_limitFlow_of_ancient {κ : ℝ} (hκ : 0 < κ) (M : ℕ → Type u)
    [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, PreconnectedSpace (M i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M i)] [∀ i, IsManifold (𝓡 3) ∞ (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M i => TangentSpace (𝓡 3) x))
    (x : ∀ i, M i) (hflow : ∀ i, IsRicciFlowOn (g i) (Iic 0)) (hc : ∀ i, IsComplete (g i 0))
    (hnn : ∀ i, ∀ t ≤ 0, HasNonnegSectionalCurvature (g i t))
    (hmono : ∀ i, ∀ t ≤ 0, ∀ y, Global.scal (g i t) y ≤ Global.scal (g i 0) y)
    (hncol : ∀ i, ∀ t ≤ 0, ∀ (y : M i) (r : ℝ), 0 < r →
      (∀ z ∈ ball (g i t) y r, curvatureNorm (g i t) z ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (g i t) (ball (g i t) y r))
    (hbd : ∀ m : ℕ, ∃ B, ∀ᶠ i in atTop, ∀ y ∈ ball (g i 0) (x i) m,
      Global.scal (g i 0) y ≤ B) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ConnectedSpace H) (_ : ProperSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H) (_ : IsManifold (𝓡 3) ∞ H)
      (_ : MeasurableSpace H) (_ : BorelSpace H)
      (h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : H => TangentSpace (𝓡 3) x)) (p : H) (F : ∀ i, H → M (φ i)),
      StrictMono φ ∧
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨(h 0).toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) ∧
      IsRicciFlowOn h (Iic 0) ∧
      (∀ t ≤ 0, IsComplete (h t) ∧ HasNonnegSectionalCurvature (h t) ∧
        (∀ y, Global.scal (h t) y ≤ Global.scal (h 0) y) ∧
        ∀ (y : H) (r : ℝ), 0 < r →
          (∀ z ∈ ball (h t) y r, curvatureNorm (h t) z ≤ (r ^ 2)⁻¹) →
          ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (h t) (ball (h t) y r)) ∧
      ∀ t ≤ 0, IsPointedLimit atTop (fun i => g (φ i) t) (fun i => x (φ i)) (h t) p F := by
  choose m hm hd using fun i => exists_metricSpace (g i 0)
  let _ : ∀ i, MetricSpace (M i) := fun i => (m i).replaceTopology (hm i).symm
  have hball : ∀ i y r, ball (g i 0) y r = Metric.ball y r := fun i =>
    ball_eq_metricBall (g := g i 0) (hd i)
  have _ : ∀ i, ProperSpace (M i) := fun i =>
    properSpace_of_isComplete (g i 0) (hc i) (hd i)
  have hb : ∀ i : ℕ, -((i : ℝ) + 1) < 0 := fun i => neg_neg_of_pos i.cast_add_one_pos
  obtain ⟨φ, H, iH, iC, iM, gH, p, F, hφ, -, hconn, hgH, hlim⟩ :=
    exists_ancientLimit (g := g) (x := x) (b := fun i => (i : ℝ) + 1)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      (fun i => (hflow i).mono (fun t ht => mem_Iic.2 ht.2) ordConnected_Icc
        (nontrivial_of_lt (left_mem_Icc.2 (hb i).le) (right_mem_Icc.2 (hb i).le) (hb i)))
      (fun i t ht => hnn i t ht.2)
      (fun i y z => (hd i y z).symm)
      (fun i y t ht => ((mul_le_mul_of_nonneg_left (by linarith [ht.2])
        ((hnn i t ht.2).scal_nonneg y)).trans
          (mul_le_mul_of_nonneg_right (hmono i t ht.2 y) (by positivity))))
      hbd
      (fun k => by
        obtain ⟨B, hB⟩ := hbd (k + 1)
        have hD : 1 ≤ √3 * |B| + 1 := le_add_of_nonneg_left (by positivity)
        refine ⟨(√3 * |B| + 1)⁻¹, by positivity, fun s hs => ⟨κ * s ^ 3,
          mul_pos hκ (pow_pos hs.1 3), hB.mono fun i hi q hq => ?_⟩⟩
        have hs1 : s ≤ 1 := hs.2.trans (inv_le_one_of_one_le₀ hD)
        refine (hncol i) 0 le_rfl q s hs.1 fun y hy => ?_
        have hy' : Global.scal (g i 0) y ≤ B := hi y (by
          rw [hball, Metric.mem_ball] at hy hq ⊢
          push_cast
          linarith [dist_triangle y q (x i)])
        refine ((hnn i 0 le_rfl).curvatureNorm_le y).trans ?_
        calc √3 * Global.scal (g i 0) y ≤ √3 * |B| + 1 :=
              (mul_le_mul_of_nonneg_left (hy'.trans (le_abs_self B)) (Real.sqrt_nonneg 3)).trans
                (le_add_of_nonneg_right zero_le_one)
          _ ≤ (s ^ 2)⁻¹ := by
            rw [le_inv_comm₀ (by positivity) (pow_pos hs.1 2)]
            exact (sq_le hs.1.le hs1).trans hs.2)
  obtain ⟨mH, hmH, hdH⟩ := exists_metricSpace (gH 0)
  let m' : MetricSpace H :=
    @MetricSpace.replaceTopology H iH.toUniformSpace.toTopologicalSpace mH hmH.symm
  have hproperH : ProperSpace H := properSpace_of_isComplete (gH 0) (hlim 0 le_rfl).1 hdH
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  refine ⟨φ, H, m', hconn, hproperH, iC, iM, inferInstance, inferInstance, gH, p, F, hφ, hdH,
    hgH, fun t ht => ⟨(hlim t ht).1, (hlim t ht).2.1, (hlim t ht).2.2.2, fun y r hr hb => ?_⟩,
    fun t ht => (hlim t ht).2.2.1⟩
  obtain ⟨mt, hmt, hdt⟩ := exists_metricSpace (gH t)
  let _ : MetricSpace H :=
    @MetricSpace.replaceTopology H iH.toUniformSpace.toTopologicalSpace mt hmt.symm
  have := properSpace_of_isComplete (gH t) (hlim t ht).1 hdt
  exact (hlim t ht).2.2.1.noncollapsed hdt
    (Eventually.of_forall fun i a s hs _ => hncol (φ i) t ht a s hs) y hr hb

/-- **Limits of pointed kappa solutions.** Three-dimensional kappa solutions with scalar curvature
bounded at bounded distance at the time zero have a subsequence converging at every time to an
ancient flow of complete metrics of nonnegative curvature, non-collapsed on all scales. -/
theorem IsKappaSolution.exists_limitFlow {κ : ℝ} (hκ : 0 < κ) (M : ℕ → Type u)
    [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, PreconnectedSpace (M i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M i)] [∀ i, IsManifold (𝓡 3) ∞ (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M i => TangentSpace (𝓡 3) x))
    (x : ∀ i, M i) (hsol : ∀ i, IsKappaSolution κ (g i))
    (hbd : ∀ m : ℕ, ∃ B, ∀ᶠ i in atTop, ∀ y ∈ ball (g i 0) (x i) m,
      Global.scal (g i 0) y ≤ B) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ConnectedSpace H) (_ : ProperSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H) (_ : IsManifold (𝓡 3) ∞ H)
      (_ : MeasurableSpace H) (_ : BorelSpace H)
      (h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : H => TangentSpace (𝓡 3) x)) (p : H) (F : ∀ i, H → M (φ i)),
      StrictMono φ ∧
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨(h 0).toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) ∧
      IsRicciFlowOn h (Iic 0) ∧
      (∀ t ≤ 0, IsComplete (h t) ∧ HasNonnegSectionalCurvature (h t) ∧
        (∀ y, Global.scal (h t) y ≤ Global.scal (h 0) y) ∧
        ∀ (y : H) (r : ℝ), 0 < r →
          (∀ z ∈ ball (h t) y r, curvatureNorm (h t) z ≤ (r ^ 2)⁻¹) →
          ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (h t) (ball (h t) y r)) ∧
      ∀ t ≤ 0, IsPointedLimit atTop (fun i => g (φ i) t) (fun i => x (φ i)) (h t) p F :=
  exists_limitFlow_of_ancient hκ M g x (fun i => (hsol i).flow)
    (fun i => (hsol i).isComplete 0 le_rfl) (fun i => (hsol i).nonneg)
    (fun i _ ht y => (hsol i).monotoneOn_scal_of_le_three le_rfl y (mem_Iic.2 ht)
      (mem_Iic.2 le_rfl) ht)
    (fun i => (hsol i).noncollapsed) hbd

/-- **Blow-up limits of ancient flows**: with `R = 1` at the base points and `R ≤ 4` on larger and
larger balls the limit is a kappa solution. -/
theorem exists_blowUpLimit_of_ancient {κ : ℝ} (hκ : 0 < κ) (M : ℕ → Type u)
    [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ConnectedSpace (M i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M i)] [∀ i, IsManifold (𝓡 3) ∞ (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M i => TangentSpace (𝓡 3) x))
    (x : ∀ i, M i) (hflow : ∀ i, IsRicciFlowOn (g i) (Iic 0)) (hc : ∀ i, IsComplete (g i 0))
    (hnn : ∀ i, ∀ t ≤ 0, HasNonnegSectionalCurvature (g i t))
    (hmono : ∀ i, ∀ t ≤ 0, ∀ y, Global.scal (g i t) y ≤ Global.scal (g i 0) y)
    (hncol : ∀ i, ∀ t ≤ 0, ∀ (y : M i) (r : ℝ), 0 < r →
      (∀ z ∈ ball (g i t) y r, curvatureNorm (g i t) z ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (g i t) (ball (g i t) y r))
    {A : ℕ → ℝ} (hA : Tendsto A atTop atTop) (h1 : ∀ i, Global.scal (g i 0) (x i) = 1)
    (h4 : ∀ i, ∀ y ∈ ball (g i 0) (x i) (A i), Global.scal (g i 0) y ≤ 4) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ConnectedSpace H) (_ : ProperSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H) (_ : IsManifold (𝓡 3) ∞ H)
      (_ : MeasurableSpace H) (_ : BorelSpace H)
      (h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : H => TangentSpace (𝓡 3) x)) (p : H) (F : ∀ i, H → M (φ i)),
      StrictMono φ ∧ IsKappaSolution κ h ∧
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨(h 0).toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) ∧
      IsPointedLimit atTop (fun i => g (φ i) 0) (fun i => x (φ i)) (h 0) p F := by
  obtain ⟨φ, H, iH, iCo, iP, iC, iM, iMe, iB, h, p, F, hφ, hd, hgH, hprop, hlim⟩ :=
    exists_limitFlow_of_ancient hκ M g x hflow hc hnn hmono hncol
      (fun k => ⟨4, (hA.eventually (eventually_ge_atTop (k : ℝ))).mono fun i hi y hy =>
        h4 i y ((show ball (g i 0) (x i) k ⊆ ball (g i 0) (x i) (A i) from fun z hz =>
          lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal hi)) hy)⟩)
  have hF := hlim 0 le_rfl
  have hp : Global.scal (h 0) p = 1 := tendsto_nhds_unique (hF.tendsto_scal p)
    (tendsto_const_nhds.congr' (hF.base.mono fun i hi => by
      show 1 = Global.scal (g (φ i) 0) (F i p)
      rw [hi, h1]))
  choose d hd' using fun i => exists_metricSpace (g (φ i) 0)
  have h0 : ∀ y, Global.scal (h 0) y ≤ 4 := fun y => by
    refine le_of_tendsto (hF.tendsto_scal y) ?_
    filter_upwards [hF.eventually_dist_map_le hd (D := fun i => (d i).dist)
        (fun i => (hd' i).2) p (dist p y + 1) one_lt_two,
      hF.base, (hA.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop (2 * dist p y))]
      with i hi hbase hAi
    refine h4 (φ i) _ ?_
    rw [ball, mem_ofPred_eq, ← hbase, (hd' i).2]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hAi)).2
      ((hi y (lt_add_one _)).trans_lt hAi)
  exact ⟨φ, H, iH, iCo, iP, iC, iM, iMe, iB, h, p, F, hφ,
    IsKappaSolution.of_flow hκ hgH (fun t ht => (hprop t ht).1)
      (fun t ht => (hprop t ht).2.1) (fun t ht y => ((hprop t ht).2.2.1 y).trans (h0 y))
      (x₀ := p) (hp ▸ one_pos) (fun t ht => (hprop t ht).2.2.2), hd, hF⟩

/-- **Blow-up limits exist** in dimension three. -/
theorem hasBlowUpLimits_three {κ : ℝ} : HasBlowUpLimits.{u} 3 κ := by
  intro M _ _ _ _ _ _ _ g x A hA hsol h1 h4
  exact exists_blowUpLimit_of_ancient (hsol 0).kappa_pos M g x (fun i => (hsol i).flow)
    (fun i => (hsol i).isComplete 0 le_rfl) (fun i => (hsol i).nonneg)
    (fun i _ ht y => (hsol i).monotoneOn_scal_of_le_three le_rfl y (mem_Iic.2 ht)
      (mem_Iic.2 le_rfl) ht)
    (fun i => (hsol i).noncollapsed) hA h1 h4

end KappaSolutions

end Riemannian
