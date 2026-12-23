/-
The distance of connections up to gauge transformations.
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Algebra.Order.Round
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowEnergy
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal

/-!
# The distance of connections up to gauge

The supremum distance between connections is invariant under gauge transformations, so its
infimum over the gauge group is a pseudo-metric, and its separation quotient a metric space in
which trajectories are continuous paths.  Where the vector field is bounded the perturbed
functional is Lipschitz for this distance up to integers, and so, on an interval of times, two
paths that stay near up to gauge have nearly the same drop of the functional.

## Main definitions

* `FarTopology.InstantonClosed.GaugeSpace e`: connections with the gauge distance.
* `FarTopology.InstantonClosed.GaugeSpace.point`: the point of a connection in the quotient.

## Main results

* `FarTopology.InstantonClosed.exists_abs_perturbedChernSimons_sub_le_of_vectorField`: the
  functional is Lipschitz where the vector field is bounded.
* `FarTopology.InstantonClosed.exists_radius_abs_drop_sub_le`: paths near up to gauge have nearly
  equal drops.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The supremum of the norms of the values of a form. -/
def supNorm (b : Form M) : ℝ :=
  ⨆ p : Fin 3 × M, ‖b p.1 p.2‖

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The values of a continuous form on a compact manifold are bounded by the supremum. -/
theorem norm_le_supNorm [CompactSpace M] {b : Form M} (hb : ∀ a, Continuous (b a)) (a : Fin 3)
    (x : M) : ‖b a x‖ ≤ supNorm b := by
  have hc : Continuous fun p : Fin 3 × M => ‖b p.1 p.2‖ :=
    continuous_prod_of_discrete_left.2 fun a => (hb a).norm
  exact le_ciSup (isCompact_range hc).bddAbove (a, x)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The supremum is at most a non-negative bound of the values. -/
theorem supNorm_le {b : Form M} {r : ℝ} (hr : 0 ≤ r) (h : ∀ a x, ‖b a x‖ ≤ r) : supNorm b ≤ r :=
  Real.iSup_le (fun p => h p.1 p.2) hr

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The supremum of norms is not negative. -/
theorem supNorm_nonneg (b : Form M) : 0 ≤ supNorm b :=
  Real.iSup_nonneg fun _ => norm_nonneg _

omit [IsManifold (𝓡 3) ∞ M] in
/-- Conjugation by a gauge transformation keeps norms. -/
theorem norm_star_mul_mul {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (x : M) (v : ℍ[ℝ]) :
    ‖star (g x) * v * g x‖ = ‖v‖ := by
  rw [norm_mul, norm_mul, norm_star, hg.2 x, one_mul, mul_one]

/-- The identity fixes every connection. -/
theorem gaugeTransform_const_one (A : Form M) : gaugeTransform e (fun _ => 1) A = A := by
  funext a x
  have hd : e.deriv a (fun _ => (1 : ℍ[ℝ])) x = 0 := by
    simp [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]
    rfl
  simp [gaugeTransform, hd]

/-- A gauge transformation is undone by its conjugate. -/
theorem gaugeTransform_star_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (A : Form M) :
    gaugeTransform e (fun x => star (g x)) (gaugeTransform e g A) = A := by
  rw [← gaugeTransform_mul e hg (star_mem_gaugeGroup hg)]
  simp_rw [mul_star_of_mem_gaugeGroup hg]
  exact gaugeTransform_const_one A

/-- A gauge transformation is an isometry of the supremum distance. -/
theorem supNorm_gaugeTransform_sub {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (A B : Form M) :
    supNorm (gaugeTransform e g A - gaugeTransform e g B) = supNorm (A - B) := by
  refine congrArg iSup (funext fun p => ?_)
  rw [← norm_star_mul_mul hg p.2 ((A - B) p.1 p.2)]
  simp [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, mul_sub, sub_mul]

/-- The connections, for the distance up to gauge transformations of the frame `e`. -/
structure GaugeSpace (e : OrientedFrame o) where
  /-- The connection form. -/
  form : Form M
  /-- It is a connection. -/
  isConnection : IsConnection form

namespace GaugeSpace

/-- The infimum over the gauge group of the supremum distances. -/
def gaugeDist (A B : GaugeSpace e) : ℝ :=
  ⨅ g : gaugeGroup M, supNorm (gaugeTransform e g.1 A.form - B.form)

/-- The supremum distances are bounded below. -/
theorem bddBelow_dists (A B : GaugeSpace e) :
    BddBelow (range fun g : gaugeGroup M => supNorm (gaugeTransform e g.1 A.form - B.form)) :=
  ⟨0, by rintro _ ⟨g, rfl⟩; exact supNorm_nonneg _⟩

/-- Each gauge transformation bounds the distance. -/
theorem gaugeDist_le {A B : GaugeSpace e} {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    gaugeDist A B ≤ supNorm (gaugeTransform e g A.form - B.form) :=
  ciInf_le (bddBelow_dists A B) (⟨g, hg⟩ : gaugeGroup M)

variable [CompactSpace M]

instance : PseudoMetricSpace (GaugeSpace e) where
  dist := gaugeDist
  dist_self A := le_antisymm ((gaugeDist_le (gaugeGroup M).one_mem).trans (supNorm_le le_rfl
    fun a x => by rw [show (1 : M → ℍ[ℝ]) = fun _ => 1 from rfl, gaugeTransform_const_one]; simp))
    (le_ciInf fun _ => supNorm_nonneg _)
  dist_comm A B := by
    have h : ∀ A B : GaugeSpace e, gaugeDist A B ≤ gaugeDist B A := fun A B => by
      refine le_ciInf fun g => (gaugeDist_le (star_mem_gaugeGroup g.2)).trans_eq ?_
      rw [← supNorm_gaugeTransform_sub (e := e) g.2
        (gaugeTransform e (fun x => star (g.1 x)) A.form)]
      have h1 : gaugeTransform e g.1 (gaugeTransform e (fun x => star (g.1 x)) A.form) =
          A.form := by
        have := gaugeTransform_star_gaugeTransform (e := e) (star_mem_gaugeGroup g.2) A.form
        simpa using this
      rw [h1]
      exact congrArg iSup (funext fun p => by simp [norm_sub_rev])
    exact le_antisymm (h A B) (h B A)
  dist_triangle A B C := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (gaugeDist A B) (half_pos hε))
    obtain ⟨h, hh⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (gaugeDist B C) (half_pos hε))
    have hgh := mul_mem_gaugeGroup g.2 h.2
    have hA := isConnection_gaugeTransform e g.2 A.isConnection
    have hc : ∀ {X Y : Form M}, IsConnection X → IsConnection Y → ∀ a, Continuous ((X - Y) a) :=
      fun hX hY a => (hX a).1.continuous.sub (hY a).1.continuous
    refine (gaugeDist_le hgh).trans
      ((supNorm_le (add_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) fun a x => ?_).trans
        (show supNorm (gaugeTransform e g.1 A.form - B.form) +
            supNorm (gaugeTransform e h.1 B.form - C.form) ≤ _ by linarith))
    rw [gaugeTransform_mul e g.2 h.2, ← supNorm_gaugeTransform_sub (e := e) h.2
      (gaugeTransform e g.1 A.form) B.form]
    refine le_trans ?_ (add_le_add
      (norm_le_supNorm (hc (isConnection_gaugeTransform e h.2 hA)
        (isConnection_gaugeTransform e h.2 B.isConnection)) a x)
      (norm_le_supNorm (hc (isConnection_gaugeTransform e h.2 B.isConnection) C.isConnection) a x))
    simpa using norm_sub_le_norm_sub_add_norm_sub
      (gaugeTransform e h.1 (gaugeTransform e g.1 A.form) a x)
      (gaugeTransform e h.1 B.form a x) (C.form a x)

/-- The point of a connection in the metric space of the gauge distance. -/
def point (A : Form M) (hA : IsConnection A) : SeparationQuotient (GaugeSpace e) :=
  SeparationQuotient.mk ⟨A, hA⟩

/-- Gauge equivalent connections give the same point. -/
theorem point_gaugeTransform {A : Form M} (hA : IsConnection A) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) :
    point (e := e) (gaugeTransform e g A) (isConnection_gaugeTransform e hg hA) = point A hA := by
  rw [eq_comm, point, point, SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]
  refine le_antisymm ((gaugeDist_le hg).trans (supNorm_le le_rfl fun a x => by simp))
    dist_nonneg

/-- The distance of two points is at most a bound for the difference. -/
theorem dist_point_le {A B : Form M} (hA : IsConnection A) (hB : IsConnection B) {r : ℝ}
    (hr : 0 ≤ r)
    (h : ∀ a x, ‖A a x - B a x‖ ≤ r) : dist (point (e := e) A hA) (point B hB) ≤ r := by
  rw [point, point, SeparationQuotient.dist_mk]
  refine (gaugeDist_le (gaugeGroup M).one_mem).trans (supNorm_le hr fun a x => ?_)
  rw [show (1 : M → ℍ[ℝ]) = fun _ => 1 from rfl, gaugeTransform_const_one]
  exact h a x

/-- A smaller bound than the distance is beaten by a gauge transformation. -/
theorem exists_gauge_of_dist_lt {A B : Form M} (hA : IsConnection A) (hB : IsConnection B) {r : ℝ}
    (h : dist (point (e := e) A hA) (point B hB) < r) :
    ∃ g ∈ gaugeGroup M, ∀ a x, ‖gaugeTransform e g A a x - B a x‖ < r := by
  rw [point, point, SeparationQuotient.dist_mk] at h
  obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt h
  refine ⟨g.1, g.2, fun a x => lt_of_le_of_lt ?_ hg⟩
  exact norm_le_supNorm (fun a => (isConnection_gaugeTransform e g.2 hA a).1.continuous.sub
    (hB a).1.continuous) a x

/-- A path of connections that is continuous in time and point is a continuous path. -/
theorem continuous_point {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hc : ∀ a, Continuous fun p : ℝ × M => A p.1 a p.2) :
    Continuous fun t => point (e := e) (A t) (hA t) := by
  refine Metric.continuous_iff'.2 fun t ε hε => ?_
  have hF : Continuous fun p : ℝ × (Fin 3 × M) => A p.1 p.2.1 p.2.2 := by
    have h : Continuous fun q : Fin 3 × (ℝ × M) => A q.2.1 q.1 q.2.2 :=
      continuous_prod_of_discrete_left.2 hc
    exact h.comp ((continuous_snd.fst).prodMk (continuous_fst.prodMk continuous_snd.snd))
  obtain ⟨v, hv, hvs⟩ := (isCompact_univ (X := Fin 3 × M)).mem_uniformity_of_prod
    (f := fun s (p : Fin 3 × M) => A s p.1 p.2) (s := univ) hF.continuousOn (mem_univ t)
    (Metric.dist_mem_uniformity (half_pos hε))
  rw [nhdsWithin_univ] at hv
  filter_upwards [hv] with s hs
  refine lt_of_le_of_lt (dist_point_le (hA s) (hA t) (half_pos hε).le fun a x => ?_)
    (half_lt_self hε)
  rw [← dist_eq_norm]
  exact le_of_lt (hvs s hs (a, x) trivial : dist (A s a x) (A t a x) < ε / 2)

end GaugeSpace

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  (P : PerturbationFamily e) (π : P.Element)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- On a segment of connections the curvature is the interpolation of the values at its ends up
to a quadratic term. -/
theorem starCurvature_segment {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) (s : ℝ)
    (a : Fin 3) (x : M) :
    starCurvature e (A + s • b) a x = (1 - s) • starCurvature e A a x +
      s • starCurvature e (A + b) a x + (s ^ 2 - s) • ⁅b (a + 1) x, b (a + 2) x⁆ := by
  have hsb : ∀ (r : ℝ) j, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => r • b j y := fun r j =>
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := r)).smul (hb j).1
  have hd : ∀ (r : ℝ) i j, e.deriv i ((A + r • b) j) x =
      e.deriv i (A j) x + r • e.deriv i (b j) x := fun r i j => by
    rw [show (A + r • b) j = fun y => A j y + r • b j y from rfl,
      e.deriv_fun_add i (((hA j).1 x).mdifferentiableAt (by simp))
        ((hsb r j x).mdifferentiableAt (by simp))]
    congr 1
    exact e.deriv_const_smul i r ((hb j).1.mdifferentiableAt (by simp))
  have hd1 := hd 1
  simp only [one_smul] at hd1
  simp only [starCurvature, hd, hd1]
  simp only [Pi.add_apply, Pi.smul_apply, Ring.lie_def, smul_add,
    Fin.sum_univ_three, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

omit [T2Space M] in
/-- The norm of the vector field does not change under gauge transformations. -/
theorem norm_vectorField_gaugeTransform {A : Form M} (hA : IsConnection A) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (a : Fin 3) (x : M) :
    ‖vectorField P π (gaugeTransform e g A) a x‖ = ‖vectorField P π A a x‖ := by
  simp only [vectorField, Pi.add_apply, starCurvature_gaugeTransform e hg hA,
    P.gradient_gaugeTransform π hg hA, ← add_mul, ← mul_add]
  exact norm_star_mul_mul hg x _

/-- **The functional is Lipschitz for the supremum where the vector field is bounded.** -/
theorem exists_abs_perturbedChernSimons_sub_le_of_vectorField : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (A B : Form M) (V r : ℝ), IsConnection A → IsConnection B → 0 ≤ V → 0 ≤ r →
      (∀ a x, ‖vectorField P π A a x‖ ≤ V) → (∀ a x, ‖vectorField P π B a x‖ ≤ V) →
      (∀ a x, ‖B a x - A a x‖ ≤ r) →
        |perturbedChernSimons P π B - perturbedChernSimons P π A| ≤ K * (1 + V + r ^ 2) * r := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨K', hK'⟩ := P.exists_norm_gradient_le
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set vol := (Manifold.frameVolume e.toFun).real univ
  have hvol : 0 ≤ vol := measureReal_nonneg
  have hc0 : 0 ≤ 1 / (2 * Real.pi ^ 2) := by positivity
  set G := |K'| * P.norm π
  have hG : 0 ≤ G := mul_nonneg (abs_nonneg _) hn
  refine ⟨1 / (2 * Real.pi ^ 2) * (3 * (2 + 3 * G) * vol), by positivity,
    fun A B V r hA hB hV hr hAV hBV hbr => ?_⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, IsConnection b ∧ B = A + b :=
    ⟨B + (-1 : ℝ) • A, hB.add (hA.smul _), by funext a x; simp⟩
  simp only [Pi.add_apply, add_sub_cancel_left] at hbr
  have hp : IsSmoothPath fun s : ℝ => A + s • b := fun a => by
    show ContMDiff _ _ _ fun p : ℝ × M => A a p.2 + p.1 • b a p.2
    exact ((hA a).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hb a).1.comp contMDiff_snd))
  have hv : ∀ s, formVelocity (fun s : ℝ => A + s • b) s = b := fun s => by
    funext a x
    exact (((hasDerivAt_id s).smul_const (b a x)).const_add (A a x)).deriv.trans (one_smul ℝ _)
  have hd := fun s => hasDerivAt_perturbedChernSimons P π hp (fun s => hA.add (hb.smul s)) s
  have hgr : ∀ X, IsConnection X → ∀ a x, ‖P.gradient π X a x‖ ≤ G := fun X hX a x =>
    (hK' π X hX a x).trans (mul_le_mul_of_nonneg_right (le_abs_self K') hn)
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖-(1 / (2 * Real.pi ^ 2)) * l2Inner e (vectorField P π (A + s • b))
          (formVelocity (fun s : ℝ => A + s • b) s)‖ ≤
        1 / (2 * Real.pi ^ 2) * (3 * (2 + 3 * G) * vol) * (1 + V + r ^ 2) * r := by
    intro s hs
    rw [hv, norm_mul, norm_neg, Real.norm_of_nonneg hc0, Real.norm_eq_abs]
    have hVF : ∀ a x, ‖vectorField P π (A + s • b) a x‖ ≤ (2 + 3 * G) * (1 + V + r ^ 2) := by
      intro a x
      have hF : ∀ X, IsConnection X → ‖vectorField P π X a x‖ ≤ V →
          ‖starCurvature e X a x‖ ≤ V + G := fun X hX h => by
        have h' := norm_sub_le (vectorField P π X a x) (P.gradient π X a x)
        simp only [vectorField, Pi.add_apply, add_sub_cancel_right] at h' h ⊢
        linarith [hgr X hX a x]
      have h1 : ‖starCurvature e (A + s • b) a x‖ ≤
          (1 - s) * (V + G) + s * (V + G) + (s - s ^ 2) * (2 * (r * r)) := by
        rw [starCurvature_segment hA hb]
        refine (norm_add₃_le).trans ?_
        have hs' : 0 ≤ s - s ^ 2 := by nlinarith [hs.1, hs.2]
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.2),
          Real.norm_of_nonneg hs.1, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hs']
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hF A hA (hAV a x))
          (sub_nonneg.2 hs.2)) (mul_le_mul_of_nonneg_left (hF _ (hA.add hb) (hBV a x)) hs.1))
          (mul_le_mul_of_nonneg_left ((norm_lie_le _ _).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul (hbr _ x) (hbr _ x) (norm_nonneg _) hr) zero_le_two)) hs')
      have h2 : (s - s ^ 2) * (2 * (r * r)) ≤ r ^ 2 := by
        nlinarith [sq_nonneg (2 * s - 1), mul_self_nonneg r]
      refine (norm_add_le _ _).trans ?_
      nlinarith [h1, h2, hgr _ (hA.add (hb.smul s)) a x, mul_nonneg hG hV,
        mul_nonneg hG (sq_nonneg r)]
    refine (mul_le_mul_of_nonneg_left (abs_l2Inner_le (by positivity) hVF hbr) hc0).trans_eq ?_
    ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hbound (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa using h

/-- Near up to gauge, where the vector field is bounded, the functional takes nearly equal values
up to integers. -/
theorem exists_radius_perturbedChernSimons_near {V ε : ℝ} (hV : 0 ≤ V) (hε : 0 < ε) : ∃ r > 0,
    ∀ A B (hA : IsConnection A) (hB : IsConnection B), (∀ a x, ‖vectorField P π A a x‖ ≤ V) →
      (∀ a x, ‖vectorField P π B a x‖ ≤ V) →
      dist (GaugeSpace.point (e := e) A hA) (GaugeSpace.point B hB) ≤ r →
        ∃ k : ℤ, |perturbedChernSimons P π B - perturbedChernSimons P π A - k| ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_perturbedChernSimons_sub_le_of_vectorField P π
  set δ := min 1 (ε / (K * (2 + V) + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨δ / 2, half_pos hδ, fun A B hA hB hAV hBV hd => ?_⟩
  obtain ⟨g, hg, hgd⟩ :=
    GaugeSpace.exists_gauge_of_dist_lt hA hB (hd.trans_lt (half_lt_self hδ))
  obtain ⟨k, hk⟩ := exists_int_perturbedChernSimons_gaugeTransform P π hA hg
  refine ⟨k, ?_⟩
  have h := hK _ B V δ (isConnection_gaugeTransform e hg hA) hB hV hδ.le
    (fun a x => (norm_vectorField_gaugeTransform P π hA hg a x).trans_le (hAV a x)) hBV
    (fun a x => by rw [norm_sub_rev]; exact (hgd a x).le)
  have h1 : K * (1 + V + δ ^ 2) * δ ≤ (K * (2 + V) + 1) * δ := by
    have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le (min_le_left _ _)
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hK0 hδ.le)]
  have h2 : (K * (2 + V) + 1) * δ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  rw [hk, sub_add_eq_sub_sub] at h
  linarith

/-- **Paths near up to gauge have nearly equal drops.**  If two continuous paths with bounded
vector field stay near up to gauge on a preconnected set of times, their drops of the functional
between two of these times are nearly equal. -/
theorem exists_radius_abs_drop_sub_le {V ε : ℝ} (hV : 0 ≤ V) (hε : 0 < ε) : ∃ r > 0,
    ∀ (S : Set ℝ) (A B : ℝ → Form M) (hA : ∀ t, IsConnection (A t))
      (hB : ∀ t, IsConnection (B t)), IsPreconnected S →
      ContinuousOn (fun t => perturbedChernSimons P π (A t)) S →
      ContinuousOn (fun t => perturbedChernSimons P π (B t)) S →
      (∀ t ∈ S, ∀ a x, ‖vectorField P π (A t) a x‖ ≤ V) →
      (∀ t ∈ S, ∀ a x, ‖vectorField P π (B t) a x‖ ≤ V) →
      (∀ t ∈ S, dist (GaugeSpace.point (e := e) (A t) (hA t)) (GaugeSpace.point (B t) (hB t)) ≤ r) →
      ∀ t ∈ S, ∀ t' ∈ S,
        |(perturbedChernSimons P π (A t) - perturbedChernSimons P π (A t')) -
          (perturbedChernSimons P π (B t) - perturbedChernSimons P π (B t'))| ≤ ε := by
  set η := min (ε / 2) (1 / 4)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  obtain ⟨r, hr, h⟩ := exists_radius_perturbedChernSimons_near P π hV hη
  refine ⟨r, hr, fun S A B hA hB hS hcA hcB hAV hBV hd t ht t' ht' => ?_⟩
  set f := fun s => perturbedChernSimons P π (B s) - perturbedChernSimons P π (A s)
  have hk : ∀ s ∈ S, |f s - round (f s)| ≤ η := fun s hs =>
    have ⟨k, hk⟩ := h _ _ (hA s) (hB s) (hAV s hs) (hBV s hs) (hd s hs)
    (round_le (f s) k).trans hk
  have himg := hS.image f (hcB.sub hcA)
  have key : ∀ s ∈ S, ∀ s' ∈ S, f s ≤ f s' → round (f s) = round (f s') := by
    intro s hs s' hs' hle
    by_contra hne
    have hfl := abs_le.1 (hk s hs)
    have hfl' := abs_le.1 (hk s' hs')
    have hη4 : η ≤ 1 / 4 := min_le_right _ _
    have h1 : (round (f s) : ℝ) + 1 ≤ round (f s') := by
      have : round (f s) < round (f s') := by
        refine lt_of_le_of_ne (Int.cast_le (R := ℝ).1 ?_) hne
        by_contra hlt
        have : round (f s') + 1 ≤ round (f s) := Int.cast_lt.1 (not_le.1 hlt)
        have : (round (f s') : ℝ) + 1 ≤ round (f s) := by exact_mod_cast this
        linarith
      exact_mod_cast this
    obtain ⟨u, hu, hfu⟩ := himg.Icc_subset (mem_image_of_mem f hs) (mem_image_of_mem f hs')
      (show (round (f s) : ℝ) + 1 / 2 ∈ Icc (f s) (f s') from ⟨by linarith, by linarith⟩)
    have hu' := hk u hu
    rw [hfu] at hu'
    obtain hle' | hlt := le_or_gt (round (f u)) (round (f s))
    · have : (round (f u) : ℝ) ≤ round (f s) := by exact_mod_cast hle'
      rw [hfu] at this
      linarith [(abs_le.1 hu').2]
    · have : (round (f s) : ℝ) + 1 ≤ round (f u) := by exact_mod_cast hlt
      rw [hfu] at this
      linarith [(abs_le.1 hu').1]
  have he : round (f t) = round (f t') :=
    (le_total (f t) (f t')).elim (key t ht t' ht') fun hle => (key t' ht' t ht hle).symm
  have h1 := abs_le.1 (hk t ht)
  have h2 := abs_le.1 (hk t' ht')
  rw [he] at h1
  have : η ≤ ε / 2 := min_le_left _ _
  simp only [f] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end FarTopology.InstantonClosed

end
