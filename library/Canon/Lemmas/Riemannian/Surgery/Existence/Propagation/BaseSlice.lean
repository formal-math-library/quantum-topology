/-
The limit of the last slices of a blow-up sequence.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.SliceCompactness
import Canon.Lemmas.Riemannian.Surgery.Existence.ComponentRestriction
import Canon.Lemmas.Riemannian.Surgery.Existence.DerivativesBack
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Extend
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.LimitKappa

/-!
# The limit of the last slices

Let `R` be at most a multiple of `Q` at every bounded distance from the base points at the last
times, and let `|∂R/∂t| ≤ C R²` hold along bounded trajectories where `R` is large, with no new
points. Then `R` stays bounded for a time that depends on the distance, so all derivatives of the
curvature are bounded at bounded distance, and if the balls are not collapsed a subsequence of the
rescaled last slices tends to a complete metric, of non-negative curvature by pinching.

* `Riemannian.Surgery.exists_eventually_scalLEBack`: a short time backwards at bounded distance.
* `Riemannian.Surgery.exists_eventually_derivSq_le_finish`: the bounds on derivatives.
* `Riemannian.Surgery.exists_limitSlice_finish`: the limit.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter MeasureTheory
open TopologicalSpace (Opens)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open KappaSolutions (HasNonnegSectionalCurvature)

universe u

variable {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)}
  {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ} {C Q₀ κ : ℝ}

/-- **A short time backwards.** A bound of `R` at bounded distance gives one for a time of the
scale of the base points that depends on the distance. -/
theorem exists_eventually_scalLEBack (hH : ∀ k, (H k).IsBubblingOff (P k)) (hQ : ∀ k, 0 < Q k)
    (hfin : Tendsto (fun k => Q k * (S k).finish) atTop atTop) (hC : 0 ≤ C)
    (hrate : ∀ A K T : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
      (A / √(Q k)), ∀ u ∈ Ioo ((S k).finish - T / Q k) (S k).finish,
        (H k).ScalLEBack u (fun _ => K * Q k) w →
        (H k).valueBack (fun S' u z => S'.start < u → Q₀ * Q k ≤ Global.scal (S'.metric u) z →
          |Global.lap (S'.metric u) (Global.scal (S'.metric u)) z +
            2 * Global.ricNormSq (S'.metric u) z| ≤ C * Global.scal (S'.metric u) z ^ 2) u w)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hnew : ∀ A K : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
      (A / √(Q k)), ∀ u ∈ Ioc ((S k).finish - η₀ / Q k) (S k).finish,
        (H k).ScalLEBack u (fun _ => K * Q k) w → ¬ (H k).IsNewAt u w)
    (hdist : ∀ A : ℝ, ∃ K : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball
      ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        Global.scal ((S k).metric (S k).finish) w ≤ K * Q k)
    (A : ℝ) :
    ∃ τ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball
      ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        (H k).ScalLEBack ((S k).finish - τ / Q k) (fun _ => M * Q k) w := by
  obtain ⟨K, hK⟩ := hdist A
  obtain ⟨η, hη, K', -, hback⟩ := exists_scalLEBack_extend_finish hH hQ hfin hC hrate hη₀ hnew K
  refine ⟨η, hη, max K' 1, lt_max_of_lt_right one_pos, ?_⟩
  filter_upwards [hK, hback A] with k hk hb w hw
  exact (hb w hw (hk w hw)).mono fun _ _ =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hQ k).le

/-- **Bounds on all derivatives** of the curvature of the rescaled last slices at bounded
distance, from bounds back for a short time. -/
theorem exists_eventually_derivSq_le_finish (hH : ∀ k, (H k).IsBubblingOff (P k))
    (hQ : ∀ k, 0 < Q k) (hfin : Tendsto (fun k => Q k * (S k).finish) atTop atTop)
    (hshort : ∀ A : ℝ, ∃ τ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball
      ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        (H k).ScalLEBack ((S k).finish - τ / Q k) (fun _ => M * Q k) w)
    (A : ℝ) (m : ℕ) :
    ∃ c : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
      Global.derivSq (scaleMetric ((S k).metric (S k).finish) (Q k)) m w ≤ c := by
  obtain ⟨τ, hτ, M, hM, hback⟩ := hshort (max A 0 + 1)
  obtain ⟨c, hc⟩ :=
    History.exists_derivSq_family_le.{u} hτ (zero_lt_one.trans_le (le_max_right M 1))
  refine ⟨c m, ?_⟩
  filter_upwards [hback, hfin.eventually_ge_atTop (τ + 1)] with k hb hf w hw
  have hq := hQ k
  have hsq := Real.sqrt_pos.2 hq
  set r := 1 / √(Q k)
  have hr : 0 < r := by positivity
  have hr2 : r ^ 2 = (Q k)⁻¹ := by rw [div_pow, one_pow, Real.sq_sqrt hq.le, one_div]
  set g := (S k).metric (S k).finish
  let _ : RiemannianBundle (fun y : (S k).space.carrier => TangentSpace (𝓡 3) y) :=
    ⟨g.toRiemannianMetric⟩
  have hball : ∀ z ∈ Riemannian.ball g w r,
      z ∈ Riemannian.ball g (x k) ((max A 0 + 1) / √(Q k)) := fun z hz => by
    refine Manifold.riemannianEDist_triangle.trans_lt ((ENNReal.add_lt_add hw hz).trans_le ?_)
    rw [add_div, ENNReal.ofReal_add (by positivity) hr.le]
    exact add_le_add_left (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_left _ _) hsq.le)) _
  set e := chartAt (Space 3) w
  have he : e ∈ atlas (Space 3) (S k).space.carrier := chart_mem_atlas _ _
  set W := e.target ∩ e.symm ⁻¹' Riemannian.ball g w (r / 4)
  have hwW : e w ∈ W := ⟨e.map_source (mem_chart_source _ w), by
    rw [mem_preimage, e.left_inv (mem_chart_source _ w)]
    exact mem_ball_self _ _ (by positivity)⟩
  have key := hc (hH k) w hr ?_ ?_ (fun z hz => ?_) e.symm W
    (e.isOpen_inter_preimage_symm (isOpen_ball _ _ _))
    ((contMDiffOn_chart_symm (H := Space 3) (x := w)).mono inter_subset_left)
    (fun z hz => ((mdifferentiable_of_mem_atlas (I := 𝓡 3) he).symm.mfderiv_bijective hz.1).1)
    (fun z hz => hz.2) _ (right_mem_Icc.2 (by
      rw [sub_le_self_iff]
      positivity)) (e w) hwW m
  · rw [History.family_eq_of_start_le (S k).start_lt_finish.le,
      show pullback ((S k).metric (S k).finish) e.symm = chartMetric g.inner e from rfl,
      ← Global.derivSq_eq g he (mem_chart_source _ w)] at key
    rw [Global.derivSq_scaleMetric hq, inv_mul_le_iff₀ (by positivity)]
    refine key.trans_eq ?_
    rw [show 4 + 2 * m = 2 * (2 + m) by ring, pow_mul, hr2, inv_pow, inv_inv, mul_comm]
  · rw [hr2, ← div_eq_mul_inv, div_le_iff₀ hq]
    linarith
  · rw [hr2, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hq]
    have h1 : (1 : ℝ) ≤ max M 1 := le_max_right _ _
    have h2 : τ / Q k * Q k = τ := div_mul_cancel₀ τ hq.ne'
    calc (1 : ℝ) ≤ max M 1 * 1 := by rw [mul_one]; exact h1
      _ ≤ max M 1 * ((1 + ((S k).finish - τ / Q k)) * Q k) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      _ = max M 1 * (1 + ((S k).finish - τ / Q k)) * Q k := by ring
  · rw [hr2, ← div_eq_mul_inv, div_inv_eq_mul]
    exact (hb z (hball z hz)).mono fun _ _ =>
      mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le

/-- **The limit of the last slices.** Bounds on `R` and all derivatives of the curvature at bounded
distance and non-collapsing give a subsequence of the rescaled last slices tending to a complete
connected limit of non-negative curvature. -/
theorem exists_limitSlice_finish (hH : ∀ k, (H k).IsBubblingOff (P k)) (hQ : ∀ k, 0 < Q k)
    (hfin : Tendsto (fun k => Q k * (S k).finish) atTop atTop) (hκ : 0 < κ)
    (hdist : ∀ A : ℝ, ∃ K : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball
      ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        Global.scal ((S k).metric (S k).finish) w ≤ K * Q k)
    (hder : ∀ (A : ℝ) (m : ℕ), ∃ c : ℝ, ∀ᶠ k in atTop,
      ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        Global.derivSq (scaleMetric ((S k).metric (S k).finish) (Q k)) m w ≤ c)
    (hnc : ∀ a : ℝ, 0 < a → ∀ᶠ k in atTop, ∀ z ∈ Riemannian.ball ((S k).metric (S k).finish)
      (x k) (a / √(Q k)), ∀ r, 0 < r → r * √(Q k) ≤ a →
        (S k).IsNoncollapsedAt κ (S k).finish z r) :
    ∃ (φ : ℕ → ℕ) (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (Space 3) X)
      (_ : IsManifold (𝓡 3) ∞ X)
      (h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun y : X => TangentSpace (𝓡 3) y))
      (p : X) (F : ∀ i, X → (S (φ i)).space.carrier),
      StrictMono φ ∧ ProperSpace X ∧ ConnectedSpace X ∧ IsComplete h ∧
      HasNonnegSectionalCurvature h ∧
      IsPointedLimit atTop (fun i => scaleMetric ((S (φ i)).metric (S (φ i)).finish) (Q (φ i)))
        (fun i => x (φ i)) h p F := by
  choose U gU hxU hUc hUconn hUinj hUiso using fun k =>
    exists_comap_connectedComponent (scaleMetric ((S k).metric (S k).finish) (Q k)) (x k)
  have hiso : ∀ k (z : U k) v w, (scaleMetric ((S k).metric (S k).finish) (Q k)).inner z
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U k → (S k).space.carrier) z v)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U k → (S k).space.carrier) z w) =
      (gU k).inner z v w := fun k z v w => (hUiso k z v w).symm
  have : ∀ k, PreconnectedSpace (U k) := fun k => (hUconn k).toPreconnectedSpace
  choose m hm hd using fun k => exists_metricSpace (gU k)
  let _ : ∀ k, MetricSpace (U k) := fun k => (m k).replaceTopology (hm k).symm
  let _ : ∀ k, MeasurableSpace (U k) := fun k => borel _
  have : ∀ k, BorelSpace (U k) := fun k => ⟨rfl⟩
  set x' : ∀ k, U k := fun k => ⟨x k, hxU k⟩
  have hmem : ∀ k (a : ℝ) (y : U k), y ∈ Riemannian.ball (gU k) (x' k) a →
      (y : (S k).space.carrier) ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
        (a / √(Q k)) := fun k a y hy => by
    rw [← ball_scaleMetric_eq _ (hQ k)]
    exact image_ball_subset_of_isometric (hiso k) (x' k) a ⟨y, hy, rfl⟩
  have hderU : ∀ k (y : U k) (j : ℕ), Global.derivSq (gU k) j y =
      Global.derivSq (scaleMetric ((S k).metric (S k).finish) (Q k)) j y := fun k y j => by
    have : Nonempty (U k) := ⟨y⟩
    exact Geometrisation.derivSq_comp_eq
      (Φ := (U k).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
        (Subtype.val : U k → (S k).space.carrier))
      (contMDiff_subtype_val (n := ∞)).contMDiffOn (fun z _ v w => hiso k z v w) (mem_univ _) j
  obtain ⟨φ, X, iM, iC, iI, h, p, F, hφ, hprop, hconn, hc, -, hlim⟩ :=
    exists_limitSlice (M := fun k => U k) (g := gU) (x := x') (fun k y z => (hd k y z).symm)
      (fun _ => Eventually.of_forall fun k => ⟨univ, isCompact_univ, subset_univ _⟩)
      (fun a j => by
        obtain ⟨c, hc⟩ := hder a j
        exact ⟨c, hc.mono fun k hk y hy => (hderU k y j).trans_le (hk y (hmem k a y hy))⟩)
      (fun a => by
        obtain ⟨c, hc⟩ := hder ((a : ℝ) + 1) 0
        refine ⟨(√c + 1)⁻¹, by positivity, fun s hs =>
          ⟨κ * s ^ 3, mul_pos hκ (pow_pos hs.1 3), ?_⟩⟩
        filter_upwards [hc, hnc ((a : ℝ) + 1) (by positivity)] with k hck hnck z hz
        have hq := Real.sqrt_pos.2 (hQ k)
        have hs1 : s ≤ 1 := hs.2.trans (inv_le_one_of_one_le₀ (by linarith [Real.sqrt_nonneg c]))
        let _ : MeasurableSpace (S k).space.carrier := borel _
        have : BorelSpace (S k).space.carrier := ⟨rfl⟩
        have : SecondCountableTopology (S k).space.carrier :=
          ChartedSpace.secondCountable_of_sigmaCompact (Space 3) _
        rw [volumeMeasure_ball_eq_of_isometric (hiso k) z (isCompact_iff_compactSpace.2 (hUc k))
          subset_rfl fun y hy => ?_]
        · refine (hnck z (ball_subset_ball (div_le_div_of_nonneg_right (by linarith) hq.le)
            (hmem k a z hz)) (s / √(Q k)) (div_pos hs.1 hq)
            (by rw [div_mul_cancel₀ s hq.ne']; linarith [Nat.cast_nonneg (α := ℝ) a])).scaleMetric
            (hQ k) fun w hw => ?_
          rw [ball_scaleMetric_eq _ (hQ k)] at hw
          have hw' : w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
              (((a : ℝ) + 1) / √(Q k)) := by
            let _ : RiemannianBundle (fun y : (S k).space.carrier => TangentSpace (𝓡 3) y) :=
              ⟨((S k).metric (S k).finish).toRiemannianMetric⟩
            refine Manifold.riemannianEDist_triangle.trans_lt
              ((ENNReal.add_lt_add (hmem k a z hz) hw).trans_le ?_)
            rw [← ENNReal.ofReal_add (by positivity) (by linarith [div_pos hs.1 hq]), ← add_div]
            exact ENNReal.ofReal_le_ofReal
              (div_le_div_of_nonneg_right (by linarith) hq.le)
          rw [Global.curvatureNorm_eq_sqrt_derivSq_zero]
          refine (Real.sqrt_le_sqrt (hck w hw')).trans ?_
          have h1 : s * (√c + 1) ≤ 1 := by
            have := hs.2
            rwa [← one_div, le_div_iff₀ (by positivity)] at this
          rw [← one_div, le_div_iff₀ (pow_pos hs.1 2)]
          nlinarith [mul_nonneg hs.1.le (Real.sqrt_nonneg c),
            mul_le_mul_of_nonneg_left hs1 (mul_nonneg hs.1.le (Real.sqrt_nonneg c))]
        · -- balls of the manifold stay in the component
          have h1 := (isPreconnected_ball _ (z : (S k).space.carrier) s).subset_connectedComponent
            (mem_ball_self _ _ hs.1) hy
          exact isPreconnected_connectedComponent.subset_isClopen
            ⟨(isCompact_iff_compactSpace.2 (hUc k)).isClosed, (U k).isOpen⟩
            ⟨z, mem_connectedComponent, z.2⟩ h1)
  have hpl : IsPointedLimit atTop
      (fun i => scaleMetric ((S (φ i)).metric (S (φ i)).finish) (Q (φ i)))
      (fun i => x (φ i)) h p (fun i y => (F i y : (S (φ i)).space.carrier)) :=
    hlim.comp_isOpenEmbedding
      (fun i => scaleMetric ((S (φ i)).metric (S (φ i)).finish) (Q (φ i)))
      (fun i (y : U (φ i)) => (y : (S (φ i)).space.carrier)) (Eventually.of_forall fun i =>
        ⟨(U (φ i)).isOpen.isOpenEmbedding_subtypeVal, contMDiff_subtype_val, hiso (φ i)⟩)
  refine ⟨φ, X, iM, iC, iI, h, p, fun i y => (F i y : (S (φ i)).space.carrier), hφ, hprop, hconn,
    hc, ?_, hpl⟩
  -- pinching gives non-negative curvature
  refine hasNonnegSectionalCurvature_of_tendstoNear
    (P := fun a : X => (chartAt (Space 3) a).symm)
    (G := fun i a => pullback (scaleMetric ((S (φ i)).metric (S (φ i)).finish) (Q (φ i)))
      (fun w => (F i ((chartAt (Space 3) a).symm w) : (S (φ i)).space.carrier)))
    (l := atTop) (Q := fun i => Q (φ i)) (τ := fun i => (S (φ i)).finish)
    (fun a => by simpa only [OpenPartialHomeomorph.symm_symm] using chart_mem_atlas (Space 3) a)
    (iUnion_eq_univ_iff.2 fun y => ⟨y, mem_chart_source _ y⟩) (fun a z hz => ?_)
    (Eventually.of_forall fun i => hQ _) ?_ (fun a z hz => ?_)
  · rw [OpenPartialHomeomorph.symm_symm]
    exact
      hpl.tendstoNear_pullback (φ := (chartAt (Space 3) a).symm) (chartAt (Space 3) a).open_target
        (contMDiffOn_chart_symm (H := Space 3) (x := a)) hz
  · refine tendsto_atTop_mono' atTop (Eventually.of_forall fun i => ?_)
      (hfin.comp hφ.tendsto_atTop)
    simp only [Function.comp_apply]
    nlinarith [hQ (φ i)]
  · set c := chartAt (Space 3) a
    have hw : IsCompact ({c.symm z} : Set X) := isCompact_singleton
    obtain ⟨O, hO, hwO, hOc, hev⟩ := hpl.eventually_exists_openPartialHomeomorph hw
    obtain ⟨R, hR⟩ := hpl.exists_image_subset_ball hc hw
    obtain ⟨K, hK⟩ := hdist R
    refine ⟨K, ?_⟩
    filter_upwards [hev, hpl.eventually_bijective_mfderiv hOc, hR,
      hφ.tendsto_atTop.eventually hK] with i ⟨Ψ, hΨs, hΨF, hΨ⟩ hbij hRi hKi
    have hQ0 := hQ (φ i)
    set g := (S (φ i)).metric (S (φ i)).finish
    set φc : Space 3 → (S (φ i)).space.carrier :=
      fun w => (F i (c.symm w) : (S (φ i)).space.carrier)
    set V := c.target ∩ c.symm ⁻¹' O
    have hV : IsOpen V := c.isOpen_inter_preimage_symm hO
    have hzV : z ∈ V := ⟨hz, hwO rfl⟩
    have hFsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞
        (fun y => (F i y : (S (φ i)).space.carrier)) O := by
      rw [← hΨF, ← hΨs]; exact hΨ
    have hcs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c.symm V :=
      (contMDiffOn_chart_symm (H := Space 3) (x := a)).mono inter_subset_left
    have hφc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φc V := hFsm.comp hcs fun y hy => hy.2
    have hinj : ∀ y ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φc y) := fun y hy => by
      rw [show φc = (fun y => (F i y : (S (φ i)).space.carrier)) ∘ c.symm from rfl,
        mfderiv_comp y ((hFsm.contMDiffAt (hO.mem_nhds hy.2)).mdifferentiableAt (by simp))
          ((hcs.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp))]
      exact (hbij _ (subset_closure hy.2)).1.comp
        ((mdifferentiable_of_mem_atlas (I := 𝓡 3) (chart_mem_atlas _ a)).symm.mfderiv_bijective
          hy.1).1
    have ht0 : 0 ≤ (S (φ i)).finish :=
      (hH _).isValid.start_nonneg.trans (S (φ i)).start_lt_finish.le
    refine ⟨pullback g φc, V, (S (φ i)).finish,
      isMetricOn_pullback_of_injective_mfderiv _ hV hφc hinj, hzV, ⟨ht0, le_rfl⟩,
      ((hH _).isValid.pinched _
        (right_mem_Icc.2 (S (φ i)).start_lt_finish.le)).isPinchedIn_pullback ht0 hV hφc hinj hzV,
      ?_, Eventually.of_forall fun y => ?_⟩
    · rw [scal_pullback_of_contMDiffOn _ hV hφc hinj hzV]
      refine hKi _ ?_
      rw [← ball_scaleMetric_eq _ hQ0]
      exact hRi ⟨_, rfl, rfl⟩
    · ext u v
      show (scaleMetric g (Q (φ i))).inner (φc y) (mfderiv (𝓡 3) (𝓡 3) φc y u)
          (mfderiv (𝓡 3) (𝓡 3) φc y v) =
        Q (φ i) * g.inner (φc y) (mfderiv (𝓡 3) (𝓡 3) φc y u) (mfderiv (𝓡 3) (𝓡 3) φc y v)
      rw [scaleMetric_inner hQ0]

end Riemannian.Surgery

end
