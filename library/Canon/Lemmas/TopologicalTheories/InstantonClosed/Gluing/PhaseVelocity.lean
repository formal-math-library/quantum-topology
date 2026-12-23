/-
The field of the phase of glued solutions: the vector field at the points of a half-line.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedPhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalStable
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.WeakCrossing
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TrajectoryQuantum

/-!
# The velocity of a half-line on the moving window

Let the points of a half-line be the transforms to the temporal gauge of paths `B T` whose time
components are small in the weighted supremum and which on the windows about `κ T` are near a
trajectory in value and first derivatives.  The vector field at the points is then a field `V T` as
`neckPhase` wants: continuous, bounded on the windows, continuous in the length and there near the
velocity of the trajectory.  A trajectory with two ends has, on a window, a velocity of positive
weighted square.

* `FarTopology.InstantonClosed.exists_norm_vectorField_sub_le_of_bound`: the vector field is
  Lipschitz on bounded connections.
* `FarTopology.InstantonClosed.continuous_vectorField_path`: it is continuous along smooth paths.
* `FarTopology.InstantonClosed.eventually_norm_vectorField_transform_sub_le`: the vector field at
  the transforms on the windows.
* `FarTopology.InstantonClosed.exists_phaseField`: the field.
* `FarTopology.InstantonClosed.exists_window_pos`: a window.
* `FarTopology.InstantonClosed.exists_window_pos_pair`: one window for two trajectories.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e f : OrientedFrame o} (P : PerturbationFamily f)
  (π : P.Element)

omit [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A continuous function of time and point is continuous in time uniformly in the point. -/
theorem eventually_norm_slice_sub_le {W : Type*} [NormedAddCommGroup W] {g : ℝ × M → W}
    (hg : Continuous g) (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ x, ‖g (t, x) - g (t₀, x)‖ ≤ ε := by
  filter_upwards [Metric.tendsto_nhds.1
    ((ContinuousMap.curry ⟨g, hg⟩).continuous.tendsto t₀) ε hε] with t ht x
  rw [dist_eq_norm] at ht
  exact (ContinuousMap.norm_coe_le_norm
    (ContinuousMap.curry ⟨g, hg⟩ t - ContinuousMap.curry ⟨g, hg⟩ t₀) x).trans ht.le

/-- **The vector field is Lipschitz on bounded connections** for the supremum with one
derivative. -/
theorem exists_norm_vectorField_sub_le_of_bound (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (A B : Form M) (ε : ℝ), IsConnection A → IsConnection B → 0 < ε →
      (∀ a x, ‖A a x - B a x‖ ≤ ε) →
      (∀ c a x, ‖f.deriv c (A a) x - f.deriv c (B a) x‖ ≤ ε) →
      (∀ a x, ‖A a x‖ ≤ R) → (∀ a x, ‖B a x‖ ≤ R) →
        ∀ a x, ‖vectorField P π A a x - vectorField P π B a x‖ ≤ K * ε := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradient_add_sub_le P π
  choose C hC using fun a b k => isCompact_univ.exists_bound_of_continuousOn
    (Manifold.contMDiff_structureFunction f.isFrame a b k).continuous.continuousOn
  set C' := ∑ a, ∑ b, ∑ k, |C a b k|
  have hCk : ∀ a b k x, ‖Manifold.structureFunction f.isFrame a b k x‖ ≤ C' := fun a b k x =>
    (hC a b k x (mem_univ x)).trans ((le_abs_self _).trans
      (((Finset.single_le_sum (f := fun k => |C a b k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun b => ∑ k, |C a b k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b))).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ∑ k, |C a b k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ a))))
  refine ⟨2 + 3 * C' + 4 * |R| + K, by positivity, fun A B ε hA hB hε h0 h1 hA' hB' a x => ?_⟩
  have hAB : IsConnection (A - B) := fun i =>
    ⟨(hA i).1.sub (hB i).1, fun y => by simp [(hA i).2 y, (hB i).2 y]⟩
  have hgr := hK B (A - B) ε hB hAB hε (fun a x => h0 a x) a x
  rw [add_sub_cancel] at hgr
  have hmul : ∀ i j, ‖A i x * A j x - B i x * B j x‖ ≤ 2 * |R| * ε := fun i j => by
    rw [show A i x * A j x - B i x * B j x =
      (A i x - B i x) * A j x + B i x * (A j x - B j x) by rw [sub_mul, mul_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    nlinarith [mul_le_mul (h0 i x) ((hA' j x).trans (le_abs_self R)) (norm_nonneg _) hε.le,
      mul_le_mul ((hB' i x).trans (le_abs_self R)) (h0 j x) (norm_nonneg _) (abs_nonneg R)]
  have hsum : ‖∑ k, Manifold.structureFunction f.isFrame (a + 1) (a + 2) k x • A k x -
      ∑ k, Manifold.structureFunction f.isFrame (a + 1) (a + 2) k x • B k x‖ ≤ 3 * C' * ε := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n := fun _ => C' * ε) fun k _ => ?_).trans_eq
      (by simp; ring)
    rw [← smul_sub, norm_smul]
    exact mul_le_mul (hCk _ _ k x) (h0 k x) (norm_nonneg _) ((norm_nonneg _).trans (hCk 0 0 0 x))
  simp only [vectorField, Pi.add_apply, starCurvature, Ring.lie_def]
  calc _ = ‖(f.deriv (a + 1) (A (a + 2)) x - f.deriv (a + 1) (B (a + 2)) x) -
        (f.deriv (a + 2) (A (a + 1)) x - f.deriv (a + 2) (B (a + 1)) x) -
        (∑ k, Manifold.structureFunction f.isFrame (a + 1) (a + 2) k x • A k x -
          ∑ k, Manifold.structureFunction f.isFrame (a + 1) (a + 2) k x • B k x) +
        ((A (a + 1) x * A (a + 2) x - B (a + 1) x * B (a + 2) x) -
          (A (a + 2) x * A (a + 1) x - B (a + 2) x * B (a + 1) x)) +
        (P.gradient π A a x - P.gradient π B a x)‖ := by congr 1; abel
    _ ≤ (ε + ε + 3 * C' * ε) + (2 * |R| * ε + 2 * |R| * ε) + K * ε :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (h1 _ _ x) (h1 _ _ x))) hsum))
          ((norm_sub_le _ _).trans (add_le_add (hmul _ _) (hmul _ _))))) hgr)
    _ = _ := by ring

/-- **The vector field is continuous along a smooth path of connections.** -/
theorem continuous_vectorField_path {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (a : Fin 3) :
    Continuous fun p : ℝ × M => vectorField P π (A p.1) a p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t₀, x₀⟩ => ?_
  choose S hS using fun a => isCompact_univ.exists_bound_of_continuousOn
    ((hA' t₀) a).1.continuous.continuousOn
  set R := ∑ a, |S a| + 1
  have hR : ∀ a x, ‖A t₀ a x‖ ≤ R - 1 := fun a x => by
    simpa [R] using (hS a x (mem_univ x)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (S i)) (Finset.mem_univ a)))
  obtain ⟨K, hK0, hK⟩ := exists_norm_vectorField_sub_le_of_bound P π R
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  set η := min 1 (ε / (3 * (K + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hηε : K * η ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) three_pos]
    nlinarith
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ b x, ‖A t b x - A t₀ b x‖ ≤ η := eventually_all.2 fun b =>
    eventually_norm_slice_sub_le (g := fun p => A p.1 b p.2) (hA b).continuous t₀ hη
  have h2 : ∀ᶠ t in 𝓝 t₀, ∀ c b x, ‖f.deriv c (A t b) x - f.deriv c (A t₀ b) x‖ ≤ η :=
    eventually_all.2 fun c => eventually_all.2 fun b =>
      eventually_norm_slice_sub_le (g := fun p => f.deriv c (A p.1 b) p.2)
        (contMDiff_deriv_family f (hA b) c).continuous t₀ hη
  have h3 := Metric.continuous_iff'.1
    ((isConnection_vectorField (P := P) (π := π) (hA' t₀)) a).1.continuous x₀ (ε / 3)
      (by positivity)
  rw [nhds_prod_eq]
  filter_upwards [(h1.and h2).prod_mk h3] with ⟨t, x⟩ ⟨⟨ht, ht'⟩, hx⟩
  dsimp only at ht ht' hx ⊢
  rw [dist_eq_norm] at hx ⊢
  have hη1 : η ≤ 1 := min_le_left _ _
  have hAt : ∀ b y, ‖A t b y‖ ≤ R := fun b y => by
    linarith [norm_le_norm_add_norm_sub' (A t b y) (A t₀ b y), ht b y, hR b y]
  have e1 := hK (A t) (A t₀) η (hA' t) (hA' t₀) hη ht ht' hAt
    (fun b y => (hR b y).trans (sub_le_self R zero_le_one)) a x
  calc ‖vectorField P π (A t) a x - vectorField P π (A t₀) a x₀‖
      ≤ ‖vectorField P π (A t) a x - vectorField P π (A t₀) a x‖ +
          ‖vectorField P π (A t₀) a x - vectorField P π (A t₀) a x₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith

variable {δ κ R T₀ : ℝ} {B : ℝ → ℝ → Form M} {γ u : ℝ → ℝ → M → ℍ[ℝ]} {r : ℝ → ℝ}
  {A : ℝ → Form M}

/-- **The vector field at the transforms on the windows** is near the velocity of the trajectory:
the time components are at most `r T` in the weighted supremum and the paths on the windows near
the trajectory `A`. -/
theorem eventually_norm_vectorField_transform_sub_le (hδ : 0 < δ)
    (hu : ∀ T, T₀ ≤ T → IsSmoothFamily (γ T) ∧ (∀ t x, (γ T t x).re = 0) ∧
      IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun s => u T s x) (-γ T t x * u T t x) t) ∧
      (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
      ∀ a x, Tendsto (fun t => e.deriv a (u T t) x) atBot (𝓝 0))
    (hγ : ∀ᶠ T in atTop, ∀ t x, ‖γ T t x‖ ≤ r T * Real.exp (-δ * |t|) ∧
      ∀ a, ‖e.deriv a (γ T t) x‖ ≤ r T * Real.exp (-δ * |t|))
    (hr : Tendsto r atTop (𝓝 0))
    (hB : ∀ T, T₀ ≤ T → ∀ t, IsConnection (B T t))
    (hA : IsSmoothPath A) (hA' : ∀ s, IsConnection (A s))
    (hBA : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ a x,
      ‖B T (κ * T + s) a x - A s a x‖ ≤ ε ∧
      ∀ c, ‖f.deriv c (B T (κ * T + s) a) x - f.deriv c (A s a) x‖ ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ a x,
      ‖vectorField P π (gaugeTransform f (u T (κ * T + s)) (B T (κ * T + s))) a x -
        vectorField P π (A s) a x‖ ≤ ε := by
  -- bounds on the window
  choose S hS using fun a => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hA a).continuous.continuousOn
  choose S' hS' using fun a => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (continuous_vectorField_path P π hA hA' a).continuousOn
  set R₀ := ∑ a, |S a| + 1
  set K₀ := ∑ a, |S' a|
  have hR₀ : ∀ s ∈ Icc (-R) R, ∀ a x, ‖A s a x‖ ≤ R₀ - 1 := fun s hs a x => by
    simpa [R₀] using (hS a (s, x) ⟨hs, mem_univ x⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (S i)) (Finset.mem_univ a)))
  have hK₀ : ∀ s ∈ Icc (-R) R, ∀ a x, ‖vectorField P π (A s) a x‖ ≤ K₀ := fun s hs a x =>
    (hS' a (s, x) ⟨hs, mem_univ x⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (S' i)) (Finset.mem_univ a)))
  obtain ⟨L, hL0, hL⟩ := exists_norm_vectorField_sub_le_of_bound P π R₀
  set η := min 1 (ε / (2 * (L + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hηL : L * η ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hL0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h0 : Tendsto (fun T => 8 * (r T / δ) * K₀) atTop (𝓝 0) := by
    simpa using ((hr.div_const δ).const_mul 8).mul_const K₀
  filter_upwards [eventually_ge_atTop T₀, hBA η hη, hγ,
    h0.eventually (eventually_le_nhds (half_pos hε))] with T hT hb hg hsmall s hs a x
  obtain ⟨hγs, hre, hus, hgg, hud, h1, hd⟩ := hu T hT
  have hu1 := (norm_temporalGauge_le hδ hγs hus hre hgg hud a x (h1 x) (hd a x)
    (fun t => (hg t x).1) (fun t => (hg t x).2 a) (κ * T + s)).1
  have hXv := (hL (B T (κ * T + s)) (A s) η (hB T hT _) (hA' s) hη
    (fun b y => (hb s hs b y).1) (fun c b y => (hb s hs b y).2 c)
    (fun b y => by linarith [norm_le_norm_add_norm_sub' (B T (κ * T + s) b y) (A s b y),
      (hb s hs b y).1, hR₀ s hs b y, min_le_left 1 (ε / (2 * (L + 1)))])
    (fun b y => by linarith [hR₀ s hs b y]) a x).trans hηL
  have hn : ‖u T (κ * T + s) x‖ = 1 := (hgg _).2 x
  rw [vectorField_gaugeTransform_apply P π (hB T hT _) (hgg _) a x]
  set p := u T (κ * T + s) x
  set w := vectorField P π (A s) a x
  rw [show star p * vectorField P π (B T (κ * T + s)) a x * p - w =
    star p * (vectorField P π (B T (κ * T + s)) a x - w) * p +
      (star (p - 1) * w * p + w * (p - 1)) by
    simp only [star_sub, star_one]; noncomm_ring]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  simp only [norm_mul, norm_star, hn, one_mul, mul_one]
  have h4 : 0 ≤ r T / δ := by linarith [norm_nonneg (p - 1)]
  nlinarith [mul_le_mul hu1 (hK₀ s hs a x) (norm_nonneg _) (by linarith)]

/-- **The field of the phase**: the vector field at the points of a half-line.  The time
components are at most `r T` in the weighted supremum and the paths on the windows near the
trajectory `A`. -/
theorem exists_phaseField (hδ : 0 < δ)
    (hu : ∀ T, T₀ ≤ T → IsSmoothFamily (γ T) ∧ (∀ t x, (γ T t x).re = 0) ∧
      IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun s => u T s x) (-γ T t x * u T t x) t) ∧
      (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
      ∀ a x, Tendsto (fun t => e.deriv a (u T t) x) atBot (𝓝 0))
    (hγ : ∀ᶠ T in atTop, ∀ t x, ‖γ T t x‖ ≤ r T * Real.exp (-δ * |t|) ∧
      ∀ a, ‖e.deriv a (γ T t) x‖ ≤ r T * Real.exp (-δ * |t|))
    (hr : Tendsto r atTop (𝓝 0))
    (hγc : ∀ T ∈ Ici T₀, ∀ ε > 0, ∀ᶠ T' in 𝓝[Ici T₀] T, ∀ t x,
      ‖γ T' t x - γ T t x‖ ≤ ε * Real.exp (-δ * |t|) ∧
      ∀ a, ‖e.deriv a (γ T' t) x - e.deriv a (γ T t) x‖ ≤ ε * Real.exp (-δ * |t|))
    (hB : ∀ T, T₀ ≤ T → IsSmoothPath (B T) ∧ ∀ t, IsConnection (B T t))
    (hBc : ∀ T ∈ Ici T₀, ∀ t, ∀ ε > 0, ∀ᶠ T' in 𝓝[Ici T₀] T, ∀ a x,
      ‖B T' t a x - B T t a x‖ ≤ ε ∧
      ∀ c, ‖f.deriv c (B T' t a) x - f.deriv c (B T t a) x‖ ≤ ε)
    (hA : IsSmoothPath A) (hA' : ∀ s, IsConnection (A s))
    (hBA : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ a x,
      ‖B T (κ * T + s) a x - A s a x‖ ≤ ε ∧
      ∀ c, ‖f.deriv c (B T (κ * T + s) a) x - f.deriv c (A s a) x‖ ≤ ε) :
    ∃ (V : ℝ → ℝ → Form M) (T₁ K : ℝ), T₀ ≤ T₁ ∧ 0 ≤ K ∧
      (∀ T a, Continuous fun p : ℝ × M => V T p.1 a p.2) ∧
      (∀ T s, |s| ≤ R → ∀ a x, ‖V T (κ * T + s) a x‖ ≤ K) ∧
      (∀ t a x, ContinuousOn (fun T => V T t a x) (Ici T₁)) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ a x,
        ‖V T (κ * T + s) a x - vectorField P π (A s) a x‖ ≤ ε) ∧
      ∀ T, T₁ ≤ T → ∀ t, V T t = vectorField P π (gaugeTransform f (u T t) (B T t)) := by
  classical
  -- a bound on the window
  choose S' hS' using fun a => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (continuous_vectorField_path P π hA hA' a).continuousOn
  set K₀ := ∑ a, |S' a|
  have hK₀ : ∀ s ∈ Icc (-R) R, ∀ a x, ‖vectorField P π (A s) a x‖ ≤ K₀ := fun s hs a x =>
    (hS' a (s, x) ⟨hs, mem_univ x⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (S' i)) (Finset.mem_univ a)))
  -- the field at the points
  set X : ℝ → ℝ → Form M := fun T t a x => star (u T t x) * vectorField P π (B T t) a x * u T t x
  have hXeq : ∀ T, T₀ ≤ T → ∀ t,
      vectorField P π (gaugeTransform f (u T t) (B T t)) = X T t := fun T hT t =>
    funext fun a => funext fun x =>
      vectorField_gaugeTransform_apply P π ((hB T hT).2 t) ((hu T hT).2.2.2.1 t) a x
  have hnear : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ a x,
      ‖X T (κ * T + s) a x - vectorField P π (A s) a x‖ ≤ ε := fun ε hε => by
    filter_upwards [eventually_ge_atTop T₀, eventually_norm_vectorField_transform_sub_le P π hδ hu
      hγ hr (fun T hT => (hB T hT).2) hA hA' hBA hε] with T hT h s hs
    rw [← hXeq T hT]
    exact h s hs
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((eventually_ge_atTop T₀).and ((hnear 1 one_pos).and hγ))
  set V : ℝ → ℝ → Form M := fun T => if T₁ ≤ T then X T else fun _ => 0
  have hV : ∀ {T}, T₁ ≤ T → V T = X T := fun hT => if_pos hT
  refine ⟨V, T₁, K₀ + 1, (hT₁ T₁ le_rfl).1, by positivity, fun T a => ?_, fun T s hs a x => ?_,
    fun t a x T hT => ?_, fun ε hε => ?_, fun T hT t => ?_⟩
  · by_cases hT : T₁ ≤ T
    · obtain ⟨h₀, -⟩ := hT₁ T hT
      simp only [hV hT, X]
      have huc : Continuous fun p : ℝ × M => u T p.1 p.2 := (hu T h₀).2.2.1.continuous
      exact ((continuous_star.comp huc).mul
        (continuous_vectorField_path P π (hB T h₀).1 (hB T h₀).2 a)).mul huc
    · simp only [V, if_neg hT, Pi.zero_apply]
      exact continuous_const
  · by_cases hT : T₁ ≤ T
    · obtain ⟨-, h, -⟩ := hT₁ T hT
      rw [hV hT]
      linarith [norm_le_norm_add_norm_sub' (X T (κ * T + s) a x) (vectorField P π (A s) a x),
        h s (abs_le.1 hs) a x, hK₀ s (abs_le.1 hs) a x]
    · simp only [V, if_neg hT, Pi.zero_apply, norm_zero]
      positivity
  · obtain ⟨h₀, -, hgT⟩ := hT₁ T hT
    have hsub : Ici T₁ ⊆ Ici T₀ := fun T' hT' => (hT₁ T' hT').1
    obtain ⟨hγs, hre, hus, hgg, hud, h1, hd⟩ := hu T h₀
    have hr0 : 0 ≤ r T :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hgT 0 x).1) (Real.exp_pos _)
    have huc : Tendsto (fun T' => u T' t x) (𝓝[Ici T₁] T) (𝓝 (u T t x)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [nhdsWithin_mono T hsub (hγc T h₀ (ε * δ / 8) (by positivity)),
        self_mem_nhdsWithin] with T' hc hT'
      obtain ⟨hγs', hre', hus', hgg', hud', h1', hd'⟩ := hu T' (hsub hT')
      have h := (norm_temporalGauge_sub_le hδ hr0 hγs' hγs hus' hus hre' hre hgg' hgg hud' hud a x
        (h1' x) (h1 x) (hd' a x) (hd a x) (fun s => (hgT s x).2 a) (fun s => (hc s x).1)
        (fun s => (hc s x).2 a) t).1
      rw [dist_eq_norm]
      refine lt_of_le_of_lt h ?_
      rw [mul_div_assoc', div_lt_iff₀ hδ]
      nlinarith
    have hXc : Tendsto (fun T' => vectorField P π (B T' t) a x) (𝓝[Ici T₁] T)
        (𝓝 (vectorField P π (B T t) a x)) := by
      choose S₁ hS₁ using fun b => isCompact_univ.exists_bound_of_continuousOn
        (((hB T h₀).2 t) b).1.continuous.continuousOn
      obtain ⟨L₁, hL₁0, hL₁⟩ := exists_norm_vectorField_sub_le_of_bound P π (∑ b, |S₁ b| + 1)
      have hb1 : ∀ b y, ‖B T t b y‖ ≤ ∑ b, |S₁ b| := fun b y =>
        (hS₁ b y (mem_univ y)).trans ((le_abs_self _).trans
          (Finset.single_le_sum (fun i _ => abs_nonneg (S₁ i)) (Finset.mem_univ b)))
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      set η := min 1 (ε / (2 * (L₁ + 1)))
      have hη : 0 < η := lt_min one_pos (by positivity)
      filter_upwards [nhdsWithin_mono T hsub (hBc T h₀ t η hη), self_mem_nhdsWithin] with T' hc hT'
      rw [dist_eq_norm]
      refine ((hL₁ _ _ η ((hB T' (hsub hT')).2 t) ((hB T h₀).2 t) hη (fun b y => (hc b y).1)
        (fun c b y => (hc b y).2 c) (fun b y => ?_) (fun b y => by linarith [hb1 b y]) a x).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hL₁0)).trans_lt ?_
      · linarith [norm_le_norm_add_norm_sub' (B T' t b y) (B T t b y), hb1 b y, (hc b y).1,
          min_le_left 1 (ε / (2 * (L₁ + 1)))]
      · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
    show Tendsto (fun T' => V T' t a x) (𝓝[Ici T₁] T) (𝓝 (V T t a x))
    rw [hV hT]
    exact ((((continuous_star.tendsto _).comp huc).mul hXc).mul huc).congr'
      (eventually_of_mem self_mem_nhdsWithin fun T' hT' => by
        simp only [Function.comp_apply, hV hT', X])
  · filter_upwards [hnear ε hε, eventually_ge_atTop T₁] with T h hT s hs a x
    rw [hV hT]
    exact h s hs a x
  · rw [hV hT, hXeq T (hT₁ T hT).1 t]

/-- **A window on which a trajectory with two ends moves.** -/
theorem exists_window_pos [T2Space M] {α β : Form M} (hA : IsFlowLine P π α β A) (hne : α ≠ β) :
    ∃ (ρ : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ ρ ∧ (∀ s, 0 ≤ ρ s) ∧ (∀ s, R < |s| → ρ s = 0) ∧
      0 < ∫ s, ρ s * l2Inner f (vectorField P π (A s)) (vectorField P π (A s)) := by
  obtain ⟨s₀, hs₀⟩ : ∃ s, vectorField P π (A s) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hne (funext fun a => funext fun x => ?_)
    obtain ⟨hbot, htop⟩ := tendsto_ends_of_isFlowLine hA a x
    have hd : ∀ t, HasDerivAt (fun s => A s a x) 0 t := fun t => by
      have h := hasDerivAt_formVelocity (isSmoothPath_of_isFlowLine hA) t a x
      rwa [formVelocity_of_isFlowLine hA, hcon t] at h
    have hconst : ∀ t, A t a x = A 0 a x := fun t =>
      is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simp only [hconst] at hbot htop
    rw [← tendsto_nhds_unique tendsto_const_nhds hbot,
      tendsto_nhds_unique tendsto_const_nhds htop]
  let b : ContDiffBump s₀ := ⟨1, 2, one_pos, by norm_num⟩
  set g := fun s => b s * l2Inner f (vectorField P π (A s)) (vectorField P π (A s))
  have hv := fun a => continuous_vectorField_path P π (isSmoothPath_of_isFlowLine hA) hA.1 a
  refine ⟨b, |s₀| + 2, b.contDiff, fun s => b.nonneg, fun s hs => b.zero_of_le_dist ?_, ?_⟩
  · show (2 : ℝ) ≤ dist s s₀
    rw [Real.dist_eq]
    linarith [abs_sub_abs_le_abs_sub s s₀]
  · refine (b.continuous.mul (continuous_l2Inner_family hv hv)
      ).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := s₀) b.hasCompactSupport.mul_right
      (fun s => mul_nonneg b.nonneg (l2Inner_self_nonneg _)) (mul_ne_zero ?_ ?_)
    · rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
      exact one_ne_zero
    · exact fun h => hs₀ (eq_zero_of_l2Inner_self_eq_zero (b := vectorField P π (A s₀))
        (fun a => ((isConnection_vectorField (P := P) (π := π) (hA.1 s₀)) a).1.continuous) h)

/-- **One window on which two trajectories move.** -/
theorem exists_window_pos_pair [T2Space M] {α β α' β' : Form M} {A A' : ℝ → Form M}
    (hA : IsFlowLine P π α β A) (hne : α ≠ β) (hA' : IsFlowLine P π α' β' A') (hne' : α' ≠ β') :
    ∃ (ρ : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ ρ ∧ (∀ s, 0 ≤ ρ s) ∧ (∀ s, R < |s| → ρ s = 0) ∧
      0 < (∫ s, ρ s * l2Inner f (vectorField P π (A s)) (vectorField P π (A s))) ∧
      0 < ∫ s, ρ s * l2Inner f (vectorField P π (A' s)) (vectorField P π (A' s)) := by
  obtain ⟨ρ₁, R₁, hρ₁, hρ₁0, hρ₁s, h₁⟩ := exists_window_pos (f := f) P π hA hne
  obtain ⟨ρ₂, R₂, hρ₂, hρ₂0, hρ₂s, h₂⟩ := exists_window_pos (f := f) P π hA' hne'
  have hsum : ∀ {b g : Form M} {Y : ℝ → Form M}, IsFlowLine P π b g Y →
      (∫ s, (ρ₁ s + ρ₂ s) * l2Inner f (vectorField P π (Y s)) (vectorField P π (Y s))) =
        (∫ s, ρ₁ s * l2Inner f (vectorField P π (Y s)) (vectorField P π (Y s))) +
          ∫ s, ρ₂ s * l2Inner f (vectorField P π (Y s)) (vectorField P π (Y s)) :=
    fun {b g Y} hY => by
      have hq := continuous_l2Inner_family (f := f) (u := fun s => vectorField P π (Y s))
        (v := fun s => vectorField P π (Y s))
        (fun a => continuous_vectorField_path P π hY.2.1 hY.1 a)
        (fun a => continuous_vectorField_path P π hY.2.1 hY.1 a)
      have hi : ∀ {σ : ℝ → ℝ} {r : ℝ}, Continuous σ → (∀ s, r < |s| → σ s = 0) → Integrable
          fun s => σ s * l2Inner f (vectorField P π (Y s)) (vectorField P π (Y s)) :=
        fun {σ r} hσ hσs => (hσ.mul hq).integrable_of_hasCompactSupport
          (HasCompactSupport.intro isCompact_Icc (K := Icc (-r) r) fun s hs => by
            simp [hσs s (lt_of_not_ge fun h => hs (abs_le.1 h))])
      rw [← integral_add (hi hρ₁.continuous hρ₁s) (hi hρ₂.continuous hρ₂s)]
      simp only [add_mul]
  refine ⟨fun s => ρ₁ s + ρ₂ s, max R₁ R₂, hρ₁.add hρ₂, fun s => add_nonneg (hρ₁0 s) (hρ₂0 s),
    fun s hs => by
      simp [hρ₁s s ((le_max_left _ _).trans_lt hs), hρ₂s s ((le_max_right _ _).trans_lt hs)],
    ?_, ?_⟩
  · exact hsum hA ▸ add_pos_of_pos_of_nonneg h₁
      (integral_nonneg fun s => mul_nonneg (hρ₂0 s) (l2Inner_self_nonneg _))
  · exact hsum hA' ▸ add_pos_of_nonneg_of_pos
      (integral_nonneg fun s => mul_nonneg (hρ₁0 s) (l2Inner_self_nonneg _)) h₂

end FarTopology.InstantonClosed

end
