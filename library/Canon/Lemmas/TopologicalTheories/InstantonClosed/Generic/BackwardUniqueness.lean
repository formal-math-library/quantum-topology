/-
Two solutions of the flow equation that agree at one time agree at every time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.LogConvexity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NonlinearMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial.Basic
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TrajectoryQuantum

/-!
# Uniqueness of the flow in both directions of time

The difference `u` of two solutions of `∂A/∂t = *F_A + grad π A` satisfies `u' = L u + f` with
`L = *d` symmetric and independent of the time, and `f` bounded in square mean by a multiple of
`u` on each interval of time, the gradient being Lipschitz in square mean.  The square mean of `u`
is thus log-convex up to bounded terms and vanishes at all times when it vanishes at one.

## Main results

* `FarTopology.InstantonClosed.eq_zero_of_norm_velocity_sub_le`: the linear uniqueness.
* `FarTopology.InstantonClosed.eq_of_flow_of_eq`: the uniqueness.
* `FarTopology.InstantonClosed.eq_of_isFlowLine_of_eq`: trajectories through one connection at
  one time agree.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The covariant rotation at the trivial connection. -/
theorem starCovCurl_zero_left (b : Form M) (a : Fin 3) (x : M) :
    starCovCurl e 0 b a x = e.deriv (a + 1) (b (a + 2)) x - e.deriv (a + 2) (b (a + 1)) x -
      ∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • b k x := by
  simp [starCovCurl, Ring.lie_def]

/-- The rotation of a smooth path is a smooth path. -/
theorem isSmoothPath_starCovCurl_zero {u : ℝ → Form M} (hu : IsSmoothPath u) :
    IsSmoothPath fun t => starCovCurl e 0 (u t) := by
  intro a
  have hd : ∀ i j, IsSmoothFamily fun t x => e.deriv i (u t j) x :=
    fun i j => contMDiff_deriv_family e (hu j) i
  have hc : ∀ k, IsSmoothFamily fun (_ : ℝ) (x : M) =>
      Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x := fun k =>
    (Manifold.contMDiff_structureFunction e.isFrame _ _ k).comp contMDiff_snd
  exact (((hd (a + 1) (a + 2)).sub (hd (a + 2) (a + 1))).sub
    (ContMDiff.sum fun k _ => (hc k).smul (hu k))).congr fun p =>
      starCovCurl_zero_left e (u p.1) a p.2

/-- The rotation commutes with the derivative in time. -/
theorem formVelocity_starCovCurl_zero {u : ℝ → Form M} (hu : IsSmoothPath u) (t : ℝ) :
    formVelocity (fun s => starCovCurl e 0 (u s)) t = starCovCurl e 0 (formVelocity u t) := by
  funext a x
  rw [starCovCurl_zero_left e (formVelocity u t)]
  have hd : ∀ i j, HasDerivAt (fun s => e.deriv i (u s j) x)
      (e.deriv i (formVelocity u t j) x) t := fun i j => hasDerivAt_deriv_family e (hu j) i t x
  exact ((((hd (a + 1) (a + 2)).fun_sub (hd (a + 2) (a + 1))).fun_sub
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun k _ =>
      (hasDerivAt_formVelocity hu t k x).const_smul
        (Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x))).congr_of_eventuallyEq
          (.of_forall fun s => starCovCurl_zero_left e (u s) a x)).deriv

/-- The curvatures of two connections differ by the rotation of the difference and the difference
of the brackets. -/
theorem starCurvature_sub {A B : Form M} (hA : IsConnection A) (hB : IsConnection B) (a : Fin 3)
    (x : M) :
    starCurvature e A a x - starCurvature e B a x = starCovCurl e 0 (A - B) a x +
      (⁅A (a + 1) x, A (a + 2) x⁆ - ⁅B (a + 1) x, B (a + 2) x⁆) := by
  have hu : IsConnection (A - B) := fun i =>
    ⟨(hA i).1.sub (hB i).1, fun y => by simp [(hA i).2 y, (hB i).2 y]⟩
  have h := starCurvature_add_sub (e := e) hB hu a x
  rw [add_sub_cancel] at h
  rw [h, starCovCurl_zero_left]
  simp only [Pi.sub_apply, Ring.lie_def, sub_mul, mul_sub]
  abel

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
/-- The square mean pairing is symmetric. -/
theorem l2Inner_comm (u v : Form M) : l2Inner e u v = l2Inner e v u :=
  integral_congr_ae (.of_forall fun _ => Finset.sum_congr rfl fun _ _ => real_inner_comm _ _)

omit [T2Space M] in
/-- The square mean pairing is linear in the first form. -/
theorem l2Inner_add_smul_left {u v w : Form M} (hu : ∀ a, Continuous (u a))
    (hv : ∀ a, Continuous (v a)) (hw : ∀ a, Continuous (w a)) (c d : ℝ) :
    l2Inner e (c • u + d • v) w = c * l2Inner e u w + d * l2Inner e v w := by
  simp only [l2Inner, Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [integral_add ((integrable_inner_forms e hu hw).const_mul c)
    ((integrable_inner_forms e hv hw).const_mul d), integral_const_mul, integral_const_mul]

omit [T2Space M] in
/-- The square mean of a combination of two forms. -/
theorem l2Inner_add_smul_self {u v : Form M} (hu : ∀ a, Continuous (u a))
    (hv : ∀ a, Continuous (v a)) (c d : ℝ) :
    l2Inner e (c • u + d • v) (c • u + d • v) =
      c ^ 2 * l2Inner e u u + 2 * c * d * l2Inner e u v + d ^ 2 * l2Inner e v v := by
  have hw : ∀ a, Continuous ((c • u + d • v) a) := fun a =>
    ((hu a).const_smul c).add ((hv a).const_smul d)
  rw [l2Inner_add_smul_left e hu hv hw c d, l2Inner_comm e u (c • u + d • v),
    l2Inner_comm e v (c • u + d • v), l2Inner_add_smul_left e hu hv hu c d,
    l2Inner_add_smul_left e hu hv hv c d, l2Inner_comm e v u]
  ring

omit [T2Space M] in
/-- The inequality behind log-convexity: `(2 ⟨l, u'⟩) |u|² - ⟨l, u⟩ (2 ⟨u, u'⟩)` is at least
`-|u|² |f|² / 2` for `u' = l + f`. -/
theorem neg_le_frequency {u l f : Form M} (hu : ∀ a, Continuous (u a))
    (hl : ∀ a, Continuous (l a)) (hf : ∀ a, Continuous (f a)) (hp : 0 < l2Inner e u u) :
    -(l2Inner e u u * l2Inner e f f / 2) ≤
      2 * (l2Inner e l l + l2Inner e l f) * l2Inner e u u -
        l2Inner e l u * (2 * (l2Inner e l u + l2Inner e u f)) := by
  set h := l2Inner e u u
  set g := l2Inner e l u
  have hlf : ∀ a, Continuous ((h • l + (h / 2) • f) a) := fun a =>
    ((hl a).const_smul h).add ((hf a).const_smul (h / 2))
  have h0 := l2Inner_self_nonneg (e := e) ((1 : ℝ) • (h • l + (h / 2) • f) + (-g) • u)
  rw [l2Inner_add_smul_self e hlf hu, l2Inner_add_smul_self e hl hf,
    l2Inner_add_smul_left e hl hf hu, l2Inner_comm e f u] at h0
  refine le_of_mul_le_mul_left ?_ hp
  linear_combination 2 * h0

variable {e} {P : PerturbationFamily e} {π : P.Element}

variable (P π) in
omit [T2Space M] in
/-- On sets of connections with bounded components the vector fields differ from the rotation of
the difference by an amount bounded in square mean by the difference. -/
theorem exists_l2_vectorField_sub_le (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : Form M,
    IsConnection A → IsConnection B → (∀ a x, ‖A a x‖ ≤ R) → (∀ a x, ‖B a x‖ ≤ R) →
      l2Inner e (vectorField P π A - vectorField P π B - starCovCurl e 0 (A - B))
          (vectorField P π A - vectorField P π B - starCovCurl e 0 (A - B)) ≤
        C * l2Inner e (A - B) (A - B) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  obtain ⟨K, -, hK⟩ := exists_l2_lipschitz P
  refine ⟨128 * R ^ 2 + 2 * (K * P.norm π) ^ 2, by positivity, fun A B hA hB hAR hBR => ?_⟩
  set u := A - B
  set G := P.gradient π A - P.gradient π B
  set f := vectorField P π A - vectorField P π B - starCovCurl e 0 u
  have hpt : ∀ a x, f a x =
      (⁅A (a + 1) x, A (a + 2) x⁆ - ⁅B (a + 1) x, B (a + 2) x⁆) + G a x := fun a x => by
    simp only [f, G, vectorField, Pi.sub_apply, Pi.add_apply]
    linear_combination (norm := abel) starCurvature_sub e hA hB a x
  have hle : ∀ x, ∑ a, ⟪f a x, f a x⟫ ≤
      128 * R ^ 2 * (∑ a, ‖u a x‖ ^ 2) + 2 * ∑ a, ‖G a x‖ ^ 2 := by
    intro x
    have h1 : ∀ a, ⟪f a x, f a x⟫ ≤
        64 * R ^ 2 * (‖u (a + 1) x‖ ^ 2 + ‖u (a + 2) x‖ ^ 2) + 2 * ‖G a x‖ ^ 2 := fun a => by
      rw [real_inner_self_eq_norm_sq, hpt]
      have hb : ‖⁅A (a + 1) x, A (a + 2) x⁆ - ⁅B (a + 1) x, B (a + 2) x⁆‖ ≤
          4 * (R * (‖u (a + 1) x‖ + ‖u (a + 2) x‖)) := norm_lie_sub_lie_le (hAR _ x) (hBR _ x)
          (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
        (add_le_add hb le_rfl)) 2).trans ?_
      nlinarith [sq_nonneg (4 * R * (‖u (a + 1) x‖ + ‖u (a + 2) x‖) - ‖G a x‖),
        sq_nonneg (4 * R * (‖u (a + 1) x‖ - ‖u (a + 2) x‖))]
    refine (Finset.sum_le_sum fun a _ => h1 a).trans_eq ?_
    simp only [Fin.sum_univ_three, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, zero_add]
    ring
  have hgc : ∀ a, Continuous (G a) := fun a =>
    (P.isConnection_gradient π hA a).1.continuous.sub
      (P.isConnection_gradient π hB a).1.continuous
  have huc : ∀ a, Continuous (u a) := fun a => (hA a).1.continuous.sub (hB a).1.continuous
  have hbr : ∀ a, Continuous fun x =>
      ⁅A (a + 1) x, A (a + 2) x⁆ - ⁅B (a + 1) x, B (a + 2) x⁆ := fun a => by
    have hA' : ∀ b, Continuous (A b) := fun b => (hA b).1.continuous
    have hB' : ∀ b, Continuous (B b) := fun b => (hB b).1.continuous
    simp only [Ring.lie_def]
    fun_prop
  have hfc : ∀ a, Continuous (f a) := fun a =>
    ((hbr a).add (hgc a)).congr fun x => (hpt a x).symm
  have hint : ∀ {F : Form M}, (∀ a, Continuous (F a)) →
      Integrable (fun x => ∑ a, ‖F a x‖ ^ 2) (Manifold.frameVolume e.toFun) := fun hF =>
    (continuous_finsetSum _ fun a _ => (hF a).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI := integral_mono (integrable_inner_forms e hfc hfc)
    (((hint huc).const_mul (128 * R ^ 2)).add ((hint hgc).const_mul 2)) hle
  simp only [Pi.add_apply] at hI
  rw [integral_add ((hint huc).const_mul _) ((hint hgc).const_mul _), integral_const_mul,
    integral_const_mul] at hI
  have hl := hK π A B hA hB
  simp only [l2Inner, real_inner_self_eq_norm_sq] at hI ⊢
  linarith

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A smooth path is bounded on bounded intervals of time. -/
theorem exists_norm_le_of_isSmoothPath {A : ℝ → Form M} (hA : IsSmoothPath A) (a b : ℝ) :
    ∃ R : ℝ, ∀ t ∈ Icc a b, ∀ i x, ‖A t i x‖ ≤ R := by
  have h : ∀ i, ∃ C, ∀ p ∈ Icc a b ×ˢ (univ : Set M), ‖A p.1 i p.2‖ ≤ C := fun i =>
    ((isCompact_Icc (a := a) (b := b)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn (hA i).continuous.continuousOn
  choose C hC using h
  exact ⟨∑ i, |C i|, fun t ht i x => (hC i (t, x) ⟨ht, trivial⟩).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The rotation of a fixed multiple of a smooth path is a smooth path. -/
theorem isSmoothPath_smul_starCovCurl_zero {u : ℝ → Form M} (hu : IsSmoothPath u) (ε : ℝ) :
    IsSmoothPath fun s => ε • starCovCurl e 0 (u s) := fun i =>
  (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := ε)).smul (isSmoothPath_starCovCurl_zero e hu i)

/-- **Uniqueness of the linearised flow.**  A smooth path of forms whose velocity differs from a
fixed multiple of its rotation by terms bounded in square mean by the path vanishes on an interval
of times if it vanishes at one of them. -/
theorem eq_zero_of_norm_velocity_sub_le {u : ℝ → Form M} (hu : IsSmoothPath u)
    (hu' : ∀ s, IsConnection (u s)) (ε : ℝ) {a b C : ℝ}
    (hf : ∀ s ∈ Icc a b, l2Inner e (formVelocity u s - ε • starCovCurl e 0 (u s))
      (formVelocity u s - ε • starCovCurl e 0 (u s)) ≤ C * l2Inner e (u s) (u s))
    {c t : ℝ} (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (h0 : u c = 0) : u t = 0 := by
  set l : ℝ → Form M := fun s => ε • starCovCurl e 0 (u s)
  have hl : IsSmoothPath l := isSmoothPath_smul_starCovCurl_zero hu ε
  set f : ℝ → Form M := fun s => formVelocity u s - l s
  have hv : ∀ s, IsConnection (formVelocity u s) := fun s => isConnection_formVelocity hu hu' s
  have huc : ∀ s i, Continuous (u s i) := fun s i => (contMDiff_slice (hu i) s).continuous
  have hlc : ∀ s i, Continuous (l s i) := fun s i => (contMDiff_slice (hl i) s).continuous
  have hfc : ∀ s i, Continuous (f s i) := fun s i =>
    (hv s i).1.continuous.sub (hlc s i)
  have hsplit : ∀ s, formVelocity u s = (1 : ℝ) • l s + (1 : ℝ) • f s := fun s => by
    simp [f]
  have hlu : ∀ s, l2Inner e (formVelocity l s) (u s) = l2Inner e (formVelocity u s) (l s) :=
    fun s => by
    have hvl : formVelocity l s = ε • starCovCurl e 0 (formVelocity u s) := by
      rw [← formVelocity_starCovCurl_zero e hu s]
      funext i x
      exact ((hasDerivAt_formVelocity (isSmoothPath_starCovCurl_zero e hu) s i x).const_smul
        ε).deriv
    have hsym := congrArg (ε * ·)
      (l2Inner_starCovCurl_comm e isConnection_trivial (hv s) (hu' s))
    simpa [hvl, l, l2Inner, real_inner_smul_left, real_inner_smul_right, ← Finset.mul_sum,
      integral_const_mul] using hsym
  -- the derivatives of `|u|²` and `⟨L u, u⟩`
  have hd : ∀ s, HasDerivAt (fun r => l2Inner e (u r) (u r))
      (2 * (l2Inner e (l s) (u s) + l2Inner e (u s) (f s))) s := fun s => by
    refine (hasDerivAt_l2Inner e hu hu s).congr_deriv ?_
    rw [l2Inner_comm e (u s) (formVelocity u s), hsplit,
      l2Inner_add_smul_left e (hlc s) (hfc s) (huc s), l2Inner_comm e (f s) (u s)]
    ring
  have hd' : ∀ s, HasDerivAt (fun r => l2Inner e (l r) (u r))
      (2 * (l2Inner e (l s) (l s) + l2Inner e (l s) (f s))) s := fun s => by
    refine (hasDerivAt_l2Inner e hl hu s).congr_deriv ?_
    rw [hlu, l2Inner_comm e (l s) (formVelocity u s), hsplit,
      l2Inner_add_smul_left e (hlc s) (hfc s) (hlc s), l2Inner_comm e (f s) (l s)]
    ring
  refine eq_zero_of_l2Inner_self_eq_zero (e := e) (huc t) ?_
  refine eq_zero_of_logConvex (h := fun s => l2Inner e (u s) (u s)) (K := 1 + C) (L := |C| / 2)
    (fun s _ => hd s) (fun s _ => hd' s) (fun s hs => ?_) (fun s hs hp => ?_)
    (fun s _ => l2Inner_self_nonneg _) (c := c) hc ?_ ht
  · have hfs : l2Inner e (f s) (f s) ≤ C * l2Inner e (u s) (u s) := hf s hs
    have hp := l2Inner_self_nonneg (e := e) ((1 : ℝ) • u s + (1 : ℝ) • f s)
    have hm := l2Inner_self_nonneg (e := e) ((1 : ℝ) • u s + (-1 : ℝ) • f s)
    rw [l2Inner_add_smul_self e (huc s) (hfc s)] at hp hm
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hfs := mul_le_mul_of_nonneg_left
      (show l2Inner e (f s) (f s) ≤ C * l2Inner e (u s) (u s) from hf s hs) hp.le
    refine le_trans ?_ (neg_le_frequency e (huc s) (hlc s) (hfc s) hp)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (mul_self_nonneg (l2Inner e (u s) (u s))),
      mul_nonneg (mul_nonneg (abs_nonneg C) hp.le) (abs_nonneg (l2Inner e (l s) (u s)))]
  · show l2Inner e (u c) (u c) = 0
    simp [h0, l2Inner]

/-- The square mean of the difference of two solutions vanishes on an interval of time if it
vanishes at one of its times. -/
theorem l2Inner_sub_eq_zero_of_flow {A B : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (hAf : ∀ t, formVelocity A t = vectorField P π (A t))
    (hB : IsSmoothPath B) (hB' : ∀ t, IsConnection (B t))
    (hBf : ∀ t, formVelocity B t = vectorField P π (B t)) {c t : ℝ} (hc : A c = B c) :
    l2Inner e (A t - B t) (A t - B t) = 0 := by
  set a := min c t
  set b := max c t
  obtain ⟨R₁, hR₁⟩ := exists_norm_le_of_isSmoothPath hA a b
  obtain ⟨R₂, hR₂⟩ := exists_norm_le_of_isSmoothPath hB a b
  obtain ⟨C, -, hC⟩ := exists_l2_vectorField_sub_le P π (max R₁ R₂)
  have hvel : ∀ s, formVelocity (fun r => A r - B r) s =
      vectorField P π (A s) - vectorField P π (B s) := fun s => by
    rw [← hAf s, ← hBf s]
    funext i x
    exact ((hasDerivAt_formVelocity hA s i x).fun_sub (hasDerivAt_formVelocity hB s i x)).deriv
  have h := eq_zero_of_norm_velocity_sub_le (e := e) (u := fun s => A s - B s)
    (fun i => (hA i).sub (hB i))
    (fun s i => ⟨(hA' s i).1.sub (hB' s i).1, fun x => by simp [(hA' s i).2 x, (hB' s i).2 x]⟩)
    1 (a := a) (b := b) (C := C) (fun s hs => by
      rw [one_smul, hvel]
      exact hC (A s) (B s) (hA' s) (hB' s) (fun i x => (hR₁ s hs i x).trans (le_max_left _ _))
        fun i x => (hR₂ s hs i x).trans (le_max_right _ _))
    (c := c) (t := t) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    (sub_eq_zero.2 hc)
  rw [show A t - B t = 0 from h]
  simp [l2Inner]

/-- **Backward and forward uniqueness**: two solutions of the flow equation that agree at one
time agree at all times. -/
theorem eq_of_flow_of_eq {A B : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (hAf : ∀ t, formVelocity A t = vectorField P π (A t))
    (hB : IsSmoothPath B) (hB' : ∀ t, IsConnection (B t))
    (hBf : ∀ t, formVelocity B t = vectorField P π (B t)) {c : ℝ} (hc : A c = B c) : A = B :=
  funext fun t => sub_eq_zero.1 <| eq_zero_of_l2Inner_self_eq_zero (e := e)
    (fun a => (hA' t a).1.continuous.sub (hB' t a).1.continuous)
    (l2Inner_sub_eq_zero_of_flow hA hA' hAf hB hB' hBf hc)

/-- **Two trajectories that agree at one time are equal.** -/
theorem eq_of_isFlowLine_of_eq {α β α' β' : Form M} {A B : ℝ → Form M}
    (hA : IsFlowLine P π α β A) (hB : IsFlowLine P π α' β' B) {c : ℝ} (hc : A c = B c) : A = B :=
  eq_of_flow_of_eq (isSmoothPath_of_isFlowLine hA) hA.1 (formVelocity_of_isFlowLine hA)
    (isSmoothPath_of_isFlowLine hB) hB.1 (formVelocity_of_isFlowLine hB) hc

end FarTopology.InstantonClosed
