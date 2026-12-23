/-
The lines in a plug of exact fields that are different from the field of the plug near the zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedVariant

/-!
# Lines between saddles

An exact field has the lines of the field of a plug off small balls about the zeros, and the time of
the plug, changed near the zeros, grows along it. A line that stays in the plug has bounded times.
So it runs from a zero to a zero.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.HasSaddles.exists_tendsto`: **the limits of a line.**
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A map into a compact space converges along a connected end if it has finitely many limit
points. -/
theorem exists_tendsto_of_finite {R X : Type*} [TopologicalSpace R] [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {l : Filter R} [l.NeBot] (hl : ∀ s ∈ l, ∃ s' ∈ l, s' ⊆ s ∧ IsPreconnected s')
    {γ : R → X} (hγ : Continuous γ) {Z : Set X} (hZ : Z.Finite)
    (h : ∀ x, MapClusterPt x l γ → x ∈ Z) : ∃ x ∈ Z, Tendsto γ l (𝓝 x) := by
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (map γ l)
  have hx' : MapClusterPt x l γ := hx
  obtain ⟨V, U, hV, hU, hZV, hxU, hd⟩ :=
    (hZ.subset (sdiff_subset (t := {x}))).isCompact.separation_of_notMem fun h => h.2 rfl
  have h1 : ∀ᶠ t in l, γ t ∈ U ∪ V := by
    by_contra h1
    obtain ⟨y, hy, hy'⟩ := (hU.union hV).isClosed_compl.isCompact.exists_mapClusterPt_of_frequently
      (not_eventually.1 h1)
    by_cases hyx : y = x
    · exact hy (.inl (hyx ▸ hxU))
    · exact hy (.inr (hZV ⟨h y hy', hyx⟩))
  obtain ⟨s, hs, hsU, hsc⟩ := hl _ h1
  have h2 : γ '' s ⊆ U := by
    refine ((hsc.image γ hγ.continuousOn).subset_or_subset hU hV hd.symm
      (image_subset_iff.2 hsU)).resolve_right fun h2 => ?_
    obtain ⟨t, ht, ht'⟩ := ((mapClusterPt_iff_frequently.1 hx' U (hU.mem_nhds hxU)).and_eventually
      (eventually_mem_set.2 hs)).exists
    exact disjoint_left.1 hd (h2 ⟨t, ht', rfl⟩) ht
  refine ⟨x, h x hx', tendsto_nhds_of_unique_mapClusterPt fun y hy => by_contra fun hyx => ?_⟩
  obtain ⟨t, ht, ht'⟩ := ((mapClusterPt_iff_frequently.1 hy V (hV.mem_nhds
    (hZV ⟨h y hy, hyx⟩))).and_eventually (eventually_mem_set.2 hs)).exists
  exact disjoint_left.1 hd ht (h2 ⟨t, ht', rfl⟩)

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

namespace PlugField

variable {F : PlugField o ι a b c thin T L} {G : ExactField o} {u v : M → ℝ} {r μ : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a part of a complex function. -/
private theorem mfderiv_clm_comp (l : ℂ →L[ℝ] ℝ) {f : M → ℂ} {x : M}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) f x) (w : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => l (f x)) x w) =
      l (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x w) :=
  congrArg (fun A => A w) (l.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv

/-- The time of the plug grows continuously. -/
theorem continuousAt_timeSpeed (F : PlugField o ι a b c thin T L) (G : ExactField o) {x : M}
    (hx : F.winding x ≠ 0) : ContinuousAt (F.timeSpeed G) x := by
  have h1 (l : ℂ →L[ℝ] ℝ) : Continuous fun x =>
      l (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x (G.vector (G.field x) x)) :=
    (G.continuous_mfderiv_vector (f := fun x => l (F.winding x))
      (l.contDiff.contMDiff.comp F.contMDiff_winding)).congr fun x =>
        mfderiv_clm_comp l (F.contMDiff_winding.mdifferentiableAt (by simp)) _
  have h2 : Continuous fun x =>
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x (G.vector (G.field x) x)) :=
    ((continuous_ofReal.comp (h1 reCLM)).add ((continuous_ofReal.comp (h1 imCLM)).mul
      continuous_const)).congr fun x => re_add_im _
  exact continuousAt_const.mul (continuous_im.continuousAt.comp
    (h2.continuousAt.div F.contMDiff_winding.continuous.continuousAt hx))

/-- A changed time that converges along a line does not grow at the limit points. -/
theorem timeSpeed_add_eq_zero [T2Space M] [CompactSpace M] (F : PlugField o ι a b c thin T L)
    (hT : T ≠ 0) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v) {γ : ℝ → M} (hγ : G.IsTrajectory γ)
    {l : Filter ℝ} (hl : ∀ r : ℝ, Tendsto (r + ·) l l) {z : ℂ}
    (hz : Tendsto (fun t => F.winding (γ t) * exp (2 * π / T * (v (γ t) * I))) l (𝓝 z)) {x : M}
    (hx : MapClusterPt x l γ) (hW : F.winding x ≠ 0) :
    F.timeSpeed G x + G.dirDeriv v x (G.field x) = 0 := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => exp (2 * π / T * (v x * I)) :=
    (show ContDiff ℝ ∞ fun s : ℝ => exp (2 * π / T * (s * I)) from (contDiff_const.mul
      (ofRealCLM.contDiff.mul contDiff_const)).cexp).contMDiff.comp hv
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => F.winding x * exp (2 * π / T * (v x * I)) :=
    contDiff_mul.contMDiff.comp (F.contMDiff_winding.prodMk_space h1)
  have h3 (m : ℂ →L[ℝ] ℝ) := (mfderiv_clm_comp m (h2.mdifferentiableAt (by simp))
    (G.vector (G.field x) x)).symm.trans (hγ.mfderiv_eq_zero (m.contDiff.contMDiff.comp h2) hl
      ((m.continuous.tendsto z).comp hz) hx)
  have h4 : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => F.winding x *
      exp (2 * π / T * (v x * I))) x (G.vector (G.field x) x)) = 0 :=
    Complex.ext (h3 reCLM) (h3 imCLM)
  have h5 := (F.contMDiff_winding.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.mul
    ((HasDerivAt.hasFDerivAt (((ofRealCLM.hasDerivAt (x := v x)).mul_const I).const_mul
      (2 * π / T : ℂ)).cexp).hasMFDerivAt.comp x
        (hv.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt)
  set y : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x (G.vector (G.field x) x) with hy
  set d : ℝ := G.dirDeriv v x (G.field x) with hd
  have h6 : F.winding x * (d * (exp (2 * π / T * (v x * I)) * (2 * π / T * (1 * I)))) +
      exp (2 * π / T * (v x * I)) * y = 0 :=
    (congrArg (fun A => A (G.vector (G.field x) x)) h5.mfderiv).symm.trans h4
  have h7 : y / F.winding x = ((-(2 * π / T * d) : ℝ) : ℂ) * I := by
    rw [div_eq_iff hW]
    refine mul_left_cancel₀ (exp_ne_zero (2 * π / T * (v x * I))) ?_
    push_cast
    linear_combination h6
  rw [timeSpeed, ← hy, h7, im_ofReal_mul, I_im, mul_one]
  field_simp
  ring

/-- Off the small balls the two-forms agree. -/
theorem HasSaddles.extDeriv_eq [T2Space M]
    (h : F.HasSaddles (Sum.elim F.lower F.upper) G u v r μ) (hr : r ≤ 1 / 2) {x : M}
    (hx : ∀ j, ∀ p ∈ closedBall 0 r, Sum.elim F.lower F.upper j p ≠ x) :
    extDeriv (𝓡 3) G.form x = extDeriv (𝓡 3) F.form x := by
  let f := Sum.elim F.lower F.upper
  have h1 (j : Fin g ⊕ Fin g) : ∀ᶠ y in 𝓝 x, y ∉ f j '' closedBall 0 r :=
    ((isCompact_closedBall _ _).image_of_continuousOn ((f j).continuousOn.mono
      ((closedBall_subset_closedBall hr).trans (F.isFlatZero j).closedBall_subset))
        ).isClosed.isOpen_compl.mem_nhds fun ⟨p, hp, h⟩ => hx j p hp h
  have h2 : ∀ᶠ y in 𝓝 x, G.form y = (F.form + differential (𝓡 3) u) y := by
    filter_upwards [eventually_all.2 h1] with y hy
    refine ContinuousAlternatingMap.ext_fin_one fun w => ?_
    have h2 := h.form_vector y hy (G.coord y w)
    rw [G.vector_coord, ExactField.dirDeriv, G.vector_coord] at h2
    have h3 : (fun _ => w) = ![w] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    rw [h3, ← differential_apply (h.contMDiff_potential.mdifferentiableAt (by simp))] at h2
    exact h2
  rw [extDeriv_congr_of_eventuallyEq h2, extDeriv_add F.isSmoothForm
    (isSmoothForm_differential h.contMDiff_potential), differential,
    extDeriv_extDeriv (isSmoothForm_functionForm h.contMDiff_potential), add_zero]

/-- A continuous function that is not negative off the zeros is not negative. -/
private theorem apply_nonneg [T2Space M] (F : PlugField o ι a b c thin T L) {φ : M → ℝ} {x : M}
    (hφ : ContinuousAt φ x)
    (h : ∀ᶠ y in 𝓝 x, (∀ j, y ≠ Sum.elim F.lower F.upper j 0) → 0 ≤ φ y) : 0 ≤ φ x := by
  let f := Sum.elim F.lower F.upper
  by_cases hxf : ∀ j, x ≠ f j 0
  · exact h.self_of_nhds hxf
  push Not at hxf
  obtain ⟨j, rfl⟩ := hxf
  have h1 := (f j).continuousAt (F.zero_mem_source j)
  refine ge_of_tendsto ((hφ.tendsto.comp h1).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  have h2 := h1.eventually (((finite_range fun i => f i 0).subset
    (sdiff_subset (t := {f j 0}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((f j).open_source.mem_nhds (F.zero_mem_source j)), nhdsWithin_le_nhds h2,
    nhdsWithin_le_nhds (h1.eventually h)] with p hp hps h3 h4
  exact h4 fun i hi =>
    h3 ⟨⟨i, hi.symm⟩, fun h => hp ((f j).injOn hps (F.zero_mem_source j) h)⟩

theorem HasSaddles.density_nonneg [T2Space M]
    (h : F.HasSaddles (Sum.elim F.lower F.upper) G u v r μ) (x : M) : 0 ≤ G.density x :=
  F.apply_nonneg G.continuous_density.continuousAt (.of_forall fun y hy => (h.density_pos y hy).le)

/-- The changed time does not decrease. -/
theorem HasSaddles.speed_nonneg [T2Space M]
    (h : F.HasSaddles (Sum.elim F.lower F.upper) G u v r μ) {x : M} (hx : F.winding x ≠ 0) :
    0 ≤ F.timeSpeed G x + G.dirDeriv v x (G.field x) := by
  refine F.apply_nonneg (φ := fun x => F.timeSpeed G x + G.dirDeriv v x (G.field x))
    ((F.continuousAt_timeSpeed G hx).add
      (G.continuous_mfderiv_vector h.contMDiff_delay).continuousAt) ?_
  filter_upwards [F.contMDiff_winding.continuous.continuousAt.eventually_ne hx] with y hy hy'
  exact (h.speed_pos y hy' hy).le

/-- The winding turns along the field. -/
theorem HasSaddles.hasDerivAt_winding [T2Space M]
    (h : F.HasSaddles (Sum.elim F.lower F.upper) G u v r μ) (hr : r ≤ 1 / 2)
    (hA : F.handles ⊆ interior {x | ‖F.winding x‖ = 1}) (hT : T ≠ 0) {γ : ℝ → M}
    (hγ : G.IsTrajectory γ) {t : ℝ} (hW : F.winding (γ t) ≠ 0) :
    HasDerivAt (fun t => F.winding (γ t))
      (2 * π / T * (F.timeSpeed G (γ t) * I) * F.winding (γ t)) t := by
  have h1 := hγ.hasDerivAt (F.contMDiff_winding.mdifferentiableAt (x := γ t) (by simp))
  refine h1.congr_deriv ?_
  set z : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding (γ t) (G.vector (G.field (γ t)) (γ t)) with hz
  have h2 : (z / F.winding (γ t)).re = 0 := by
    by_cases hx : γ t ∈ F.handles
    · have h3 := h1.norm_sq
      have h4 : (fun t => ‖F.winding (γ t)‖ ^ 2) =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [hγ.continuous.continuousAt (isOpen_interior.mem_nhds (hA hx))] with s hs
        have h5 : γ s ∈ {x | ‖F.winding x‖ = 1} := interior_subset hs
        rw [h5, one_pow]
      have h5 := h3.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h4)
      rw [Complex.inner] at h5
      have h6 : (z * conj (F.winding (γ t))).re = 0 := (mul_eq_zero.1 h5).resolve_left two_ne_zero
      rw [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add] at h6
      rw [div_re, ← add_div, h6, zero_div]
    · have h3 : extDeriv (𝓡 3) G.form (γ t) = extDeriv (𝓡 3) F.form (γ t) := by
        refine h.extDeriv_eq hr fun j p hp hpx => hx ?_
        exact hpx ▸ F.target_subset j ((Sum.elim F.lower F.upper j).map_source
          ((F.isFlatZero j).closedBall_subset (closedBall_subset_closedBall hr hp)))
      obtain ⟨c, -, h3⟩ := ExactField.exists_vector_eq_smul_vector h3
      have h4 := F.mfderiv_winding (γ t) hx (F.field (γ t))
      have h5 : F.vector (F.field (γ t) ⨯₃ F.field (γ t)) (γ t) = 0 := by simp [ExactField.vector]
      rw [h5, map_zero, F.dotProduct_self _ hx, ofReal_one, mul_one] at h4
      set y : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding (γ t) (F.vector (F.field (γ t)) (γ t))
      have h6 : z = c * y := by
        rw [hz, h3, map_smul, ← real_smul]
        rfl
      have h7 : z / F.winding (γ t) = ((c * (2 * π / T) : ℝ) : ℂ) * I := by
        have h8 : 0 = I * y + 2 * π / T * F.winding (γ t) := h4
        rw [h6, div_eq_iff hW]
        push_cast
        linear_combination c * I * h8 + c * y * I_sq
      rw [h7, re_ofReal_mul, I_re, mul_zero]
  have h3 : z / F.winding (γ t) = 2 * π / T * (F.timeSpeed G (γ t) * I) := by
    have h3 : (F.timeSpeed G (γ t) : ℂ) = T / (2 * π) * (z / F.winding (γ t)).im := by
      push_cast [timeSpeed]
      rfl
    have h4 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT
    rw [h3]
    conv_lhs => rw [← re_add_im (z / F.winding (γ t)), h2, ofReal_zero, zero_add]
    field_simp
  rw [← h3, div_mul_cancel₀ _ hW]

/-- Points of the plug have times between `1 / 2` and `5 / 2`. -/
private theorem notMem_Ioo (hT : 6 < T) {x : M} (hx : x ∉ F.outside) (hW : F.winding x ≠ 0)
    {s t : ℝ} (hs : 0 ≤ s) (h : F.winding x = s * exp (2 * π / T * (t * I))) :
    t ∉ Ioo (5 / 2) (T + 1 / 2) := by
  intro ht
  obtain ⟨q, -, hq, rfl⟩ := F.exists_back_eq hT ht.1 ht.2 (x := x)
    (mem_iUnion₂.2 ⟨t, ⟨le_rfl, le_rfl⟩, s, hs, h⟩) hW
  exact hx ⟨q, ⟨mem_univ _, ht.1.trans_le hq.1, hq.2.trans_lt ht.2⟩, rfl⟩

/-- The exponential has a period. -/
private theorem exp_add_mul (hT : T ≠ 0) (t : ℝ) (k : ℤ) :
    exp (2 * π / T * ((t + k * T : ℝ) * I)) = exp (2 * π / T * (t * I)) := by
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
  have h1 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT
  push_cast
  field_simp

/-- The exponentials of times have length one. -/
private theorem norm_exp_time (t : ℝ) : ‖exp (2 * π / T * (t * I))‖ = 1 := by
  rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_div, ← mul_assoc, ← ofReal_mul,
    Complex.norm_exp_ofReal_mul_I]

/-- The time along a line that stays in the plug. -/
private theorem exists_angle_mem (hT : 6 < T) {γ : ℝ → M} (ho : ∀ t, γ t ∉ F.outside)
    (hW : ∀ t, F.winding (γ t) ≠ 0) {θ : ℝ → ℝ} (hθ : Continuous θ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ t, F.winding (γ t) = s * exp (2 * π / T * (θ t * I))) :
    ∃ k : ℤ, ∀ t, θ t + k * T ∈ Icc (1 / 2) (5 / 2) := by
  have h1 (k : ℤ) (t : ℝ) : θ t + k * T ∉ Ioo (5 / 2) (T + 1 / 2) := by
    refine notMem_Ioo hT (ho t) (hW t) hs (by rw [h, exp_add_mul (by linarith)])
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (show 0 < T by linarith) (θ 0) (1 / 2)
  rw [zsmul_eq_mul] at hk
  have h2 : θ 0 + k * T ≤ 5 / 2 := not_lt.1 fun h => h1 k 0 ⟨h, by linarith [hk.2]⟩
  have h3 : Continuous fun t => θ t + k * T := hθ.add_const _
  refine ⟨k, fun t => ⟨not_lt.1 fun h4 => ?_, not_lt.1 fun h4 => ?_⟩⟩
  · obtain ⟨t', ht'⟩ := mem_range_of_exists_le_of_exists_ge h3
      ⟨t, le_max_left (θ t + k * T) 0⟩ ⟨0, (max_lt h4 one_half_pos).le.trans hk.1⟩
    refine h1 (k + 1) t' ?_
    have h5 := le_max_right (θ t + k * T) 0
    have h6 := max_lt h4 one_half_pos
    push_cast
    constructor <;> linarith
  · obtain ⟨t', ht'⟩ := mem_range_of_exists_le_of_exists_ge h3
      ⟨0, h2.trans (lt_min h4 (by norm_num : (5 / 2 : ℝ) < 3)).le⟩ ⟨t, min_le_left _ _⟩
    refine h1 k t' ?_
    have h5 := min_le_right (θ t + k * T) 3
    have h6 := lt_min h4 (by norm_num : (5 / 2 : ℝ) < 3)
    constructor <;> linarith

/-- **A line that stays in the plug** runs from a lower zero to an upper one. -/
theorem HasSaddles.exists_tendsto [T2Space M] [CompactSpace M]
    (hD : IsPlugDiagram a b c T) (hA : F.handles ⊆ interior {x | ‖F.winding x‖ = 1})
    (hr : r ≤ 1 / 2) (h : F.HasSaddles (Sum.elim F.lower F.upper) G u v r μ) {γ : ℝ → M}
    (hγ : G.IsTrajectory γ) (h0 : G.field (γ 0) ≠ 0) (ho : ∀ t, γ t ∉ F.outside)
    (hW : ∀ t, F.winding (γ t) ≠ 0) :
    ∃ θ : ℝ → ℝ, (∀ t, HasDerivAt θ (F.timeSpeed G (γ t)) t) ∧
      (∀ t, θ t ∈ Icc (1 / 2) (5 / 2) ∧ F.winding (γ t) = exp (2 * π / T * (θ t * I))) ∧
      Tendsto θ atBot (𝓝 1) ∧ Tendsto θ atTop (𝓝 2) ∧
      ∃ i j, Tendsto γ atBot (𝓝 (F.lower i 0)) ∧ Tendsto γ atTop (𝓝 (F.upper j 0)) := by
  have hT : 0 < T := by linarith [hD.lt]
  obtain ⟨θ, h1, h2⟩ := exists_angle_of_hasDerivAt hT.ne' (continuous_iff_continuousAt.2 fun t =>
    (F.continuousAt_timeSpeed G (hW t)).comp hγ.continuous.continuousAt)
      fun t => h.hasDerivAt_winding hr hA hT.ne' hγ (hW t)
  obtain ⟨k, hk⟩ := exists_angle_mem hD.lt ho hW (continuous_iff_continuousAt.2 fun t =>
    (h1 t).continuousAt) (norm_nonneg _) h2
  let f := Sum.elim F.lower F.upper
  let τ (t : ℝ) : ℝ := θ t + k * T + v (γ t)
  have h3 (t : ℝ) : F.winding (γ t) = ‖F.winding (γ 0)‖ *
      exp (2 * π / T * ((θ t + k * T : ℝ) * I)) := by rw [exp_add_mul hT.ne', h2]
  have hτ (t : ℝ) : HasDerivAt τ (F.timeSpeed G (γ t) + G.dirDeriv v (γ t) (G.field (γ t))) t :=
    ((h1 t).add_const _).add (hγ.hasDerivAt (h.contMDiff_delay.mdifferentiableAt (by simp)))
  have hn (t : ℝ) : ‖F.winding (γ t)‖ = ‖F.winding (γ 0)‖ := by
    rw [h3, norm_mul, norm_exp_time, mul_one, norm_real, norm_norm]
  have hc : Continuous fun s : ℝ => ‖F.winding (γ 0)‖ * exp (2 * π / T * (s * I)) := by fun_prop
  have hlim {l : Filter ℝ} [l.NeBot] (hl : ∀ r : ℝ, Tendsto (r + ·) l l)
      (hl' : ∀ s ∈ l, ∃ s' ∈ l, s' ⊆ s ∧ IsPreconnected s') {k₁ : ℝ} (hk₁ : Tendsto τ l (𝓝 k₁)) :
      ∃ j, Tendsto γ l (𝓝 (f j 0)) ∧ Tendsto (fun t => θ t + k * T) l (𝓝 k₁) ∧
        k₁ = (3 - zeroSign j) / 2 ∧ ‖F.winding (γ 0)‖ = 1 := by
    obtain ⟨-, ⟨j, rfl⟩, hj⟩ := exists_tendsto_of_finite hl' hγ.continuous
      (finite_range fun j => f j 0) fun x hx => by
        by_contra hxf
        have hx' : F.winding x ≠ 0 := by
          have h4 : MapClusterPt ‖F.winding x‖ l fun t => ‖F.winding (γ t)‖ :=
            hx.continuousAt_comp (f := fun x => ‖F.winding x‖)
              F.contMDiff_winding.continuous.norm.continuousAt
          have h5 : Tendsto (fun t => ‖F.winding (γ t)‖) l (𝓝 ‖F.winding (γ 0)‖) :=
            tendsto_const_nhds.congr fun t => (hn t).symm
          have h6 : ‖F.winding x‖ = ‖F.winding (γ 0)‖ := eq_of_nhds_neBot (ClusterPt.mono h4 h5)
          exact norm_ne_zero_iff.1 (h6.trans_ne (norm_ne_zero_iff.2 (hW 0)))
        refine (h.speed_pos x (fun j hj => hxf ⟨j, hj.symm⟩) hx').ne' ?_
        refine F.timeSpeed_add_eq_zero hT.ne' h.contMDiff_delay hγ hl (z := ‖F.winding (γ 0)‖ *
          exp (2 * π / T * (k₁ * I))) ?_ hx hx'
        refine ((hc.tendsto k₁).comp hk₁).congr fun t => ?_
        rw [h3 t, mul_assoc, ← Complex.exp_add, ← mul_add, ← add_mul, ← ofReal_add]
        rfl
    have h4 : Tendsto (fun t => θ t + k * T) l (𝓝 k₁) := by
      have h4 := hk₁.sub ((h.contMDiff_delay.continuous.tendsto _).comp hj)
      rw [(h.apply_zero j).2, sub_zero] at h4
      exact h4.congr fun t => add_sub_cancel_right _ _
    have h5 : Tendsto (fun t => F.winding (γ t)) l
        (𝓝 (‖F.winding (γ 0)‖ * exp (2 * π / T * (k₁ * I)))) :=
      ((hc.tendsto k₁).comp h4).congr fun t => (h3 t).symm
    have h6 := tendsto_nhds_unique h5 ((F.contMDiff_winding.continuous.tendsto _).comp hj)
    rw [F.winding_zero hD] at h6
    have h7 : ‖F.winding (γ 0)‖ = 1 := by
      have h7 := congrArg norm h6
      rwa [norm_mul, norm_exp_time, norm_exp_time, mul_one, norm_real, norm_norm] at h7
    rw [h7, ofReal_one, one_mul] at h6
    refine ⟨j, hj, h4, eq_of_exp_eq hT (h := 0) (h' := 0) ?_ (by simpa using h6), h7⟩
    have h8 := isClosed_Icc.mem_of_tendsto h4 (.of_forall hk)
    have h9 : |zeroSign j| ≤ 1 := by cases j <;> simp [zeroSign]
    rw [abs_lt]
    constructor <;> linarith [h8.1, h8.2, (abs_le.1 h9).1, (abs_le.1 h9).2, hD.lt]
  have hmono : Monotone τ := monotone_of_deriv_nonneg (fun t => (hτ t).differentiableAt) fun t => by
    rw [(hτ t).deriv]
    exact h.speed_nonneg (hW t)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    h.contMDiff_delay.continuous.continuousOn
  have hB' (t : ℝ) := abs_le.1 (hB (γ t) (mem_univ _))
  have h4 : BddBelow (range τ) := ⟨1 / 2 + -B, by
    rintro _ ⟨t, rfl⟩
    exact add_le_add (hk t).1 (hB' t).1⟩
  have h5 : BddAbove (range τ) := ⟨5 / 2 + B, by
    rintro _ ⟨t, rfl⟩
    exact add_le_add (hk t).2 (hB' t).2⟩
  obtain ⟨j₁, h6, hθ₁, h7, h8⟩ := hlim (fun r => tendsto_atBot_add_const_left _ r tendsto_id)
    (fun s hs => by
      obtain ⟨t, ht⟩ := mem_atBot_sets.1 hs
      exact ⟨Iic t, Iic_mem_atBot t, ht, isPreconnected_Iic⟩) (tendsto_atBot_ciInf hmono h4)
  obtain ⟨j₂, h9, hθ₂, h10, -⟩ := hlim (fun r => tendsto_atTop_add_const_left _ r tendsto_id)
    (fun s hs => by
      obtain ⟨t, ht⟩ := mem_atTop_sets.1 hs
      exact ⟨Ici t, Ici_mem_atTop t, ht, isPreconnected_Ici⟩) (tendsto_atTop_ciSup hmono h5)
  have h11 : ⨅ t, τ t ≠ ⨆ t, τ t := by
    intro h11
    have h12 (t : ℝ) : τ t = ⨅ t, τ t :=
      ((le_ciSup h5 t).trans_eq h11.symm).antisymm (ciInf_le h4 t)
    have h13 (t : ℝ) : γ t ∈ range fun j => f j 0 := by
      by_contra h13
      refine (h.speed_pos _ (fun j hj => h13 ⟨j, hj.symm⟩) (hW t)).ne ?_
      exact ((hasDerivAt_const t _).congr_of_eventuallyEq (.of_forall h12)).unique (hτ t)
    have h14 : (range γ).Subsingleton := not_nontrivial_iff.1 fun h14 =>
      (isPreconnected_range hγ.continuous).infinite_of_nontrivial h14
        ((finite_range fun j => f j 0).subset (range_subset_iff.2 h13))
    have h15 : γ = fun _ => γ 0 := funext fun t => h14 ⟨t, rfl⟩ ⟨0, rfl⟩
    have h16 := hasMFDerivAt_unique (hγ 0)
      ((hasMFDerivAt_const (γ 0) (0 : ℝ)).congr_of_eventuallyEq (.of_forall (congrFun h15)))
    have h17 : G.vector (G.field (γ 0)) (γ 0) = 0 :=
      (one_smul ℝ _).symm.trans (congrArg (fun A => A (1 : ℝ)) h16)
    exact h0 (by rw [← G.coord_vector (γ 0) (G.field (γ 0)), h17, map_zero])
  refine ⟨fun t => θ t + k * T, fun t => (h1 t).add_const _, fun t => ⟨hk t, ?_⟩, ?_⟩
  · rw [h3 t, h8, ofReal_one, one_mul]
  · have h12 := lt_of_le_of_ne ((ciInf_le h4 0).trans (le_ciSup h5 0)) h11
    rw [h7] at h12 hθ₁
    rw [h10] at h12 hθ₂
    cases j₁ <;> cases j₂ <;> norm_num [zeroSign] at h12
    norm_num [zeroSign] at hθ₁ hθ₂
    exact ⟨hθ₁, hθ₂, _, _, h6, h9⟩

end PlugField

end SeibergWitten.HeegaardPlug
