/-
The index of the opposite points where a trajectory crosses a positively oriented level.
-/
import Canon.Lemmas.Sutured.Decomposition.Outer.FieldIndex
import Canon.Lemmas.Sutured.Decomposition.Outer.SaddleEnd

/-!
# The index at a crossing

A trajectory of `w` runs from a saddle of index one to higher values of a height `f`, and `ψ`
changes sign from minus to plus where the trajectory passes the time zero.  Then a field which
agrees with `w` outside a small neighbourhood of the trajectory has index `-1` on `ψ = 0` there:
the level and its normal move to a level of `f` with normal `w`, this slides down the trajectory,
and near the saddle it is the one computed in `Sutured.Outer.exists_nhd_oppositeIndex_saddle`.

## Main results

* `Sutured.Outer.exists_ray_centredChart`: the trajectory enters the saddle along a ray.
* `Sutured.Outer.exists_nhd_fieldIndex_crossing`: the index at the crossing.
-/

open Module Set Filter Bundle AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace Sutured.Outer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {a b : M}
  {c : ℝ → M}

omit [T2Space M] [CompactSpace M] in
/-- An integral curve that tends to a saddle of index one without reaching it runs, early enough,
along a ray of the plane of the two positive coordinates. -/
theorem exists_ray_centredChart {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)} {R σ : ℝ}
    {B : Set M} (hB : IsSaddleBox o w a e R σ B) (hc : IsMIntegralCurve c w)
    (ha : Tendsto c atBot (𝓝 a)) (hne : ∀ t, c t ≠ a) :
    ∃ (θ : Fin 3 → ℝ) (r : ℝ → ℝ) (T : ℝ), θ 0 = 0 ∧ θ 1 ^ 2 + θ 2 ^ 2 = 1 ∧
      (∀ τ ≤ T, c τ ∈ B ∧ centredChart e a (c τ) = r τ • θ) ∧ (∀ τ ≤ T, 0 < r τ) ∧
        StrictMonoOn r (Iic T) := by
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 (ha.eventually (hB.isOpen.mem_nhds hB.mem))
  have hsrc : B ⊆ e.source := by rw [hB.eq]; exact inter_subset_left
  set x := centredChart e a with hxdef
  have hxa : x a = 0 := by simp [hxdef, centredChart]
  have hd : ∀ τ ∈ Iio T₁, HasDerivAt (x ∘ c) (saddle (x (c τ))) τ := fun τ hτ => by
    have hs := hsrc (hT₁ τ hτ.le)
    have h := ((hB.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hs)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp τ (hc τ)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h
    refine hasDerivAt_iff_hasFDerivAt.2 (h.congr_fderiv (ContinuousLinearMap.ext_ring ?_))
    show mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) x (c τ) ((1 : ℝ) • w (c τ)) = (1 : ℝ) • saddle (x (c τ))
    rw [one_smul, one_smul]
    exact hB.field_eq _ hs
  -- each coordinate is an exponential
  set T := T₁ - 1 with hT
  have key : ∀ (i : Fin 3) (ε : ℝ), (∀ v : Fin 3 → ℝ, saddle v i = ε * v i) → ∀ τ ≤ T,
      x (c T) i = Real.exp (-(ε * (τ - T))) * x (c τ) i := by
    intro i ε hε τ hτ
    set g : ℝ → ℝ := fun s => Real.exp (-(ε * (s - T))) * x (c s) i
    have hg : ∀ s ∈ Iio T₁, HasDerivAt g 0 s := fun s hs => by
      have hi : HasDerivAt (fun s => x (c s) i) (ε * x (c s) i) s := by
        have := hasDerivAt_pi.1 (hd s hs) i
        rwa [hε] at this
      refine ((((hasDerivAt_id s).sub_const T).const_mul ε).neg.exp.mul hi).congr_deriv ?_
      simp only [id]
      ring
    have h := isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
      (fun s hs => (hg s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hg s hs).deriv) (x := T) (y := τ) (mem_Iio.2 (by linarith))
      (mem_Iio.2 (by linarith))
    simpa [g] using h
  have h0 : x (c T) 0 = 0 := by
    have hlim : Tendsto (fun τ => Real.exp (-(-1 * (τ - T))) * x (c τ) 0) atBot (𝓝 0) := by
      have h1 : Tendsto (fun τ => x (c τ) 0) atBot (𝓝 0) := by
        have := ((continuous_apply 0).tendsto _).comp
          ((hB.contMDiffOn.continuousOn.continuousAt
            (e.open_source.mem_nhds (hsrc hB.mem))).tendsto.comp ha)
        rw [← hxdef, hxa] at this
        simpa [Function.comp_def] using this
      have h2 : Tendsto (fun τ => Real.exp (-(-1 * (τ - T)))) atBot (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-T) tendsto_id
      simpa using h2.mul h1
    refine tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ?_)
    exact (eventually_le_atBot T).mono fun τ hτ =>
      (key 0 (-1) (fun v => by simp [saddle]) τ hτ).symm
  have hxτ : ∀ τ ≤ T, x (c τ) = Real.exp (τ - T) • x (c T) := fun τ hτ => funext fun i => by
    show x (c τ) i = Real.exp (τ - T) * x (c T) i
    fin_cases i
    · have h := key 0 (-1) (fun v => by simp [saddle]) τ hτ
      rw [h0] at h
      simp only [Fin.zero_eta, h0, mul_zero]
      exact (mul_eq_zero.1 h.symm).resolve_left (Real.exp_ne_zero _)
    · show x (c τ) 1 = Real.exp (τ - T) * x (c T) 1
      rw [key 1 1 (fun v => by simp [saddle]) τ hτ, ← mul_assoc, ← Real.exp_add]
      simp
    · show x (c τ) 2 = Real.exp (τ - T) * x (c T) 2
      rw [key 2 1 (fun v => by simp [saddle]) τ hτ, ← mul_assoc, ← Real.exp_add]
      simp
  set v := x (c T) with hv
  set n := Real.sqrt (v 1 ^ 2 + v 2 ^ 2) with hn
  have hvpos : 0 < v 1 ^ 2 + v 2 ^ 2 := by
    by_contra h
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    refine hne T (hB.injOn (hsrc (hT₁ T (by linarith))) (hsrc hB.mem) ?_)
    rw [← hxdef, hxa, ← hv]
    funext i
    fin_cases i <;> assumption
  have hn0 : 0 < n := Real.sqrt_pos.2 hvpos
  refine ⟨n⁻¹ • v, fun τ => Real.exp (τ - T) * n, T, by simp [h0], ?_, fun τ hτ =>
    ⟨hT₁ τ (by linarith), ?_⟩, fun τ _ => mul_pos (Real.exp_pos _) hn0, fun s _ t _ hst =>
      mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) hn0⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
    rw [hn, inv_pow, Real.sq_sqrt hvpos.le, inv_mul_cancel₀ hvpos.ne']
  · rw [hxτ τ hτ, smul_smul, mul_assoc, mul_inv_cancel₀ hn0.ne', mul_one]

/-- In the open set `N` the closed set `C` consists of the trajectory `c` of `w` from the saddle
`a` of index one towards the point `b` and of these two ends, and the height `f`, with
differential `df`, increases along `w` off them and along `c`. -/
structure IsSaddleTrajectory (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ)
    (df : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ) (N C : Set M) (a b : M) (c : ℝ → M) : Prop where
  isOpen : IsOpen N
  isInteriorPoint : ∀ q ∈ N, (𝓡∂ 3).IsInteriorPoint q
  hasStandardZero : HasStandardZero w a 1
  isCurve : IsMIntegralCurve c w
  tendsto : Tendsto c atBot (𝓝 a)
  mem : a ∈ N
  range_subset : range c ⊆ N
  inter_subset : C ∩ N ⊆ insert a (insert b (range c))
  strictMono : StrictMono (f ∘ c)
  lt_end : ∀ t, f (c t) < f b
  pos : ∀ q ∈ N, q ≠ a → q ≠ b → 0 < df q (w q)

variable {f : M → ℝ} {df : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ} {N C : Set M}

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The saddle lies below the trajectory. -/
theorem IsSaddleTrajectory.lt (h : IsSaddleTrajectory w f df N C a b c) (hf : Continuous f)
    (t : ℝ) : f a < f (c t) := by
  refine lt_of_le_of_lt (le_of_tendsto ((hf.tendsto a).comp h.tendsto) ?_)
    (h.strictMono (show t - 1 < t by linarith))
  exact (eventually_le_atBot (t - 1)).mono fun s hs => h.strictMono.monotone hs

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- In `N` the set `C` meets the level of each point of the trajectory in that point only. -/
theorem IsSaddleTrajectory.eq_of_height_eq (h : IsSaddleTrajectory w f df N C a b c)
    (hf : Continuous f) {q : M} (hqC : q ∈ C) (hqN : q ∈ N) {t : ℝ} (ht : f q = f (c t)) :
    q = c t := by
  rcases h.inter_subset ⟨hqC, hqN⟩ with rfl | rfl | ⟨s, rfl⟩
  · exact absurd ht (h.lt hf t).ne
  · exact absurd ht (h.lt_end t).ne'
  · rw [h.strictMono.injective (show (f ∘ c) s = (f ∘ c) t from ht)]

/-- **The index at a crossing.**  For data on `V₀` around `c 0` whose level function changes sign
along `c` at `0` from minus to plus, a modification of `w` in a small neighbourhood of `C` has
index `-1` on the level near `c 0`. -/
theorem exists_nhd_fieldIndex_crossing (h : IsSaddleTrajectory w f df N C a b c) (hC : IsClosed C)
    (hf : Continuous f)
    (hdf : Continuous fun p : TangentBundle (𝓡∂ 3) M => df p.1 p.2)
    (hwc : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    {L₀ LB : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] Fin 3 → ℝ} {V₀ VB : Set M} {ψ : M → ℝ}
    {ν : ∀ q : M, TangentSpace (𝓡∂ 3) q} {ℓ : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ}
    (hL₀ : Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o V₀ L₀)
    (hd : IsFieldData V₀ w ψ ν ℓ) (h₀ : c 0 ∈ V₀)
    (hsign : ∀ᶠ τ in 𝓝 0, (τ < 0 → ψ (c τ) < 0) ∧ (0 < τ → 0 < ψ (c τ)))
    (hLB : Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o VB LB)
    (hVB : range c ⊆ VB) {U : Set M} (hU : U ∈ 𝓝 (c 0)) :
    ∃ W : Set M, IsOpen W ∧ c 0 ∈ W ∧ W ⊆ U ∧ IsCompact (closure W) ∧ closure W ⊆ V₀ ∧
      ∃ G₀ : Set M, IsOpen G₀ ∧ C ⊆ G₀ ∧ ∀ u, IsFieldModification G₀ w u →
        fieldIndex finrank_euclideanSpace_fin o L₀ W ψ ν ℓ u = -1 := by
  have hcont : Continuous c := continuous_iff_continuousAt.2 fun t => (h.isCurve t).continuousAt
  -- the saddle box below the crossing and the ray in it
  obtain ⟨e, R, σ, B, hBsub, hB⟩ := exists_isSaddleBox o h.hasStandardZero
    (inter_mem (h.isOpen.mem_nhds h.mem)
      ((isOpen_lt hf continuous_const).mem_nhds (h.lt hf 0)))
  obtain ⟨θ, r, T', hθ0, hθ, hray, hr, hrmono⟩ := exists_ray_centredChart hB h.isCurve h.tendsto
    fun t ht => (h.lt hf t).ne (congrArg f ht).symm
  set T := min T' 0 - 1
  have hTT' : T < T' := by linarith [min_le_left T' 0]
  have hT0 : T < 0 := by linarith [min_le_right T' 0]
  -- where the height is the level
  set V₂ : Set M := VB ∩ N ∩ {q | f a < f q} ∩ {q | f q < f b}
  have hV₂ : IsOpen V₂ := ((hLB.1.inter h.isOpen).inter (isOpen_lt continuous_const hf)).inter
    (isOpen_lt hf continuous_const)
  have hcV₂ : ∀ t, c t ∈ V₂ := fun t => ⟨⟨⟨hVB ⟨t, rfl⟩, h.range_subset ⟨t, rfl⟩⟩, h.lt hf t⟩,
    h.lt_end t⟩
  have hd₂ : IsFieldData V₂ w (fun q => f q - f (c 0)) w df :=
    ⟨hV₂, (hf.sub continuous_const).continuousOn, hwc.continuousOn, hdf.continuousOn, fun q hq =>
      have h1 := h.pos q hq.1.1.2 (fun e => hq.1.2.ne (congrArg f e).symm)
        fun e => hq.2.ne (congrArg f e)
      ⟨h1, h1⟩⟩
  obtain ⟨WC, hWC, hsegWC, hclWC, hWCc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_Icc.image (f := c) hcont) hV₂ (image_subset_iff.2 fun t (_ : t ∈ Icc T 0) => hcV₂ t)
  have hclWCi : ∀ q ∈ closure WC, (𝓡∂ 3).IsInteriorPoint q := fun q hq =>
    h.isInteriorPoint q (hclWC hq).1.1.2
  -- the crossing
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hsign
  set η := ε / 2
  have hη : 0 < η := half_pos hε
  set V₁ : Set M := V₀ ∩ V₂ ∩ {q | f (c (-η)) < f q} ∩ {q | f q < f (c η)}
  have hV₁ : IsOpen V₁ := ((hd.1.inter hV₂).inter (isOpen_lt continuous_const hf)).inter
    (isOpen_lt hf continuous_const)
  have hpV₁ : c 0 ∈ V₁ := ⟨⟨⟨h₀, hcV₂ 0⟩, h.strictMono (neg_lt_zero.2 hη)⟩, h.strictMono hη⟩
  obtain ⟨U', hU'U, hU'o, hpU'⟩ := mem_nhds_iff.1 hU
  obtain ⟨W, hW, hpW, hclW, hWc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    ((hV₁.inter hU'o).inter hWC)
    (singleton_subset_iff.2 ⟨⟨hpV₁, hpU'⟩, hsegWC ⟨0, ⟨hT0.le, le_rfl⟩, rfl⟩⟩)
  have hclW₁ : closure W ⊆ V₁ := fun q hq => (hclW hq).1.1
  have hWi : ∀ q ∈ closure W, (𝓡∂ 3).IsInteriorPoint q := fun q hq =>
    h.isInteriorPoint q (hclW₁ hq).1.1.2.1.1.2
  have hp : c 0 ∈ W := singleton_subset_iff.1 hpW
  have hnear : ∀ q ∈ C, q ∈ closure W → ∃ τ, |τ| < ε ∧ q = c τ := fun q hqC hq => by
    obtain ⟨⟨⟨-, hq2⟩, hlo⟩, hhi⟩ := hclW₁ hq
    rcases h.inter_subset ⟨hqC, hq2.1.1.2⟩ with rfl | rfl | ⟨τ, rfl⟩
    · exact absurd (show f q < f q from hq2.1.2) (lt_irrefl _)
    · exact absurd (show f q < f q from hq2.2) (lt_irrefl _)
    · have hηε : η < ε := half_lt_self hε
      exact ⟨τ, abs_lt.2 ⟨by linarith [h.strictMono.lt_iff_lt.1 hlo],
        by linarith [h.strictMono.lt_iff_lt.1 hhi]⟩, rfl⟩
  have hlev : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ C, q ∈ closure W →
      (1 - s) * ψ q + s * (f q - f (c 0)) = 0 → q = c 0 := fun s hs q hqC hq h0 => by
    obtain ⟨τ, hτ, rfl⟩ := hnear q hqC hq
    obtain ⟨hneg, hpos⟩ := hεs (y := τ) (by rwa [Real.dist_eq, sub_zero])
    rcases lt_trichotomy τ 0 with ht | rfl | ht
    · exfalso
      have a2 : f (c τ) < f (c 0) := h.strictMono ht
      rcases hs.1.eq_or_lt with rfl | hs0
      · linarith [hneg ht]
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (neg_nonneg.2 (hneg ht).le)]
    · rfl
    · exfalso
      have a2 : f (c 0) < f (c τ) := h.strictMono ht
      rcases hs.1.eq_or_lt with rfl | hs0
      · linarith [hpos ht]
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (hpos ht).le]
  have hd₁ : IsFieldData V₁ w ψ ν ℓ :=
    hd.mono hV₁ fun q hq => hq.1.1.1
  have hLB₁ : Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o V₁ LB :=
    hLB.mono hV₁ fun q hq => hq.1.1.2.1.1.1
  -- surface coordinates to those along the trajectory
  obtain ⟨G₁, hG₁, hCG₁, e₁⟩ := exists_nhd_fieldIndex_change (w := w) hC hd₁
    (hL₀.mono hV₁ fun q hq => hq.1.1.1) hLB₁ hW hWc hclW₁ hWi hp
    fun q hqC hq h0 => hlev 0 (by simp) q hqC hq (by simp [h0])
  -- the normal becomes the field
  obtain ⟨G₂, hG₂, hCG₂, e₂⟩ := exists_nhd_fieldIndex_move (w := w) hC hLB₁
    (Ψ := fun p => ψ p.2) (hd₁.2.1.comp continuousOn_snd fun p hp => hp.2) hd₁.2.2.1
    hwc.continuousOn hd₁.2.2.2.1 hd₁.2.2.2.1
    (fun s hs q hq => by
      obtain ⟨a1, a2⟩ := hd₁.2.2.2.2 q (hclW₁ (subset_closure hq))
      rw [← add_smul, sub_add_cancel, one_smul, map_add, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul]
      refine ⟨?_, a2⟩
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using a1
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) a1.le, mul_pos hs0 a2])
    hW hWc hclW₁ hWi fun s _ q hqC hq h0 => hlev 0 (by simp) q hqC hq (by simpa using h0) ▸ hp
  -- the level becomes that of the height
  obtain ⟨G₃, hG₃, hCG₃, e₃⟩ := exists_nhd_fieldIndex_move (w := w) hC hLB₁
    (Ψ := fun p => (1 - p.1) * ψ p.2 + p.1 * (f p.2 - f (c 0)))
    (((continuousOn_const.sub continuousOn_fst).mul
      (hd₁.2.1.comp continuousOn_snd fun p hp => hp.2)).add
        (continuousOn_fst.mul ((hf.comp continuous_snd).sub continuous_const).continuousOn))
    hwc.continuousOn hwc.continuousOn hd₁.2.2.2.1 hdf.continuousOn
    (fun s hs q hq => by
      have a2 := (hd₁.2.2.2.2 q (hclW₁ (subset_closure hq))).2
      have a3 := (hd₂.2.2.2.2 q (hclW₁ (subset_closure hq)).1.1.2).2
      rw [← add_smul, sub_add_cancel, one_smul]
      refine ⟨?_, ?_⟩ <;>
      · show 0 < (1 - s) * ℓ q (w q) + s * df q (w q)
        rcases hs.1.eq_or_lt with rfl | hs0
        · simpa using a2
        · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) a2.le, mul_pos hs0 a3])
    hW hWc hclW₁ hWi fun s hs q hqC hq h0 => hlev s hs q hqC hq h0 ▸ hp
  -- along the trajectory
  have hLB₂ : Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o V₂ LB :=
    hLB.mono hV₂ fun q hq => hq.1.1.1
  have hWWC : W ⊆ WC := fun q hq => (hclW (subset_closure hq)).2
  obtain ⟨G₄, hG₄, hCG₄, e₄⟩ := exists_nhd_fieldIndex_shrink (w := w) hC hd₂ hLB₂ hWC hWCc hclWC
    hclWCi hW (fun q hqC hq h0 => by
      rw [h.eq_of_height_eq hf hqC (hclWC hq).1.1.2 (sub_eq_zero.1 h0)]
      exact hp) hWWC
  obtain ⟨G₅, hG₅, hCG₅, e₅⟩ := exists_nhd_fieldIndex_move (w := w) hC hLB₂
    (Ψ := fun p => f p.2 - f (c (p.1 * T)))
    (((hf.comp continuous_snd).sub
      (hf.comp (hcont.comp (continuous_fst.mul continuous_const)))).continuousOn)
    hwc.continuousOn hwc.continuousOn hdf.continuousOn hdf.continuousOn
    (fun s _ q hq => by
      simp only [← add_smul, sub_add_cancel, one_smul]
      exact hd₂.2.2.2.2 q (hclWC (subset_closure hq)))
    hWC hWCc hclWC hclWCi fun s hs q hqC hq h0 => by
      rw [h.eq_of_height_eq hf hqC (hclWC hq).1.1.2 (sub_eq_zero.1 h0)]
      exact hsegWC ⟨s * T, ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩, rfl⟩
  -- into the box
  obtain ⟨WT, hWT, hcTWT, hWTU, hWTc, hWTB, G₆, hG₆, hCG₆, e₆⟩ :=
    exists_nhd_oppositeIndex_saddle (C := C) (df := df) hB hθ0 hθ hC hTT' hray hr hrmono hf
      (h.strictMono.strictMonoOn _) (h.lt hf T')
      (fun q hq hqle => by
        rcases h.inter_subset ⟨hq.1, (hBsub hq.2).1⟩ with rfl | rfl | ⟨τ, rfl⟩
        · exact Or.inl rfl
        · exact absurd hqle (not_le.2 (h.lt_end T'))
        · exact Or.inr ⟨τ, h.strictMono.le_iff_le.1 hqle, rfl⟩)
      hdf.continuousOn
      (fun q hq hqa => h.pos q (hBsub hq).1 hqa fun e =>
        lt_asymm (h.lt_end 0) (e ▸ (hBsub hq).2))
      hwc (hWC.mem_nhds (hsegWC ⟨T, ⟨le_rfl, hT0.le⟩, rfl⟩))
  have hd₅ : IsFieldData V₂ w (fun q => f q - f (c T)) w df :=
    ⟨hV₂, (hf.sub continuous_const).continuousOn, hd₂.2.2.1, hd₂.2.2.2.1, hd₂.2.2.2.2⟩
  have hclWT₂ : closure WT ⊆ V₂ := (closure_mono hWTU).trans hclWC
  have hlevT : ∀ q ∈ C, q ∈ V₂ → f q - f (c T) = 0 → q = c T := fun q hqC hq h0 =>
    h.eq_of_height_eq hf hqC hq.1.1.2 (sub_eq_zero.1 h0)
  obtain ⟨G₇, hG₇, hCG₇, e₇⟩ := exists_nhd_fieldIndex_shrink (w := w) hC hd₅ hLB₂ hWC hWCc hclWC
    hclWCi hWT (fun q hqC hq h0 => hlevT q hqC (hclWC hq) h0 ▸ hcTWT) hWTU
  obtain ⟨G₈, hG₈, hCG₈, e₈⟩ := exists_nhd_fieldIndex_change (w := w) hC
    (hd₅.mono (hV₂.inter hB.isOpen) inter_subset_left)
    (hLB₂.mono (hV₂.inter hB.isOpen) inter_subset_left)
    (hB.isPositiveCoordinates.mono (hV₂.inter hB.isOpen) inter_subset_right) hWT hWTc
    (fun q hq => ⟨hclWT₂ hq, (hWTB hq).1⟩) (fun q hq => hclWCi q (closure_mono hWTU hq)) hcTWT
    fun q hqC hq h0 => hlevT q hqC (hclWT₂ hq) h0
  refine ⟨W, hW, hp, fun q hq => hU'U (hclW (subset_closure hq)).1.2, hWc,
    fun q hq => (hclW₁ hq).1.1.1,
    G₁ ∩ G₂ ∩ G₃ ∩ G₄ ∩ G₅ ∩ G₆ ∩ G₇ ∩ G₈, ((((((hG₁.inter hG₂).inter hG₃).inter hG₄).inter
      hG₅).inter hG₆).inter hG₇).inter hG₈, subset_inter (subset_inter (subset_inter
        (subset_inter (subset_inter (subset_inter (subset_inter hCG₁ hCG₂) hCG₃) hCG₄) hCG₅)
          hCG₆) hCG₇) hCG₈, fun u hu => ?_⟩
  have k₁ := e₁ u (hu.mono fun q hq => hq.1.1.1.1.1.1.1)
  have k₂ := e₂ u (hu.mono fun q hq => hq.1.1.1.1.1.1.2)
  have k₃ := e₃ u (hu.mono fun q hq => hq.1.1.1.1.1.2)
  have k₄ := e₄ u (hu.mono fun q hq => hq.1.1.1.1.2)
  have k₅ := e₅ u (hu.mono fun q hq => hq.1.1.1.2)
  have k₆ := e₆ u (hu.mono fun q hq => hq.1.1.2)
  have k₇ := e₇ u (hu.mono fun q hq => hq.1.2)
  have k₈ := e₈ u (hu.mono fun q hq => hq.2)
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at k₃ k₅
  rw [← k₁, k₂, k₃, ← k₄, k₅, k₇, ← k₈]
  exact k₆

end Sutured.Outer
