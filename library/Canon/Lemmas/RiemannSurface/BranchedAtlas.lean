/-
The surface with boundary of a space over the disc with branched local parameters.
-/
import Canon.Lemmas.RiemannSurface.DiscBranchedCover
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Surfaces from branched local parameters over the disc

Let `f` map a space to the closed disc so that over the open disc it is locally `z ↦ a + z ^ m`
in some parameter and over the circle it has local sections.  The parameters inside, and the
half-plane coordinates of the values near the circle, are the charts of a Riemann surface with
boundary for which `f` is a nowhere constant map to the disc, with the boundary over the circle.

## Main results

* `DiscBranchedCover.HasBranchedParameters`: the hypothesis.
* `DiscBranchedCover.HasBranchedParameters.exists_borderedRiemannSurface`: the surface.
-/

noncomputable section

open Complex Set Metric Filter Topology
open scoped Manifold ContDiff

namespace DiscBranchedCover

open EuclideanHalfSpace BorderedRiemannSurface

/-- The point of the disc with a given coordinate at the point `c` of the circle. -/
def fromHalfPlane (c z : ℂ) : ℂ := c * (I - z) / (I + z)

theorem I_add_ne_zero {z : ℂ} (hz : 0 ≤ z.im) : I + z ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

/-- The coordinate at `c` inverts `fromHalfPlane`. -/
theorem toHalfPlane_fromHalfPlane {c z : ℂ} (hc : ‖c‖ = 1) (hz : I + z ≠ 0) :
    c + fromHalfPlane c z ≠ 0 ∧ toHalfPlane c (fromHalfPlane c z) = z := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have h1 : c + fromHalfPlane c z = c * (2 * I) / (I + z) := by
    rw [fromHalfPlane, eq_div_iff hz, add_mul, div_mul_cancel₀ _ hz]; ring
  have h2 : c - fromHalfPlane c z = c * (2 * z) / (I + z) := by
    rw [fromHalfPlane, eq_div_iff hz, sub_mul, div_mul_cancel₀ _ hz]; ring
  refine ⟨by rw [h1]; simp [hc0, hz, I_ne_zero], ?_⟩
  rw [toHalfPlane, h1, h2]
  field_simp

/-- `fromHalfPlane` inverts the coordinate at `c`. -/
theorem fromHalfPlane_toHalfPlane {c w : ℂ} (hc : ‖c‖ = 1) (hw : c + w ≠ 0) :
    I + toHalfPlane c w ≠ 0 ∧ fromHalfPlane c (toHalfPlane c w) = w := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have h1 : I + toHalfPlane c w = I * (2 * c) / (c + w) := by
    rw [toHalfPlane, eq_div_iff hw, add_mul, div_mul_cancel₀ _ hw]; ring
  have h2 : I - toHalfPlane c w = I * (2 * w) / (c + w) := by
    rw [toHalfPlane, eq_div_iff hw, sub_mul, div_mul_cancel₀ _ hw]; ring
  refine ⟨by rw [h1]; simp [hc0, hw, I_ne_zero], ?_⟩
  rw [fromHalfPlane, h1, h2]
  field_simp

/-- The half-plane goes to the disc, the real line to the circle and no other point. -/
theorem norm_fromHalfPlane {c z : ℂ} (hc : ‖c‖ = 1) (hz : 0 ≤ z.im) :
    ‖fromHalfPlane c z‖ ≤ 1 ∧ (‖fromHalfPlane c z‖ = 1 ↔ z.im = 0) := by
  obtain ⟨h1, h2⟩ := toHalfPlane_fromHalfPlane hc (I_add_ne_zero hz)
  have hpos : 0 < ‖c + fromHalfPlane c z‖ ^ 2 := by positivity
  have h3 := im_toHalfPlane (w := fromHalfPlane c z) hc
  rw [h2, eq_div_iff hpos.ne'] at h3
  have hn0 := norm_nonneg (fromHalfPlane c z)
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hlt
    nlinarith [mul_nonneg hz hpos.le]
  · rw [h, one_pow, sub_self] at h3
    exact (mul_eq_zero.1 h3).resolve_right hpos.ne'
  · rw [h, zero_mul] at h3
    nlinarith

theorem analyticAt_fromHalfPlane {c z : ℂ} (hz : I + z ≠ 0) :
    AnalyticAt ℂ (fromHalfPlane c) z :=
  (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
    (analyticAt_const.add analyticAt_id) hz

theorem deriv_fromHalfPlane_ne_zero {c z : ℂ} (hc : ‖c‖ = 1) (hz : I + z ≠ 0) :
    deriv (fromHalfPlane c) z ≠ 0 := by
  have h : HasDerivAt (fromHalfPlane c) ((c * -1 * (I + z) - c * (I - z) * 1) / (I + z) ^ 2) z :=
    ((hasDerivAt_id z |>.const_sub I).const_mul c).div ((hasDerivAt_id z).const_add I) hz
  rw [h.deriv, show c * -1 * (I + z) - c * (I - z) * 1 = -(2 * I * c) by ring]
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  simp [hc0, I_ne_zero, hz]

/-- A continuous injective function whose composite with an analytic function, critical at one
point at most, is holomorphic is holomorphic. -/
theorem differentiableOn_of_comp {s : Set ℂ} (hs : IsOpen s) {g k k' : ℂ → ℂ}
    (hg : ContinuousOn g s) (hinj : InjOn g s) (hk : DifferentiableOn ℂ k s)
    (h : ∀ z ∈ s, k' (g z) = k z ∧ AnalyticAt ℂ k' (g z)) {b : ℂ}
    (hb : ∀ z ∈ s, g z ≠ b → deriv k' (g z) ≠ 0) : DifferentiableOn ℂ g s := by
  have hreg : ∀ z ∈ s, g z ≠ b → DifferentiableAt ℂ g z := fun z hz hne => by
    have hst := (h z hz).2.hasStrictDerivAt.hasStrictFDerivAt_equiv (hb z hz hne)
    have hgc : ContinuousAt g z := hg.continuousAt (hs.mem_nhds hz)
    have hl : DifferentiableAt ℂ (hst.localInverse k' _ (g z)) (k z) := by
      rw [← (h z hz).1]
      exact hst.to_localInverse.differentiableAt
    refine (hl.comp z (hk.differentiableAt (hs.mem_nhds hz))).congr_of_eventuallyEq ?_
    filter_upwards [hgc.eventually hst.eventually_left_inverse, hs.mem_nhds hz] with w hw hws
    rw [Function.comp_apply, ← (h w hws).1, hw]
  intro z hz
  by_cases hzb : g z = b
  · refine ((differentiableOn_compl_singleton_and_continuousAt_iff (hs.mem_nhds hz)).1
      ⟨fun w hw => (hreg w hw.1 fun e => hw.2 ?_).differentiableWithinAt,
        hg.continuousAt (hs.mem_nhds hz)⟩) z hz
    exact hinj hw.1 hz (e.trans hzb.symm)
  · exact (hreg z hz hzb).differentiableWithinAt

variable {X : Type*} [TopologicalSpace X]

/-- Over the open disc the map is a power in local parameters and near the circle it has local
sections. -/
structure HasBranchedParameters (f : X → ℂ) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous f
  /-- It takes values in the closed disc. -/
  norm_le : ∀ q, ‖f q‖ ≤ 1
  /-- The parameters over the open disc. -/
  inside : ∀ q, ‖f q‖ < 1 → ∃ (m : ℕ) (r : ℝ) (ψ : ℂ → X), 0 < m ∧ 0 < r ∧
    ContinuousOn ψ (closedBall 0 r) ∧ InjOn ψ (closedBall 0 r) ∧ ψ 0 = q ∧
    IsOpen (ψ '' ball 0 r) ∧
    ∀ z ∈ ball 0 r, f (ψ z) = f q + z ^ m ∧ ‖f q + z ^ m‖ < 1
  /-- The sections near the circle. -/
  circle : ∀ q, ‖f q‖ = 1 → ∃ (r : ℝ) (σ : ℂ → X), 0 < r ∧
    ContinuousOn σ (ball (f q) r ∩ closedBall 0 1) ∧ σ (f q) = q ∧
    IsOpen (σ '' (ball (f q) r ∩ closedBall 0 1)) ∧
    ∀ w ∈ ball (f q) r ∩ closedBall 0 1, f (σ w) = w

/-- The chart is a parameter inside or the coordinate of the value near the circle. -/
def IsParameter (f : X → ℂ) (e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) : Prop :=
  (∃ (m : ℕ) (r : ℝ) (a : ℂ), 0 < m ∧ ∀ v ∈ e.target,
    toComplex v ∈ ball ((2 * r : ℝ) * I) r ∧
      f (e.symm v) = a + (toComplex v - (2 * r : ℝ) * I) ^ m ∧ ‖f (e.symm v)‖ < 1) ∨
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v ∈ e.target, f (e.symm v) = fromHalfPlane c (toComplex v)

variable {f : X → ℂ} {e e' : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}

theorem im_pos_of_mem_ball {r : ℝ} {z : ℂ} (hz : z ∈ ball (((2 * r : ℝ) : ℂ) * I) r) : 0 < z.im := by
  rw [mem_ball, dist_eq] at hz
  have h := (abs_im_le_norm (z - ((2 * r : ℝ) : ℂ) * I)).trans_lt hz
  have h' := abs_lt.1 h
  simp at h'
  linarith [norm_nonneg (z - ((2 * r : ℝ) : ℂ) * I)]

/-- In a chart the map is an analytic function critical at one point at most. -/
theorem IsParameter.exists_model (he : IsParameter f e) :
    ∃ (k : ℂ → ℂ) (b : ℂ), ∀ z : ℂ, 0 ≤ z.im → ofComplex z ∈ e.target →
      f (e.symm (ofComplex z)) = k z ∧ AnalyticAt ℂ k z ∧ (z ≠ b → deriv k z ≠ 0) := by
  rcases he with ⟨m, r, a, hm, h⟩ | ⟨c, hc, h⟩
  · refine ⟨fun z => a + (z - ((2 * r : ℝ) : ℂ) * I) ^ m, ((2 * r : ℝ) : ℂ) * I,
      fun z hz hzt => ⟨?_, by fun_prop, fun hne => ?_⟩⟩
    · rw [(h _ hzt).2.1, toComplex_ofComplex hz]
    · have hd : HasDerivAt (fun w : ℂ => a + (w - ((2 * r : ℝ) : ℂ) * I) ^ m)
          (m * (z - ((2 * r : ℝ) : ℂ) * I) ^ (m - 1)) z := by
        simpa using (((hasDerivAt_id z).sub_const (((2 * r : ℝ) : ℂ) * I)).pow m).const_add a
      rw [hd.deriv]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') (pow_ne_zero _ (sub_ne_zero.2 hne))
  · refine ⟨fromHalfPlane c, 0, fun z hz hzt => ⟨?_, analyticAt_fromHalfPlane (I_add_ne_zero hz),
      fun _ => deriv_fromHalfPlane_ne_zero hc (I_add_ne_zero hz)⟩⟩
    rw [h _ hzt, toComplex_ofComplex hz]

/-- The coordinate is real exactly over the circle. -/
theorem IsParameter.im_eq_zero_iff (he : IsParameter f e) {q : X} (hq : q ∈ e.source) :
    (toComplex (e q)).im = 0 ↔ ‖f q‖ = 1 := by
  rcases he with ⟨m, r, a, hm, h⟩ | ⟨c, hc, h⟩
  · obtain ⟨h1, -, h3⟩ := h _ (e.map_source hq)
    rw [e.left_inv hq] at h3
    exact ⟨fun h0 => absurd h0 (im_pos_of_mem_ball h1).ne', fun h0 => absurd h0 h3.ne⟩
  · have := h _ (e.map_source hq)
    rw [e.left_inv hq] at this
    rw [this]
    exact (norm_fromHalfPlane hc (e q).2).2.symm

/-- Changes of parameters are holomorphic inside. -/
theorem IsParameter.differentiableOn_change (he : IsParameter f e) (he' : IsParameter f e') :
    DifferentiableOn ℂ (fun z => toComplex (e' (e.symm (ofComplex z))))
      {z | 0 < z.im ∧ ofComplex z ∈ (e.symm ≫ₕ e').source} := by
  set s := {z : ℂ | 0 < z.im ∧ ofComplex z ∈ (e.symm ≫ₕ e').source}
  obtain ⟨k, _, hk⟩ := he.exists_model
  obtain ⟨k', b, hk'⟩ := he'.exists_model
  have hs : IsOpen s := (isOpen_lt continuous_const continuous_im).inter
    ((e.symm ≫ₕ e').open_source.preimage continuous_ofComplex)
  refine differentiableOn_of_comp hs (k := k) (k' := k') (b := b) ?_ ?_ (fun z hz => ?_)
    (fun z hz => ?_) fun z hz => ?_
  · exact continuous_toComplex.comp_continuousOn ((e.symm ≫ₕ e').continuousOn.comp
      continuous_ofComplex.continuousOn fun z hz => hz.2)
  · intro z hz w hw hzw
    have h1 : (e.symm ≫ₕ e') (ofComplex z) = (e.symm ≫ₕ e') (ofComplex w) :=
      toComplex_injective hzw
    have := congrArg toComplex ((e.symm ≫ₕ e').injOn hz.2 hw.2 h1)
    rwa [toComplex_ofComplex hz.1.le, toComplex_ofComplex hw.1.le] at this
  · exact ((hk z hz.1.le hz.2.1).2.1).differentiableAt.differentiableWithinAt
  · have h1 : e.symm (ofComplex z) ∈ e'.source := hz.2.2
    have hv := (e' (e.symm (ofComplex z))).2
    have h2 := hk' _ hv (by rw [ofComplex_toComplex]; exact e'.map_source h1)
    rw [ofComplex_toComplex, e'.left_inv h1] at h2
    exact ⟨h2.1.symm.trans (hk z hz.1.le hz.2.1).1, h2.2.1⟩
  · have h1 : e.symm (ofComplex z) ∈ e'.source := hz.2.2
    exact (hk' _ (e' (e.symm (ofComplex z))).2
      (by rw [ofComplex_toComplex]; exact e'.map_source h1)).2.2

/-- The real coordinates of a complex number, in the order of the model half-plane. -/
theorem contDiff_toModel : ContDiff ℝ ∞ fun z : ℂ =>
    (WithLp.toLp 2 ![z.im, z.re] : EuclideanSpace ℝ (Fin 2)) :=
  (contDiff_piLp 2).2 <| Fin.forall_fin_two.2
    ⟨by simpa [Function.comp_def] using! Complex.imCLM.contDiff,
      by simpa [Function.comp_def] using! Complex.reCLM.contDiff⟩

/-- The complex coordinate of the model plane is smooth. -/
theorem contDiff_fromModel : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) => (⟨u 1, u 0⟩ : ℂ) := by
  have : (fun u : EuclideanSpace ℝ (Fin 2) => (⟨u 1, u 0⟩ : ℂ)) =
      ⇑((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (1 : ℂ) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight Complex.I) :=
    funext fun u => by apply Complex.ext <;> simp
  rw [this]
  exact ContinuousLinearMap.contDiff _

/-- Changes of parameters are smooth up to the boundary. -/
theorem IsParameter.contDiffOn_change (he : IsParameter f e) (he' : IsParameter f e') :
    ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 2)) := by
  set g := fun z => toComplex (e' (e.symm (ofComplex z)))
  rintro u₀ ⟨hu₀, hr₀⟩
  have hval : ∀ u ∈ range (𝓡∂ 2), toComplex ((𝓡∂ 2).symm u) = (⟨u 1, u 0⟩ : ℂ) ∧
      ofComplex ⟨u 1, u 0⟩ = (𝓡∂ 2).symm u := fun u hu => by
    have h := (𝓡∂ 2).right_inv hu
    simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
    have h' : toComplex ((𝓡∂ 2).symm u) = (⟨u 1, u 0⟩ : ℂ) := by rw [toComplex, h]
    exact ⟨h', by rw [← h', ofComplex_toComplex]⟩
  have heq : ∀ u ∈ range (𝓡∂ 2),
      ((𝓡∂ 2) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 2).symm) u =
        (WithLp.toLp 2 ![(g ⟨u 1, u 0⟩).im, (g ⟨u 1, u 0⟩).re] : EuclideanSpace ℝ (Fin 2)) := by
    intro u hu
    show (e' (e.symm ((𝓡∂ 2).symm u))).val = _
    simp only [g, (hval u hu).2]
    exact PiLp.ext <| Fin.forall_fin_two.2 ⟨by simp [toComplex], by simp [toComplex]⟩
  -- a holomorphic function on a neighbourhood agreeing with the change
  suffices H : ∃ O G, IsOpen O ∧ (⟨u₀ 1, u₀ 0⟩ : ℂ) ∈ O ∧ DifferentiableOn ℂ G O ∧
      ∀ z ∈ O, 0 ≤ z.im → ofComplex z ∈ (e.symm ≫ₕ e').source → g z = G z by
    obtain ⟨O, G, hO, h0, hG, hGg⟩ := H
    have hG' : ContDiffOn ℝ ∞ G O := (hG.contDiffOn hO).restrict_scalars ℝ
    have hc : ContDiffWithinAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) =>
        (WithLp.toLp 2 ![(G ⟨u 1, u 0⟩).im, (G ⟨u 1, u 0⟩).re] : EuclideanSpace ℝ (Fin 2)))
        ((fun u : EuclideanSpace ℝ (Fin 2) => (⟨u 1, u 0⟩ : ℂ)) ⁻¹' O) u₀ :=
      (contDiff_toModel.comp_contDiffOn (hG'.comp contDiff_fromModel.contDiffOn
        fun _ h => h)) u₀ h0
    have hnhds : (fun u : EuclideanSpace ℝ (Fin 2) => (⟨u 1, u 0⟩ : ℂ)) ⁻¹' O ∈ 𝓝 u₀ :=
      (hO.preimage contDiff_fromModel.continuous).mem_nhds h0
    refine (hc.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hnhds)).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnhds] with u hu huO
      rw [heq u hu.2, hGg _ huO
        (show (0 : ℝ) ≤ (⟨u 1, u 0⟩ : ℂ).im by rw [← (hval u hu.2).1]; exact ((𝓡∂ 2).symm u).2)
        (by rw [(hval u hu.2).2]; exact hu.1)]
    · rw [heq u₀ hr₀, hGg _ h0 (by rw [← (hval u₀ hr₀).1]; exact ((𝓡∂ 2).symm u₀).2)
        (by rw [(hval u₀ hr₀).2]; exact hu₀)]
  set z₀ : ℂ := ⟨u₀ 1, u₀ 0⟩
  have hz₀ : 0 ≤ z₀.im := by
    show (0 : ℝ) ≤ (⟨u₀ 1, u₀ 0⟩ : ℂ).im
    rw [← (hval u₀ hr₀).1]
    exact ((𝓡∂ 2).symm u₀).2
  have hz₀s : ofComplex z₀ ∈ (e.symm ≫ₕ e').source := by rw [(hval u₀ hr₀).2]; exact hu₀
  rcases hz₀.lt_or_eq with hpos | h0
  · exact ⟨_, g, (isOpen_lt continuous_const continuous_im).inter
      ((e.symm ≫ₕ e').open_source.preimage continuous_ofComplex), ⟨hpos, hz₀s⟩,
      he.differentiableOn_change he', fun _ _ _ _ => rfl⟩
  -- on the real line both charts are coordinates near the circle
  rcases he with ⟨m, r, a, -, h⟩ | ⟨c, hc, h⟩
  · have h1 := im_pos_of_mem_ball (h _ hz₀s.1).1
    rw [toComplex_ofComplex hz₀] at h1
    exact absurd h0 h1.ne
  rcases he' with ⟨m, r, a, -, h'⟩ | ⟨c', hc', h'⟩
  · have hp : e.symm (ofComplex z₀) ∈ e'.source := hz₀s.2
    obtain ⟨-, -, h3⟩ := h' _ (e'.map_source hp)
    rw [e'.left_inv hp, h _ hz₀s.1, toComplex_ofComplex hz₀,
      (norm_fromHalfPlane hc hz₀).2.2 h0.symm] at h3
    exact absurd h3 (lt_irrefl _)
  have key : ∀ z : ℂ, 0 ≤ z.im → ofComplex z ∈ (e.symm ≫ₕ e').source →
      c' + fromHalfPlane c z ≠ 0 ∧ g z = toHalfPlane c' (fromHalfPlane c z) := fun z hz hzs => by
    have hp : e.symm (ofComplex z) ∈ e'.source := hzs.2
    have h2 := h' _ (e'.map_source hp)
    rw [e'.left_inv hp, h _ hzs.1, toComplex_ofComplex hz] at h2
    have hv : 0 ≤ (toComplex (e' (e.symm (ofComplex z)))).im := (e' _).2
    obtain ⟨h3, h4⟩ := toHalfPlane_fromHalfPlane hc' (I_add_ne_zero hv)
    rw [← h2] at h3 h4
    exact ⟨h3, h4.symm⟩
  refine ⟨{z | I + z ≠ 0 ∧ c' + fromHalfPlane c z ≠ 0},
    fun z => toHalfPlane c' (fromHalfPlane c z), ?_,
    ⟨I_add_ne_zero hz₀, (key z₀ hz₀ hz₀s).1⟩, fun z hz => ?_, fun z _ hz hzs => (key z hz hzs).2⟩
  · exact ContinuousOn.isOpen_inter_preimage
      (fun z hz => (continuousAt_const.add (analyticAt_fromHalfPlane hz).continuousAt).continuousWithinAt)
      (isOpen_ne_fun (by fun_prop) continuous_const) isOpen_ne
  · have h1 := (analyticAt_fromHalfPlane (c := c) hz.1).differentiableAt
    exact (((h1.const_sub c').const_mul I).div (h1.const_add c') hz.2).differentiableWithinAt

namespace HasBranchedParameters

variable [T2Space X] (h : HasBranchedParameters f)
include h

/-- Every point has a chart of either kind. -/
theorem exists_parameter (q : X) : ∃ e, q ∈ e.source ∧ IsParameter f e := by
  rcases (h.norm_le q).lt_or_eq with hlt | heq
  · obtain ⟨m, r, ψ, hm, hr, hψc, hψi, hψ0, hopen, hψ⟩ := h.inside q hlt
    have : Nonempty X := ⟨q⟩
    set c : ℂ := ((2 * r : ℝ) : ℂ) * I
    let E : OpenPartialHomeomorph ℂ X :=
      OpenPartialHomeomorph.ofContinuousOpenRestrict
        ((hψi.mono ball_subset_closedBall).toPartialEquiv ψ (ball 0 r))
        (hψc.mono ball_subset_closedBall) (by
          intro V hV
          obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
          have hcl : IsClosed (ψ '' (closedBall 0 r \ O)) :=
            (((isCompact_closedBall 0 r).diff hO).image_of_continuousOn
              (hψc.mono sdiff_subset)).isClosed
          convert hopen.sdiff hcl using 1
          ext p
          constructor
          · rintro ⟨⟨z, hz⟩, hzO, rfl⟩
            refine ⟨⟨z, hz, rfl⟩, ?_⟩
            rintro ⟨w, ⟨hw, hwO⟩, hwz⟩
            exact hwO (hψi hw (ball_subset_closedBall hz) hwz ▸ hzO)
          · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
            exact ⟨⟨z, hz⟩, by_contra fun hzO => hnot ⟨z, ⟨ball_subset_closedBall hz, hzO⟩, rfl⟩,
              rfl⟩) isOpen_ball
    let P : OpenPartialHomeomorph ℂ (EuclideanHalfSpace 2) :=
      { toFun := fun z => ofComplex (z + c)
        invFun := fun v => toComplex v - c
        source := ball 0 r
        target := toComplex ⁻¹' ball c r
        map_source' := fun z hz => by
          have hz' : z + c ∈ ball c r := by simpa [mem_ball, dist_eq] using hz
          show toComplex (ofComplex (z + c)) ∈ ball c r
          rwa [toComplex_ofComplex (im_pos_of_mem_ball hz').le]
        map_target' := fun v hv => by simpa [mem_ball, dist_eq] using hv
        left_inv' := fun z hz => by
          have hz' : z + c ∈ ball c r := by simpa [mem_ball, dist_eq] using hz
          rw [toComplex_ofComplex (im_pos_of_mem_ball hz').le, add_sub_cancel_right]
        right_inv' := fun v _ => by rw [sub_add_cancel, ofComplex_toComplex]
        open_source := isOpen_ball
        open_target := isOpen_ball.preimage continuous_toComplex
        continuousOn_toFun := (continuous_ofComplex.comp (by fun_prop)).continuousOn
        continuousOn_invFun := (continuous_toComplex.sub continuous_const).continuousOn }
    have hq : q ∈ E.target := ⟨0, mem_ball_self hr, hψ0⟩
    refine ⟨E.symm.trans P, ⟨hq, E.map_target hq⟩, .inl ⟨m, r, f q, hm, fun v hv => ?_⟩⟩
    obtain ⟨hv1, hv2⟩ := hv
    have hv' : toComplex v - c ∈ ball 0 r := hv2
    exact ⟨hv1, (hψ _ hv').1, by
      show ‖f (ψ (toComplex v - c))‖ < 1
      rw [(hψ _ hv').1]
      exact (hψ _ hv').2⟩
  · obtain ⟨r, σ, hr, hσc, hσ0, hopen, hσ⟩ := h.circle q heq
    set c := f q
    set r' := min r 1 with hr'
    have hr'0 : 0 < r' := lt_min hr one_pos
    have hcw : ∀ w ∈ ball c r', c + w ≠ 0 := fun w hw h0 => by
      have : w - c = -(2 * c) := by linear_combination h0
      rw [mem_ball, dist_eq, this, norm_neg, norm_mul, heq] at hw
      simp [hr'] at hw
    have hsub : ball c r' ∩ closedBall 0 1 ⊆ ball c r ∩ closedBall 0 1 :=
      inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))
    have hto : ∀ w ∈ ball c r' ∩ closedBall (0 : ℂ) 1, 0 ≤ (toHalfPlane c w).im := fun w hw => by
      rw [im_toHalfPlane heq]
      have := mem_closedBall_zero_iff.1 hw.2
      exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
    have hfrom : ∀ v : EuclideanHalfSpace 2, fromHalfPlane c (toComplex v) ∈ ball c r' →
        fromHalfPlane c (toComplex v) ∈ ball c r' ∩ closedBall 0 1 := fun v hv =>
      ⟨hv, mem_closedBall_zero_iff.2 (norm_fromHalfPlane heq v.2).1⟩
    have hcont : Continuous fun v : EuclideanHalfSpace 2 => fromHalfPlane c (toComplex v) :=
      continuous_iff_continuousAt.2 fun v =>
        (analyticAt_fromHalfPlane (I_add_ne_zero v.2)).continuousAt.comp
          continuous_toComplex.continuousAt
    let e : OpenPartialHomeomorph X (EuclideanHalfSpace 2) :=
      { toFun := fun p => ofComplex (toHalfPlane c (f p))
        invFun := fun v => σ (fromHalfPlane c (toComplex v))
        source := σ '' (ball c r ∩ closedBall 0 1) ∩ f ⁻¹' ball c r'
        target := (fun v => fromHalfPlane c (toComplex v)) ⁻¹' ball c r'
        map_source' := fun p hp => by
          have hp' : f p ∈ ball c r' ∩ closedBall 0 1 :=
            ⟨hp.2, mem_closedBall_zero_iff.2 (h.norm_le p)⟩
          show fromHalfPlane c (toComplex (ofComplex (toHalfPlane c (f p)))) ∈ ball c r'
          rw [toComplex_ofComplex (hto _ hp'), (fromHalfPlane_toHalfPlane heq (hcw _ hp.2)).2]
          exact hp.2
        map_target' := fun v hv => ⟨⟨_, hsub (hfrom v hv), rfl⟩, by
          rw [mem_preimage, hσ _ (hsub (hfrom v hv))]
          exact hv⟩
        left_inv' := fun p hp => by
          obtain ⟨⟨w, hw, rfl⟩, hp2⟩ := hp
          rw [mem_preimage, hσ w hw] at hp2
          simp only [hσ w hw]
          rw [toComplex_ofComplex (hto _ ⟨hp2, hw.2⟩),
            (fromHalfPlane_toHalfPlane heq (hcw _ hp2)).2]
        right_inv' := fun v hv => by
          simp only [hσ _ (hsub (hfrom v hv))]
          rw [(toHalfPlane_fromHalfPlane heq (I_add_ne_zero v.2)).2, ofComplex_toComplex]
        open_source := hopen.inter (isOpen_ball.preimage h.continuous)
        open_target := isOpen_ball.preimage hcont
        continuousOn_toFun := fun p hp =>
          (continuous_ofComplex.continuousAt.comp
            ((continuousAt_const.mul (continuousAt_const.sub h.continuous.continuousAt)).div
              (continuousAt_const.add h.continuous.continuousAt)
              (hcw _ hp.2))).continuousWithinAt
        continuousOn_invFun := hσc.comp hcont.continuousOn fun v hv => hsub (hfrom v hv) }
    refine ⟨e, ⟨⟨c, ⟨mem_ball_self hr, mem_closedBall_zero_iff.2 heq.le⟩, hσ0⟩,
      mem_ball_self hr'0⟩, .inr ⟨c, heq, fun v hv => hσ _ (hsub (hfrom v hv))⟩⟩

/-- **The surface of branched parameters.**  The charts make the space a Riemann surface with
boundary over which the map is a nowhere constant map to the disc, with the boundary over the
circle. -/
theorem exists_borderedRiemannSurface :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) X, BorderedRiemannSurface X ∧ IsDiscMap f ∧
      IsNowhereConstant f ∧ ∀ q, q ∈ (𝓡∂ 2).boundary X ↔ ‖f q‖ = 1 := by
  choose ch hch using h.exists_parameter
  let C : ChartedSpace (EuclideanHalfSpace 2) X :=
    { atlas := {e | IsParameter f e}
      chartAt := ch
      mem_chart_source := fun q => (hch q).1
      chart_mem_atlas := fun q => (hch q).2 }
  have hM : IsManifold (𝓡∂ 2) ∞ X := isManifold_of_contDiffOn _ _ _
    fun e e' (he : IsParameter f e) (he' : IsParameter f e') => he.contDiffOn_change he'
  have hB : BorderedRiemannSurface X :=
    { toIsManifold := hM
      toT2Space := inferInstance
      isHolomorphicInside := fun e (he : IsParameter f e) e' (he' : IsParameter f e') =>
        he.differentiableOn_change he' }
  have hbd : ∀ q, q ∈ (𝓡∂ 2).boundary X ↔ ‖f q‖ = 1 := fun q =>
    (coord_im_eq_zero_iff (chart_mem_atlas _ q) (mem_chart_source _ q)).symm.trans
      ((hch q).2.im_eq_zero_iff (hch q).1)
  refine ⟨C, hB, ⟨h.continuous, fun e (he : IsParameter f e) => ?_, h.norm_le,
    fun q hq => (hbd q).1 hq⟩, fun q hq => ?_, hbd⟩
  · obtain ⟨k, _, hk⟩ := he.exists_model
    refine fun z hz => (hk z hz.1.le hz.2).2.1.differentiableAt.differentiableWithinAt.congr
      (fun w hw => (hk w hw.1.le hw.2).1) (hk z hz.1.le hz.2).1
  · rcases (h.norm_le q).lt_or_eq with hlt | heq
    · obtain ⟨m, r, ψ, hm, hr, hψc, -, hψ0, -, hψ⟩ := h.inside q hlt
      have hca : ContinuousAt ψ 0 := hψc.continuousAt (closedBall_mem_nhds 0 hr)
      rw [← hψ0] at hq
      have hev := (hca.eventually hq).and (ball_mem_nhds (0 : ℂ) hr)
      obtain ⟨z, ⟨hz, hzr⟩, hz0⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
          (f := 𝓝[≠] (0 : ℂ))
      rw [(hψ z hzr).1, hψ0, add_eq_left, pow_eq_zero_iff hm.ne'] at hz
      exact hz0 hz
    · obtain ⟨r, σ, hr, hσc, hσ0, -, hσ⟩ := h.circle q heq
      set c := f q
      have hcm : c ∈ ball c r ∩ closedBall (0 : ℂ) 1 :=
        ⟨mem_ball_self hr, mem_closedBall_zero_iff.2 heq.le⟩
      have hev : ∀ᶠ w in 𝓝[ball c r ∩ closedBall 0 1] c, w = c := by
        have h1 := hσc c hcm
        rw [ContinuousWithinAt, hσ0] at h1
        filter_upwards [h1.eventually hq, self_mem_nhdsWithin] with w hw hws
        rwa [hσ w hws] at hw
      obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 hev
      set t := min (min δ r) 1 / 2 with ht
      have ht0 : 0 < t := by positivity
      have ht1 : t < δ ∧ t < r ∧ t < 1 := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [ht] <;>
          linarith [min_le_left (min δ r) 1, min_le_right (min δ r) 1, min_le_left δ r,
            min_le_right δ r]
      have hw : ((1 - t : ℝ) : ℂ) * c - c = -((t : ℂ) * c) := by push_cast; ring
      have hd : dist (((1 - t : ℝ) : ℂ) * c) c = t := by
        rw [dist_eq, hw, norm_neg, norm_mul, heq, mul_one, norm_real, Real.norm_of_nonneg ht0.le]
      have := hδs ⟨mem_ball.2 (hd.trans_lt ht1.1), mem_ball.2 (hd.trans_lt ht1.2.1),
        mem_closedBall_zero_iff.2 (by
          rw [norm_mul, heq, mul_one, norm_real, Real.norm_of_nonneg (by linarith [ht1.2.2])]
          linarith)⟩
      rw [mem_ofPred_eq] at this
      rw [this, dist_self] at hd
      linarith

end HasBranchedParameters

end DiscBranchedCover

end
