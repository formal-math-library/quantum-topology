import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The flow near a linear zero

Near a linear zero the flow is, read in the chart, the flow of the linear field, for as long as
both ends of the orbit segment lie in a box about the origin: each coordinate is monotone along
the segment, so the segment stays in the box. An orbit tends to the zero as time grows exactly
when it enters the box with all coordinates of positive rate zero.

## Main results

* `IsLinearChart.flow_eq`: the flow in a box is linear;
* `IsLinearChart.tendsto_atTop_iff`, `IsLinearChart.tendsto_atBot_iff`.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ}

/-- The flow of the linear field with `i` rates `-1` and the others `1`. -/
def linFlow (i : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun l => exp (morseSign i l * t) * y l

/-- The closed cube of radius `r` about the origin. -/
def coordBox (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ l, |y l| ≤ r}

variable {i : ℕ}

/-- A coordinate of the linear flow. -/
@[simp]
theorem linFlow_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    linFlow i t y l = exp (morseSign i l * t) * y l := rfl

/-- The linear flow at time zero is the identity. -/
@[simp]
theorem linFlow_zero (y : EuclideanSpace ℝ (Fin n)) : linFlow i 0 y = y := by
  ext l; simp

/-- The linear flow is a one-parameter group. -/
theorem linFlow_add (s t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    linFlow i (s + t) y = linFlow i s (linFlow i t y) := by
  ext l; simp only [linFlow_apply, mul_add, exp_add]; ring

/-- The sign of a rate is `1` or `-1`. -/
theorem morseSign_eq_or (i : ℕ) (l : Fin n) :
    (morseSign i l : ℝ) = -1 ∨ (morseSign i l : ℝ) = 1 := by
  unfold morseSign; split_ifs <;> simp

/-- The velocity of the linear flow. -/
theorem hasDerivAt_linFlow (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s => linFlow i s y)
      (WithLp.toLp 2 fun l => morseSign i l * linFlow i t y l) t := by
  have h : HasDerivAt (fun s l => exp (morseSign i l * s) * y l)
      (fun l => morseSign i l * linFlow i t y l) t := hasDerivAt_pi.2 fun l => by
    refine (((hasDerivAt_id t).const_mul (morseSign i l)).exp.mul_const (y l)).congr_deriv ?_
    simp [mul_assoc, mul_comm]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- The linear flow is smooth in time and point together. -/
theorem contDiff_linFlow :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin n) => linFlow i q.1 q.2 := by
  refine (contDiff_piLp 2).2 fun l => ?_
  simp only [linFlow_apply]
  exact ((contDiff_const.mul contDiff_fst).exp).mul ((contDiff_piLp 2).1 contDiff_snd l)

/-- If the ends of a segment of a linear orbit lie in a cube, so does the segment. -/
theorem linFlow_mem_coordBox {r s t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (h0 : y ∈ coordBox r) (h1 : linFlow i t y ∈ coordBox r) (hs : s ∈ uIcc 0 t) :
    linFlow i s y ∈ coordBox r := fun l => by
  have hz : morseSign i l * s ∈ uIcc 0 (morseSign i l * t) := by
    rcases morseSign_eq_or i l with e | e <;> rw [e]
    · rw [mem_uIcc] at hs ⊢
      rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact .inr ⟨by linarith, by linarith⟩
      · exact .inl ⟨by linarith, by linarith⟩
    · simpa using hs
  have hle : exp (morseSign i l * s) ≤ max 1 (exp (morseSign i l * t)) := by
    rw [← exp_zero, ← exp_monotone.map_max]
    exact exp_le_exp.2 hz.2
  rw [linFlow_apply, abs_mul, abs_exp]
  refine (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans ?_
  rw [max_mul_of_nonneg _ _ (abs_nonneg _), one_mul]
  exact max_le (h0 l) (by simpa [abs_mul] using h1 l)

/-- Cubes about the origin of small radius lie in a given neighbourhood of it. -/
theorem exists_coordBox_subset {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 0) :
    ∃ r, 0 < r ∧ coordBox r ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε / (n + 1), by positivity, fun y hy => hball ?_⟩
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' hε]
  calc ∑ l, ‖y l‖ ^ 2 ≤ ∑ _l : Fin n, (ε / (n + 1)) ^ 2 :=
        Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (hy l) 2
    _ = n * (ε / (n + 1)) ^ 2 := by simp
    _ < (n + 1) ^ 2 * (ε / (n + 1)) ^ 2 := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        nlinarith [sq_nonneg (n : ℝ)]
    _ = ε ^ 2 := by field_simp

/-- A cube about the origin is a neighbourhood of it. -/
theorem coordBox_mem_nhds {r : ℝ} (hr : 0 < r) :
    coordBox r ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
  Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) fun y hy l =>
    ((PiLp.norm_apply_le y l).trans (mem_ball_zero_iff.1 hy).le)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A chart centred at `p` in which the field is linear with `i` rates `-1`. -/
structure IsLinearChart (X : M → EuclideanSpace ℝ (Fin n)) (p : M) (i : ℕ)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop where
  mem_atlas : φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M
  mem_source : p ∈ φ.source
  map_center : φ p = 0
  differential_apply : ∀ x ∈ φ.source, ∀ l,
    differential (𝓡 n) (𝓡 n) φ x (X x) l = morseSign i l * φ x l

/-- A linear zero has a chart in which the field is linear. -/
theorem IsLinearZero.exists_chart {X : M → EuclideanSpace ℝ (Fin n)} {p : M}
    (h : IsLinearZero X p i) : ∃ φ, IsLinearChart X p i φ := by
  obtain ⟨-, φ, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨φ, h₁, h₂, h₃, h₄⟩

variable [IsManifold (𝓡 n) ∞ M] {X : M → EuclideanSpace ℝ (Fin n)} {p : M}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

namespace IsLinearChart

omit [IsManifold (𝓡 n) ∞ M] in
/-- The chart is a differentiable partial homeomorphism. -/
theorem mdifferentiable (hc : IsLinearChart X p i φ) : φ.MDifferentiable (𝓡 n) (𝓡 n) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas hc.mem_atlas).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).mdifferentiableOn (by simp)⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- The inverse chart carries orbits of the linear field to integral curves. -/
theorem hasMFDerivAt_symm_linFlow (hc : IsLinearChart X p i φ) {y : EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (ht : linFlow i t y ∈ φ.target) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun s => φ.symm (linFlow i s y)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ.symm (linFlow i t y)))) := by
  set z := linFlow i t y
  have hx : φ.symm z ∈ φ.source := φ.map_target ht
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun s => linFlow i s y) t
      (ContinuousLinearMap.toSpanSingleton ℝ
        (WithLp.toLp 2 fun l => morseSign i l * z l : EuclideanSpace ℝ (Fin n))) :=
    ((hasDerivAt_linFlow y t).hasFDerivAt).hasMFDerivAt
  have h2 := (hc.mdifferentiable.mdifferentiableAt_symm ht).hasMFDerivAt.comp t h1
  have hv : differential (𝓡 n) (𝓡 n) φ.symm z (WithLp.toLp 2 fun l => morseSign i l * z l) =
      X (φ.symm z) := by
    have e : (WithLp.toLp 2 fun l => morseSign i l * z l : EuclideanSpace ℝ (Fin n)) =
        differential (𝓡 n) (𝓡 n) φ (φ.symm z) (X (φ.symm z)) := by
      ext l; rw [hc.differential_apply _ hx l, φ.right_inv ht]
    have h3 := DFunLike.congr_fun (hc.mdifferentiable.symm_comp_deriv hx) (X (φ.symm z))
    rw [φ.right_inv ht] at h3
    rw [e]
    exact h3
  refine h2.congr_mfderiv (ContinuousLinearMap.ext fun c : ℝ => ?_)
  change differential (𝓡 n) (𝓡 n) φ.symm z
    (c • (WithLp.toLp 2 fun l => morseSign i l * z l : EuclideanSpace ℝ (Fin n))) = _
  rw [map_smul, hv]
  rfl

variable {flow : ℝ → M → M}

/-- The inverse chart commutes with the flows, for segments whose ends lie in a cube in the
target. -/
theorem flow_symm [T2Space M] (hc : IsLinearChart X p i φ) (hF : IsFlowOf flow X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {r t : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hr : coordBox r ⊆ φ.target)
    (h0 : y ∈ coordBox r) (h1 : linFlow i t y ∈ coordBox r) :
    flow t (φ.symm y) = φ.symm (linFlow i t y) := by
  have hc' : Continuous fun s => linFlow i s y :=
    (contDiff_linFlow (i := i)).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := t)).exists_thickening_subset_open
    (φ.open_target.preimage hc') fun s hs => hr (linFlow_mem_coordBox h0 h1 hs)
  have hIoo : Ioo (min 0 t - δ) (max 0 t + δ) ⊆ {s | linFlow i s y ∈ φ.target} := fun s hs => by
    refine hsub (Metric.mem_thickening_iff.2
      ⟨max (min 0 t) (min s (max 0 t)), ⟨le_max_left _ _, ?_⟩, ?_⟩)
    · exact max_le min_le_max (min_le_right _ _)
    · rw [Real.dist_eq, abs_lt]
      rcases le_total s (max 0 t) with h | h
      · rw [min_eq_left h]
        rcases le_total (min 0 t) s with h' | h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith [hs.1]
      · rw [min_eq_right h, max_eq_right (min_le_max)]
        constructor <;> linarith [hs.2]
  have h0mem : (0 : ℝ) ∈ Ioo (min 0 t - δ) (max 0 t + δ) :=
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
  refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0mem
    (hX.of_le (by simp)) ((hF.isIntegralCurve _).isMIntegralCurveOn _)
    (fun s hs => (hc.hasMFDerivAt_symm_linFlow (hIoo hs)).hasMFDerivWithinAt)
    (by simp [hF.map_zero]) ⟨?_, ?_⟩
  · linarith [min_le_right (0 : ℝ) t]
  · linarith [le_max_right (0 : ℝ) t]

/-- In a cube in the target the flow is linear in the chart. -/
theorem flow_eq [T2Space M] (hc : IsLinearChart X p i φ) (hF : IsFlowOf flow X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {r t : ℝ} {x : M} (hr : coordBox r ⊆ φ.target) (hx : x ∈ φ.source)
    (h0 : φ x ∈ coordBox r) (h1 : linFlow i t (φ x) ∈ coordBox r) :
    flow t x = φ.symm (linFlow i t (φ x)) := by
  conv_lhs => rw [← φ.left_inv hx]
  exact hc.flow_symm hF hX hr h0 h1

/-- The zero is fixed by the flow. -/
theorem flow_center [T2Space M] (hc : IsLinearChart X p i φ) (hF : IsFlowOf flow X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (t : ℝ) : flow t p = p := by
  obtain ⟨r, hr0, hr⟩ := exists_coordBox_subset (φ.open_target.mem_nhds
    (hc.map_center ▸ φ.map_source hc.mem_source))
  have hz : (0 : EuclideanSpace ℝ (Fin n)) ∈ coordBox r := fun l => by simpa using hr0.le
  have e : linFlow i t (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext l; simp
  rw [hc.flow_eq hF hX hr hc.mem_source (hc.map_center ▸ hz) (by rwa [hc.map_center, e]),
    hc.map_center, e, ← hc.map_center, φ.left_inv hc.mem_source]

/-- An orbit, run in the direction `d = ±1`, tends to the zero exactly when it meets the cube
with all coordinates that grow in that direction zero. -/
theorem tendsto_iff [T2Space M] (hc : IsLinearChart X p i φ) (hF : IsFlowOf flow X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {r d : ℝ} (hd : d = 1 ∨ d = -1) (hr0 : 0 < r) (hr : coordBox r ⊆ φ.target) {x : M} :
    Tendsto (fun t => flow (d * t) x) atTop (𝓝 p) ↔ ∃ t, flow t x ∈ φ.source ∧
      φ (flow t x) ∈ coordBox r ∧ ∀ l, morseSign i l = d → φ (flow t x) l = 0 := by
  have hdd : d * d = 1 := by rcases hd with e | e <;> simp [e]
  have hsign : ∀ l : Fin n, morseSign i l ≠ d → morseSign i l * d = -1 := fun l hl => by
    rcases morseSign_eq_or i l with e | e <;> rcases hd with e' | e' <;>
      simp [e, e'] at hl ⊢
  constructor
  · intro h
    have hcm : Tendsto (fun t => φ (flow (d * t) x)) atTop (𝓝 0) :=
      hc.map_center ▸ (φ.continuousAt hc.mem_source).tendsto.comp h
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((h.eventually (φ.open_source.eventually_mem hc.mem_source)).and
        (hcm.eventually (coordBox_mem_nhds (half_pos hr0))))
    obtain ⟨h1, h2⟩ := hT T le_rfl
    have hle : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ coordBox (r / 2) → z ∈ coordBox r :=
      fun hz l => (hz l).trans (by linarith)
    refine ⟨d * T, h1, hle h2, fun l hl => ?_⟩
    set y := φ (flow (d * T) x) with hy
    by_contra hne
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun k => morseSign i k = d) (fun k => |y k|) ⟨l, by simp [hl]⟩
    rw [Finset.mem_filter] at hk
    have hkpos : 0 < |y k| := (abs_pos.2 hne).trans_le (hmax l (by simp [hl]))
    -- In this much time the largest growing coordinate reaches the face of the cube.
    set s := log (r / |y k|)
    have hexp : exp s = r / |y k| := exp_log (div_pos hr0 hkpos)
    have hs0 : 0 ≤ s := log_nonneg (by
      rw [le_div_iff₀ hkpos, one_mul]; exact (h2 k).trans (by linarith))
    have hval : ∀ j, morseSign i j = d → |linFlow i (d * s) y j| = r / |y k| * |y j| :=
      fun j hj => by rw [linFlow_apply, abs_mul, abs_exp, hj, ← mul_assoc, hdd, one_mul, hexp]
    have hmem : linFlow i (d * s) y ∈ coordBox r := fun j => by
      by_cases hj : morseSign i j = d
      · rw [hval j hj, div_mul_eq_mul_div, div_le_iff₀ hkpos]
        exact mul_le_mul_of_nonneg_left (hmax j (by simp [hj])) hr0.le
      · refine le_trans ?_ (hle h2 j)
        rw [linFlow_apply, abs_mul, abs_exp]
        refine mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 ?_)
        rw [← mul_assoc, hsign j hj]
        linarith
    have hfl := hc.flow_eq hF hX hr h1 (hle h2) hmem
    rw [← hF.map_add, ← mul_add, add_comm] at hfl
    have h3 := (hT (T + s) (by linarith)).2 k
    rw [hfl, φ.right_inv (hr hmem), hval k hk.2, div_mul_cancel₀ _ hkpos.ne'] at h3
    linarith
  · rintro ⟨T, h1, h2, h3⟩
    set y := φ (flow T x)
    have hlin : Tendsto (fun s => linFlow i (d * s) y) atTop (𝓝 0) := by
      refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun l => ?_)
      by_cases e : morseSign i l = d
      · simp [y, h3 l e]
      · simp only [← mul_assoc, hsign l e, neg_mul, one_mul]
        simpa using (tendsto_exp_neg_atTop_nhds_zero.mul_const (y l))
    have heq : ∀ᶠ s in atTop, φ.symm (linFlow i (d * s) y) = flow (d * s + T) x := by
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [hF.map_add, hc.flow_eq hF hX hr h1 h2]
      intro l
      by_cases e : morseSign i l = d
      · simp [y, h3 l e, hr0.le]
      · refine le_trans ?_ (h2 l)
        rw [linFlow_apply, abs_mul, abs_exp]
        refine mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 ?_)
        rw [← mul_assoc, hsign l e]
        linarith
    have hz : φ.symm (0 : EuclideanSpace ℝ (Fin n)) = p := by
      rw [← hc.map_center, φ.left_inv hc.mem_source]
    have h4 : Tendsto (fun s => flow (d * s + T) x) atTop (𝓝 p) :=
      (hz ▸ (φ.continuousAt_symm (hc.map_center ▸ φ.map_source hc.mem_source)).tendsto.comp
        hlin).congr' heq
    refine (h4.comp (tendsto_atTop_add_const_right atTop (-(d * T)) tendsto_id)).congr fun s => ?_
    change flow (d * (s + -(d * T)) + T) x = flow (d * s) x
    congr 1
    linear_combination -T * hdd

/-- An orbit tends to the zero in the future exactly when it meets the cube with all coordinates
of rate one zero. -/
theorem tendsto_atTop_iff [T2Space M] (hc : IsLinearChart X p i φ) (hF : IsFlowOf flow X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {r : ℝ} (hr0 : 0 < r) (hr : coordBox r ⊆ φ.target) {x : M} :
    Tendsto (fun t => flow t x) atTop (𝓝 p) ↔ ∃ t, flow t x ∈ φ.source ∧
      φ (flow t x) ∈ coordBox r ∧ ∀ l, morseSign i l = 1 → φ (flow t x) l = 0 := by
  simpa using hc.tendsto_iff hF hX (d := 1) (.inl rfl) hr0 hr (x := x)

/-- An orbit tends to the zero in the past exactly when it meets the cube with all coordinates
of rate minus one zero. -/
theorem tendsto_atBot_iff [T2Space M] (hc : IsLinearChart X p i φ) (hF : IsFlowOf flow X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {r : ℝ} (hr0 : 0 < r) (hr : coordBox r ⊆ φ.target) {x : M} :
    Tendsto (fun t => flow t x) atBot (𝓝 p) ↔ ∃ t, flow t x ∈ φ.source ∧
      φ (flow t x) ∈ coordBox r ∧ ∀ l, morseSign i l = -1 → φ (flow t x) l = 0 := by
  rw [← hc.tendsto_iff hF hX (d := -1) (.inr rfl) hr0 hr]
  simp only [neg_mul, one_mul]
  exact ⟨fun h => h.comp tendsto_neg_atTop_atBot,
    fun h => (h.comp tendsto_neg_atBot_atTop).congr fun s => by simp⟩

end IsLinearChart

end Canon
