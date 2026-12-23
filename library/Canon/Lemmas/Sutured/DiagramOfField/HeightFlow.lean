/-
Global flows along which a height increases from -1 to 1.
-/
import Canon.Lemmas.Bordism.FlowLine
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flows with an increasing height

A height flow on a 3-manifold with boundary is the global flow of a smooth field `v` together with
a function `g` which lies strictly between `-1` and `1` in the interior, increases along `v`
where `v` is not zero, and is only `±1` where `v` is zero.  Reversing the time and the height
gives another one, so whatever is shown for the levels below zero holds above it as well.

## Main definitions

* `Sutured.IsHeightFlow v g Θ`.

## Main results

* `Sutured.IsHeightFlow.eq_flow`: integral curves are orbits.
* `Sutured.IsHeightFlow.strictMono_height`: the height increases along every orbit of a point
  that is not a zero.
* `Sutured.IsHeightFlow.contMDiffAt_flow`: the flow is smooth over the interior.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The flow `Θ` of the smooth field `v` with the height `g`. -/
structure IsHeightFlow (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M → ℝ) (Θ : ℝ → M → M) :
    Prop where
  /-- The field is smooth. -/
  contMDiff_field :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M)
  /-- The height is smooth. -/
  contMDiff_height : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g
  /-- The flow is continuous. -/
  continuous_flow : Continuous fun p : ℝ × M => Θ p.1 p.2
  /-- The flow starts at the identity. -/
  map_zero : ∀ q, Θ 0 q = q
  /-- The flow is a group of maps. -/
  map_add : ∀ s t q, Θ (s + t) q = Θ s (Θ t q)
  /-- The orbits are integral curves. -/
  isMIntegralCurve : ∀ q, IsMIntegralCurve (fun t => Θ t q) v
  /-- The field vanishes where the height is extreme. -/
  field_eq_zero : ∀ q, 1 ≤ |g q| → v q = 0
  /-- The height increases along the field. -/
  mfderiv_pos : ∀ q, v q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (v q))
  /-- The height is not extreme in the interior. -/
  abs_lt_one : ∀ q ∈ (𝓡∂ 3).interior M, |g q| < 1

namespace IsHeightFlow

variable {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  (h : IsHeightFlow v g Θ)

include h

/-- The height of a point that is not a zero is not extreme. -/
theorem abs_lt_one_of_ne {q : M} (hq : v q ≠ 0) : |g q| < 1 :=
  not_le.1 fun h1 => hq (h.field_eq_zero q h1)

/-- The field is once continuously differentiable. -/
theorem contMDiff_field_one :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent 1 fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M) :=
  h.contMDiff_field.of_le (by simp)

/-- An orbit is continuous. -/
theorem continuous_orbit (q : M) : Continuous fun t => Θ t q :=
  h.continuous_flow.comp (continuous_id.prodMk continuous_const)

/-- A time map is continuous. -/
theorem continuous_time (t : ℝ) : Continuous (Θ t) :=
  h.continuous_flow.comp (continuous_const.prodMk continuous_id)

/-- The opposite time undoes the flow. -/
theorem flow_neg_flow (t : ℝ) (q : M) : Θ (-t) (Θ t q) = q := by
  rw [← h.map_add, neg_add_cancel, h.map_zero]

/-- The opposite time undoes the flow. -/
theorem flow_flow_neg (t : ℝ) (q : M) : Θ t (Θ (-t) q) = q := by
  rw [← h.map_add, add_neg_cancel, h.map_zero]

/-- A time map is a homeomorphism. -/
def flowHomeomorph (t : ℝ) : M ≃ₜ M where
  toFun := Θ t
  invFun := Θ (-t)
  left_inv := h.flow_neg_flow t
  right_inv := h.flow_flow_neg t
  continuous_toFun := h.continuous_time t
  continuous_invFun := h.continuous_time (-t)

/-- The flow keeps the interior. -/
theorem mem_interior_iff (t : ℝ) (q : M) :
    Θ t q ∈ (𝓡∂ 3).interior M ↔ q ∈ (𝓡∂ 3).interior M :=
  Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡∂ 3) (𝓡∂ 3)
    (h.flowHomeomorph t).isOpenEmbedding q

variable [T2Space M]

/-- An integral curve on an open interval is an orbit. -/
theorem eq_flow {c : ℝ → M} {a b : ℝ} (hc : IsMIntegralCurveOn c v (Ioo a b)) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) : c t = Θ (t - s) (c s) := by
  have horb : IsMIntegralCurve (fun u => Θ (u + -s) (c s)) v :=
    (h.isMIntegralCurve (c s)).comp_add (-s)
  exact Manifold.eqOn_Ioo_of_isMIntegralCurveOn h.contMDiff_field_one hs hc
    (horb.isMIntegralCurveOn _) (by simp [h.map_zero]) ht

/-- An integral curve on a closed interval is an orbit. -/
theorem eq_flow_of_Icc {c : ℝ → M} {a b : ℝ} (hc : IsMIntegralCurveOn c v (Icc a b)) {t : ℝ}
    (ht : t ∈ Icc a b) : c t = Θ (t - a) (c a) := by
  have horb : IsMIntegralCurve (fun u => Θ (u + -a) (c a)) v :=
    (h.isMIntegralCurve (c a)).comp_add (-a)
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact Manifold.eqOn_Icc_of_isMIntegralCurveOn hc (horb.isMIntegralCurveOn _)
    (fun u _ => h.contMDiff_field_one.contMDiffAt) (by simp [h.map_zero]) ht

/-- A zero stays where it is. -/
theorem flow_of_eq_zero {q : M} (hq : v q = 0) (t : ℝ) : Θ t q = q := by
  have hc : IsMIntegralCurve (fun _ : ℝ => q) v := isMIntegralCurve_const hq
  simpa using (h.eq_flow (hc.isMIntegralCurveOn _) (s := 0) (t := t) (a := -(|t| + 1))
    (b := |t| + 1) (by constructor <;> linarith [abs_nonneg t])
    (by constructor <;> linarith [neg_abs_le t, le_abs_self t])).symm

/-- A point that is not a zero never becomes one. -/
theorem field_flow_ne_zero {q : M} (hq : v q ≠ 0) (t : ℝ) : v (Θ t q) ≠ 0 := fun h0 => by
  have h1 := h.flow_of_eq_zero h0 (-t)
  rw [h.flow_neg_flow] at h1
  exact hq (h1 ▸ h0)

omit [T2Space M] in
/-- The derivative of the height along an orbit. -/
theorem hasDerivAt_height (q : M) (t : ℝ) :
    HasDerivAt (fun u => g (Θ u q))
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (Θ t q) (v (Θ t q))) t :=
  Manifold.hasDerivAt_comp_of_hasMFDerivAt
    ((h.contMDiff_height (Θ t q)).mdifferentiableAt (by simp)) (h.isMIntegralCurve q t)

/-- The height increases along the orbit of a point that is not a zero. -/
theorem strictMono_height {q : M} (hq : v q ≠ 0) : StrictMono fun t => g (Θ t q) :=
  strictMono_of_deriv_pos fun t => by
    rw [(h.hasDerivAt_height q t).deriv]
    exact h.mfderiv_pos _ (h.field_flow_ne_zero hq t)

/-- The height does not fall along any orbit. -/
theorem monotone_height (q : M) : Monotone fun t => g (Θ t q) := by
  by_cases hq : v q = 0
  · intro s t _
    simp [h.flow_of_eq_zero hq]
  · exact (h.strictMono_height hq).monotone

omit [T2Space M] in
/-- Reversing the time and the height gives a height flow. -/
theorem neg : IsHeightFlow (fun q => -v q) (fun q => -g q) fun t q => Θ (-t) q where
  contMDiff_field := by
    have := (h.contMDiff_field.const_smul_section (a := (-1 : ℝ)))
    simpa using this
  contMDiff_height := h.contMDiff_height.neg
  continuous_flow := h.continuous_flow.comp (continuous_fst.neg.prodMk continuous_snd)
  map_zero q := by simp [h.map_zero]
  map_add s t q := by rw [neg_add, h.map_add]
  isMIntegralCurve q := by
    have := (h.isMIntegralCurve q).comp_mul (-1)
    simpa [Function.comp_def, Pi.neg_def] using this
  field_eq_zero q hq := by simp [h.field_eq_zero q (by simpa using hq)]
  mfderiv_pos q hq := by
    have h0 := h.mfderiv_pos q (fun e => hq (by simp [e]))
    have e : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => -g q) q = -mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q :=
      mfderiv_neg
    rw [e]
    refine h0.trans_eq ?_
    show _ = -(mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (-v q))
    rw [map_neg, neg_neg]
  abs_lt_one q hq := by simpa using h.abs_lt_one q hq

variable [CompactSpace M]

/-- The flow is smooth at the interior points. -/
theorem contMDiffAt_flow {t₀ : ℝ} {q₀ : M} (hq₀ : q₀ ∈ (𝓡∂ 3).interior M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun p : ℝ × M => Θ p.1 p.2) (t₀, q₀) := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hopen : IsOpen ((𝓡∂ 3).interior M) := Brouwer.isOpen_manifoldInterior (𝓡∂ 3)
  set T := |t₀| + 1
  set K₀ := (fun t => Θ t q₀) '' Icc (-T) T
  have hK₀ : IsCompact K₀ := isCompact_Icc.image (h.continuous_orbit q₀)
  have hK₀i : K₀ ⊆ (𝓡∂ 3).interior M := by
    rintro _ ⟨t, -, rfl⟩
    exact (h.mem_interior_iff t q₀).2 hq₀
  obtain ⟨K₁, hK₁, hK₀₁, hK₁i⟩ := exists_compact_between hK₀ hopen hK₀i
  obtain ⟨K, hK, hK₁K, hKi⟩ := exists_compact_between hK₁ hopen hK₁i
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) (𝓡∂ 3) hK₁.isClosed hK₁K
  set v' : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => χ q • v q with hv'
  have hv's : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, v' q⟩ : TangentBundle (𝓡∂ 3) M) :=
    χ.contMDiff.smul_section h.contMDiff_field
  obtain ⟨Θ', hΘ's, -, -, -, -, -, huniq⟩ :=
    Manifold.exists_contMDiff_flow hv's hK (fun x hx => hKi hx)
      fun x hx => by simp [hv', hχ0 x hx]
  -- a neighbourhood whose orbit segments stay where the two fields agree
  obtain ⟨U, hU, hUK⟩ : ∃ U ∈ 𝓝 q₀, ∀ q ∈ U, ∀ t ∈ Icc (-T) T, Θ t q ∈ interior K₁ := by
    obtain ⟨A, B, -, hBo, hA, hB, hsub⟩ := generalized_tube_lemma (isCompact_Icc (a := -T) (b := T))
      (isCompact_singleton (x := q₀)) (isOpen_interior.preimage h.continuous_flow) (s := Icc (-T) T)
      (t := {q₀}) (n := (fun p : ℝ × M => Θ p.1 p.2) ⁻¹' interior K₁) (by
        rintro ⟨t, q⟩ ⟨ht, rfl⟩
        exact hK₀₁ ⟨t, ht, rfl⟩)
    exact ⟨B, hBo.mem_nhds (hB rfl), fun q hq t ht => hsub (mk_mem_prod (hA ht) hq)⟩
  refine (hΘ's (t₀, q₀)).congr_of_eventuallyEq ?_
  have hT : t₀ ∈ Ioo (-T) T := by
    constructor <;> simp only [T] <;> linarith [neg_abs_le t₀, le_abs_self t₀]
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (Ioo_mem_nhds hT.1 hT.2) hU] with p ⟨hp1, hp2⟩
  have hcurve : IsMIntegralCurveOn (fun t => Θ t p.2) v' (Ioo (-T) T) := by
    intro t ht
    have h1 : χ (Θ t p.2) = 1 :=
      hχ1.self_of_nhdsSet _ (interior_subset (hUK _ hp2 t (Ioo_subset_Icc_self ht)))
    simpa [hv', h1] using (h.isMIntegralCurve p.2 t).hasMFDerivWithinAt (s := Ioo (-T) T)
  have h0T : (0 : ℝ) ∈ Ioo (-T) T := by
    constructor <;> simp only [T] <;> linarith [abs_nonneg t₀]
  have := huniq _ (-T) T h0T hcurve p.1 hp1
  simpa [h.map_zero] using this

/-- A time map is smooth at the interior points. -/
theorem contMDiffAt_time (t : ℝ) {q : M} (hq : q ∈ (𝓡∂ 3).interior M) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (Θ t) q :=
  (h.contMDiffAt_flow hq).comp q (contMDiffAt_const.prodMk contMDiffAt_id)

end IsHeightFlow

end Sutured
