import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.PlaneField
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.TangentFields
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Flow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The motion of a column

During a column a flow of space-time over a flow of the plane, both at unit speed in time, keeps
the disc and the points outside a large one and carries the surface outside the open disc into
itself.

## Main definitions

* `LinkCobordism.ColumnMotion`.

## Main results

* `LinkCobordism.IsColumn.exists_motion`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff NNReal

namespace Canon

/-- A bounded Lipschitz velocity gives a flow at unit speed in time. -/
theorem exists_unitSpeedFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u : E × ℝ → E} {K : ℝ≥0} {B : ℝ} (hu : ContDiff ℝ ∞ u)
    (hK : LipschitzWith K u) (hB : ∀ x, ‖u x‖ ≤ B) :
    ∃ Φ : ℝ → E × ℝ → E × ℝ, ContDiff ℝ ∞ (fun z : ℝ × (E × ℝ) => Φ z.1 z.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      (∀ x t, HasDerivAt (fun v => Φ v x) (u (Φ t x), 1) t) ∧ ∀ t x, (Φ t x).2 = x.2 + t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hV : LipschitzWith K fun x => (u x, (1 : ℝ)) := LipschitzWith.of_dist_le_mul fun p q => by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hK.dist_le_mul p q
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦ⟩ := exists_smoothFlow hV
    (L := ⟨max B 1, le_max_of_le_right zero_le_one⟩) (fun x => by
      show ‖((u x, 1) : E × ℝ)‖ ≤ max B 1
      rw [Prod.norm_def, norm_one]
      exact max_le_max (hB x) le_rfl) (hu.prodMk contDiff_const)
  refine ⟨Φ, hΦs, hΦ0, hΦa, hΦ, fun t x => ?_⟩
  have hd : ∀ v, HasDerivAt (fun v => (Φ v x).2 - v) 0 v := fun v => by
    simpa [comp_def, Pi.sub_def] using
      ((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt v (hΦ x v)).sub
        (hasDerivAt_id v)
  have := is_const_of_deriv_eq_zero (fun v => (hd v).differentiableAt) (fun v => (hd v).deriv) t 0
  simp only [hΦ0, sub_zero] at this
  linarith

/-- The point of a round circle at an angle. -/
def circlePlanePoint (c : ℝ × ℝ) (r θ : ℝ) : ℝ × ℝ :=
  (c.1 + r * Real.cos θ, c.2 + r * Real.sin θ)

/-- A moving point of a circle has an angle that follows it continuously. -/
theorem exists_circleAngle {c : ℝ × ℝ} {r θ : ℝ} (hr : r ≠ 0) {P Q : ℝ → ℝ × ℝ} (hQ : Continuous Q)
    (hP : ∀ u, HasDerivAt P (Q u) u) (hon : ∀ u, ((P u).1 - c.1) ^ 2 + ((P u).2 - c.2) ^ 2 = r ^ 2)
    (hperp : ∀ u, ((P u).1 - c.1) * (Q u).1 + ((P u).2 - c.2) * (Q u).2 = 0)
    (h0 : P 0 = circlePlanePoint c r θ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧ ∀ u, P u = circlePlanePoint c r (φ u) := by
  have hc : Continuous P := continuous_iff_continuousAt.2 fun u => (hP u).continuousAt
  let k : ℝ → ℝ := fun u => (((P u).1 - c.1) * (Q u).2 - ((P u).2 - c.2) * (Q u).1) / r ^ 2
  have hk : Continuous k := by fun_prop
  let φ : ℝ → ℝ := fun u => θ + ∫ v in (0 : ℝ)..u, k v
  have hφ : ∀ u, HasDerivAt φ (k u) u := fun u =>
    (hk.integral_hasStrictDerivAt 0 u).hasDerivAt.const_add θ
  have h1 : ∀ u, (Q u).1 = -(k u) * ((P u).2 - c.2) ∧ (Q u).2 = k u * ((P u).1 - c.1) := fun u => by
    simp only [k]
    constructor <;> field_simp
    · linear_combination -(Q u).1 * hon u + ((P u).1 - c.1) * hperp u
    · linear_combination -(Q u).2 * hon u + ((P u).2 - c.2) * hperp u
  let f : ℝ → ℝ := fun u => ((P u).1 - c.1 - r * Real.cos (φ u)) ^ 2 +
    ((P u).2 - c.2 - r * Real.sin (φ u)) ^ 2
  have hf : ∀ u, HasDerivAt f 0 u := fun u => by
    have hP1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hP u)
    have hP2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hP u)
    have := (((hP1.sub_const c.1).sub ((hφ u).cos.const_mul r)).pow 2).add
      (((hP2.sub_const c.2).sub ((hφ u).sin.const_mul r)).pow 2)
    refine this.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', comp_apply,
      Pi.sub_apply, (h1 u).1, (h1 u).2]
    ring
  refine ⟨φ, continuous_iff_continuousAt.2 fun u => (hφ u).continuousAt, by simp [φ], fun u => ?_⟩
  have h := is_const_of_deriv_eq_zero (fun v => (hf v).differentiableAt) (fun v => (hf v).deriv) u 0
  simp only [f, φ, h0, circlePlanePoint, intervalIntegral.integral_same, add_zero,
    add_sub_cancel_left, sub_self, zero_pow two_ne_zero] at h
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
  rw [sq_eq_zero_iff, sub_eq_zero, sub_eq_iff_eq_add'] at ha hb
  exact Prod.ext ha hb

/-- A smooth function of compact support on the plane and the time that vanishes over a round
circle is bounded by a multiple of the equation of the circle. -/
theorem exists_bound_of_eq_zero_on_rim {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    {g : (ℝ × ℝ) × ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (h0 : ∀ x : (ℝ × ℝ) × ℝ, (x.1.1 - c.1) ^ 2 + (x.1.2 - c.2) ^ 2 = r ^ 2 → g x = 0)
    (hc : ∀ τ, g (c, τ) = 0) (x : (ℝ × ℝ) × ℝ) :
    |g x| ≤ K / r * |(x.1.1 - c.1) ^ 2 + (x.1.2 - c.2) ^ 2 - r ^ 2| := by
  obtain ⟨⟨x₁, x₂⟩, τ⟩ := x
  set d₁ := x₁ - c.1 with hd₁
  set d₂ := x₂ - c.2 with hd₂
  set n := √(d₁ ^ 2 + d₂ ^ 2)
  have hn : n ^ 2 = d₁ ^ 2 + d₂ ^ 2 := Real.sq_sqrt (by positivity)
  rcases (Real.sqrt_nonneg (d₁ ^ 2 + d₂ ^ 2)).eq_or_lt' with hn0 | hnpos
  · have h : d₁ = 0 ∧ d₂ = 0 := by
      have := (add_eq_zero_iff_of_nonneg (sq_nonneg d₁) (sq_nonneg d₂)).1
        (by rw [← hn]; simp [n, hn0])
      simpa using this
    have hx : ((x₁, x₂) : ℝ × ℝ) = c :=
      Prod.ext (sub_eq_zero.1 h.1) (sub_eq_zero.1 h.2)
    rw [hx, hc, abs_zero]
    positivity
  · have hn' : n ≠ 0 := hnpos.ne'
    set y : (ℝ × ℝ) × ℝ := ((c.1 + r / n * d₁, c.2 + r / n * d₂), τ)
    have hy : g y = 0 := h0 y (by
      simp only [y, add_sub_cancel_left, mul_pow, ← mul_add, ← hn]
      field_simp)
    have hdist : dist ((x₁, x₂), τ) y ≤ |n - r| := by
      have hi : ∀ d : ℝ, |d| ≤ n → |d - r / n * d| ≤ |n - r| := fun d hd => by
        rw [show d - r / n * d = (n - r) * (d / n) by field_simp, abs_mul, abs_div,
          abs_of_pos hnpos]
        exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hnpos).2 hd)
      have h1 := hi d₁ (Real.abs_le_sqrt (by nlinarith [sq_nonneg d₂]))
      have h2 := hi d₂ (Real.abs_le_sqrt (by nlinarith [sq_nonneg d₁]))
      simp only [y, Prod.dist_eq, dist_self, Real.dist_eq]
      refine max_le (max_le ?_ ?_) (abs_nonneg _)
      · rw [← sub_sub]; exact h1
      · rw [← sub_sub]; exact h2
    calc |g ((x₁, x₂), τ)| = dist (g ((x₁, x₂), τ)) (g y) := by rw [hy, Real.dist_eq, sub_zero]
      _ ≤ K * dist ((x₁, x₂), τ) y := hg.dist_le_mul _ _
      _ ≤ K * |n - r| := by gcongr
      _ ≤ K / r * |d₁ ^ 2 + d₂ ^ 2 - r ^ 2| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
        rw [← hn, sq_sub_sq, abs_mul, abs_of_pos (by linarith : 0 < n + r), mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- A flow over a velocity of the plane tangent to a round circle keeps its disc and turns the
points of the circle continuously. -/
theorem keepsDisc_of_tangent {X : (ℝ × ℝ) × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X)
    (hXc : HasCompactSupport X) {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hrim : ∀ x, (x.1.1 - c.1) ^ 2 + (x.1.2 - c.2) ^ 2 = r ^ 2 →
      (x.1.1 - c.1) * (X x).1 + (x.1.2 - c.2) * (X x).2 = 0)
    {Ψ : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hΨc : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ) => Ψ z.1 z.2) (hΨ0 : ∀ x, Ψ 0 x = x)
    (hΨ : ∀ x t, HasDerivAt (fun v => Ψ v x) (X (Ψ t x), 1) t) :
    (∀ t x, (Ψ t x).1 ∈ openRoundDisc c r ↔ x.1 ∈ openRoundDisc c r) ∧
      (∀ t x, (Ψ t x).1 ∈ roundDisc c r ↔ x.1 ∈ roundDisc c r) ∧
      ∀ x θ, x.1 = circlePlanePoint c r θ →
        ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧ ∀ u, (Ψ u x).1 = circlePlanePoint c r (φ u) := by
  let d₁ : (ℝ × ℝ) × ℝ → ℝ := fun x => x.1.1 - c.1
  let d₂ : (ℝ × ℝ) × ℝ → ℝ := fun x => x.1.2 - c.2
  let g : (ℝ × ℝ) × ℝ → ℝ := fun x => d₁ x * (X x).1 + d₂ x * (X x).2
  have hg : ContDiff ℝ ∞ g := ((contDiff_fst.fst.sub contDiff_const).mul hX.fst).add
    ((contDiff_fst.snd.sub contDiff_const).mul hX.snd)
  obtain ⟨Kg, hKg⟩ := (hg.of_le (by simp) : ContDiff ℝ 1 g).lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro hXc.isCompact fun x hx => by
      simp [g, image_eq_zero_of_notMem_tsupport hx]) one_ne_zero
  have hgrim : ∀ x : (ℝ × ℝ) × ℝ, (x.1.1 - c.1) ^ 2 + (x.1.2 - c.2) ^ 2 = r ^ 2 → g x = 0 :=
    hrim
  let h : (ℝ × ℝ) × ℝ → ℝ := fun x => d₁ x ^ 2 + d₂ x ^ 2 - r ^ 2
  have hd : ∀ x v, HasDerivAt (fun v => h (Ψ v x)) (2 * g (Ψ v x)) v := fun x v => by
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt v (hΨ x v)
    have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt v (hΨ x v)
    exact ((((h1.sub_const c.1).pow 2).add ((h2.sub_const c.2).pow 2)).sub_const (r ^ 2)
      ).congr_deriv (by simp [g, d₁, d₂]; ring)
  have hzero : ∀ x v v', h (Ψ v x) = 0 → h (Ψ v' x) = 0 := fun x v v' h0 =>
    eq_zero_of_abs_deriv_le_mul (M := 2 * (Kg / r)) (hd x) (fun v => by
      rw [abs_mul, abs_two, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      exact exists_bound_of_eq_zero_on_rim hr hKg hgrim (fun τ => by simp [g, d₁, d₂])
        (Ψ v x)) h0 v'
  have hcont : ∀ x, Continuous fun v => h (Ψ v x) := fun x =>
    continuous_iff_continuousAt.2 fun v => (hd x v).continuousAt
  have hneg : ∀ x v v', h (Ψ v x) < 0 → h (Ψ v' x) < 0 := fun x v v' hv => by
    by_contra hv'
    obtain ⟨v'', -, h0⟩ := isPreconnected_univ.intermediate_value (mem_univ v) (mem_univ v')
      (hcont x).continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨hv.le, not_lt.1 hv'⟩)
    exact hv.ne (hzero x v'' v h0)
  have hopen : ∀ t x, (Ψ t x).1 ∈ openRoundDisc c r ↔ x.1 ∈ openRoundDisc c r := fun t x => by
    have key : ∀ y : (ℝ × ℝ) × ℝ, y.1 ∈ openRoundDisc c r ↔ h y < 0 := fun y =>
      (sub_neg (a := d₁ y ^ 2 + d₂ y ^ 2) (b := r ^ 2)).symm
    rw [key, key]
    exact ⟨fun h' => by simpa [hΨ0] using hneg x t 0 h', fun h' => hneg x 0 t (by rwa [hΨ0])⟩
  refine ⟨hopen, fun t x => ?_, fun x θ hx => ?_⟩
  · have key : ∀ y : (ℝ × ℝ) × ℝ, y.1 ∈ roundDisc c r ↔ h y < 0 ∨ h y = 0 := fun y =>
      (sub_nonpos (a := d₁ y ^ 2 + d₂ y ^ 2) (b := r ^ 2)).symm.trans le_iff_lt_or_eq
    rw [key, key]
    constructor <;> rintro (h' | h')
    exacts [.inl (by simpa [hΨ0] using hneg x t 0 h'), .inr (by simpa [hΨ0] using hzero x t 0 h'),
      .inl (hneg x 0 t (by rwa [hΨ0])), .inr (hzero x 0 t (by rwa [hΨ0]))]
  · have hon : ∀ v, ((Ψ v x).1.1 - c.1) ^ 2 + ((Ψ v x).1.2 - c.2) ^ 2 = r ^ 2 := fun v =>
      sub_eq_zero.1 (hzero x 0 v (by
        simp only [h, d₁, d₂, hΨ0, hx, circlePlanePoint, add_sub_cancel_left]
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ))
    exact exists_circleAngle hr.ne' (P := fun v => (Ψ v x).1)
      (Q := fun v => X (Ψ v x))
      (hX.continuous.comp (hΨc.comp (continuous_id.prodMk continuous_const)))
      (fun v => by
        simpa [comp_def] using
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt v (hΨ x v))
      hon (fun v => hrim _ (hon v)) (by simp [hΨ0, hx])

namespace LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- Points of a cobordism have points of it at inner times arbitrarily near. -/
theorem frequently_time_mem_Ioo {p : SpaceTime} (hp : p ∈ T.carrier) :
    ∃ᶠ q in 𝓝 p, q ∈ T.carrier ∧ q.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨φ, hpφ, -, -, hslab, hmem⟩ := T.exists_chart p hp
  obtain ⟨h0, h2, h3⟩ := (hmem p hpφ).1 hp
  set γ : ℝ → SpaceTime := fun ε => φ.symm (φ p + ε • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
  have hlim : Tendsto γ (𝓝 0) (𝓝 p) := by
    have : ContinuousAt γ 0 :=
      ((φ.continuousAt_symm (by simpa using φ.map_source hpφ))).comp (by fun_prop)
    simpa [ContinuousAt, γ, φ.left_inv hpφ] using this
  have htarget : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      φ p + ε • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ φ.target :=
    mem_nhdsWithin_of_mem_nhds (ContinuousAt.preimage_mem_nhds (by fun_prop)
      (φ.open_target.mem_nhds (by simpa using φ.map_source hpφ)))
  refine (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).frequently (Eventually.frequently ?_)
  filter_upwards [htarget, self_mem_nhdsWithin] with ε hε (hpos : 0 < ε)
  have hsrc := φ.map_target hε
  refine ⟨(hmem _ hsrc).2 ?_, ?_⟩
  · rw [φ.right_inv hε]
    simp [h2, h3]
    linarith
  · have hopen : IsOpen (φ.source ∩ φ ⁻¹' {z | 0 < z 0}) :=
      φ.isOpen_inter_preimage (isOpen_lt continuous_const (by fun_prop))
    have hint : φ.source ∩ φ ⁻¹' {z | 0 < z 0} ⊆
        (Prod.snd : SpaceTime → ℝ) ⁻¹' Ioo (0 : ℝ) 1 := by
      rw [← interior_Icc, isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd]
      exact interior_maximal (fun x hx => (hslab x hx.1).2 (le_of_lt hx.2)) hopen
    refine hint ⟨hsrc, ?_⟩
    show 0 < φ (φ.symm _) 0
    rw [φ.right_inv hε]
    simp
    linarith

variable (c : ℝ × ℝ) (r a b : ℝ) in
/-- A point of the picture that moves by an isotopy of the plane from `a` to `b`: it is outside
the open disc, or no event takes place. -/
def IsMovingPart (P : ℝ × ℝ) : Prop :=
  P ∉ openRoundDisc c r ∨ ∀ τ ∈ Icc a b, T.IsGenericOver τ univ

/-- A motion of the picture during an interval: a flow of space-time at unit speed in time over
one of the plane, which keeps the circle and the points outside the large disc and carries the
surface outside the open disc, and all of it when no event takes place, into itself. -/
structure ColumnMotion (c : ℝ × ℝ) (r : ℝ) (c₀ : ℝ × ℝ) (ρ a b : ℝ) where
  /-- The flow of space-time. -/
  flow : ℝ → SpaceTime → SpaceTime
  /-- The flow of the plane and the time. -/
  planeFlow : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ
  /-- The velocity in space-time. -/
  field : SpaceTime → SpaceTime
  contDiff_flow : ContDiff ℝ ∞ fun z : ℝ × SpaceTime => flow z.1 z.2
  continuous_planeFlow : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ) => planeFlow z.1 z.2
  flow_zero : ∀ p, flow 0 p = p
  flow_add : ∀ s t p, flow (s + t) p = flow s (flow t p)
  continuous_field : Continuous field
  field_time : ∀ p, (field p).2 = 1
  hasDerivAt_flow : ∀ p t, HasDerivAt (fun u => flow u p) (field (flow t p)) t
  flow_time : ∀ t p, (flow t p).2 = p.2 + t
  shadowTime_flow : ∀ t p, shadowTime (flow t p) = planeFlow t (shadowTime p)
  mem_openRoundDisc_iff : ∀ t x, (planeFlow t x).1 ∈ openRoundDisc c r ↔ x.1 ∈ openRoundDisc c r
  mem_roundDisc_iff : ∀ t x, (planeFlow t x).1 ∈ roundDisc c r ↔ x.1 ∈ roundDisc c r
  exists_angle : ∀ x θ, x.1 = circlePlanePoint c r θ →
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧ ∀ u, (planeFlow u x).1 = circlePlanePoint c r (φ u)
  eq_of_notMem : ∀ t x, x.1 ∉ openRoundDisc c₀ ρ → (planeFlow t x).1 = x.1
  field_mem : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → T.IsMovingPart c r a b (shadowPoint p) →
    field p ∈ tangentSpan T.carrier p
  eventually_flow_mem : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → T.IsMovingPart c r a b (shadowPoint p) →
    ∀ᶠ q in 𝓝 p, q ∈ T.carrier → q.2 ∈ Icc a b →
      ∀ σ ∈ Icc a b, flow (σ - q.2) q ∈ T.carrier

variable {T} {c c₀ : ℝ × ℝ} {r ρ a b : ℝ}

/-- The moving part is closed. -/
theorem isClosed_isMovingPart : IsClosed {P | T.IsMovingPart c r a b P} :=
  ((isOpen_lt (f := fun x : ℝ × ℝ => (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2) (by fun_prop)
    continuous_const).isClosed_compl).union isClosed_const

/-- Over its moving part the picture of a column is in general position at all its times. -/
theorem IsColumn.generic_moving (hcol : T.IsColumn c r a b) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    T.IsGenericOver τ {P | T.IsMovingPart c r a b P} := by
  by_cases h : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ
  · rw [show {P | T.IsMovingPart c r a b P} = univ from eq_univ_of_forall fun P => .inr h]
    exact h τ hτ
  · rw [show {P | T.IsMovingPart c r a b P} = (openRoundDisc c r)ᶜ from
      Set.ext fun P => or_iff_left h]
    exact hcol.generic_outside τ hτ

/-- A velocity of the picture during a column gives a motion, which keeps every disc to whose rim
the velocity is tangent. -/
theorem IsColumn.exists_motion_of_planeField (hcol : T.IsColumn c r a b)
    {X : (ℝ × ℝ) × ℝ → ℝ × ℝ} {O : Set ((ℝ × ℝ) × ℝ)} (hX : ContDiff ℝ ∞ X)
    (hXc : HasCompactSupport X) (hO : IsOpen O)
    (hZO : {P | T.IsMovingPart c r a b P} ×ˢ Icc a b ⊆ O)
    (hrim : ∀ x, (x.1.1 - c.1) ^ 2 + (x.1.2 - c.2) ^ 2 = r ^ 2 →
      (x.1.1 - c.1) * (X x).1 + (x.1.2 - c.2) * (X x).2 = 0)
    (hfar : ∀ x, x.1 ∉ openRoundDisc c₀ ρ → X x = 0)
    (htan : ∀ p ∈ T.carrier, shadowTime p ∈ O →
      ∃ z, liftVelocity (X (shadowTime p)) z ∈ tangentSpan T.carrier p) :
    ∃ M : T.ColumnMotion c r c₀ ρ a b, ∀ {c' : ℝ × ℝ} {r' : ℝ}, 0 < r' →
      (∀ x, (x.1.1 - c'.1) ^ 2 + (x.1.2 - c'.2) ^ 2 = r' ^ 2 →
        (x.1.1 - c'.1) * (X x).1 + (x.1.2 - c'.2) * (X x).2 = 0) →
      (∀ t x, (M.planeFlow t x).1 ∈ openRoundDisc c' r' ↔ x.1 ∈ openRoundDisc c' r') ∧
        (∀ t x, (M.planeFlow t x).1 ∈ roundDisc c' r' ↔ x.1 ∈ roundDisc c' r') ∧
        ∀ x θ, x.1 = circlePlanePoint c' r' θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
          ∀ u, (M.planeFlow u x).1 = circlePlanePoint c' r' (φ u) := by
  set U : Set (ℝ × ℝ) := {P | T.IsMovingPart c r a b P}
  have hU : IsClosed U := isClosed_isMovingPart
  have hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ U := fun τ hτ => hcol.generic_moving hτ
  set Z : Set ((ℝ × ℝ) × ℝ) := U ×ˢ Icc a b
  have hZ : IsClosed Z := hU.prod isClosed_Icc
  obtain ⟨w, W, hw, hwc, hW, hZW, hwtan⟩ := T.exists_heightField hX hZ hO hZO
    (fun p hp hpZ => (hgen _ hpZ.2).1 p ⟨hp, rfl, hpZ.1⟩) htan
  -- the flow of the plane
  obtain ⟨KX, hKX⟩ := (hX.of_le (by simp) : ContDiff ℝ 1 X).lipschitzWith_of_hasCompactSupport
    hXc one_ne_zero
  obtain ⟨BX, hBX⟩ := hXc.exists_bound_of_continuous hX.continuous
  obtain ⟨Ψ, hΨs, hΨ0, hΨa, hΨ, hΨt⟩ := exists_unitSpeedFlow hX hKX hBX
  -- the flow of space-time
  obtain ⟨Kw, hKw⟩ := (hw.of_le (by simp) : ContDiff ℝ 1 w).lipschitzWith_of_hasCompactSupport
    hwc one_ne_zero
  obtain ⟨Bw, hBw⟩ := hwc.exists_bound_of_continuous hw.continuous
  let ι : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => !₂[z.1.1, z.1.2, z.2]
        map_add' := fun y z => by ext j; fin_cases j <;> simp
        map_smul' := fun s z => by ext j; fin_cases j <;> simp }
  let u : SpaceTime → EuclideanSpace ℝ (Fin 3) := fun p => ι (X (shadowTime p), w p)
  have hu : ContDiff ℝ ∞ u := ι.contDiff.comp ((hX.comp shadowTime.contDiff).prodMk hw)
  have hKu : LipschitzWith (‖ι‖₊ * max (KX * ‖shadowTime‖₊) Kw) u :=
    ι.lipschitz.comp ((hKX.comp shadowTime.lipschitz).prodMk hKw)
  have hBu : ∀ p, ‖u p‖ ≤ ‖ι‖ * max BX Bw := fun p =>
    (ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left (max_le_max (hBX _) (hBw _)) (norm_nonneg _))
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦ, hΦt⟩ := exists_unitSpeedFlow hu hKu hBu
  have hlift : ∀ p, ((u p, 1) : SpaceTime) = liftVelocity (X (shadowTime p)) (w p) := fun p => rfl
  have hKV : LipschitzWith KX fun x => (X x, (1 : ℝ)) := LipschitzWith.of_dist_le_mul fun p q => by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hKX.dist_le_mul p q
  have hproj : ∀ t p, shadowTime (Φ t p) = Ψ t (shadowTime p) := fun t p => congrFun
    (integralCurve_unique hKV (γ := fun t => shadowTime (Φ t p))
      (δ := fun t => Ψ t (shadowTime p)) (fun v => by
        have h := shadowTime.hasFDerivAt.comp_hasDerivAt v (hΦ p v)
        rwa [hlift, shadowTime_liftVelocity] at h)
      (hΨ _) (t₀ := 0) (by simp [hΦ0, hΨ0])) t
  obtain ⟨hopen, hclosed, hangle⟩ :=
    keepsDisc_of_tangent hX hXc hcol.radius_pos hrim hΨs.continuous hΨ0 hΨ
  -- the surface is carried into itself
  have horbit : ∀ p : SpaceTime, T.IsMovingPart c r a b (shadowPoint p) → ∀ σ ∈ Icc a b,
      Φ (σ - p.2) p ∈ W := fun p hp σ hσ => by
    refine hZW ?_
    show shadowTime (Φ (σ - p.2) p) ∈ Z
    refine ⟨hp.imp_left fun hp h' => hp ((hopen (σ - p.2) (shadowTime p)).1 (hproj _ p ▸ h')), ?_⟩
    show (Φ (σ - p.2) p).2 ∈ Icc a b
    rwa [hΦt, add_sub_cancel]
  have hVs : ContDiff ℝ ∞ fun p => ((u p, 1) : SpaceTime) := hu.prodMk contDiff_const
  have hin : ∀ q ∈ T.carrier, q.2 ∈ Ioo a b → (∀ σ ∈ Icc a b, Φ (σ - q.2) q ∈ W) →
      ∀ σ ∈ Icc a b, Φ (σ - q.2) q ∈ T.carrier := by
    intro q hq hqt hqW
    set γ : ℝ → SpaceTime := fun σ => Φ (σ - q.2) q
    have hγ : ∀ σ, HasDerivAt γ ((u (γ σ), 1) : SpaceTime) σ := fun σ => by
      simpa [comp_def] using (hΦ q (σ - q.2)).scomp σ ((hasDerivAt_id σ).sub_const q.2)
    have hγc : Continuous γ := continuous_iff_continuousAt.2 fun σ => (hγ σ).continuousAt
    have key : ∀ σ ∈ Ioo a b, γ σ ∈ T.carrier := fun σ hσ => by
      refine (isPreconnected_Ioo.induction₂ (fun s t => γ s ∈ T.carrier ↔ γ t ∈ T.carrier)
        (fun s hs => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hqt
        hσ).1 (by simpa [γ, hΦ0] using hq)
      by_cases hsT : γ s ∈ T.carrier
      · have htime : (γ s).2 ∈ Ioo (0 : ℝ) 1 := by
          have h1 := hcol.subset (left_mem_Icc.2 hcol.lt.le)
          have h2 := hcol.subset (right_mem_Icc.2 hcol.lt.le)
          simp only [γ, hΦt, add_sub_cancel]
          exact ⟨h1.1.trans_lt hs.1, hs.2.trans_le h2.2⟩
        have hnear : ∀ᶠ z in 𝓝 (s, γ s), z.2 ∈ W :=
          continuousAt_snd.eventually (hW.mem_nhds (hqW s (Ioo_subset_Icc_self hs)))
        filter_upwards [mem_nhdsWithin_of_mem_nhds (T.eventually_mem_of_tangent
          (U := fun z => ((u z.2, 1) : SpaceTime))
          ((hVs.of_le (by simp)).comp contDiff_snd).contDiffAt htime hsT
          (Eventually.of_forall hγ)
          (hnear.mono fun z hz hzT => by rw [hlift]; exact hwtan _ hzT hz))] with t ht
        exact iff_of_true hsT ht
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hγc.continuousAt.preimage_mem_nhds
          (T.isCompact.isClosed.isOpen_compl.mem_nhds hsT))] with t ht
        exact iff_of_false hsT ht
    intro σ hσ
    rw [← closure_Ioo hcol.lt.ne] at hσ
    exact T.isCompact.isClosed.closure_subset_iff.2 (image_subset_iff.2 key)
      (image_closure_subset_closure_image hγc ⟨σ, hσ, rfl⟩)
  refine ⟨{
    flow := Φ
    planeFlow := Ψ
    field := fun p => (u p, 1)
    contDiff_flow := hΦs
    continuous_planeFlow := hΨs.continuous
    flow_zero := hΦ0
    flow_add := hΦa
    continuous_field := hu.continuous.prodMk continuous_const
    field_time := fun _ => rfl
    hasDerivAt_flow := hΦ
    flow_time := hΦt
    shadowTime_flow := hproj
    mem_openRoundDisc_iff := hopen
    mem_roundDisc_iff := hclosed
    exists_angle := hangle
    eq_of_notMem := fun t x hx => ?_
    field_mem := fun p hp ht hout => ?_
    eventually_flow_mem := fun p hp ht hout => ?_ },
    fun hr' hrim' => keepsDisc_of_tangent hX hXc hr' hrim' hΨs.continuous hΨ0 hΨ⟩
  · have := congrFun (integralCurve_unique hKV
      (δ := fun v => ((x.1, x.2 + v) : (ℝ × ℝ) × ℝ)) (hΨ x) (fun v => by
        have h' : HasDerivAt (fun v => ((x.1, x.2 + v) : (ℝ × ℝ) × ℝ)) ((0 : ℝ × ℝ), (1 : ℝ)) v :=
          (hasDerivAt_const v x.1).prodMk ((hasDerivAt_id v).const_add x.2)
        simpa [hfar (x.1, x.2 + v) hx] using h') (t₀ := 0) (by simp [hΨ0])) t
    rw [this]
  · show ((u p, 1) : SpaceTime) ∈ _
    rw [hlift]
    exact hwtan p hp (by simpa [hΦ0] using horbit p hout p.2 ht)
  · have htube : ∀ᶠ q in 𝓝 p, ∀ σ ∈ Icc a b, Φ (σ - q.2) q ∈ W :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun σ hσ => by
        have hc : Continuous fun z : SpaceTime × ℝ => Φ (z.2 - z.1.2) z.1 :=
          hΦs.continuous.comp ((continuous_snd.sub continuous_fst.snd).prodMk continuous_fst)
        exact hc.continuousAt.eventually (hW.mem_nhds (horbit p hout σ hσ))
    filter_upwards [eventually_eventually_nhds.2 htube] with q hqW hqT hqt σ hσ
    -- nearby points at inner times
    have hnear : ∃ᶠ q' in 𝓝 q, q' ∈ T.carrier ∧ q'.2 ∈ Ioo a b := by
      have h0 := hcol.subset (left_mem_Icc.2 hcol.lt.le)
      have h1 := hcol.subset (right_mem_Icc.2 hcol.lt.le)
      by_cases hend : q.2 ∈ Ioo (0 : ℝ) 1
      · have hev := T.eventually_mem_of_tangent (γ := fun v => Φ v q)
          (U := fun z => ((u z.2, 1) : SpaceTime)) (s₀ := 0)
          ((hVs.of_le (by simp)).comp contDiff_snd).contDiffAt
          (by simpa [hΦ0] using hend) (by simpa [hΦ0] using hqT) (Eventually.of_forall (hΦ q))
          ((continuousAt_snd.eventually (hW.mem_nhds
            (by simpa [hΦ0] using hqW.self_of_nhds q.2 hqt))).mono
              fun z hz hzT => by rw [hlift]; exact hwtan _ hzT hz)
        have hfr : ∃ᶠ v in 𝓝 (0 : ℝ), q.2 + v ∈ Ioo a b := by
          have hcl : q.2 ∈ closure (Ioo a b) := by rwa [closure_Ioo hcol.lt.ne]
          have hs : Tendsto (fun s => s - q.2) (𝓝 q.2) (𝓝 0) := by
            simpa using (continuous_id.sub continuous_const).tendsto (f := fun s => s - q.2) q.2
          exact hs.frequently ((mem_closure_iff_frequently.1 hcl).mono fun s hs => by
            rwa [add_sub_cancel])
        have hlim : Tendsto (fun v => Φ v q) (𝓝 0) (𝓝 q) := by
          simpa [ContinuousAt, hΦ0] using (hΦ q 0).continuousAt
        exact hlim.frequently ((hfr.and_eventually hev).mono fun v hv =>
          ⟨hv.2, by simpa [hΦt] using hv.1⟩)
      · have hq01 := T.mem_slab q hqT
        refine ((T.frequently_time_mem_Ioo hqT).and_eventually
          (continuousAt_snd.eventually (Ioo_mem_nhds (a := q.2 - (b - a)) (b := q.2 + (b - a))
            (by linarith [hcol.lt]) (by linarith [hcol.lt])))).mono fun q' hq' => ⟨hq'.1.1, ?_⟩
        rcases not_and_or.1 hend with he | he
        · have : q.2 = 0 := le_antisymm (not_lt.1 he) hq01.1
          constructor <;> linarith [hq'.1.2.1, hq'.2.2, hqt.1, h0.1]
        · have : q.2 = 1 := le_antisymm hq01.2 (not_lt.1 he)
          constructor <;> linarith [hq'.1.2.2, hq'.2.1, hqt.2, h1.2]
    have hcσ : Continuous fun q' : SpaceTime => Φ (σ - q'.2) q' :=
      hΦs.continuous.comp ((continuous_const.sub continuous_snd).prodMk continuous_id)
    exact T.isCompact.isClosed.mem_of_frequently_of_tendsto
      ((hnear.and_eventually hqW).mono fun q' hq' => hin q' hq'.1.1 hq'.1.2 hq'.2 σ hσ)
      (hcσ.tendsto q)

/-- Every column has a motion. -/
theorem IsColumn.exists_motion (hcol : T.IsColumn c r a b)
    (hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc c₀ ρ)
    (hsub : roundDisc c r ⊆ openRoundDisc c₀ ρ) : Nonempty (T.ColumnMotion c r c₀ ρ a b) := by
  obtain ⟨X, O, hX, hXc, hO, hZO, hrim, hfar, htan⟩ := exists_planeField hcol.rim_transverse
    hcol.rim_injective hbig hsub
    (U₀ := {P | T.IsMovingPart c r a b P})
    isClosed_isMovingPart fun τ hτ => hcol.generic_moving hτ
  obtain ⟨M, -⟩ := hcol.exists_motion_of_planeField hX hXc hO hZO hrim hfar htan
  exact ⟨M⟩

end LinkCobordism

end Canon
