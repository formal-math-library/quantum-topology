import Canon.Models.BridgeTrefoil.Statement
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section

open Function Set Real Filter Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace BridgeTrefoil

open TrefoilR3

/-- The chord quotient of a map with a derivative `v` at `t`, over parameters `y ≤ t ≤ x`,
`y < x`, tending to `t`, tends to `v`. -/
theorem tendsto_chord_quotient {ι : Type*} {l : Filter ι} {g : ℝ → ℝ³} {v : ℝ³} {t : ℝ}
    (hg : HasDerivAt g v t) {x y : ι → ℝ} (hx : Tendsto x l (𝓝 t)) (hy : Tendsto y l (𝓝 t))
    (hxy : ∀ᶠ i in l, y i ≤ t ∧ t ≤ x i ∧ y i < x i) :
    Tendsto (fun i => (x i - y i)⁻¹ • (g (x i) - g (y i))) l (𝓝 v) := by
  rw [hasDerivAt_iff_isLittleO] at hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := hg.def (half_pos hε)
  filter_upwards [hx.eventually h1, hy.eventually h1, hxy] with i hxi hyi hi
  obtain ⟨hy', hx', hlt⟩ := hi
  have hpos : 0 < x i - y i := sub_pos.2 hlt
  rw [dist_eq_norm]
  have e : (x i - y i)⁻¹ • (g (x i) - g (y i)) - v =
      (x i - y i)⁻¹ • ((g (x i) - g t - (x i - t) • v) - (g (y i) - g t - (y i - t) • v)) := by
    have : (x i - y i)⁻¹ • ((g (x i) - g t - (x i - t) • v) - (g (y i) - g t - (y i - t) • v))
        = (x i - y i)⁻¹ • (g (x i) - g (y i)) - ((x i - y i)⁻¹ * (x i - y i)) • v := by
      module
    rw [this, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
  have hb : ‖(g (x i) - g t - (x i - t) • v) - (g (y i) - g t - (y i - t) • v)‖ ≤
      ε / 2 * (x i - y i) := by
    calc _ ≤ ‖g (x i) - g t - (x i - t) • v‖ + ‖g (y i) - g t - (y i - t) • v‖ :=
          norm_sub_le _ _
      _ ≤ ε / 2 * ‖x i - t‖ + ε / 2 * ‖y i - t‖ := add_le_add hxi hyi
      _ = ε / 2 * (x i - y i) := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
            abs_of_nonpos (by linarith)]
          ring
  calc (x i - y i)⁻¹ * ‖_‖ ≤ (x i - y i)⁻¹ * (ε / 2 * (x i - y i)) :=
        mul_le_mul_of_nonneg_left hb (inv_pos.2 hpos).le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- The horizontal part is additive. -/
theorem horiz_sub (x y : ℝ³) : horiz (x - y) = horiz x - horiz y :=
  Complex.ext (by simp [horiz]) (by simp [horiz])

/-- The horizontal part commutes with real scalars. -/
theorem horiz_smul (r : ℝ) (x : ℝ³) : horiz (r • x) = (r : ℂ) * horiz x :=
  Complex.ext (by simp [horiz]) (by simp [horiz])

/-- The horizontal part of a point of `ℝ³` depends continuously on the point. -/
theorem continuous_horiz' : Continuous horiz := by
  have e : horiz = fun x : ℝ³ => ((x 0 : ℝ) : ℂ) + ((x 1 : ℝ) : ℂ) * Complex.I :=
    funext fun x => Complex.ext (by simp [horiz]) (by simp [horiz])
  rw [e]
  fun_prop

/-- The unit vector of a complex number: `w / ‖w‖`. -/
def unitOf (w : ℂ) : ℂ := w / (‖w‖ : ℂ)

/-- A positive real multiple has the same unit vector. -/
theorem unitOf_mul {r : ℝ} (hr : 0 < r) (w : ℂ) : unitOf ((r : ℂ) * w) = unitOf w := by
  unfold unitOf
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.ofReal_mul]
  have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  by_cases hw : w = 0
  · simp [hw]
  · have : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    field_simp

/-- The unit vector of a nonzero complex number has norm `1`. -/
theorem norm_unitOf {w : ℂ} (hw : w ≠ 0) : ‖unitOf w‖ = 1 := by
  unfold unitOf
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 hw)]

/-- The unit vector is continuous at a nonzero number. -/
theorem continuousAt_unitOf {w : ℂ} (hw : w ≠ 0) : ContinuousAt unitOf w :=
  continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))

/-- A nonzero vector of `ℝ³` with third coordinate zero has a nonzero horizontal part. -/
theorem horiz_ne_zero {v : ℝ³} (hv : v ≠ 0) (h2 : v 2 = 0) : horiz v ≠ 0 := by
  intro h
  apply hv
  have h0 : v 0 = 0 := congrArg Complex.re h
  have h1 : v 1 = 0 := congrArg Complex.im h
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- (3a) holds: the direction of the chord between the two arcs of a knot with one valley
extends continuously to the closed interval of heights. -/
theorem holds_owed_3a_chord_direction : owed_3a_chord_direction := by
  intro f t₀ m hf hv hτ₁ hτ₂ hpair
  obtain ⟨h1, h2, ha, hm⟩ := hv
  set H := knotHeight f with hHdef
  set g : ℝ → ℝ³ := fun t => f (Circle.exp t) with hgdef
  set τ₁ := arcParam H t₀ m with hτ₁def
  set τ₂ := arcParam H m (t₀ + 2 * π) with hτ₂def
  have hH : Continuous H :=
    (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).continuous.comp hf.2.1.continuous
  have hend : H (t₀ + 2 * π) = H t₀ := knotHeight_periodic f t₀
  have hlow : H m < H t₀ := ha ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1
  have spec1 : ∀ c ∈ Icc (H m) (H t₀), τ₁ c ∈ Icc t₀ m ∧ H (τ₁ c) = c := fun c hc =>
    arcParam_spec h1.le hH.continuousOn (by rwa [uIcc_of_ge hlow.le])
  have spec2 : ∀ c ∈ Icc (H m) (H t₀), τ₂ c ∈ Icc m (t₀ + 2 * π) ∧ H (τ₂ c) = c :=
    fun c hc => arcParam_spec h2.le hH.continuousOn (by rwa [hend, uIcc_of_le hlow.le])
  have e1b : τ₁ (H t₀) = t₀ := arcParam_apply ha.injOn ⟨le_rfl, h1.le⟩
  have e2b : τ₂ (H t₀) = t₀ + 2 * π := by
    rw [← hend]
    exact arcParam_apply hm.injOn ⟨h2.le, le_rfl⟩
  have e1a : τ₁ (H m) = m := arcParam_apply ha.injOn ⟨h1.le, le_rfl⟩
  have e2a : τ₂ (H m) = m := arcParam_apply hm.injOn ⟨le_rfl, h2.le⟩
  have hgp : ∀ t, g (t - 2 * π) = g t := fun t => by
    simp only [hgdef]
    rw [← Circle.periodic_exp (t - 2 * π), sub_add_cancel]
  have hgd : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    ((hf.2.1.differentiable (by simp)) t).hasDerivAt
  have hHd : ∀ t, HasDerivAt H (deriv g t 2) t := fun t =>
    (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hgd t)
  have hmax : IsLocalMax H t₀ := by
    have hU : Ioo (m - 2 * π) m ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) h1
    filter_upwards [hU] with t ht
    rcases le_total t₀ t with htt | htt
    · exact ha.antitoneOn ⟨le_rfl, h1.le⟩ ⟨htt, ht.2.le⟩ htt
    · have e : H t = H (t + 2 * π) := (knotHeight_periodic f t).symm
      rw [e, ← hend]
      exact hm.monotoneOn ⟨by linarith [ht.1], by linarith⟩ ⟨h2.le, le_rfl⟩ (by linarith)
  have hmin : IsLocalMin H m := by
    have hU : Ioo t₀ (t₀ + 2 * π) ∈ 𝓝 m := Ioo_mem_nhds h1 h2
    filter_upwards [hU] with t ht
    rcases le_total t m with htm | htm
    · exact ha.antitoneOn ⟨ht.1.le, htm⟩ ⟨h1.le, le_rfl⟩ htm
    · exact hm.monotoneOn ⟨le_rfl, h2.le⟩ ⟨htm, ht.2.le⟩ htm
  have hvt : horiz (deriv g t₀) ≠ 0 :=
    horiz_ne_zero (hf.2.2 t₀) (IsLocalMax.hasDerivAt_eq_zero hmax (hHd t₀))
  have hvm : horiz (deriv g m) ≠ 0 :=
    horiz_ne_zero (hf.2.2 m) (IsLocalMin.hasDerivAt_eq_zero hmin (hHd m))
  obtain ⟨hab, hp₁, hp₂, -, -, hne⟩ := hpair
  set Q : ℝ → ℂ := fun c => arc₂ f t₀ m c - arc₁ f t₀ m c with hQdef
  have hQ : ∀ c, Q c = horiz (g (τ₂ c)) - horiz (g (τ₁ c)) := fun c => rfl
  have hQne : ∀ c ∈ Ioo (H m) (H t₀), Q c ≠ 0 := fun c hc =>
    sub_ne_zero.2 (hne c hc).symm
  set F : ℝ → ℂ := fun c => unitOf (Q c) with hFdef
  have hFc : ContinuousOn F (Ioo (H m) (H t₀)) := by
    intro c hc
    have hQc : ContinuousWithinAt Q (Ioo (H m) (H t₀)) c :=
      ((hp₂.sub hp₁) c (Ioo_subset_Icc_self hc)).mono Ioo_subset_Icc_self
    exact (continuousAt_unitOf (hQne c hc)).comp_continuousWithinAt hQc
  have hIoo : ∀ c ∈ Ioo (H m) (H t₀), t₀ < τ₁ c ∧ τ₂ c < t₀ + 2 * π ∧ τ₁ c < m ∧ m < τ₂ c := by
    intro c hc
    obtain ⟨hs₁, hH₁⟩ := spec1 c (Ioo_subset_Icc_self hc)
    obtain ⟨hs₂, hH₂⟩ := spec2 c (Ioo_subset_Icc_self hc)
    refine ⟨lt_of_le_of_ne hs₁.1 fun e => ?_, lt_of_le_of_ne hs₂.2 fun e => ?_,
      lt_of_le_of_ne hs₁.2 fun e => ?_, lt_of_le_of_ne hs₂.1 fun e => ?_⟩
    · rw [← e] at hH₁
      rw [hH₁] at hc
      exact lt_irrefl _ hc.2
    · rw [e, hend] at hH₂
      rw [← hH₂] at hc
      exact lt_irrefl _ hc.2
    · rw [e] at hH₁
      rw [← hH₁] at hc
      exact lt_irrefl _ hc.1
    · rw [← e] at hH₂
      rw [← hH₂] at hc
      exact lt_irrefl _ hc.1
  have hτ₁b : Tendsto τ₁ (𝓝[Ioo (H m) (H t₀)] H t₀) (𝓝 t₀) := by
    have := (hτ₁ (H t₀) ⟨hlow.le, le_rfl⟩).tendsto
    rw [e1b] at this
    exact this.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hτ₂b : Tendsto (fun c => τ₂ c - 2 * π) (𝓝[Ioo (H m) (H t₀)] H t₀) (𝓝 t₀) := by
    have := (hτ₂ (H t₀) ⟨hlow.le, le_rfl⟩).tendsto
    rw [e2b] at this
    simpa using (this.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)).sub_const (2 * π)
  have hτ₁a : Tendsto τ₁ (𝓝[Ioo (H m) (H t₀)] H m) (𝓝 m) := by
    have := (hτ₁ (H m) ⟨le_rfl, hlow.le⟩).tendsto
    rw [e1a] at this
    exact this.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hτ₂a : Tendsto τ₂ (𝓝[Ioo (H m) (H t₀)] H m) (𝓝 m) := by
    have := (hτ₂ (H m) ⟨le_rfl, hlow.le⟩).tendsto
    rw [e2a] at this
    exact this.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hqt := tendsto_chord_quotient (hgd t₀) hτ₁b hτ₂b (by
    filter_upwards [self_mem_nhdsWithin] with c hc
    obtain ⟨i1, i2, -, -⟩ := hIoo c hc
    exact ⟨by linarith, i1.le, by linarith⟩)
  have hqm := tendsto_chord_quotient (hgd m) hτ₂a hτ₁a (by
    filter_upwards [self_mem_nhdsWithin] with c hc
    obtain ⟨-, -, i3, i4⟩ := hIoo c hc
    exact ⟨i3.le, i4.le, by linarith⟩)
  have htop : Tendsto F (𝓝[<] H t₀) (𝓝 (unitOf (-horiz (deriv g t₀)))) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hlow]
    have h' := (continuousAt_unitOf (neg_ne_zero.2 hvt)).tendsto.comp
      ((continuous_horiz'.neg.tendsto (deriv g t₀)).comp hqt)
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    obtain ⟨i1, i2, -, -⟩ := hIoo c hc
    have hr : 0 < (τ₁ c - (τ₂ c - 2 * π))⁻¹ := inv_pos.2 (by linarith)
    simp only [comp_apply, hFdef, Pi.neg_apply]
    rw [horiz_smul, horiz_sub, hgp, ← mul_neg, neg_sub, unitOf_mul hr]
    exact congrArg unitOf (hQ c).symm
  have hbot : Tendsto F (𝓝[>] H m) (𝓝 (unitOf (horiz (deriv g m)))) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hlow]
    have h' := (continuousAt_unitOf hvm).tendsto.comp
      ((continuous_horiz'.tendsto (deriv g m)).comp hqm)
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    obtain ⟨-, -, i3, i4⟩ := hIoo c hc
    have hr : 0 < (τ₂ c - τ₁ c)⁻¹ := inv_pos.2 (by linarith)
    simp only [comp_apply, hFdef]
    rw [horiz_smul, horiz_sub, unitOf_mul hr]
    exact congrArg unitOf (hQ c).symm
  set E := extendFrom (Ioo (H m) (H t₀)) F with hEdef
  have hE : ContinuousOn E (Icc (H m) (H t₀)) := continuousOn_Icc_extendFrom_Ioo hFc hbot htop
  have hEF : ∀ c ∈ Ioo (H m) (H t₀), E c = F c := extendFrom_extends hFc
  have hnorm : ∀ c ∈ Icc (H m) (H t₀), ‖E c‖ = 1 := by
    intro c hc
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hc with rfl | rfl | hc'
    · rw [hEdef, eq_lim_at_left_extendFrom_Ioo hlow hbot]
      exact norm_unitOf hvm
    · rw [hEdef, eq_lim_at_right_extendFrom_Ioo hlow htop]
      exact norm_unitOf (neg_ne_zero.2 hvt)
    · rw [hEF c hc']
      exact norm_unitOf (hQne c hc')
  let u : ℝ → Circle := fun c =>
    if h : ‖E c‖ = 1 then ⟨E c, mem_sphere_zero_iff_norm.2 h⟩ else 1
  have hu : ∀ c ∈ Icc (H m) (H t₀), (u c : ℂ) = E c := fun c hc => by
    rw [show u c = ⟨E c, mem_sphere_zero_iff_norm.2 (hnorm c hc)⟩ from dif_pos (hnorm c hc)]
  refine ⟨u, ?_, fun c hc => ?_⟩
  · have hind : Topology.IsInducing (fun z : Circle => (z : ℂ)) :=
      Topology.IsInducing.subtypeVal
    exact hind.continuousOn_iff.2 (hE.congr fun c hc => hu c hc)
  · rw [hu c (Ioo_subset_Icc_self hc), hEF c hc]
    rfl

end BridgeTrefoil
