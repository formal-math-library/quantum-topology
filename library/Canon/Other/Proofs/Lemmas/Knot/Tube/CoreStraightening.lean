import Canon.Other.Proofs.Lemmas.Manifold.Disc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Straightening a map of the solid torus near its core

A map of `S¹ × ℂ` that follows the core with degree one and is fibrewise differentiable along it,
turning once about it and not round it, agrees near the core with a homeomorphism supported in a
compact set. The map is split into a small fibrewise perturbation, a fibrewise linear map,
straightened in radius and in angle, and a map of the circle in each level.
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.SolidTorus

/-- A continuous bijection which is the identity off a compact set is a homeomorphism. -/
theorem exists_homeomorph_of_bijective {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactlyCoherentSpace X] {F : X → X} (hc : Continuous F) (hb : Bijective F) {K : Set X}
    (hK : IsCompact K) (hF : ∀ x ∉ K, F x = x) : ∃ r : X ≃ₜ X, ⇑r = F := by
  have hp : IsProperMap F := isProperMap_iff_isCompact_preimage.2 ⟨hc, fun C hC =>
    (hC.union hK).of_isClosed_subset (hC.isClosed.preimage hc) fun x hx =>
      (em (x ∈ K)).elim Or.inr fun h => Or.inl (hF x h ▸ hx)⟩
  exact ⟨(Equiv.ofBijective F hb).toHomeomorphOfContinuousClosed hc hp.isClosedMap, rfl⟩

/-- A circle map with real angle `η` that is injective stays bijective when the angle is shrunk. -/
theorem bijective_exp_mul (η : C(Circle, ℝ)) (h : Injective fun z => Circle.exp (η z) * z)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Bijective fun z => Circle.exp (s * η z) * z := by
  set L : ℝ → ℝ := fun t => η (Circle.exp t) + t with hL
  have hper : ∀ t, L (t + 2 * Real.pi) = L t + 2 * Real.pi := fun t => by
    simp only [hL, Circle.exp_add, Circle.exp_two_pi, mul_one]; ring
  have hLc : Continuous L := by fun_prop
  have hLi : Injective L := fun t t' e => by
    have hz : Circle.exp t = Circle.exp t' := h <| by
      show Circle.exp (η (Circle.exp t)) * Circle.exp t =
        Circle.exp (η (Circle.exp t')) * Circle.exp t'
      simp only [← Circle.exp_add]
      exact congrArg Circle.exp e
    simpa [hL, hz] using e
  have hmono : StrictMono L := (hLc.strictMono_of_inj hLi).resolve_right fun ha => by
    have := ha (show (0 : ℝ) < 0 + 2 * Real.pi by linarith [Real.pi_pos])
    linarith [hper 0, Real.pi_pos]
  set M : ℝ → ℝ := fun t => s * η (Circle.exp t) + t with hM
  have hMmono : StrictMono M := fun t t' htt => by
    have h1 := hmono htt
    simp only [hL, hM] at h1 ⊢
    rcases hs.2.lt_or_eq with h2 | h2
    · nlinarith [mul_le_mul_of_nonneg_left h1.le hs.1,
        mul_lt_mul_of_pos_left htt (sub_pos.2 h2)]
    · subst h2; linarith
  have hMper : ∀ (t : ℝ) (m : ℤ), M (t + m * (2 * Real.pi)) = M t + m * (2 * Real.pi) :=
    fun t m => by simp only [hM, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]; ring
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, ‖η z‖ ≤ C :=
    ⟨‖η‖, η.norm_coe_le_norm⟩
  refine ⟨fun z z' e => ?_, fun y => ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    obtain ⟨t', rfl⟩ : ∃ t, Circle.exp t = z' := ⟨_, Circle.exp_arg z'⟩
    simp only [← Circle.exp_add] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    have : t = t' + m * (2 * Real.pi) := hMmono.injective (hm.trans (hMper t' m).symm)
    rw [this, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  · obtain ⟨u, rfl⟩ : ∃ u, Circle.exp u = y := ⟨_, Circle.exp_arg y⟩
    have hb : ∀ t, |M t - t| ≤ C := fun t => by
      simp only [hM, add_sub_cancel_right, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hC _)
    have h1 := abs_le.1 (hb (u - C))
    have h2 := abs_le.1 (hb (u + C))
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show u - C ≤ u + C by linarith)
      (show Continuous M by fun_prop).continuousOn
      (show u ∈ Icc (M (u - C)) (M (u + C)) from ⟨by linarith, by linarith⟩)
    exact ⟨Circle.exp t, by simp only [← Circle.exp_add]; exact congrArg Circle.exp ht⟩

/-- A cut-off which is `1` up to `δ` and `0` from `2 δ` on. -/
private def cutoff (δ r : ℝ) : ℝ := max 0 (min 1 (2 - r / δ))

/-- The cut-off takes values in the unit interval. -/
private theorem cutoff_mem {δ r : ℝ} : cutoff δ r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The cut-off is `1` up to `δ`. -/
private theorem cutoff_eq_one {δ r : ℝ} (hδ : 0 < δ) (h : r ≤ δ) : cutoff δ r = 1 := by
  have : r / δ ≤ 1 := (div_le_one hδ).2 h
  simp [cutoff, min_eq_left (show (1 : ℝ) ≤ 2 - r / δ by linarith)]

/-- The cut-off vanishes from `2 δ` on. -/
private theorem cutoff_eq_zero {δ r : ℝ} (hδ : 0 < δ) (h : 2 * δ ≤ r) : cutoff δ r = 0 := by
  have : 2 ≤ r / δ := (le_div_iff₀ hδ).2 h
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The cut-off is Lipschitz with constant `1 / δ`. -/
private theorem abs_cutoff_sub_le {δ : ℝ} (hδ : 0 < δ) (r r' : ℝ) :
    |cutoff δ r - cutoff δ r'| ≤ |r - r'| / δ := by
  refine (abs_max_sub_max_le_max 0 (min 1 (2 - r / δ)) 0 (min 1 (2 - r' / δ))).trans
    (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max 1 (2 - r / δ) 1 (2 - r' / δ)).trans
    (max_le (by simp; positivity) ?_)
  rw [show 2 - r / δ - (2 - r' / δ) = (r' - r) / δ by ring, abs_div, abs_of_pos hδ, abs_sub_comm]

/-- A bounded complex multiplier, continuous off the core, gives a continuous map of the solid
torus that multiplies the fibre coordinate by it. -/
private theorem continuous_fibreMul {μ : Circle × ℂ → ℂ}
    (hμ : ContinuousOn μ {p | p.2 ≠ 0}) {C : ℝ} (hC : ∀ p, ‖μ p‖ ≤ C) :
    Continuous fun p : Circle × ℂ => ((p.1, μ p * p.2) : Circle × ℂ) := by
  refine continuous_fst.prodMk (continuous_iff_continuousAt.2 fun p => ?_)
  by_cases hp : p.2 = 0
  · show Filter.Tendsto _ _ (𝓝 (μ p * p.2))
    rw [hp, mul_zero]
    refine squeeze_zero_norm (fun q => (norm_mul_le (μ q) q.2).trans
      (mul_le_mul_of_nonneg_right (hC q) (norm_nonneg _))) ?_
    exact ((continuous_const (y := C)).mul (continuous_snd (X := Circle) (Y := ℂ)).norm).tendsto'
      p _ (by simp [hp])
  · exact (hμ.continuousAt ((isOpen_ne.preimage continuous_snd).mem_nhds hp)).mul
      continuous_snd.continuousAt

/-- The direction is continuous away from the origin. -/
private theorem continuousOn_direction :
    ContinuousOn Manifold.CollaredDisc.direction {w : ℂ | w ≠ 0} :=
  Manifold.CollaredDisc.contMDiffOn_direction.continuousOn

/-- An angle function that makes each level circle map injective is realised near the core by a
compactly supported homeomorphism that moves each point along its level. -/
theorem exists_homeomorph_baseTwist (η : C(Circle × ℂ, ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hinj : ∀ w, ‖w‖ ≤ 2 * δ → Injective fun z => Circle.exp (η (z, w)) * z) :
    ∃ r : Circle × ℂ ≃ₜ Circle × ℂ, (∀ p : Circle × ℂ, 2 * δ < ‖p.2‖ → r p = p) ∧
      ∀ z w, ‖w‖ ≤ δ → r (z, w) = (Circle.exp (η (z, w)) * z, w) := by
  let F : Circle × ℂ → Circle × ℂ := fun p =>
    (Circle.exp (cutoff δ ‖p.2‖ * η p) * p.1, p.2)
  have hc : Continuous F := by simp only [F, cutoff]; fun_prop
  have hlevel : ∀ w, Bijective fun z => Circle.exp (cutoff δ ‖w‖ * η (z, w)) * z := fun w => by
    rcases le_or_gt ‖w‖ (2 * δ) with h | h
    · exact bijective_exp_mul ⟨fun z => η (z, w), by fun_prop⟩ (hinj w h) cutoff_mem
    · simp only [cutoff_eq_zero hδ h.le, zero_mul, Circle.exp_zero, one_mul]; exact bijective_id
  have hb : Bijective F := ⟨fun ⟨z, w⟩ ⟨z', w'⟩ e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain rfl : w = w' := e2
    exact Prod.ext ((hlevel w).1 e1) rfl, fun y => by
    obtain ⟨z, hz⟩ := (hlevel y.2).2 y.1
    exact ⟨(z, y.2), Prod.ext hz rfl⟩⟩
  obtain ⟨r, hr⟩ := exists_homeomorph_of_bijective hc hb
    (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (2 * δ))) fun p hp => by
      have : 2 * δ < ‖p.2‖ := by simpa using hp
      simp [F, cutoff_eq_zero hδ this.le]
  exact ⟨r, fun p hp => by simp [hr, F, cutoff_eq_zero hδ hp.le],
    fun z w hw => by simp [hr, F, cutoff_eq_one hδ hw]⟩

/-- A turning of each fibre circle is realised near the core by a compactly supported
homeomorphism that keeps fibres and radii. -/
theorem exists_homeomorph_angleTwist (η : C(Circle × Circle, ℝ))
    (hinj : ∀ z, Injective fun u => Circle.exp (η (z, u)) * u) :
    ∃ r : Circle × ℂ ≃ₜ Circle × ℂ, (∀ p : Circle × ℂ, 2 < ‖p.2‖ → r p = p) ∧
      ∀ z w, ‖w‖ ≤ 1 → r (z, w) =
        (z, (Circle.exp (η (z, Manifold.CollaredDisc.direction w)) : ℂ) * w) := by
  open Manifold.CollaredDisc in
  let μ : Circle × ℂ → ℂ := fun p =>
    (Circle.exp (cutoff 1 ‖p.2‖ * η (p.1, direction p.2)) : ℂ)
  have hμ : ContinuousOn μ {p | p.2 ≠ 0} := by
    have hd : ContinuousOn (fun p : Circle × ℂ => direction p.2) {p | p.2 ≠ 0} :=
      continuousOn_direction.comp continuous_snd.continuousOn fun _ h => h
    exact (continuous_subtype_val.comp Circle.exp.continuous).comp_continuousOn
      (((by unfold cutoff; fun_prop : Continuous fun p : Circle × ℂ =>
          cutoff 1 ‖p.2‖).continuousOn).mul
        (η.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk hd)))
  have hc := continuous_fibreMul hμ (C := 1) fun p => (Circle.norm_coe _).le
  have hdir : ∀ (u : Circle) {r : ℝ}, 0 < r → direction ((r : ℂ) * u) = u := fun u r hr =>
    Circle.coe_injective (by
      rw [coe_direction (by simp [hr.ne', Circle.coe_ne_zero])]
      simp [abs_of_pos hr, hr.ne', Circle.norm_coe])
  have hpolar : ∀ w : ℂ, w ≠ 0 → ((‖w‖ : ℂ) * direction w) = w := fun w hw => by
    rw [coe_direction hw, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), Complex.ofReal_one, one_mul]
  have hlevel : ∀ z (t : ℝ), Bijective fun u => Circle.exp (cutoff 1 t * η (z, u)) * u :=
    fun z t => bijective_exp_mul ⟨fun u => η (z, u), by fun_prop⟩ (hinj z) cutoff_mem
  have hb : Bijective fun p : Circle × ℂ => ((p.1, μ p * p.2) : Circle × ℂ) := by
    refine ⟨fun p q e => ?_, fun y => ?_⟩
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨z, w⟩ := p
      obtain ⟨z', w'⟩ := q
      obtain rfl : z = z' := e1
      have hn : ‖w‖ = ‖w'‖ := by
        simpa only [μ, norm_mul, Circle.norm_coe, one_mul] using congrArg norm e2
      by_cases hw : w = 0
      · subst hw
        rw [norm_zero, eq_comm, norm_eq_zero] at hn
        rw [hn]
      · have hw' : w' ≠ 0 := fun h => hw (norm_eq_zero.1 (by rw [hn, h, norm_zero]))
        refine Prod.ext rfl ?_
        rw [← hpolar w hw, ← hpolar w' hw', hn]
        refine congrArg (fun u : Circle => ((‖w'‖ : ℂ) * u)) ((hlevel z ‖w'‖).1 ?_)
        refine Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
          (norm_ne_zero_iff.2 hw')) ?_)
        have e3 : (Circle.exp (cutoff 1 ‖w‖ * η (z, direction w)) : ℂ) * w =
            (Circle.exp (cutoff 1 ‖w'‖ * η (z, direction w')) : ℂ) * w' := e2
        rw [hn] at e3
        conv_lhs at e3 => arg 2; rw [← hpolar w hw, hn]
        conv_rhs at e3 => arg 2; rw [← hpolar w' hw']
        simp only [Circle.coe_mul]
        linear_combination e3
    · obtain ⟨z, y⟩ := y
      by_cases hy : y = 0
      · exact ⟨(z, 0), by simp [hy]⟩
      · obtain ⟨u, hu⟩ := (hlevel z ‖y‖).2 (direction y)
        have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
        refine ⟨(z, (‖y‖ : ℂ) * u), Prod.ext rfl ?_⟩
        show μ (z, _) * ((‖y‖ : ℂ) * u) = y
        simp only [μ, hdir u hpos, norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe,
          mul_one]
        conv_rhs => rw [← hpolar y hy, ← hu]
        rw [Circle.coe_mul]; ring
  obtain ⟨r, hr⟩ := exists_homeomorph_of_bijective hc hb
    (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 2)) fun p hp => by
      have : 2 < ‖p.2‖ := by simpa using hp
      simp [μ, cutoff_eq_zero one_pos (show 2 * (1 : ℝ) ≤ _ by linarith)]
  exact ⟨r, fun p hp => by simp [hr, μ, cutoff_eq_zero one_pos (show 2 * (1 : ℝ) ≤ _ by linarith)],
    fun z w hw => by simp [hr, μ, cutoff_eq_one one_pos hw]⟩

/-- A positive change of scale on each ray is realised near the core by a compactly supported
homeomorphism that keeps fibres and rays. -/
theorem exists_homeomorph_radial (ρ : C(Circle × Circle, ℝ)) (hρ : ∀ p, 0 < ρ p) :
    ∃ (r : Circle × ℂ ≃ₜ Circle × ℂ) (B : ℝ), (∀ p : Circle × ℂ, B < ‖p.2‖ → r p = p) ∧
      ∀ z w, ‖w‖ ≤ 1 → r (z, w) = (z, (ρ (z, Manifold.CollaredDisc.direction w) : ℂ) * w) := by
  open Manifold.CollaredDisc in
  obtain ⟨B, hρB, hB⟩ : ∃ B, (∀ p, ρ p < B) ∧ 1 < B :=
    ⟨‖ρ‖ + 2, fun p => by
      have := (Real.le_norm_self (ρ p)).trans (ρ.norm_coe_le_norm p); linarith,
      by linarith [norm_nonneg ρ]⟩
  -- `t (1 + (c - 1) q t)` is piecewise linear: slope `c` up to `1`, equal to `t` from `B` on
  let q : ℝ → ℝ := fun t => max 0 (min 1 ((B / max t 1 - 1) / (B - 1)))
  have hq1 : ∀ t, t ≤ 1 → q t = 1 := fun t ht => by
    simp [q, max_eq_right ht, div_self (sub_pos.2 hB).ne']
  have hqB : ∀ t, B ≤ t → q t = 0 := fun t ht => by
    have h0 : 0 < t := by linarith
    simp only [q, max_eq_left (show (1 : ℝ) ≤ t by linarith)]
    refine max_eq_left ((min_le_right _ _).trans ?_)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((div_le_one h0).2 ht)) (by linarith)
  have hqmid : ∀ t, 1 ≤ t → t ≤ B → q t * t = (B - t) / (B - 1) := fun t h1 h2 => by
    have h0 : 0 < t := by linarith
    have h3 : (B / t - 1) / (B - 1) ≤ 1 := by
      rw [div_le_one (sub_pos.2 hB), sub_le_sub_iff_right, div_le_iff₀ h0]; nlinarith
    have h4 : 0 ≤ (B / t - 1) / (B - 1) :=
      div_nonneg (sub_nonneg.2 ((one_le_div h0).2 h2)) (by linarith)
    simp only [q, max_eq_left h1, min_eq_right h3, max_eq_right h4]
    field_simp
  have hqc : Continuous q := continuous_const.max (continuous_const.min (((continuous_const.div
    (continuous_id.max continuous_const) fun t =>
      (lt_of_lt_of_le one_pos (le_max_right t 1)).ne').sub continuous_const).div_const _))
  have hqI : ∀ t, q t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let m : ℝ → ℝ → ℝ := fun c t => 1 + (c - 1) * q t
  have hmpos : ∀ c t, 0 < c → 0 < m c t := fun c t hc => by
    obtain ⟨h0, h1⟩ := hqI t
    rcases h1.lt_or_eq with h | h
    · simp only [m]; nlinarith [mul_nonneg hc.le h0]
    · simp only [m, h]; linarith
  have hmono : ∀ c, 0 < c → c < B → StrictMonoOn (fun t => m c t * t) (Ici 0) := by
    intro c hc hcB
    have e1 : ∀ t, t ≤ 1 → m c t * t = c * t := fun t ht => by simp [m, hq1 t ht]
    have e2 : ∀ t, 1 ≤ t → t ≤ B → m c t * t = t + (c - 1) * ((B - t) / (B - 1)) :=
      fun t h h' => by rw [← hqmid t h h']; simp only [m]; ring
    have e3 : ∀ t, B ≤ t → m c t * t = t := fun t ht => by simp [m, hqB t ht]
    have h01 : StrictMonoOn (fun t => m c t * t) (Icc 0 1) := fun a ha b hb hab => by
      show m c a * a < m c b * b
      rw [e1 a ha.2, e1 b hb.2]; exact mul_lt_mul_of_pos_left hab hc
    have h12 : StrictMonoOn (fun t => m c t * t) (Icc 1 B) := fun a ha b hb hab => by
      show m c a * a < m c b * b
      rw [e2 a ha.1 ha.2, e2 b hb.1 hb.2, ← sub_pos,
        show b + (c - 1) * ((B - b) / (B - 1)) - (a + (c - 1) * ((B - a) / (B - 1))) =
          (b - a) * (B - c) / (B - 1) by
        field_simp [(sub_pos.2 hB).ne']; ring]
      exact div_pos (mul_pos (sub_pos.2 hab) (sub_pos.2 hcB)) (sub_pos.2 hB)
    have h3' : StrictMonoOn (fun t => m c t * t) (Ici B) := fun a ha b hb hab => by
      show m c a * a < m c b * b
      rw [e3 a ha, e3 b hb]; exact hab
    have := (h12.union h3' (isGreatest_Icc hB.le) isLeast_Ici)
    rw [Icc_union_Ici_eq_Ici hB.le] at this
    have := h01.union this (isGreatest_Icc zero_le_one) isLeast_Ici
    rwa [Icc_union_Ici_eq_Ici zero_le_one] at this
  let μ : Circle × ℂ → ℂ := fun p => (m (ρ (p.1, direction p.2)) ‖p.2‖ : ℝ)
  have hμ : ContinuousOn μ {p | p.2 ≠ 0} := by
    refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add
      ((ContinuousOn.sub ?_ continuousOn_const).mul (hqc.comp continuous_snd.norm).continuousOn))
    exact ρ.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk
      (continuousOn_direction.comp continuous_snd.continuousOn fun _ h => h))
  have hc := continuous_fibreMul hμ (C := 1 + B) fun p => by
    simp only [μ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hmpos _ _ (hρ _)), m]
    have h1 := hρ (p.1, direction p.2)
    have h2 := hρB (p.1, direction p.2)
    obtain ⟨h3, h4⟩ := hqI ‖p.2‖
    nlinarith [mul_le_mul_of_nonneg_left h4 (h1.trans h2).le, mul_le_mul_of_nonneg_right h2.le h3]
  have hdir : ∀ (w : ℂ) {t : ℝ}, 0 < t → w ≠ 0 → direction ((t : ℂ) * w) = direction w :=
    fun w t ht hw => Circle.coe_injective (by
      rw [coe_direction (mul_ne_zero (by simp [ht.ne']) hw), coe_direction hw]
      simp [abs_of_pos ht, mul_assoc, mul_left_comm, ht.ne'])
  have hb : Bijective fun p : Circle × ℂ => ((p.1, μ p * p.2) : Circle × ℂ) := by
    refine ⟨fun ⟨z, w⟩ ⟨z', w'⟩ e => ?_, fun ⟨z, y⟩ => ?_⟩
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain rfl : z = z' := e1
      simp only [μ] at e2
      by_cases hw : w = 0
      · subst hw
        rw [mul_zero, eq_comm, mul_eq_zero] at e2
        rw [e2.resolve_left (by simp [(hmpos _ _ (hρ _)).ne'])]
      · have hw' : w' ≠ 0 := fun h => by
          rw [h, mul_zero, mul_eq_zero] at e2
          exact hw (e2.resolve_left (by simp [(hmpos _ _ (hρ _)).ne']))
        have hd : direction w = direction w' := by
          rw [← hdir w (hmpos _ ‖w‖ (hρ (z, direction w))) hw, e2,
            hdir w' (hmpos _ _ (hρ _)) hw']
        have hn := congrArg norm e2
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hmpos _ _ (hρ _)), hd] at hn
        have := (hmono _ (hρ _) (hρB _)).injOn (norm_nonneg w) (norm_nonneg w') hn
        simp only [hd, this] at e2
        exact Prod.ext rfl (mul_left_cancel₀ (by simp [(hmpos _ _ (hρ _)).ne']) e2)
    · by_cases hy : y = 0
      · exact ⟨(z, 0), by simp [hy]⟩
      · set c := ρ (z, direction y)
        obtain ⟨t, ht0, ht⟩ : ∃ t, 0 ≤ t ∧ m c t * t = ‖y‖ := by
          obtain ⟨t, ht, e⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ max B ‖y‖ from
            le_max_of_le_left (by linarith))
            ((continuous_const.add (continuous_const.mul hqc)).mul continuous_id).continuousOn
            (show ‖y‖ ∈ Icc (m c 0 * 0) (m c (max B ‖y‖) * max B ‖y‖) by
              simp [m, hqB _ (le_max_left B ‖y‖)])
          exact ⟨t, ht.1, e⟩
        have htpos : 0 < t := ht0.lt_of_ne fun h => hy (norm_eq_zero.1 (by rw [← ht, ← h, mul_zero]))
        refine ⟨(z, ((t / ‖y‖ : ℝ) : ℂ) * y), Prod.ext rfl ?_⟩
        have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
        simp only [μ, hdir y (div_pos htpos hny) hy, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (div_pos htpos hny), div_mul_cancel₀ _ hny.ne']
        rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_div_assoc, ht, div_self hny.ne',
          Complex.ofReal_one, one_mul]
  obtain ⟨r, hr⟩ := exists_homeomorph_of_bijective hc hb
    (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) B)) fun p hp => by
      have : B < ‖p.2‖ := by simpa using hp
      simp [μ, m, hqB _ this.le]
  exact ⟨r, B, fun p hp => by simp [hr, μ, m, hqB _ hp.le],
    fun z w hw => by simp [hr, μ, m, hq1 _ hw]⟩

/-- A family of injective linear maps of the fibres that turn once about the core and not round it
is realised near the core by a compactly supported homeomorphism. -/
theorem exists_homeomorph_linear {A : Circle → ℂ →L[ℝ] ℂ} (hA : Continuous A)
    (hinj : ∀ z, Injective (A z)) (η : C(Circle × Circle, ℝ))
    (hη : ∀ z (u : Circle),
      Manifold.CollaredDisc.direction (A z u) = Circle.exp (η (z, u)) * u) :
    ∃ (r : Circle × ℂ ≃ₜ Circle × ℂ) (B δ : ℝ), 0 < δ ∧
      (∀ p : Circle × ℂ, B < ‖p.2‖ → r p = p) ∧ ∀ z w, ‖w‖ ≤ δ → r (z, w) = (z, A z w) := by
  open Manifold.CollaredDisc in
  have hne : ∀ z (u : Circle), A z u ≠ 0 := fun z u h =>
    Circle.coe_ne_zero u (hinj z (h.trans (A z).map_zero.symm))
  let ρ : C(Circle × Circle, ℝ) := ⟨fun p => ‖A p.1 p.2‖, by fun_prop⟩
  obtain ⟨r₁, B, hr₁, hr₁'⟩ := exists_homeomorph_radial ρ fun p => norm_pos_iff.2 (hne _ _)
  have htwist : ∀ z, Injective fun u => Circle.exp (η (z, u)) * u := fun z u v e => by
    simp only [← hη] at e
    have e' : ‖A z u‖⁻¹ • A z u = ‖A z v‖⁻¹ • A z v := by
      rw [← coe_direction (hne z u), e, coe_direction (hne z v)]
    rw [← (A z).map_smul, ← (A z).map_smul] at e'
    have e'' := hinj z e'
    have hn := congrArg norm e''
    simp only [norm_smul, Circle.norm_coe, mul_one, norm_inv, norm_norm, inv_inj] at hn
    rw [hn] at e''
    exact Circle.coe_injective (smul_right_injective ℂ
      (inv_ne_zero (norm_ne_zero_iff.2 (hne z v))) e'')
  obtain ⟨r₂, hr₂, hr₂'⟩ := exists_homeomorph_angleTwist η htwist
  refine ⟨r₁.trans r₂, max B 2, 1 / (‖ρ‖ + 1), by positivity, fun p hp => ?_, fun z w hw => ?_⟩
  · rw [Homeomorph.trans_apply, hr₁ p ((le_max_left _ _).trans_lt hp),
      hr₂ p ((le_max_right _ _).trans_lt hp)]
  have hK : 0 < ‖ρ‖ + 1 := by positivity
  have hw1 : ‖w‖ ≤ 1 := hw.trans ((div_le_one hK).2 (by linarith [norm_nonneg ρ]))
  rw [Homeomorph.trans_apply, hr₁' z w hw1]
  by_cases hw0 : w = 0
  · simp [hw0, hr₂' z 0 (by simp)]
  set c := ρ (z, direction w) with hc
  have hc0 : 0 < c := norm_pos_iff.2 (hne _ _)
  have hbound : ‖(c : ℂ) * w‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
    calc c * ‖w‖ ≤ (‖ρ‖ + 1) * (1 / (‖ρ‖ + 1)) := by
          gcongr
          linarith [(Real.le_norm_self c).trans (ρ.norm_coe_le_norm (z, direction w))]
      _ = 1 := mul_one_div_cancel hK.ne'
  have hd : direction ((c : ℂ) * w) = direction w := Circle.coe_injective (by
    rw [coe_direction (mul_ne_zero (by simp [hc0.ne']) hw0), coe_direction hw0]
    simp [abs_of_pos hc0, mul_assoc, mul_left_comm, hc0.ne'])
  rw [hr₂' z _ hbound, hd]
  refine Prod.ext rfl ?_
  have hpolar : ‖w‖ • (direction w : ℂ) = w := by
    rw [coe_direction hw0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul]
  have e : (c : ℂ) * ((Circle.exp (η (z, direction w)) * direction w : Circle) : ℂ) =
      A z (direction w) := by
    rw [← hη, coe_direction (hne _ _), ← Complex.real_smul, smul_smul, hc]
    show (‖A z (direction w)‖ * ‖A z (direction w)‖⁻¹) • _ = _
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne _ _)), one_smul]
  show (Circle.exp (η (z, direction w)) : ℂ) * ((c : ℂ) * w) = A z w
  have hA' : A z w = ‖w‖ • A z (direction w) := by rw [← (A z).map_smul, hpolar]
  rw [Complex.real_smul] at hpolar
  rw [hA', ← e, Complex.real_smul, Circle.coe_mul]
  linear_combination -((Circle.exp (η (z, direction w)) : ℂ) * c) * hpolar

/-- A fibrewise perturbation of the identity with small Lipschitz constant agrees near the core
with a compactly supported homeomorphism. -/
theorem exists_homeomorph_perturb (e : C(Circle × ℂ, ℂ)) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ z, e (z, 0) = 0)
    (hlip : ∀ z w w', ‖w‖ ≤ 2 * δ → ‖w'‖ ≤ 2 * δ →
      ‖e (z, w) - e (z, w')‖ ≤ (1 / 8) * ‖w - w'‖) :
    ∃ r : Circle × ℂ ≃ₜ Circle × ℂ, (∀ p : Circle × ℂ, 2 * δ < ‖p.2‖ → r p = p) ∧
      ∀ z w, ‖w‖ ≤ δ → r (z, w) = (z, w + e (z, w)) := by
  let Ψ : Circle → ℂ → ℂ := fun z w => (cutoff δ ‖w‖ : ℂ) * e (z, w)
  have hΨ0 : ∀ z w, 2 * δ ≤ ‖w‖ → Ψ z w = 0 := fun z w h => by simp [Ψ, cutoff_eq_zero hδ h]
  have he : ∀ z w, ‖w‖ ≤ 2 * δ → ‖e (z, w)‖ ≤ δ / 4 := fun z w h => by
    have h' := hlip z w 0 h (by simpa using hδ.le)
    simp only [h0, sub_zero] at h'
    linarith
  have hcut : ∀ w w' : ℂ, |cutoff δ ‖w‖ - cutoff δ ‖w'‖| ≤ ‖w - w'‖ / δ := fun w w' =>
    (abs_cutoff_sub_le hδ _ _).trans
      (div_le_div_of_nonneg_right (abs_norm_sub_norm_le w w') hδ.le)
  have hstep : ∀ z w w', ‖w'‖ ≤ 2 * δ → ‖Ψ z w - Ψ z w'‖ ≤ 3 / 8 * ‖w - w'‖ := fun z w w' h' => by
    rcases le_or_gt ‖w‖ (2 * δ) with h | h
    · have e1 : Ψ z w - Ψ z w' = (cutoff δ ‖w‖ : ℂ) * (e (z, w) - e (z, w')) +
          ((cutoff δ ‖w‖ - cutoff δ ‖w'‖ : ℝ) : ℂ) * e (z, w') := by
        simp only [Ψ, Complex.ofReal_sub]; ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |cutoff δ ‖w‖| * ‖e (z, w) - e (z, w')‖ ≤ 1 * (1 / 8 * ‖w - w'‖) :=
        mul_le_mul (abs_le.2 ⟨by linarith [(cutoff_mem (δ := δ) (r := ‖w‖)).1],
          (cutoff_mem (δ := δ)).2⟩) (hlip z w w' h h') (norm_nonneg _) zero_le_one
      have h2 := mul_le_mul (hcut w w') (he z w' h') (norm_nonneg _) (by positivity)
      have h3 : ‖w - w'‖ / δ * (δ / 4) = ‖w - w'‖ / 4 := by field_simp
      linarith
    · have hw := cutoff_eq_zero hδ h.le
      rw [hΨ0 z w h.le, zero_sub, norm_neg]
      simp only [Ψ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 := mul_le_mul (hcut w' w) (he z w' h') (norm_nonneg _) (by positivity)
      rw [hw, sub_zero, norm_sub_rev] at h2
      have h3 : ‖w - w'‖ / δ * (δ / 4) = ‖w - w'‖ / 4 := by field_simp
      linarith [norm_nonneg (w - w')]
  have hall : ∀ z, LipschitzWith (3 / 8) (Ψ z) := fun z =>
    LipschitzWith.of_dist_le_mul fun w w' => by
      rw [dist_eq_norm, dist_eq_norm]
      push_cast
      rcases le_or_gt ‖w'‖ (2 * δ) with h' | h'
      · exact hstep z w w' h'
      rcases le_or_gt ‖w‖ (2 * δ) with h | h
      · rw [norm_sub_rev, norm_sub_rev w]; exact hstep z w' w h
      · simp [hΨ0 z w h.le, hΨ0 z w' h'.le]
  let F : Circle × ℂ → Circle × ℂ := fun p => (p.1, p.2 + Ψ p.1 p.2)
  have hc : Continuous F := by simp only [F, Ψ, cutoff]; fun_prop
  have hcon : ∀ z y, ContractingWith (3 / 8) fun w : ℂ => y - Ψ z w := fun z y =>
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w w' => by
      simpa [dist_eq_norm, norm_sub_rev, sub_sub_sub_cancel_left] using
        (hall z).dist_le_mul w w'⟩
  have hb : Bijective F := ⟨fun ⟨z, w⟩ ⟨z', w'⟩ h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : z = z' := h1
    refine Prod.ext rfl ((hcon z (w + Ψ z w)).fixedPoint_unique' ?_ ?_)
    · simp [IsFixedPt]
    · simp only [F] at h2; simp [IsFixedPt, h2], fun ⟨z, y⟩ => by
    refine ⟨(z, ContractingWith.fixedPoint _ (hcon z y)), Prod.ext rfl ?_⟩
    exact eq_sub_iff_add_eq.1 (hcon z y).fixedPoint_isFixedPt.symm⟩
  obtain ⟨r, hr⟩ := exists_homeomorph_of_bijective hc hb
    (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (2 * δ))) fun p hp => by
      have : 2 * δ < ‖p.2‖ := by simpa using hp
      simp [F, hΨ0 _ _ this.le]
  exact ⟨r, fun p hp => by simp [hr, F, hΨ0 _ _ hp.le],
    fun z w hw => by simp [hr, F, Ψ, cutoff_eq_one hδ hw]⟩

/-- A neighbourhood of the core contains all fibres of some positive radius. -/
theorem exists_fibre_subset {U : Set (Circle × ℂ)} (hU : IsOpen U)
    (h0 : ∀ z, (z, (0 : ℂ)) ∈ U) : ∃ δ > 0, ∀ z w, ‖w‖ ≤ δ → (z, w) ∈ U := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) hU
    fun p hp => by rw [show p = (p.1, 0) from Prod.ext rfl hp.2]; exact h0 _
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  exact ⟨δ / 2, half_pos hδ, fun z w hw => huv ⟨hu trivial, hball (mem_ball_zero_iff.2
    (hw.trans_lt (half_lt_self hδ)))⟩⟩

/-- A map of `S¹ × ℂ` that is injective near the core, follows it with degree one and has fibre
derivatives along it turning once about it and not round it agrees near the core with a compactly
supported homeomorphism. -/
theorem exists_homeomorph_eq_near_core (G : C(Circle × ℂ, Circle × ℂ))
    (hG0 : ∀ z, (G (z, 0)).2 = 0) {ε : ℝ} (hε : 0 < ε)
    (hGinj : InjOn G {p | ‖p.2‖ ≤ ε}) (θ : C(Circle, ℝ))
    (hθ : ∀ z, (G (z, 0)).1 = Circle.exp (θ z) * z) {A : Circle → ℂ →L[ℝ] ℂ} (hA : Continuous A)
    (hAinj : ∀ z, Injective (A z))
    (hest : ∀ c : ℝ, 0 < c → ∃ δ > 0, ∀ z w w', ‖w‖ ≤ δ → ‖w'‖ ≤ δ →
      ‖(G (z, w)).2 - (G (z, w')).2 - A z (w - w')‖ ≤ c * ‖w - w'‖)
    (η : C(Circle × Circle, ℝ))
    (hη : ∀ z (u : Circle),
      Manifold.CollaredDisc.direction (A z u) = Circle.exp (η (z, u)) * u) :
    ∃ (r : Circle × ℂ ≃ₜ Circle × ℂ) (B δ : ℝ), 0 < δ ∧
      (∀ p : Circle × ℂ, B < ‖p.2‖ → r p = p) ∧ ∀ z w, ‖w‖ ≤ δ → r (z, w) = G (z, w) := by
  obtain ⟨rA, B₂, δ₂, hδ₂, hsA, hrA⟩ := exists_homeomorph_linear hA hAinj η hη
  -- the inverse linear maps
  let Ai : Circle → ℂ →L[ℝ] ℂ := fun z => (A z).inverse
  have hAe : ∀ z, ∃ e : ℂ ≃L[ℝ] ℂ, A z = e := fun z =>
    ⟨(LinearEquiv.ofInjectiveEndo (A z).toLinearMap (hAinj z)).toContinuousLinearEquiv, rfl⟩
  have hAiA : ∀ z v, Ai z (A z v) = v := fun z v => by
    obtain ⟨e, he⟩ := hAe z
    simp [Ai, he]
  have hAAi : ∀ z v, A z (Ai z v) = v := fun z v => by
    obtain ⟨e, he⟩ := hAe z
    simp [Ai, he]
  have hAic : Continuous Ai := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨e, he⟩ := hAe z
    exact (he ▸ (contDiffAt_map_inverse e (n := 0)).continuousAt).comp hA.continuousAt
  obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn hAic.continuousOn
  obtain ⟨δ₁, hδ₁, hest'⟩ := hest (1 / (8 * (|N| + 1))) (by positivity)
  let e : C(Circle × ℂ, ℂ) := ⟨fun p => Ai p.1 ((G p).2) - p.2,
    ((hAic.comp continuous_fst).clm_apply (continuous_snd.comp G.continuous)).sub continuous_snd⟩
  obtain ⟨r₁, hs₁, hr₁⟩ := exists_homeomorph_perturb e (half_pos hδ₁) (fun z => by simp [e, hG0])
    fun z w w' hw hw' => by
      have e1 : e (z, w) - e (z, w') =
          Ai z ((G (z, w)).2 - (G (z, w')).2 - A z (w - w')) := by
        rw [map_sub (Ai z), map_sub (Ai z), hAiA]; simp [e]; abel
      rw [e1]
      refine ((Ai z).le_opNorm _).trans ((mul_le_mul ((hN z trivial).trans
        ((le_abs_self N).trans (le_add_of_nonneg_right zero_le_one)))
        (hest' z w w' (hw.trans (by linarith)) (hw'.trans (by linarith))) (norm_nonneg _)
        (by positivity)).trans (le_of_eq ?_))
      field_simp
  -- near the core `P` keeps the first coordinate and has the fibre coordinate of `G`
  let P := r₁.trans rA
  obtain ⟨δP, hδP, hδP'⟩ := exists_fibre_subset
    (U := {p : Circle × ℂ | ‖p.2‖ < δ₁ / 2 ∧ ‖Ai p.1 ((G p).2)‖ < δ₂ ∧ ‖p.2‖ < ε})
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      ((isOpen_lt ((hAic.comp continuous_fst).clm_apply
        (continuous_snd.comp G.continuous)).norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)))
    fun z => by simp [hG0, hδ₁, hδ₂, hε]
  have hP : ∀ z w, ‖w‖ ≤ δP → P (z, w) = (z, (G (z, w)).2) := fun z w hw => by
    obtain ⟨h1, h2, -⟩ := hδP' z w hw
    show rA (r₁ (z, w)) = _
    rw [hr₁ z w h1.le, show w + e (z, w) = Ai z ((G (z, w)).2) by simp [e],
      hrA z _ h2.le, hAAi]
  have hP0 : ∀ z, P.symm (z, 0) = (z, 0) := fun z =>
    P.injective (by rw [P.apply_symm_apply, hP z 0 (by simpa using hδP.le), hG0])
  -- the first coordinate of `G` in the new coordinates
  let g : C(Circle × ℂ, Circle) := ⟨fun p => (G (P.symm p)).1, by fun_prop⟩
  let q : C(Circle × ℂ, Circle) :=
    ⟨fun p => g p * (g (p.1, 0))⁻¹, by fun_prop⟩
  obtain ⟨δ₃, hδ₃, hδ₃'⟩ := exists_fibre_subset
    (U := {p : Circle × ℂ | ‖(P.symm p).2‖ < δP ∧ 0 < (q p : ℂ).re})
    ((isOpen_lt (P.symm.continuous.snd.norm) continuous_const).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_subtype_val.comp q.continuous))))
    fun z => by
      have hq0 : q (z, 0) = 1 := mul_inv_cancel _
      simp [hP0, hδP, hq0]
  let clamp : ℂ → ℂ := fun w => (δ₃ / max δ₃ ‖w‖ : ℝ) • w
  have hclampc : Continuous clamp := (continuous_const.div (continuous_const.max continuous_norm)
    fun w => (hδ₃.trans_le (le_max_left _ _)).ne').smul continuous_id
  have hclampn : ∀ w, ‖clamp w‖ ≤ δ₃ := fun w => by
    have hm : 0 < max δ₃ ‖w‖ := hδ₃.trans_le (le_max_left _ _)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ₃.le hm.le), div_mul_eq_mul_div,
      div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hδ₃.le
  have hclamp1 : ∀ w : ℂ, ‖w‖ ≤ δ₃ → clamp w = w := fun w hw => by
    simp [clamp, max_eq_left hw, hδ₃.ne']
  let η₃ : C(Circle × ℂ, ℝ) := ⟨fun p => θ p.1 + Complex.arg (q (p.1, clamp p.2) : ℂ),
    (θ.continuous.comp continuous_fst).add (continuous_iff_continuousAt.2 fun p =>
      (Complex.continuousAt_arg (Or.inl (hδ₃' _ _ (hclampn _)).2)).comp
        (f := fun p : Circle × ℂ => (q (p.1, clamp p.2) : ℂ))
        ((continuous_subtype_val.comp (q.continuous.comp
          (continuous_fst.prodMk (hclampc.comp continuous_snd)))).continuousAt))⟩
  have hη₃ : ∀ z w, ‖w‖ ≤ δ₃ → Circle.exp (η₃ (z, w)) * z = g (z, w) := fun z w hw => by
    show Circle.exp (θ z + Complex.arg (q (z, clamp w) : ℂ)) * z = g (z, w)
    rw [hclamp1 w hw, Circle.exp_add, Circle.exp_arg, mul_right_comm, ← hθ z]
    have : g (z, 0) = (G (z, 0)).1 := by simp [g, hP0]
    simp [q, ← this]
  have hpre : ∀ z w, ‖w‖ ≤ δ₃ → (P.symm (z, w)).1 = z ∧ G (P.symm (z, w)) = (g (z, w), w) := by
    intro z w hw
    have h := (hδ₃' z w hw).1
    have := hP (P.symm (z, w)).1 (P.symm (z, w)).2 h.le
    rw [Prod.eta, P.apply_symm_apply] at this
    exact ⟨(congrArg Prod.fst this).symm, Prod.ext rfl (congrArg Prod.snd this).symm⟩
  obtain ⟨r₃, hs₃, hr₃⟩ := exists_homeomorph_baseTwist η₃ (half_pos hδ₃) fun w hw z z' h => by
    have hw' : ‖w‖ ≤ δ₃ := by linarith
    simp only [hη₃ _ _ hw'] at h
    have hmem : ∀ y, P.symm (y, w) ∈ {p : Circle × ℂ | ‖p.2‖ ≤ ε} := fun y =>
      (hδP' _ _ (hδ₃' y w hw').1.le).2.2.le
    have heq := hGinj (hmem z) (hmem z') (by rw [(hpre z w hw').2, (hpre z' w hw').2, h])
    exact congrArg Prod.fst (P.symm.injective heq)
  obtain ⟨δ, hδ, hδ'⟩ := exists_fibre_subset
    (U := {p : Circle × ℂ | ‖p.2‖ < δP ∧ ‖(G p).2‖ < δ₃ / 2})
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt (continuous_snd.comp G.continuous).norm continuous_const))
    fun z => by simp [hG0, hδP, hδ₃]
  refine ⟨P.trans r₃, max (max δ₁ B₂) δ₃, δ, hδ, fun p hp => ?_, fun z w hw => ?_⟩
  · show r₃ (rA (r₁ p)) = p
    rw [hs₁ p (by linarith [le_max_left (max δ₁ B₂) δ₃, le_max_left δ₁ B₂]),
      hsA p (by linarith [le_max_left (max δ₁ B₂) δ₃, le_max_right δ₁ B₂]),
      hs₃ p (by linarith [le_max_right (max δ₁ B₂) δ₃])]
  · obtain ⟨h1, h2⟩ := hδ' z w hw
    show r₃ (P (z, w)) = _
    have hs : P.symm (z, (G (z, w)).2) = (z, w) := by
      rw [← hP z w h1.le, P.symm_apply_apply]
    rw [hP z w h1.le, hr₃ z _ h2.le, hη₃ z _ (by linarith)]
    exact Prod.ext (by simp [g, hs]) rfl

end Canon.SolidTorus

end
