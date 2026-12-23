/-
Two half-trajectories with the same value at time zero form a trajectory.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.LinearisedFlow
import Canon.Lemmas.RefinedNotions.StableManifolds.AsymptoticSum
import Canon.Lemmas.RefinedNotions.StableManifolds.Basic
import Canon.Lemmas.RefinedNotions.StableManifolds.Values

/-!
# Half-trajectories with the same value at time zero

A smooth path on the blow-up that follows the gradient flow for negative times and one that follows
it for positive times have the same derivatives of all orders at time zero, if they have the same
value there.  So together they are a smooth path.

## Main results

* `RefinedNotions.isTrajectoryOn_ite`: the two paths form a flow line.
* `RefinedNotions.IsHalfTrajectory.isTrajectory_ite`: **half-trajectories form a trajectory**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Asymptotics MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace RefinedNotions

section Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth function which vanishes on a half-line is small of every order at its end. -/
private theorem isBigO_pow {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (h0 : 0 ∈ I) (n : ℕ) {f : ℝ → V}
    (hf : ContDiff ℝ ∞ f) (h : ∀ t ∈ I, f t = 0) : f =O[𝓝 0] fun t => t ^ n := by
  induction n generalizing f with
  | zero => simpa using hf.continuous.continuousAt.isBigO_one ℝ
  | succ n ih =>
    have h1 (t : ℝ) (ht : t ∈ I) : deriv f t = 0 :=
      (hI t ht).eq_deriv _ (hf.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
        ((hasDerivWithinAt_const t I (0 : V)).congr h (h t ht))
    obtain ⟨C, hC0, hC⟩ := (ih (contDiff_infty_iff_deriv.1 hf).2 h1).exists_nonneg
    obtain ⟨ε, hε, hC⟩ := Metric.eventually_nhds_iff.1 hC.bound
    refine IsBigO.of_bound C (Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => ?_⟩)
    rw [dist_zero_right] at ht
    have h2 := (convex_closedBall (0 : ℝ) ‖t‖).norm_image_sub_le_of_norm_deriv_le (f := f)
      (C := C * ‖t‖ ^ n) (fun x _ => hf.differentiable (by simp) x) (fun x hx => ?_)
        (Metric.mem_closedBall_self (norm_nonneg t)) (mem_closedBall_zero_iff.2 le_rfl)
    · rwa [h 0 h0, sub_zero, sub_zero, mul_assoc, ← pow_succ, ← norm_pow] at h2
    · rw [mem_closedBall_zero_iff] at hx
      refine (hC (by rw [dist_zero_right]; exact hx.trans_lt ht)).trans ?_
      rw [norm_pow]
      gcongr

/-- **Two solutions** of an equation, one for negative and one for positive times, with the same
value at time zero: if they agree up to an order, they agree up to the next one. -/
private theorem eq_zero_of_deriv {f f' W : ℝ → V} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
    (hW : ContDiff ℝ ∞ W) {n : ℕ} (h : ∀ t, f t - f' t = t ^ n • W t) (h0 : f 0 = f' 0)
    {g : ℝ × ℝ → V} (hg : ContDiff ℝ ∞ g) (h₁ : ∀ t ≤ 0, deriv f t = -g (t, t ^ n))
    (h₂ : ∀ t ≥ 0, deriv f' t = -g (t, 0)) : W 0 = 0 := by
  rcases n with - | n
  · simpa [h0] using (h 0).symm
  have hd {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (hf.differentiable (by simp) t).hasDerivAt
  have h3 (t : ℝ) : t ^ n • ((n + 1 : ℝ) • W t + t • deriv W t) =
      (deriv f t + g (t, t ^ (n + 1))) - (deriv f' t + g (t, 0)) -
        (g (t, t ^ (n + 1)) - g (t, 0)) := by
    have h3 := ((hd hf t).sub (hd hf' t)).unique
      (((hasDerivAt_pow (n + 1) t).smul (hd hW t)).congr_of_eventuallyEq (.of_forall h))
    rw [add_sub_add_comm, add_sub_cancel_right, h3, Nat.add_sub_cancel]
    push_cast
    module
  have hg1 {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ fun t => g (t, a t) :=
    hg.comp (contDiff_id.prodMk ha)
  have h4 : (fun t => g (t, t ^ (n + 1)) - g (t, 0)) =O[𝓝 0] fun t : ℝ => t ^ (n + 1) := by
    obtain ⟨K, s, hs, hK⟩ := (hg.contDiffAt.of_le (by simp) :
      ContDiffAt ℝ 1 g (0, 0)).exists_lipschitzOnWith
    have h4 {a : ℝ → ℝ} (ha : Continuous a) (h0 : a 0 = 0) : ∀ᶠ t in 𝓝 0, (t, a t) ∈ s :=
      (continuous_id.prodMk ha).tendsto' 0 (0, 0) (by simp [h0]) hs
    refine IsBigO.of_bound K ?_
    filter_upwards [h4 (continuous_pow (n + 1)) (by simp), h4 continuous_const rfl] with t h5 h6
    simpa [Prod.norm_def] using hK.norm_sub_le h5 h6
  have h5 := ((isBigO_pow (uniqueDiffOn_Iic 0) self_mem_Iic (n + 1)
    ((contDiff_infty_iff_deriv.1 hf).2.add (hg1 (contDiff_id.pow (n + 1))))
      fun t ht => by simp [h₁ t ht]).sub (isBigO_pow (uniqueDiffOn_Ici 0) self_mem_Ici (n + 1)
        ((contDiff_infty_iff_deriv.1 hf').2.add (hg1 (contDiff_const (c := 0))))
          fun t ht => by simp [h₂ t ht])).sub h4
  obtain ⟨C, hC⟩ := (h5.congr_left fun t => (h3 t).symm).bound
  have h6 : Tendsto (fun t => (n + 1 : ℝ) • W t + t • deriv W t) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => C * ‖t‖) ?_
      (((continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds)
    filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with t ht ht0
    have h6 : 0 < ‖t ^ n‖ := norm_pos_iff.2 (pow_ne_zero n ht0)
    rw [norm_smul, pow_succ, norm_mul] at ht
    nlinarith
  have h7 : Continuous fun t => (n + 1 : ℝ) • W t + t • deriv W t :=
    (hW.continuous.const_smul _).add
      (continuous_id.smul (contDiff_infty_iff_deriv.1 hW).2.continuous)
  have h8 : (n + 1 : ℝ) • W 0 + (0 : ℝ) • deriv W 0 = 0 :=
    tendsto_nhds_unique ((h7.tendsto 0).mono_left nhdsWithin_le_nhds) h6
  rw [zero_smul, add_zero] at h8
  exact (smul_eq_zero.1 h8).resolve_left (Nat.cast_add_one_ne_zero n)

end Calculus

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {γ γ' : ℝ → BlownUp Y} (h₁ : IsTrajectoryOn he u (fun _ => q) (Iic 0) γ)
  (h₂ : IsTrajectoryOn he u (fun _ => q) (Ici 0) γ') (h0 : γ 0 = γ' 0)

include hu hu0 hq h₁ h₂ h0

/-- Two paths that follow the flow for negative and for positive times agree to every order at time
zero. -/
private theorem exists_eq_pow_smul (n : ℕ) : ∃ w : ℝ × Y → (Fin 3 → ℝ) × ℝ × ℍ[ℝ],
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ × ℍ[ℝ]) ∞ w ∧ ∀ t y,
      tangentAt (coordinates γ t) y - tangentAt (coordinates γ' t) y = t ^ n • w (t, y) := by
  induction n with
  | zero =>
    refine ⟨fun p => tangentAt (coordinates γ p.1) p.2 - tangentAt (coordinates γ' p.1) p.2, ?_,
      fun t y => by simp⟩
    rcases isEmpty_or_nonempty Y with hY | hY
    · exact fun p => hY.elim p.2
    · exact (isSmoothTangentPath_iff.1 h₁.1).sub (isSmoothTangentPath_iff.1 h₂.1)
  | succ n ih =>
    obtain ⟨w, hw, h⟩ := ih
    obtain ⟨w', hw', h'⟩ := exists_eq_add_smul hw
    suffices ∀ y, w (0, y) = 0 from
      ⟨w', hw', fun t y => by rw [h, h', this, zero_add, pow_succ, mul_smul]⟩
    intro y
    set z : ℝ × ℝ → MonopoleFloer.Field Y := fun p =>
      (fun x => (γ' p.1).form x + p.2 • (w (p.1, x)).1,
        fun x => (γ' p.1).spinor x + p.2 • (w (p.1, x)).2.2)
    set r : ℝ × ℝ → ℝ := fun p => (γ' p.1).radius + p.2 • (w (p.1, y)).2.1
    have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : (ℝ × ℝ) × Y => (p.1.1, p.2) :=
      (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : (ℝ × ℝ) × Y => p.1.2 :=
      contDiff_snd.contMDiff.comp contMDiff_fst
    have hz : IsSmoothFamily z :=
      ⟨(h₂.1.1.1.comp h1).add (h2.smul (contDiff_fst.contMDiff.comp (hw.comp h1))),
        (h₂.1.1.2.comp h1).add (h2.smul (contDiff_snd.snd.contMDiff.comp (hw.comp h1)))⟩
    have hwy : ContDiff ℝ ∞ fun t => w (t, y) :=
      (hw.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    have hr : ContDiff ℝ ∞ r :=
      (h₂.1.2.comp contDiff_fst).add (contDiff_snd.smul (hwy.comp contDiff_fst).snd.fst)
    have hv {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ)) :
        ContDiff ℝ ∞ fun t => tangentAt (coordinates γ t) y :=
      (contDiff_of_isSmoothFamily hγ.1 y).1.prodMk
        (hγ.2.prodMk (contDiff_of_isSmoothFamily hγ.1 y).2)
    obtain ⟨h3, h4⟩ := isSmoothFamily_blownGradient hu hu0 hq hz hr
    have h5 := contDiff_of_isSmoothFamily h3 y
    have h6 (t : ℝ) : (⟨(z (t, t ^ n)).1, r (t, t ^ n), (z (t, t ^ n)).2⟩ : BlownUp Y) = γ t :=
      BlownUp.ext (funext fun x => (sub_eq_iff_eq_add'.1 (congrArg Prod.fst (h t x))).symm)
        (sub_eq_iff_eq_add'.1 (congrArg (fun v => v.2.1) (h t y))).symm
          (funext fun x => (sub_eq_iff_eq_add'.1 (congrArg (fun v => v.2.2) (h t x))).symm)
    have h7 (t : ℝ) : (⟨(z (t, 0)).1, r (t, 0), (z (t, 0)).2⟩ : BlownUp Y) = γ' t := by
      simp [z, r]
    refine eq_zero_of_deriv (f := fun t => tangentAt (coordinates γ t) y)
      (f' := fun t => tangentAt (coordinates γ' t) y) (W := fun t => w (t, y)) (hv h₁.1) (hv h₂.1)
      hwy (h · y)
      (by simp [coordinates, h0])
      (g := fun p => tangentAt (blownGradient he u q ⟨(z p).1, r p, (z p).2⟩) y)
      (h5.1.prodMk (h4.prodMk h5.2)) (fun t ht => ?_) (fun t ht => ?_)
    · rw [(hasDerivAt_tangentAt h₁.1 y t).deriv, h₁.3 t ht, h6]
      rfl
    · rw [(hasDerivAt_tangentAt h₂.1 y t).deriv, h₂.3 t ht, h7]
      rfl

/-- The two paths form a smooth path. -/
private theorem isSmoothTangentPath_ite [Nonempty Y] :
    IsSmoothTangentPath (coordinates fun t => if t ≤ 0 then γ t else γ' t) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ × ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      if p.1 ≤ 0 then tangentAt (coordinates γ p.1) p.2 - tangentAt (coordinates γ' p.1) p.2
      else 0 := by
    simpa only [neg_nonneg] using contMDiff_ite_of_flat (τ := fun p : ℝ × Y => -p.1)
      (contDiff_neg.contMDiff.comp contMDiff_fst) fun n => by
        obtain ⟨w, hw, h⟩ := exists_eq_pow_smul hu hu0 hq h₁ h₂ h0 n
        exact ⟨_, (contDiff_const_smul ((-1 : ℝ) ^ n)).contMDiff.comp hw, fun p => by
          rw [h, Function.comp_apply, smul_smul, ← mul_pow, neg_mul_neg, mul_one]⟩
  refine isSmoothTangentPath_iff.2 (((isSmoothTangentPath_iff.1 h₂.1).add h1).congr fun p => ?_)
  rw [Pi.add_apply]
  by_cases hp : p.1 ≤ 0
  · simp [coordinates, hp]
  · simp [coordinates, hp]

/-- **Two paths that follow the flow** for negative and for positive times, with the same value at
time zero, form a flow line. -/
theorem isTrajectoryOn_ite :
    IsTrajectoryOn he u (fun _ => q) univ fun t => if t ≤ 0 then γ t else γ' t := by
  have hY := nonempty_of_isConfiguration (h₁.2 0)
  have hs := isSmoothTangentPath_ite hu hu0 hq h₁ h₂ h0
  have hI {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {γ₁ : ℝ → BlownUp Y}
      (h₁ : IsTrajectoryOn he u (fun _ => q) I γ₁)
      (h : ∀ t ∈ I, γ₁ t = if t ≤ 0 then γ t else γ' t) (t : ℝ) (ht : t ∈ I) :
      tangentTimeDeriv (coordinates fun t => if t ≤ 0 then γ t else γ' t) t =
        -blownGradient he u q (if t ≤ 0 then γ t else γ' t) := by
    rw [← h t ht, ← h₁.3 t ht]
    exact tangentTimeDeriv_congr hI hs h₁.1 (fun t ht => by simp only [coordinates, h t ht]) ht
  refine ⟨hs, fun t => ?_, fun t _ => ?_⟩
  · split_ifs
    exacts [h₁.2 t, h₂.2 t]
  · rcases le_or_gt t 0 with ht | ht
    · exact hI (uniqueDiffOn_Iic 0) h₁ (fun t ht => (if_pos ht).symm) t ht
    · refine hI (uniqueDiffOn_Ici 0) h₂ (fun t ht => ?_) t ht.le
      rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht
      · simp [h0]
      · simp [ht.not_ge]

omit h₁ h₂ in
/-- **Two half-trajectories** with the same value at time zero form a trajectory. -/
theorem IsHalfTrajectory.isTrajectory_ite {a b : CriticalClass he u q}
    (h₁ : IsHalfTrajectory he u q (Iic 0) atBot a γ)
    (h₂ : IsHalfTrajectory he u q (Ici 0) atTop b γ') :
    IsTrajectory he u q a b fun t => if t ≤ 0 then γ t else γ' t := by
  have h := isTrajectoryOn_ite hu hu0 hq h₁.1 h₂.1 h0
  refine ⟨h.1, h.2, fun t => h.3 t trivial, h₁.2.imp fun c hc => ⟨hc.1, tendsToPoint_congr ?_ hc.2⟩,
    h₂.2.imp fun c hc => ⟨hc.1, tendsToPoint_congr ?_ hc.2⟩⟩
  · filter_upwards [eventually_le_atBot 0] with t ht
    rw [if_pos ht]
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [if_neg ht.not_ge]

end RefinedNotions
