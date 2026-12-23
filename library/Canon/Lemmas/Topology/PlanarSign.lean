/-
The sign of an injective continuous map of the plane at a point: its local degree is one or
minus one.
-/
import Canon.Lemmas.Topology.PlanarLocalDegree
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Jordan.Arc

/-!
# The sign of a planar local homeomorphism

An injective continuous map `g` of an open set of the plane has local degree `1` or `-1` at
every point `x`: either `g` or its composite with the complex conjugation preserves orientation
at `x` in the sense of `IsOrientationPreservingAt`, and not both.  This gives every such map a
sign at every point, `Complex.localSign`.

The local degree is read on a small circle around `x`: it is the degree `d` of the direction of
the loop `u ↦ g (x + r u) - g x`, a self-map of the circle.  By invariance of domain the image of
a closed disc around `x` contains a disc around `g x`, on which `g` has a continuous inverse
`k`.  The loops `u ↦ k (g x + ρ f u) - x`, where `f` is the direction of the loop of `g` and the
radius `ρ` moves from the norm of the loop of `g` to a constant, have no zero; they join the
loop `u ↦ r u`, of degree one, to the loop of `k` composed with `f`.  Hence `d` times the degree
of the loop of `k` is one, and `d` is `1` or `-1`.  The conjugation inverts directions, so it
changes the sign of the degree.

## Main definitions and results

* `Complex.localSign g x`: `1` if `g` preserves orientation at `x`, and `-1` otherwise.
* `Circle.degree_invMap_comp`: inverting a self-map of the circle changes the sign of its
  degree.
* `Complex.exists_degree_circle_eq_one_or_neg_one`: the loop of an injective continuous map on
  a small circle has winding number `1` or `-1`.
* `Complex.isOrientationPreservingAt_or_conj`: an injective continuous map of an open set of
  the plane, or its composite with the conjugation, preserves orientation at each point.
* `Complex.not_isOrientationPreservingAt_conj`: a map and its composite with the conjugation do
  not both preserve orientation at a point.
-/

open scoped ComplexConjugate
open Metric Filter Topology Set

namespace Circle

/-- Inverting a self-map of the circle changes the sign of its degree. -/
theorem degree_invMap_comp (f : C(Circle, Circle)) : degree (invMap.comp f) = -degree f := by
  obtain ⟨F, hF⟩ := exists_lift f
  refine degree_eq_of_lift (F := fun t => -F t) (by fun_prop) (fun t => ?_) (t := 0) ?_
  · rw [ContinuousMap.comp_apply, invMap_apply, Circle.exp_neg, hF]
  · rw [lift_add_two_pi F.continuous hF]
    push_cast
    ring

end Circle

namespace Complex

/-- The local sign of a map of the plane at a point: `1` if the map preserves orientation there
(local degree one), `-1` otherwise.  It is meant for maps that are injective and continuous near
the point, for which `-1` means local degree `-1` (`isOrientationPreservingAt_or_conj`). -/
noncomputable def localSign (g : ℂ → ℂ) (x : ℂ) : ℝ :=
  open Classical in if IsOrientationPreservingAt g x then 1 else -1

/-- **The winding number of an injective continuous map.**  Let `g` be continuous and injective
on a closed disc around `x`.  On some smaller circle around `x` the direction of the loop
`u ↦ g (x + r u) - g x` is a self-map of the circle of degree `1` or `-1`. -/
theorem exists_degree_circle_eq_one_or_neg_one {g : ℂ → ℂ} {x : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn g (closedBall x ε)) (hi : InjOn g (closedBall x ε)) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∃ f : C(Circle, Circle),
      (∀ u : Circle, g (x + r * u) - g x = ‖g (x + r * u) - g x‖ * f u) ∧
      (Circle.degree f = 1 ∨ Circle.degree f = -1) := by
  -- the inverse of `g` on the image of the disc
  have hkc : ContinuousOn (Function.invFunOn g (closedBall x ε)) (g '' closedBall x ε) :=
    Jordan.continuousOn_invFunOn (isCompact_closedBall x ε) hc hi
  have hkg : ∀ y ∈ closedBall x ε, Function.invFunOn g (closedBall x ε) (g y) = y :=
    fun y hy => hi.leftInvOn_invFunOn hy
  have hgk : ∀ z ∈ g '' closedBall x ε, g (Function.invFunOn g (closedBall x ε) z) = z :=
    fun z hz => Function.invFunOn_eq hz
  have hxB : x ∈ closedBall x ε := mem_closedBall_self hε.le
  -- a disc around `g x` in the image
  obtain ⟨ρ, hρ, hρsub⟩ : ∃ ρ > 0, ball (g x) ρ ⊆ g '' closedBall x ε :=
    Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1
      (mem_interior_image_closedBall_of_injOn hε hc hi))
  -- a circle around `x` that is mapped into this disc
  have hcx : ContinuousAt g x := hc.continuousAt (closedBall_mem_nhds x hε)
  obtain ⟨δ, hδ, hδρ⟩ := Metric.continuousAt_iff.1 hcx ρ hρ
  have hr0 : 0 < min δ ε / 2 := half_pos (lt_min hδ hε)
  have hrδ : min δ ε / 2 < δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
  have hrε : min δ ε / 2 < ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
  generalize min δ ε / 2 = r at hr0 hrδ hrε
  have hdist : ∀ u : Circle, dist (x + (r : ℂ) * u) x = r := fun u => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
  have hmemB : ∀ u : Circle, x + (r : ℂ) * u ∈ closedBall x ε := fun u =>
    mem_closedBall.2 ((hdist u).le.trans hrε.le)
  have hne : ∀ u : Circle, g (x + r * u) - g x ≠ 0 := fun u h0 => by
    have h1 := hi (hmemB u) hxB (sub_eq_zero.1 h0)
    have h2 := hdist u
    rw [h1, dist_self] at h2
    exact hr0.ne h2
  have hsmall : ∀ u : Circle, ‖g (x + r * u) - g x‖ < ρ := fun u => by
    rw [← dist_eq_norm]
    exact hδρ (by rw [hdist u]; exact hrδ)
  let γ : C(Circle, ℂ) := ⟨fun u => g (x + r * u) - g x,
    (hc.comp_continuous (by fun_prop) hmemB).sub continuous_const⟩
  have hf : ∀ u : Circle, g (x + r * u) - g x =
      ‖g (x + r * u) - g x‖ * Circle.unitDirection γ hne u := fun u => by
    rw [Circle.coe_unitDirection]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne u)))).symm
  refine ⟨r, hr0, hrε, Circle.unitDirection γ hne, hf, ?_⟩
  -- the points of the punctured disc around `g x`, and the inverse on them
  have hpt : ∀ (R : ℝ) (v : Circle), 0 < R → R < ρ →
      g x + (R : ℂ) * v ∈ ball (g x) ρ ∧ g x + (R : ℂ) * v ≠ g x := by
    intro R v hR0 hRρ
    have hd : dist (g x + (R : ℂ) * v) (g x) = R := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR0.le, Circle.norm_coe, mul_one]
    refine ⟨mem_ball.2 (hd.trans_lt hRρ), fun h => ?_⟩
    rw [h, dist_self] at hd
    exact hR0.ne hd
  have hkne : ∀ z ∈ ball (g x) ρ, z ≠ g x →
      Function.invFunOn g (closedBall x ε) z - x ≠ 0 := fun z hz hzx h0 => by
    have h1 := hgk z (hρsub hz)
    rw [sub_eq_zero.1 h0] at h1
    exact hzx h1.symm
  -- the loop of the inverse on the circle of radius `ρ / 2`
  have hs : 0 < ρ / 2 := half_pos hρ
  have hsρ : ρ / 2 < ρ := half_lt_self hρ
  let β : C(Circle, ℂ) := ⟨fun v => Function.invFunOn g (closedBall x ε)
    (g x + ((ρ / 2 : ℝ) : ℂ) * v) - x,
    (hkc.comp_continuous (by fun_prop) fun v => hρsub (hpt _ v hs hsρ).1).sub
      continuous_const⟩
  have hβ : ∀ v, β v ≠ 0 := fun v => hkne _ (hpt _ v hs hsρ).1 (hpt _ v hs hsρ).2
  -- the radii between the loop of `g` and the circle of radius `ρ / 2`
  have hR : ∀ (t : unitInterval) (u : Circle),
      0 < (1 - (t : ℝ)) * ‖γ u‖ + t * (ρ / 2) ∧ (1 - (t : ℝ)) * ‖γ u‖ + t * (ρ / 2) < ρ := by
    intro t u
    have ha0 : 0 < ‖γ u‖ := norm_pos_iff.2 (hne u)
    have haρ : ‖γ u‖ < ρ := hsmall u
    have ht0 := t.2.1
    have ht1 := t.2.2
    constructor
    · have h1 : (1 - (t : ℝ)) * min ‖γ u‖ (ρ / 2) ≤ (1 - (t : ℝ)) * ‖γ u‖ :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      have h2 : (t : ℝ) * min ‖γ u‖ (ρ / 2) ≤ (t : ℝ) * (ρ / 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      have hm : 0 < min ‖γ u‖ (ρ / 2) := lt_min ha0 hs
      nlinarith [h1, h2, hm]
    · have h1 : (1 - (t : ℝ)) * ‖γ u‖ ≤ (1 - (t : ℝ)) * max ‖γ u‖ (ρ / 2) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      have h2 : (t : ℝ) * (ρ / 2) ≤ (t : ℝ) * max ‖γ u‖ (ρ / 2) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
      have hm : max ‖γ u‖ (ρ / 2) < ρ := max_lt haρ hsρ
      nlinarith [h1, h2, hm]
  have hHc : Continuous fun p : unitInterval × Circle =>
      g x + (((1 - (p.1 : ℝ)) * ‖γ p.2‖ + p.1 * (ρ / 2) : ℝ) : ℂ) *
        (Circle.unitDirection γ hne p.2 : ℂ) := by
    have h1 : Continuous fun p : unitInterval × Circle => ‖γ p.2‖ :=
      (γ.continuous.comp continuous_snd).norm
    have h2 : Continuous fun p : unitInterval × Circle =>
        ((Circle.unitDirection γ hne p.2 : Circle) : ℂ) :=
      continuous_subtype_val.comp ((Circle.unitDirection γ hne).continuous.comp continuous_snd)
    exact continuous_const.add ((Complex.continuous_ofReal.comp (by fun_prop)).mul h2)
  let H : C(unitInterval × Circle, ℂ) := ⟨fun p => Function.invFunOn g (closedBall x ε)
    (g x + (((1 - (p.1 : ℝ)) * ‖γ p.2‖ + p.1 * (ρ / 2) : ℝ) : ℂ) *
      (Circle.unitDirection γ hne p.2 : ℂ)) - x,
    (hkc.comp_continuous hHc fun p =>
      hρsub (hpt _ _ (hR p.1 p.2).1 (hR p.1 p.2).2).1).sub continuous_const⟩
  have hH : ∀ p, H p ≠ 0 := fun p =>
    hkne _ (hpt _ _ (hR p.1 p.2).1 (hR p.1 p.2).2).1 (hpt _ _ (hR p.1 p.2).1 (hR p.1 p.2).2).2
  let h₀ : C(Circle, ℂ) := ⟨fun u => (r : ℂ) * u, by fun_prop⟩
  have hh₀ : ∀ u, h₀ u ≠ 0 := fun u =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') u.coe_ne_zero
  have hhom := Circle.unitDirection_homotopic H hH h₀ (β.comp (Circle.unitDirection γ hne)) hh₀
    (fun u => hβ _) (fun u => ?_) (fun u => ?_)
  · have e0 : Circle.unitDirection h₀ hh₀ = ContinuousMap.id Circle := by
      refine ContinuousMap.ext fun u => Circle.ext ?_
      rw [Circle.coe_unitDirection]
      show (r : ℂ) * u / ((‖(r : ℂ) * u‖ : ℝ) : ℂ) = u
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr0.ne')]
    have e1 : Circle.unitDirection (β.comp (Circle.unitDirection γ hne)) (fun u => hβ _) =
        (Circle.unitDirection β hβ).comp (Circle.unitDirection γ hne) := rfl
    have hdeg : Circle.degree (Circle.unitDirection γ hne) *
        Circle.degree (Circle.unitDirection β hβ) = 1 := by
      rw [mul_comm, ← Circle.degree_comp, ← e1, ← Circle.degree_eq_of_homotopic hhom, e0,
        Circle.degree_id]
    exact Int.eq_one_or_neg_one_of_mul_eq_one hdeg
  · show Function.invFunOn g (closedBall x ε)
      (g x + (((1 - ((0 : unitInterval) : ℝ)) * ‖γ u‖ + ((0 : unitInterval) : ℝ) * (ρ / 2) : ℝ) :
        ℂ) * (Circle.unitDirection γ hne u : ℂ)) - x = (r : ℂ) * u
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    show Function.invFunOn g (closedBall x ε)
      (g x + (‖g (x + r * u) - g x‖ : ℂ) * (Circle.unitDirection γ hne u : ℂ)) - x = (r : ℂ) * u
    rw [← hf u, add_sub_cancel, hkg _ (hmemB u), add_sub_cancel_left]
  · show Function.invFunOn g (closedBall x ε)
      (g x + (((1 - ((1 : unitInterval) : ℝ)) * ‖γ u‖ + ((1 : unitInterval) : ℝ) * (ρ / 2) : ℝ) :
        ℂ) * (Circle.unitDirection γ hne u : ℂ)) - x = β (Circle.unitDirection γ hne u)
    simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rfl

/-- **The sign of an injective continuous map of the plane.**  An injective continuous map of
an open set of the plane has local degree `1` or `-1` at each point: it, or its composite with
the complex conjugation, preserves orientation there. -/
theorem isOrientationPreservingAt_or_conj {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) {x : ℂ} (hx : x ∈ U) :
    IsOrientationPreservingAt g x ∨ IsOrientationPreservingAt (fun z => conj (g z)) x := by
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  obtain ⟨r, hr0, hrε, f, hf, hdeg⟩ :=
    exists_degree_circle_eq_one_or_neg_one hε (hc.mono hεU) (hi.mono hεU)
  have hcb : ContinuousOn g (ball x ε) := hc.mono (ball_subset_closedBall.trans hεU)
  have hne : ∀ y ∈ ball x ε \ {x}, g y ≠ g x := fun y hy h =>
    hy.2 (hi (hεU (ball_subset_closedBall hy.1)) hx h)
  rcases hdeg with h1 | h1
  · exact Or.inl (isOrientationPreservingAt_of_homotopic_id_circle hr0 hrε hcb hne hf
      (Circle.homotopic_of_degree_eq (by rw [h1, Circle.degree_id])))
  · refine Or.inr (isOrientationPreservingAt_of_homotopic_id_circle
      (f := Circle.invMap.comp f) hr0 hrε (Complex.continuous_conj.comp_continuousOn hcb)
      (fun y hy h => hne y hy ((starRingEnd ℂ).injective h)) (fun u => ?_)
      (Circle.homotopic_of_degree_eq (by
        rw [Circle.degree_invMap_comp, h1, Circle.degree_id, neg_neg])))
    show conj (g (x + r * u)) - conj (g x) =
      ‖conj (g (x + r * u)) - conj (g x)‖ * ((f u)⁻¹ : Circle)
    rw [← map_sub, RCLike.norm_conj, Circle.coe_inv_eq_conj]
    conv_lhs => rw [hf u]
    rw [map_mul, Complex.conj_ofReal]

/-- A map of the plane and its composite with the complex conjugation do not both preserve
orientation at a point: the winding numbers of their loops on a small circle are opposite. -/
theorem not_isOrientationPreservingAt_conj {g : ℂ → ℂ} {x : ℂ}
    (h : IsOrientationPreservingAt g x) : ¬ IsOrientationPreservingAt (fun z => conj (g z)) x := by
  intro h'
  obtain ⟨ε₁, hε₁, h₁⟩ := h.exists_homotopic_id_circle
  obtain ⟨ε₂, hε₂, h₂⟩ := h'.exists_homotopic_id_circle
  have hr0 : 0 < min ε₁ ε₂ / 2 := half_pos (lt_min hε₁ hε₂)
  have hr1 : min ε₁ ε₂ / 2 < ε₁ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_left _ _)
  have hr2 : min ε₁ ε₂ / 2 < ε₂ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_right _ _)
  generalize min ε₁ ε₂ / 2 = r at hr0 hr1 hr2
  obtain ⟨hne, f, hf, hhom⟩ := h₁ r hr0 hr1
  obtain ⟨-, f', hf', hhom'⟩ := h₂ r hr0 hr2
  have hff' : f' = Circle.invMap.comp f := by
    refine ContinuousMap.ext fun u => Circle.ext ?_
    have hn : ((‖g (x + r * u) - g x‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne u)))
    have h1 := hf' u
    rw [← map_sub, RCLike.norm_conj] at h1
    have h2 : conj (g (x + r * u) - g x) =
        (‖g (x + r * u) - g x‖ : ℂ) * conj (f u : ℂ) := by
      conv_lhs => rw [hf u]
      rw [map_mul, Complex.conj_ofReal]
    rw [h2] at h1
    rw [ContinuousMap.comp_apply, Circle.invMap_apply, Circle.coe_inv_eq_conj]
    exact (mul_left_cancel₀ hn h1).symm
  have d1 : Circle.degree f = 1 := by rw [Circle.degree_eq_of_homotopic hhom, Circle.degree_id]
  have d2 : Circle.degree f' = 1 := by
    rw [Circle.degree_eq_of_homotopic hhom', Circle.degree_id]
  rw [hff', Circle.degree_invMap_comp, d1] at d2
  norm_num at d2

end Complex
