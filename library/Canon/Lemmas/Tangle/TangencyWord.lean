/-
The window of a tangency event: near the time of a tangency of two branches of the projection
of a family of tangles, a small window of the plane reads nothing or two crossings.
-/
import Canon.Lemmas.Tangle.MorseEvents
import Canon.Lemmas.Tangle.MorseCrossLayer
import Canon.Lemmas.Tangle.EventBigon
import Canon.Lemmas.Tangle.EventChain

/-!
# The window of a tangency

Let a smooth family of tangles pass, at the time `e`, a nondegenerate tangency of two branches
of its projection (`TangleB.IsTangencyEvent`), neither branch being horizontal. This file shows
that at the times near `e` at which the family is in Morse position, every small window round
the point of tangency reads the empty word or a word of two crossings of the two branches, one
above the other (`TangleB.IsTangencyEvent.exists_isWordPairAt`).

Near the tangency the two branches are graphs `x = X₁ (u, z)` and `x = X₂ (u, z)` over the
height (`TangleB.exists_branch`, `TangleB.exists_branch_jet`). The derivative of `X₁ - X₂` with
respect to the height has the sign of the slope gap: the area spanned by the two projected
velocities, times the two vertical velocities. At the tangency the slope gap vanishes and its
derivative with respect to the height does not, because the derivative of the tangency map
does not vanish on the common tangent direction of the two branches. So for every time `u`
near `e` the slope gap has one zero `z = ζ u` (`TangleB.exists_zero_of_hasDerivAt_pos`); after
exchanging the two branches if necessary, `X₁ - X₂` decreases strictly below `ζ u`, increases
strictly above it, and is positive at the bottom and at the top of the window. Hence the two
branches do not meet in the window, or they are tangent, which a generic projection excludes,
or they cross exactly twice, with opposite orders of the slopes. No other point of the tangle
comes near the tangency, by compactness. No transversality in the time is used.
-/

open Set Filter Autonomous.WordCat Reidemeister.Smooth
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The branch of the family `G` through the regular point of parameter `t₀` of the component
`κ` of `G e` at the height `z₀`: the point with velocity `J (u, z)` of `G u` at the height `z`,
its parameter `τ (u, z)`, and the neighbourhood `U` of `t₀` in which it is the only point of
the component at this height. -/
private structure IsBranch (G : ℝ → TangleB a c) (e z₀ : ℝ) (κ : Fin a ⊕ Fin c) (t₀ : ℝ)
    (J : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (U : Set ℝ) (τ : ℝ × ℝ → ℝ) : Prop where
  /-- The neighbourhood of the parameter is open. -/
  isOpen : IsOpen U
  /-- The parameter lies in its neighbourhood. -/
  mem : t₀ ∈ U
  /-- The branch starts at the given point. -/
  apply_self : J (e, z₀) = ((G e).comp κ t₀, deriv ((G e).comp κ) t₀)
  /-- The branch is continuous at the base point. -/
  continuousAt : ContinuousAt J (e, z₀)
  /-- The parameter of the branch is smooth at the base point. -/
  contDiffAt : ContDiffAt ℝ ∞ τ (e, z₀)
  /-- The parameter of the branch starts at the given parameter. -/
  param_self : τ (e, z₀) = t₀
  /-- The derivative of the parameter with respect to the height. -/
  hasDerivAt : HasDerivAt (fun z => τ (e, z)) ((deriv ((G e).comp κ) t₀).2.2)⁻¹ z₀
  /-- Near the base point the branch is the only point of the component at its height with
  parameter in the neighbourhood, and its abscissa is a differentiable function of the height
  with derivative the slope. -/
  eventually : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), J p ∈ (G p.1).jets ∧ (J p).1.2.2 = p.2 ∧
    (∀ t ∈ U, ((G p.1).comp κ t).2.2 = p.2 →
      ((G p.1).comp κ t, deriv ((G p.1).comp κ) t) = J p) ∧
    ContinuousAt (fun q => (J q).1.1) p ∧
    HasDerivAt (fun z => (J (p.1, z)).1.1) ((J p).2.1 / (J p).2.2.2) p.2 ∧
    J p = ((G p.1).comp κ (τ p), deriv ((G p.1).comp κ) (τ p))

/-- **A regular point continues as a branch with a smooth parameter.** The branch of
`TangleB.exists_branch_jet` together with its parameter of `TangleB.exists_branch`. -/
private theorem exists_isBranch {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    {κ : Fin a ⊕ Fin c} {t₀ z₀ : ℝ} (ht₀ : t₀ ∈ familyDomain κ)
    (hz₀ : ((G e).comp κ t₀).2.2 = z₀) (hz : 0 < z₀ ∧ z₀ < (G e).height)
    (hd : (deriv ((G e).comp κ) t₀).2.2 ≠ 0) :
    ∃ (J : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (U : Set ℝ) (τ : ℝ × ℝ → ℝ),
      IsBranch G e z₀ κ t₀ J U τ := by
  obtain ⟨J, U, hUo, hU, hJ0, hJc, hJ⟩ := exists_branch_jet hG ht₀ hz₀ hz hd
  obtain ⟨τ, V, -, -, hτc, hτ0, hτ⟩ := exists_branch hG ht₀ hz₀ hz hd
  refine ⟨J, U, τ, hUo, hU, hJ0, hJc, hτc, hτ0, ?_, ?_⟩
  · have hg : ContinuousAt (fun z : ℝ => τ (e, z)) z₀ :=
      ContinuousAt.comp (g := τ) (f := fun z : ℝ => (e, z)) hτc.continuousAt
        (continuousAt_const.prodMk continuousAt_id)
    have hcurve : HasDerivAt ((G e).comp κ) (deriv ((G e).comp κ) t₀) t₀ :=
      (((G e).comp_contDiff κ).differentiable (by simp) t₀).hasDerivAt
    have hf : HasDerivAt (fun t : ℝ => ((G e).comp κ t).2.2)
        ((deriv ((G e).comp κ) t₀).2.2) (τ (e, z₀)) := by
      rw [hτ0]
      exact (heightCLM.hasFDerivAt (x := (G e).comp κ t₀)).comp_hasDerivAt t₀ hcurve
    have hfg : ∀ᶠ y in 𝓝 z₀, ((G e).comp κ (τ (e, y))).2.2 = y := by
      have h1 : Tendsto (fun y : ℝ => (e, y)) (𝓝 z₀) (𝓝 (e, z₀)) :=
        (continuous_const.prodMk continuous_id).tendsto z₀
      exact (h1.eventually hτ).mono fun y hy => hy.2.2.1
    exact HasDerivAt.of_local_left_inverse hg hf hd hfg
  · have hτU : ∀ᶠ p in 𝓝 (e, z₀), τ p ∈ U := by
      have h1 : Tendsto τ (𝓝 (e, z₀)) (𝓝 t₀) := by
        have h := hτc.continuousAt.tendsto
        rwa [hτ0] at h
      exact h1.eventually (hUo.mem_nhds hU)
    filter_upwards [hJ, hτ, hτU] with p hp hpτ hpU
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2,
      (hp.2.2.1 (τ p) hpU hpτ.2.2.1).symm⟩

/-- The slope gap of two branches with the parameters `τ₁`, `τ₂`: the area spanned by the two
projected velocities, times the two vertical velocities. Where neither branch is horizontal it
has the sign of the difference of the slopes `dx / dz` of the first and the second branch. -/
private noncomputable def slopeGap (G : ℝ → TangleB a c) (k₁ k₂ : Fin a ⊕ Fin c)
    (τ₁ τ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  det2 (deriv (projCurve G k₁ p.1) (τ₁ p)) (deriv (projCurve G k₂ p.1) (τ₂ p)) *
    ((deriv (projCurve G k₁ p.1) (τ₁ p)).2 * (deriv (projCurve G k₂ p.1) (τ₂ p)).2)

/-- Exchanging the two branches changes the sign of the slope gap. -/
private theorem slopeGap_swap (G : ℝ → TangleB a c) (k₁ k₂ : Fin a ⊕ Fin c)
    (τ₁ τ₂ : ℝ × ℝ → ℝ) :
    slopeGap G k₂ k₁ τ₂ τ₁ = fun p => -slopeGap G k₁ k₂ τ₁ τ₂ p := by
  funext p
  simp only [slopeGap, det2]
  ring

/-- The slope gap of two smooth branches is smooth. -/
private theorem contDiffAt_slopeGap {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    (k₁ k₂ : Fin a ⊕ Fin c) {τ₁ τ₂ : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h₁ : ContDiffAt ℝ ∞ τ₁ x)
    (h₂ : ContDiffAt ℝ ∞ τ₂ x) : ContDiffAt ℝ ∞ (slopeGap G k₁ k₂ τ₁ τ₂) x := by
  have hv : ∀ (k : Fin a ⊕ Fin c) {τ : ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ τ x →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => deriv (projCurve G k p.1) (τ p)) x := by
    intro k τ hτ
    exact (contDiff_deriv_moving (hG.contDiff_projCurve k)).contDiffAt.comp x
      (contDiffAt_fst.prodMk hτ)
  have h1 := hv k₁ h₁
  have h2 := hv k₂ h₂
  exact ((h1.fst.mul h2.snd).sub (h1.snd.mul h2.fst)).mul (h1.snd.mul h2.snd)

/-- The derivative of a function of time and height with respect to the height. -/
private theorem hasDerivAt_slice {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun z => F (p.1, z)) (fderiv ℝ F p (0, 1)) p.2 := by
  have h1 : HasDerivAt (fun z : ℝ => (p.1, z)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact hF.hasFDerivAt.comp_hasDerivAt p.2 h1

/-- **The slope gap of a nondegenerate tangency crosses zero transversally.** Along the heights
at the time of a tangency event without horizontal branch, the slope gap of the two branches
vanishes at the height of the tangency and has a nonzero derivative there: otherwise the
derivative of the tangency map would kill the common tangent direction of the two branches. -/
private theorem fderiv_slopeGap_ne_zero {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ} (h : IsTangencyEvent G e k₁ t₁ k₂ t₂)
    (hz₁ : (deriv (projCurve G k₁ e) t₁).2 ≠ 0) (hz₂ : (deriv (projCurve G k₂ e) t₂).2 ≠ 0)
    {z₀ : ℝ} {τ₁ τ₂ : ℝ × ℝ → ℝ} (hτ₁ : ContDiffAt ℝ ∞ τ₁ (e, z₀))
    (hτ₂ : ContDiffAt ℝ ∞ τ₂ (e, z₀)) (h₁ : τ₁ (e, z₀) = t₁) (h₂ : τ₂ (e, z₀) = t₂)
    (hd₁ : HasDerivAt (fun z => τ₁ (e, z)) ((deriv (projCurve G k₁ e) t₁).2)⁻¹ z₀)
    (hd₂ : HasDerivAt (fun z => τ₂ (e, z)) ((deriv (projCurve G k₂ e) t₂).2)⁻¹ z₀) :
    fderiv ℝ (slopeGap G k₁ k₂ τ₁ τ₂) (e, z₀) (0, 1) ≠ 0 := by
  have hγ₁ := hG.contDiff_projCurve k₁
  have hγ₂ := hG.contDiff_projCurve k₂
  set w₁ := (deriv (projCurve G k₁ e) t₁).2 with hw₁
  set w₂ := (deriv (projCurve G k₂ e) t₂).2 with hw₂
  set Φ := tangencyMap det2L (projCurve G k₁) (projCurve G k₂) with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_tangencyMap hγ₁ hγ₂
  set cz : ℝ → ℝ × ℝ × ℝ := fun z => (e, τ₁ (e, z), τ₂ (e, z)) with hcz
  have hc0 : cz z₀ = (e, t₁, t₂) := by simp only [hcz, h₁, h₂]
  have hc : HasDerivAt cz ((0 : ℝ), w₁⁻¹, w₂⁻¹) z₀ :=
    (hasDerivAt_const z₀ e).prodMk (hd₁.prodMk hd₂)
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (e, t₁, t₂)) (cz z₀) := by
    rw [hc0]
    exact (hΦ.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasDerivAt (fun z => Φ (cz z))
      (fderiv ℝ Φ (e, t₁, t₂) ((0 : ℝ), w₁⁻¹, w₂⁻¹)) z₀ :=
    hΦd.comp_hasDerivAt z₀ hc
  -- the first component of the derivative along the common tangent vanishes
  have hfst : (fderiv ℝ Φ (e, t₁, t₂) ((0 : ℝ), w₁⁻¹, w₂⁻¹)).1 = 0 := by
    rw [hΦdef, fderiv_tangencyMap_fst hγ₁ hγ₂, fderiv_diffMap_apply hγ₁ hγ₂]
    have hdet := h.det_eq_zero
    unfold det2 at hdet
    rw [← hw₁, ← hw₂] at hdet
    refine Prod.ext ?_ ?_
    · simp only [zero_smul, zero_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      field_simp
      linarith
    · simp only [zero_smul, zero_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
      rw [← hw₁, ← hw₂, inv_mul_cancel₀ hz₁, inv_mul_cancel₀ hz₂, sub_self]
  -- so the second component does not, the derivative being injective
  have hsnd : (fderiv ℝ Φ (e, t₁, t₂) ((0 : ℝ), w₁⁻¹, w₂⁻¹)).2 ≠ 0 := by
    intro hzero
    have h0 : fderiv ℝ Φ (e, t₁, t₂) ((0 : ℝ), w₁⁻¹, w₂⁻¹) = fderiv ℝ Φ (e, t₁, t₂) 0 := by
      rw [map_zero]
      exact Prod.ext hfst hzero
    have h3 := h.injective_fderiv h0
    have h4 : w₁⁻¹ = 0 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h3
    exact inv_ne_zero hz₁ h4
  -- the slope gap along the heights at the time `e`
  set W : ℝ × ℝ → ℝ := fun p =>
    (deriv (projCurve G k₁ p.1) (τ₁ p)).2 * (deriv (projCurve G k₂ p.1) (τ₂ p)).2 with hWdef
  have hW : ContDiffAt ℝ ∞ W (e, z₀) := by
    have hv : ∀ (k : Fin a ⊕ Fin c) {τ : ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ τ (e, z₀) →
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => deriv (projCurve G k p.1) (τ p)) (e, z₀) := by
      intro k τ hτ
      exact (contDiff_deriv_moving (hG.contDiff_projCurve k)).contDiffAt.comp (e, z₀)
        (contDiffAt_fst.prodMk hτ)
    exact (hv k₁ hτ₁).snd.mul (hv k₂ hτ₂).snd
  have hWd := hasDerivAt_slice (hW.differentiableAt (by simp))
  have hQd := hasDerivAt_slice
    ((contDiffAt_slopeGap hG k₁ k₂ hτ₁ hτ₂).differentiableAt (by simp))
  have hA : HasDerivAt (fun z => (Φ (cz z)).2)
      (fderiv ℝ Φ (e, t₁, t₂) ((0 : ℝ), w₁⁻¹, w₂⁻¹)).2 z₀ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt z₀ hcomp
  have hprod := hA.mul hWd
  have heq : (fun z => slopeGap G k₁ k₂ τ₁ τ₂ (e, z)) = fun z => (Φ (cz z)).2 * W (e, z) := by
    funext z
    simp only [slopeGap, hΦdef, hcz, hWdef, tangencyMap, det2L_apply]
  have hΦ0 : (Φ (cz z₀)).2 = 0 := by
    rw [hc0]
    simpa only [hΦdef, tangencyMap, det2L_apply] using h.det_eq_zero
  have hW0 : W (e, z₀) = w₁ * w₂ := by simp only [hWdef, h₁, h₂, hw₁, hw₂]
  change HasDerivAt (fun z => slopeGap G k₁ k₂ τ₁ τ₂ (e, z)) _ z₀ at hQd
  rw [heq] at hQd
  rw [hQd.unique hprod]
  change (fderiv ℝ Φ (e, t₁, t₂) ((0 : ℝ), w₁⁻¹, w₂⁻¹)).2 * W (e, z₀) +
    (Φ (cz z₀)).2 * fderiv ℝ W (e, z₀) (0, 1) ≠ 0
  rw [hΦ0, zero_mul, add_zero, hW0]
  exact mul_ne_zero hsnd (mul_ne_zero hz₁ hz₂)

/-! ### A valley -/

/-- A continuous function on `[a, b]` that decreases strictly up to `m` and increases strictly
from `m` on, and is positive at `a` and at `b`, is positive everywhere, or vanishes at `m`, or
has exactly two zeros, one on each side of `m`. -/
private theorem valley_zeros {f : ℝ → ℝ} {a b m : ℝ} (ham : a < m) (hmb : m < b)
    (hc : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a m))
    (hmono : StrictMonoOn f (Icc m b)) (ha : 0 < f a) (hb : 0 < f b) :
    (∀ z ∈ Icc a b, 0 < f z) ∨ f m = 0 ∨
      ∃ ζ₁ ζ₂, a < ζ₁ ∧ ζ₁ < m ∧ m < ζ₂ ∧ ζ₂ < b ∧ f ζ₁ = 0 ∧ f ζ₂ = 0 ∧
        ∀ z ∈ Icc a b, z ≠ ζ₁ → z ≠ ζ₂ → f z ≠ 0 := by
  have hma : m ∈ Icc a m := ⟨ham.le, le_rfl⟩
  have hmb' : m ∈ Icc m b := ⟨le_rfl, hmb.le⟩
  rcases lt_trichotomy (f m) 0 with hneg | hzero | hpos
  · right
    right
    obtain ⟨ζ₁, hζ₁, h1⟩ := intermediate_value_Icc' ham.le
      (hc.mono (Icc_subset_Icc le_rfl hmb.le)) (show (0 : ℝ) ∈ Icc (f m) (f a) from
        ⟨hneg.le, ha.le⟩)
    obtain ⟨ζ₂, hζ₂, h2⟩ := intermediate_value_Icc hmb.le
      (hc.mono (Icc_subset_Icc ham.le le_rfl)) (show (0 : ℝ) ∈ Icc (f m) (f b) from
        ⟨hneg.le, hb.le⟩)
    have e1 : ζ₁ ≠ a := fun e => ha.ne' (by rw [← e]; exact h1)
    have e2 : ζ₁ ≠ m := fun e => hneg.ne (by rw [← e]; exact h1)
    have e3 : ζ₂ ≠ m := fun e => hneg.ne (by rw [← e]; exact h2)
    have e4 : ζ₂ ≠ b := fun e => hb.ne' (by rw [← e]; exact h2)
    refine ⟨ζ₁, ζ₂, lt_of_le_of_ne hζ₁.1 (Ne.symm e1), lt_of_le_of_ne hζ₁.2 e2,
      lt_of_le_of_ne hζ₂.1 (Ne.symm e3), lt_of_le_of_ne hζ₂.2 e4, h1, h2, ?_⟩
    intro z hz hz1 hz2 h0
    rcases le_total z m with hzm | hzm
    · exact hz1 (hanti.injOn ⟨hz.1, hzm⟩ hζ₁ (h0.trans h1.symm))
    · exact hz2 (hmono.injOn ⟨hzm, hz.2⟩ hζ₂ (h0.trans h2.symm))
  · exact Or.inr (Or.inl hzero)
  · left
    intro z hz
    rcases le_total z m with hzm | hzm
    · exact lt_of_lt_of_le hpos (hanti.antitoneOn ⟨hz.1, hzm⟩ hma hzm)
    · exact lt_of_lt_of_le hpos (hmono.monotoneOn hmb' ⟨hzm, hz.2⟩ hzm)

/-! ### Levels with two points -/

/-- The level `z` of `T` meets the closed window from `x₀` to `x₁` in exactly two points, with
the velocities `j` and `j'`: both lie inside the window, at different depths, and neither is a
critical point of the height. -/
private structure IsPairLevel (T : TangleB a c) (x₀ x₁ z : ℝ)
    (j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : Prop where
  /-- The first point is a point of the tangle. -/
  mem : j ∈ T.jets
  /-- The second point is a point of the tangle. -/
  mem' : j' ∈ T.jets
  /-- The first point lies at the height of the level. -/
  height : j.1.2.2 = z
  /-- The second point lies at the height of the level. -/
  height' : j'.1.2.2 = z
  /-- The first point lies inside the window. -/
  fst_mem : j.1.1 ∈ Ioo x₀ x₁
  /-- The second point lies inside the window. -/
  fst_mem' : j'.1.1 ∈ Ioo x₀ x₁
  /-- The level has no other point in the closed window. -/
  eq_or : ∀ i ∈ T.jets, i.1.2.2 = z → i.1.1 ∈ Icc x₀ x₁ → i = j ∨ i = j'
  /-- The first point is a regular point of the height. -/
  vert : j.2.2.2 ≠ 0
  /-- The second point is a regular point of the height. -/
  vert' : j'.2.2.2 ≠ 0
  /-- The two points have different depths. -/
  depth : j.1.2.1 ≠ j'.1.2.1

/-- The two points of a level with two points may be exchanged. -/
private theorem IsPairLevel.symm {T : TangleB a c} {x₀ x₁ z : ℝ}
    {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (h : IsPairLevel T x₀ x₁ z j j') :
    IsPairLevel T x₀ x₁ z j' j :=
  ⟨h.mem', h.mem, h.height', h.height, h.fst_mem', h.fst_mem,
    fun i hi hz hx => (h.eq_or i hi hz hx).symm, h.vert', h.vert, h.depth.symm⟩

/-- No point of a level with two points in a window lies over the ends of the window. -/
private theorem IsPairLevel.isClearLevel {T : TangleB a c} {x₀ x₁ z : ℝ}
    {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (h : IsPairLevel T x₀ x₁ z j j') :
    T.IsClearLevel x₀ x₁ z := by
  have hle : x₀ ≤ x₁ := (h.fst_mem.1.trans h.fst_mem.2).le
  intro i hi hz
  constructor
  · intro hx
    rcases h.eq_or i hi hz ⟨hx.ge, hx.le.trans hle⟩ with rfl | rfl
    · exact h.fst_mem.1.ne' hx
    · exact h.fst_mem'.1.ne' hx
  · intro hx
    rcases h.eq_or i hi hz ⟨hle.trans hx.ge, hx.le⟩ with rfl | rfl
    · exact h.fst_mem.2.ne hx
    · exact h.fst_mem'.2.ne hx

/-- A level with two points in a window, the first on the left of the second, is regular and
reads their two directions. -/
private theorem IsPairLevel.isLevelWord {T : TangleB a c} {x₀ x₁ z : ℝ}
    {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (h : IsPairLevel T x₀ x₁ z j j')
    (hlt : j.1.1 < j'.1.1) :
    T.IsLevelWord x₀ x₁ z [decide (j.2.2.2 < 0), decide (j'.2.2.2 < 0)] := by
  refine ⟨h.isClearLevel, [j, j'], fun i => ?_, ?_, ?_, rfl⟩
  · rw [List.mem_pair]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨h.mem, h.height, h.fst_mem.1, h.fst_mem.2⟩
      · exact ⟨h.mem', h.height', h.fst_mem'.1, h.fst_mem'.2⟩
    · rintro ⟨hi, hz, ha, hb⟩
      exact h.eq_or i hi hz ⟨ha.le, hb.le⟩
  · simp [hlt]
  · intro i hi
    rcases List.mem_pair.mp hi with rfl | rfl
    · exact h.vert
    · exact h.vert'

/-- A level with two points in a window that lie over one point of the plane and have
different slopes carries one crossing and nothing else: the first branch of the crossing is the
one with the larger slope. -/
private theorem IsPairLevel.isLayerAt {T : TangleB a c} {x₀ x₁ z : ℝ}
    {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (h : IsPairLevel T x₀ x₁ z j j')
    (hx : j.1.1 = j'.1.1) (hs : j'.2.1 / j'.2.2.2 < j.2.1 / j.2.2.2) :
    T.IsLayerAt x₀ x₁ z ⟨[], .box (decide (j.1.2.1 < j'.1.2.1), decide (j.2.2.2 < 0),
      decide (j'.2.2.2 < 0)), []⟩ := by
  have hnone : ∀ y₀ y₁ : ℝ, x₀ ≤ y₀ → y₁ ≤ x₁ → (j.1.1 ≤ y₀ ∨ y₁ ≤ j.1.1) →
      T.IsStrandWord y₀ y₁ z [] := by
    intro y₀ y₁ h0 h1 hout
    refine ⟨[], fun i => ?_, List.Pairwise.nil, fun i hi => absurd hi List.not_mem_nil, rfl⟩
    constructor
    · exact fun hi => absurd hi List.not_mem_nil
    · rintro ⟨hi, hz, ha, hb⟩
      exfalso
      have hix : i.1.1 = j.1.1 := by
        rcases h.eq_or i hi hz ⟨h0.trans ha.le, hb.le.trans h1⟩ with rfl | rfl
        · rfl
        · exact hx.symm
      rcases hout with ho | ho
      · exact absurd (hix ▸ ha) (not_lt.2 ho)
      · exact absurd (hix ▸ hb) (not_lt.2 ho)
  refine ⟨h.isClearLevel, j.1.1, h.fst_mem.1, h.fst_mem.2, ?_,
    hnone x₀ j.1.1 le_rfl h.fst_mem.2.le (Or.inr le_rfl),
    hnone j.1.1 x₁ h.fst_mem.1.le le_rfl (Or.inl le_rfl)⟩
  refine ⟨j, h.mem, j', h.mem', Prod.ext rfl h.height, Prod.ext hx.symm h.height', h.depth,
    fun i hi hq => ?_, h.vert, h.vert', hs, by simp, by simp, by simp⟩
  have h1 : i.1.1 = j.1.1 := (congrArg Prod.fst hq : (proj i.1).1 = ((j.1.1, z) : ℝ × ℝ).1)
  have h2 : i.1.2.2 = z := (congrArg Prod.snd hq : (proj i.1).2 = ((j.1.1, z) : ℝ × ℝ).2)
  exact (h.eq_or i hi h2 ⟨by rw [h1]; exact h.fst_mem.1.le, by rw [h1]; exact h.fst_mem.2.le⟩).imp
    (congrArg Prod.fst) (congrArg Prod.fst)

/-! ### The two branches near a tangency -/

/-- **No stray points near a tangency.** For the times near a tangency event and the heights
near the height of the tangency, a small window of the plane round the point of tangency
contains exactly one point of each of the two branches, and no other point of the tangle. The
two points keep their order of depth and their directions. -/
private theorem exists_eventually_isPairLevel {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e : ℝ} {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ} (h : IsTangencyEvent G e k₁ t₁ k₂ t₂)
    {q : ℝ × ℝ} (hq₁ : projCurve G k₁ e t₁ = q)
    (hv₁ : (deriv ((G e).comp k₁) t₁).2.2 ≠ 0) (hv₂ : (deriv ((G e).comp k₂) t₂).2.2 ≠ 0)
    {J₁ J₂ : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {U₁ U₂ : Set ℝ} {τ₁ τ₂ : ℝ × ℝ → ℝ}
    (hb₁ : IsBranch G e q.2 k₁ t₁ J₁ U₁ τ₁) (hb₂ : IsBranch G e q.2 k₂ t₂ J₂ U₂ τ₂) :
    ∃ r > 0, ∀ x₀ x₁ : ℝ, q.1 - r < x₀ → x₀ < q.1 → q.1 < x₁ → x₁ < q.1 + r →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (e, q.2), IsPairLevel (G p.1) x₀ x₁ p.2 (J₁ p) (J₂ p) ∧
        decide ((J₂ p).1.2.1 < (J₁ p).1.2.1) =
          decide ((J₂ (e, q.2)).1.2.1 < (J₁ (e, q.2)).1.2.1) ∧
        decide ((J₁ p).2.2.2 < 0) = decide ((J₁ (e, q.2)).2.2.2 < 0) ∧
        decide ((J₂ p).2.2.2 < 0) = decide ((J₂ (e, q.2)).2.2.2 < 0) := by
  have hq₂ : projCurve G k₂ e t₂ = q := h.proj_eq.symm.trans hq₁
  have hp₁ : proj ((G e).comp k₁ t₁) = q := by rw [comp_eq_familyCurve]; exact hq₁
  have hp₂ : proj ((G e).comp k₂ t₂) = q := by rw [comp_eq_familyCurve]; exact hq₂
  -- the two branches at the tangency
  have hJ₁x : (J₁ (e, q.2)).1.1 = q.1 := by
    rw [hb₁.apply_self]
    exact congrArg Prod.fst hp₁
  have hJ₂x : (J₂ (e, q.2)).1.1 = q.1 := by
    rw [hb₂.apply_self]
    exact congrArg Prod.fst hp₂
  have hy : (J₂ (e, q.2)).1.2.1 ≠ (J₁ (e, q.2)).1.2.1 := by
    rw [hb₁.apply_self, hb₂.apply_self]
    intro hy
    apply h.ne
    rw [← comp_eq_familyCurve, ← comp_eq_familyCurve]
    have h1 : proj ((G e).comp k₁ t₁) = proj ((G e).comp k₂ t₂) := hp₁.trans hp₂.symm
    exact Prod.ext (congrArg Prod.fst h1 : (proj ((G e).comp k₁ t₁)).1 = _)
      (Prod.ext hy.symm (congrArg Prod.snd h1 : (proj ((G e).comp k₁ t₁)).2 = _))
  have hw₁ : (J₁ (e, q.2)).2.2.2 ≠ 0 := by
    rw [hb₁.apply_self]
    exact hv₁
  have hw₂ : (J₂ (e, q.2)).2.2.2 ≠ 0 := by
    rw [hb₂.apply_self]
    exact hv₂
  have hc₁x : ContinuousAt (fun p => (J₁ p).1.1) (e, q.2) :=
    continuousAt_fst.comp (continuousAt_fst.comp hb₁.continuousAt)
  have hc₂x : ContinuousAt (fun p => (J₂ p).1.1) (e, q.2) :=
    continuousAt_fst.comp (continuousAt_fst.comp hb₂.continuousAt)
  have hc₁y : ContinuousAt (fun p => (J₁ p).1.2.1) (e, q.2) :=
    continuousAt_fst.comp (continuousAt_snd.comp (continuousAt_fst.comp hb₁.continuousAt))
  have hc₂y : ContinuousAt (fun p => (J₂ p).1.2.1) (e, q.2) :=
    continuousAt_fst.comp (continuousAt_snd.comp (continuousAt_fst.comp hb₂.continuousAt))
  have hc₁w : ContinuousAt (fun p => (J₁ p).2.2.2) (e, q.2) :=
    continuousAt_snd.comp (continuousAt_snd.comp (continuousAt_snd.comp hb₁.continuousAt))
  have hc₂w : ContinuousAt (fun p => (J₂ p).2.2.2) (e, q.2) :=
    continuousAt_snd.comp (continuousAt_snd.comp (continuousAt_snd.comp hb₂.continuousAt))
  -- the parameters of the points near the point of tangency
  let P : Fin a ⊕ Fin c → Set ℝ := fun κ => ⋃ (n : ℤ), ⋃ (_ : κ.isLeft = true → n = 0),
    (fun t : ℝ => t - n) ⁻¹' ((⋃ (_ : κ = k₁), U₁) ∪ ⋃ (_ : κ = k₂), U₂)
  have hP : ∀ κ, IsOpen (P κ) := fun κ => isOpen_iUnion fun n => isOpen_iUnion fun _ =>
    ((isOpen_iUnion fun _ => hb₁.isOpen).union (isOpen_iUnion fun _ => hb₂.isOpen)).preimage
      (continuous_id.sub continuous_const)
  have hPmem : ∀ κ t, t ∈ P κ ↔ ∃ n : ℤ, (κ.isLeft = true → n = 0) ∧
      ((κ = k₁ ∧ t - n ∈ U₁) ∨ (κ = k₂ ∧ t - n ∈ U₂)) := by
    intro κ t
    simp only [P, mem_iUnion, mem_preimage, mem_union, exists_prop]
  have hover : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, projCurve G k e τ = q → τ ∈ P k := by
    intro k τ hτ hp
    have hd := EventBigon.Icc_subset_familyDomain k hτ
    rcases h.alone k τ hd (hp.trans hq₁.symm) with h1 | h1
    · obtain ⟨hκ, m, hm, hmt⟩ := familyCurve_eq_imp G e hd h.mem₁ h1
      exact (hPmem _ _).mpr ⟨m, hm, Or.inl ⟨hκ, by rw [hmt, add_sub_cancel_right]; exact hb₁.mem⟩⟩
    · obtain ⟨hκ, m, hm, hmt⟩ := familyCurve_eq_imp G e hd h.mem₂ h1
      exact (hPmem _ _).mpr ⟨m, hm, Or.inr ⟨hκ, by rw [hmt, add_sub_cancel_right]; exact hb₂.mem⟩⟩
  obtain ⟨r, hr, hloc⟩ := EventBigon.exists_eventually_mem_of_dist_le hG hP hover
  refine ⟨r, hr, fun x₀ x₁ hx₀ hx₀' hx₁' hx₁ => ?_⟩
  have hloc' : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, q.2), ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (projCurve G k p.1 τ) q ≤ r → τ ∈ P k :=
    (continuous_fst.tendsto (e, q.2)).eventually hloc
  have hzr : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, q.2), p.2 ∈ Icc (q.2 - r) (q.2 + r) :=
    (continuous_snd.tendsto (e, q.2)).eventually (Icc_mem_nhds (by linarith) (by linarith))
  have h₁in : ∀ᶠ p in 𝓝 (e, q.2), (J₁ p).1.1 ∈ Ioo x₀ x₁ := by
    have h1 : Ioo x₀ x₁ ∈ 𝓝 ((J₁ (e, q.2)).1.1) := by
      rw [hJ₁x]
      exact Ioo_mem_nhds hx₀' hx₁'
    exact hc₁x.tendsto.eventually h1
  have h₂in : ∀ᶠ p in 𝓝 (e, q.2), (J₂ p).1.1 ∈ Ioo x₀ x₁ := by
    have h1 : Ioo x₀ x₁ ∈ 𝓝 ((J₂ (e, q.2)).1.1) := by
      rw [hJ₂x]
      exact Ioo_mem_nhds hx₀' hx₁'
    exact hc₂x.tendsto.eventually h1
  have hEy := eventually_ne_and_iff_lt hc₂y hc₁y hy (b := (J₂ (e, q.2)).1.2.1 < (J₁ (e, q.2)).1.2.1)
    Iff.rfl
  have hE₁ := eventually_ne_and_iff_lt hc₁w continuousAt_const hw₁
    (b := (J₁ (e, q.2)).2.2.2 < 0) Iff.rfl
  have hE₂ := eventually_ne_and_iff_lt hc₂w continuousAt_const hw₂
    (b := (J₂ (e, q.2)).2.2.2 < 0) Iff.rfl
  filter_upwards [hb₁.eventually, hb₂.eventually, hloc', hzr, h₁in, h₂in, hEy, hE₁, hE₂] with p
    hA hB hstr hpz hAx hBx hpy hp₁w hp₂w
  refine ⟨⟨hA.1, hB.1, hA.2.1, hB.2.1, hAx, hBx, fun i hi hz hx => ?_, hp₁w.1, hp₂w.1,
    hpy.1.symm⟩, decide_eq_decide.2 hpy.2.symm, decide_eq_decide.2 hp₁w.2.symm,
    decide_eq_decide.2 hp₂w.2.symm⟩
  obtain ⟨κ, t, ht, rfl⟩ := (mem_jets_iff_comp _).mp hi
  have hdist : dist (projCurve G κ p.1 t) q ≤ r := by
    have e1 : projCurve G κ p.1 t = (((G p.1).comp κ t).1, ((G p.1).comp κ t).2.2) := by
      rw [comp_eq_familyCurve]
      rfl
    have hz' : ((G p.1).comp κ t).2.2 = p.2 := hz
    have hx' : ((G p.1).comp κ t).1 ∈ Icc x₀ x₁ := hx
    rw [e1, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hz']
    exact max_le (abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
      (abs_le.2 ⟨by linarith [hpz.1], by linarith [hpz.2]⟩)
  obtain ⟨n, hn, hcase⟩ := (hPmem κ t).mp (hstr κ t ht hdist)
  obtain ⟨hc1, hc2⟩ := comp_sub_int (G p.1) κ t hn
  rcases hcase with ⟨hκ, hU⟩ | ⟨hκ, hU⟩
  · subst hκ
    have h1 := hA.2.2.1 (t - n) hU (by rw [hc1]; exact hz)
    rw [hc1, hc2] at h1
    exact Or.inl h1
  · subst hκ
    have h1 := hB.2.2.1 (t - n) hU (by rw [hc1]; exact hz)
    rw [hc1, hc2] at h1
    exact Or.inr h1

/-- **The height at which the two branches are parallel.** Near a tangency whose slope gap
increases with the height there is a height `ζ u`, continuous in the time `u`, below which the
first branch has the smaller slope and above which it has the larger slope. -/
private theorem exists_slope_zero {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e z₀ : ℝ}
    {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ}
    {J₁ J₂ : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {U₁ U₂ : Set ℝ} {τ₁ τ₂ : ℝ × ℝ → ℝ}
    (hb₁ : IsBranch G e z₀ k₁ t₁ J₁ U₁ τ₁) (hb₂ : IsBranch G e z₀ k₂ t₂ J₂ U₂ τ₂)
    (hv₁ : (deriv ((G e).comp k₁) t₁).2.2 ≠ 0) (hv₂ : (deriv ((G e).comp k₂) t₂).2.2 ≠ 0)
    (hdet : det2 (deriv (projCurve G k₁ e) t₁) (deriv (projCurve G k₂ e) t₂) = 0)
    (hpos : 0 < fderiv ℝ (slopeGap G k₁ k₂ τ₁ τ₂) (e, z₀) (0, 1)) :
    ∃ ζ : ℝ → ℝ, ContinuousAt ζ e ∧ ζ e = z₀ ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀),
      (p.2 < ζ p.1 → (J₁ p).2.1 / (J₁ p).2.2.2 < (J₂ p).2.1 / (J₂ p).2.2.2) ∧
      (p.2 = ζ p.1 → (J₁ p).2.1 / (J₁ p).2.2.2 = (J₂ p).2.1 / (J₂ p).2.2.2) ∧
      (ζ p.1 < p.2 → (J₂ p).2.1 / (J₂ p).2.2.2 < (J₁ p).2.1 / (J₁ p).2.2.2) := by
  set Q := slopeGap G k₁ k₂ τ₁ τ₂ with hQ
  have hQs : ContDiffAt ℝ ∞ Q (e, z₀) :=
    contDiffAt_slopeGap hG k₁ k₂ hb₁.contDiffAt hb₂.contDiffAt
  have hQ1 : ∀ᶠ p in 𝓝 (e, z₀), ContDiffAt ℝ 1 Q p :=
    (hQs.of_le (m := 1) (by simp)).eventually (by simp)
  have hQ0 : Q (e, z₀) = 0 := by
    simp only [hQ, slopeGap, hb₁.param_self, hb₂.param_self, hdet, zero_mul]
  have hQ'c : ContinuousAt (fun p => fderiv ℝ Q p (0, 1)) (e, z₀) :=
    (hQs.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  obtain ⟨ζ, hζc, hζe, hζ⟩ := exists_zero_of_hasDerivAt_pos (D := Q)
    (D' := fun p => fderiv ℝ Q p (0, 1)) hQ0 (hQ1.mono fun p hp => hp.continuousAt)
    (hQ1.mono fun p hp => hasDerivAt_slice (hp.differentiableAt one_ne_zero))
    (continuousAt_const.eventually_lt hQ'c hpos)
  refine ⟨ζ, hζc, hζe, ?_⟩
  have hw₁ : ∀ᶠ p in 𝓝 (e, z₀), (J₁ p).2.2.2 ≠ 0 := by
    have hc : ContinuousAt (fun p => (J₁ p).2.2.2) (e, z₀) :=
      continuousAt_snd.comp (continuousAt_snd.comp (continuousAt_snd.comp hb₁.continuousAt))
    refine hc.eventually_ne ?_
    rw [hb₁.apply_self]
    exact hv₁
  have hw₂ : ∀ᶠ p in 𝓝 (e, z₀), (J₂ p).2.2.2 ≠ 0 := by
    have hc : ContinuousAt (fun p => (J₂ p).2.2.2) (e, z₀) :=
      continuousAt_snd.comp (continuousAt_snd.comp (continuousAt_snd.comp hb₂.continuousAt))
    refine hc.eventually_ne ?_
    rw [hb₂.apply_self]
    exact hv₂
  filter_upwards [hζ, hb₁.eventually, hb₂.eventually, hw₁, hw₂] with p hζp hA hB h1 h2
  have e1 : deriv (projCurve G k₁ p.1) (τ₁ p) = proj (J₁ p).2 := by
    rw [hA.2.2.2.2.2, deriv_projCurve, comp_eq_familyCurve]
  have e2 : deriv (projCurve G k₂ p.1) (τ₂ p) = proj (J₂ p).2 := by
    rw [hB.2.2.2.2.2, deriv_projCurve, comp_eq_familyCurve]
  have hQeq : Q p = ((J₁ p).2.2.2 * (J₂ p).2.2.2) ^ 2 *
      ((J₁ p).2.1 / (J₁ p).2.2.2 - (J₂ p).2.1 / (J₂ p).2.2.2) := by
    simp only [hQ, slopeGap, e1, e2, det2, proj]
    field_simp
  have hsq : 0 < ((J₁ p).2.2.2 * (J₂ p).2.2.2) ^ 2 := by positivity
  refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
  · have h3 := hζp.2.1 hlt
    rw [hQeq] at h3
    by_contra hcon
    exact absurd h3 (not_lt.2 (mul_nonneg hsq.le (sub_nonneg.2 (not_lt.1 hcon))))
  · have h3 := hζp.1 heq
    rw [hQeq] at h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hsq.ne')
  · have h3 := hζp.2.2 hgt
    rw [hQeq] at h3
    by_contra hcon
    exact absurd h3 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hsq.le
      (sub_nonpos.2 (not_lt.1 hcon))))

/-! ### The window of a tangency -/

/-- **The window of a tangency, the first branch on the right.** At a tangency event whose
slope gap increases with the height, all small windows round the point of tangency read, at
the nearby times in Morse position, nothing or two crossings of the two branches: the lower
one has the second branch as its first branch, the upper one the first. -/
private theorem exists_isWordPairAt_of_pos {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ} (h : IsTangencyEvent G e k₁ t₁ k₂ t₂) {q : ℝ × ℝ}
    (hq₁ : projCurve G k₁ e t₁ = q)
    (hv₁ : (deriv ((G e).comp k₁) t₁).2.2 ≠ 0) (hv₂ : (deriv ((G e).comp k₂) t₂).2.2 ≠ 0)
    {J₁ J₂ : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {U₁ U₂ : Set ℝ} {τ₁ τ₂ : ℝ × ℝ → ℝ}
    (hb₁ : IsBranch G e q.2 k₁ t₁ J₁ U₁ τ₁) (hb₂ : IsBranch G e q.2 k₂ t₂ J₂ U₂ τ₂)
    (hpos : 0 < fderiv ℝ (slopeGap G k₁ k₂ τ₁ τ₂) (e, q.2) (0, 1)) :
    ∃ p s t, IsWordPairAt G e q [] [⟨[], .box (p, s, t), []⟩, ⟨[], .box (!p, t, s), []⟩] := by
  obtain ⟨r, hr, hpair⟩ := exists_eventually_isPairLevel hG h hq₁ hv₁ hv₂ hb₁ hb₂
  obtain ⟨ζ, hζc, hζe, hζ⟩ := exists_slope_zero hG hb₁ hb₂ hv₁ hv₂ h.det_eq_zero hpos
  set p₀ : Bool := decide ((J₂ (e, q.2)).1.2.1 < (J₁ (e, q.2)).1.2.1) with hp₀
  set s₀ : Bool := decide ((J₂ (e, q.2)).2.2.2 < 0) with hs₀
  set t₀ : Bool := decide ((J₁ (e, q.2)).2.2.2 < 0) with ht₀
  refine ⟨p₀, s₀, t₀, r, hr, fun x₀ x₁ hx₀ hx₀' hx₁' hx₁ => ?_⟩
  -- all that holds near the tangency holds on a square round it
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hpair x₀ x₁ hx₀ hx₀' hx₁' hx₁).and (hζ.and (hb₁.eventually.and hb₂.eventually)))
  have hgood := fun (u z : ℝ) (hu : |u - e| < ρ) (hz : |z - q.2| < ρ) =>
    hball (show dist ((u, z) : ℝ × ℝ) (e, q.2) < ρ by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hu hz)
  refine ⟨ρ, hρ, fun a' b' ha ha' hb' hb => ?_⟩
  have hzmem : ∀ z ∈ Icc a' b', |z - q.2| < ρ := fun z hz =>
    abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  -- the difference of the abscissas of the two branches
  set D : ℝ × ℝ → ℝ := fun p => (J₁ p).1.1 - (J₂ p).1.1 with hD
  have hDc : ∀ u z, |u - e| < ρ → z ∈ Icc a' b' → ContinuousAt D (u, z) := by
    intro u z hu hz
    obtain ⟨-, -, hA, hB⟩ := hgood u z hu (hzmem z hz)
    exact hA.2.2.2.1.sub hB.2.2.2.1
  -- it decreases up to the height `ζ u` and increases from there on
  have hvalley : ∀ u, |u - e| < ρ → a' < ζ u → ζ u < b' →
      ContinuousOn (fun z => D (u, z)) (Icc a' b') ∧
      StrictAntiOn (fun z => D (u, z)) (Icc a' (ζ u)) ∧
      StrictMonoOn (fun z => D (u, z)) (Icc (ζ u) b') := by
    intro u hu h1 h2
    have hcont : ContinuousOn (fun z => D (u, z)) (Icc a' b') := fun z hz =>
      (ContinuousAt.comp (g := D) (f := fun z : ℝ => (u, z)) (hDc u z hu hz)
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hder : ∀ z ∈ Icc a' b', HasDerivAt (fun z => D (u, z))
        ((J₁ (u, z)).2.1 / (J₁ (u, z)).2.2.2 - (J₂ (u, z)).2.1 / (J₂ (u, z)).2.2.2) z := by
      intro z hz
      obtain ⟨-, -, hA, hB⟩ := hgood u z hu (hzmem z hz)
      exact hA.2.2.2.2.1.sub hB.2.2.2.2.1
    refine ⟨hcont, ?_, ?_⟩
    · refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc le_rfl h2.le)) fun z hz => ?_
      rw [interior_Icc] at hz
      have hz' : z ∈ Icc a' b' := ⟨hz.1.le, (hz.2.trans h2).le⟩
      rw [(hder z hz').deriv]
      obtain ⟨-, hs, -⟩ := hgood u z hu (hzmem z hz')
      exact sub_neg.2 (hs.1 hz.2)
    · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc h1.le le_rfl)) fun z hz => ?_
      rw [interior_Icc] at hz
      have hz' : z ∈ Icc a' b' := ⟨(h1.trans hz.1).le, hz.2.le⟩
      rw [(hder z hz').deriv]
      obtain ⟨-, hs, -⟩ := hgood u z hu (hzmem z hz')
      exact sub_pos.2 (hs.2.2 hz.1)
  -- where the two branches have different abscissas the level is regular
  have hlevel : ∀ u z, |u - e| < ρ → z ∈ Icc a' b' → D (u, z) ≠ 0 →
      ∃ l, (G u).IsLevelWord x₀ x₁ z l := by
    intro u z hu hz hne
    obtain ⟨⟨hp, -⟩, -⟩ := hgood u z hu (hzmem z hz)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨_, hp.isLevelWord (sub_neg.1 hlt)⟩
    · exact ⟨_, hp.symm.isLevelWord (sub_pos.1 hgt)⟩
  -- at the time of the tangency the first branch is on the right, off the tangency
  have he : |e - e| < ρ := by
    rw [sub_self, abs_zero]
    exact hρ
  have hD0 : D (e, q.2) = 0 := by
    have hq₂ : projCurve G k₂ e t₂ = q := h.proj_eq.symm.trans hq₁
    have e1 : (J₁ (e, q.2)).1.1 = q.1 := by
      rw [hb₁.apply_self, comp_eq_familyCurve]
      exact congrArg Prod.fst hq₁
    have e2 : (J₂ (e, q.2)).1.1 = q.1 := by
      rw [hb₂.apply_self, comp_eq_familyCurve]
      exact congrArg Prod.fst hq₂
    simp only [hD, e1, e2, sub_self]
  have hDe : ∀ z ∈ Icc a' b', z ≠ q.2 → 0 < D (e, z) := by
    intro z hz hne
    obtain ⟨-, hanti, hmono⟩ := hvalley e he (by rw [hζe]; exact ha') (by rw [hζe]; exact hb')
    rw [hζe] at hanti hmono
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hanti ⟨hz.1, hlt.le⟩ ⟨ha'.le, le_rfl⟩ hlt
      simp only [hD0] at h1
      exact h1
    · have h1 := hmono ⟨le_rfl, hb'.le⟩ ⟨hgt.le, hz.2⟩ hgt
      simp only [hD0] at h1
      exact h1
  refine ⟨fun z hz hne => hlevel e z he hz (hDe z hz hne).ne', ?_⟩
  -- the times near the tangency
  have ha'mem : a' ∈ Icc a' b' := ⟨le_rfl, (ha'.trans hb').le⟩
  have hb'mem : b' ∈ Icc a' b' := ⟨(ha'.trans hb').le, le_rfl⟩
  have hcu : ∀ z ∈ Icc a' b', ContinuousAt (fun u : ℝ => D (u, z)) e := fun z hz =>
    ContinuousAt.comp (g := D) (f := fun u : ℝ => (u, z)) (hDc e z he hz)
      (continuousAt_id.prodMk continuousAt_const)
  have hev : ∀ᶠ u in 𝓝 e, |u - e| < ρ ∧ ζ u ∈ Ioo a' b' ∧ 0 < D (u, a') ∧ 0 < D (u, b') := by
    have h1 : ∀ᶠ u in 𝓝 e, |u - e| < ρ := by
      filter_upwards [Metric.ball_mem_nhds e hρ] with u hu
      rwa [Metric.mem_ball, Real.dist_eq] at hu
    have h2 : ∀ᶠ u in 𝓝 e, ζ u ∈ Ioo a' b' := by
      have h3 : Ioo a' b' ∈ 𝓝 (ζ e) := by
        rw [hζe]
        exact Ioo_mem_nhds ha' hb'
      exact hζc.tendsto.eventually h3
    filter_upwards [h1, h2,
      continuousAt_const.eventually_lt (hcu a' ha'mem) (hDe a' ha'mem ha'.ne),
      continuousAt_const.eventually_lt (hcu b' hb'mem) (hDe b' hb'mem hb'.ne')] with u a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  refine (hev.filter_mono nhdsWithin_le_nhds).mono ?_
  rintro u ⟨hu, hζu, hDa, hDb⟩ hm
  obtain ⟨hcont, hanti, hmono⟩ := hvalley u hu hζu.1 hζu.2
  rcases valley_zeros hζu.1 hζu.2 hcont hanti hmono hDa hDb with
    hall | hmid | ⟨ζ₁, ζ₂, h1, h2, h3, h4, hz1, hz2, hoff⟩
  · -- the two branches do not meet
    left
    exact ⟨[], [], List.Pairwise.nil, fun z hz => absurd hz List.not_mem_nil, List.Forall₂.nil,
      rfl, fun z hz _ => ⟨hlevel u z hu hz (hall z hz).ne', fun m hm =>
        absurd hm List.not_mem_nil⟩⟩
  · -- the two branches are tangent, which a generic projection excludes
    exfalso
    have hζmem : ζ u ∈ Icc a' b' := ⟨hζu.1.le, hζu.2.le⟩
    obtain ⟨⟨hp, -⟩, hs, -⟩ := hgood u (ζ u) hu (hzmem _ hζmem)
    refine hm.generic.2.1 _ hp.mem _ hp.mem' (fun e => hp.depth (by rw [e]))
      (Prod.ext (sub_eq_zero.1 hmid) (hp.height.trans hp.height'.symm)) ?_
    have h5 := (div_eq_div_iff hp.vert hp.vert').1 (hs.2.1 rfl)
    simp only [det2, proj]
    linarith
  · -- the two branches cross twice
    right
    have m1 : ζ₁ ∈ Icc a' b' := ⟨h1.le, (h2.trans hζu.2).le⟩
    have m2 : ζ₂ ∈ Icc a' b' := ⟨(hζu.1.trans h3).le, h4.le⟩
    obtain ⟨⟨hp1, hk1, hk2, hk3⟩, hs1, -⟩ := hgood u ζ₁ hu (hzmem _ m1)
    obtain ⟨⟨hp2, hk1', hk2', hk3'⟩, hs2, -⟩ := hgood u ζ₂ hu (hzmem _ m2)
    have hl1 := hp1.symm.isLayerAt (sub_eq_zero.1 hz1).symm (hs1.1 h2)
    have hl2 := hp2.isLayerAt (sub_eq_zero.1 hz2) (hs2.2.2 h3)
    have hflip : decide ((J₁ (u, ζ₂)).1.2.1 < (J₂ (u, ζ₂)).1.2.1) = !p₀ := by
      rw [← hk1']
      rcases lt_or_gt_of_ne hp2.depth with hlt | hgt
      · simp [hlt, not_lt.2 hlt.le]
      · simp [hgt, not_lt.2 hgt.le]
    rw [hk1, hk3, hk2] at hl1
    rw [hflip, hk2', hk3'] at hl2
    refine ⟨[ζ₁, ζ₂], [[⟨[], .box (p₀, s₀, t₀), []⟩], [⟨[], .box (!p₀, t₀, s₀), []⟩]], ?_, ?_,
      ?_, rfl, ?_⟩
    · simp [h2.trans h3]
    · intro z hz
      rcases List.mem_pair.1 hz with rfl | rfl
      · exact ⟨h1, h2.trans hζu.2⟩
      · exact ⟨hζu.1.trans h3, h4⟩
    · exact List.Forall₂.cons (isItemAt_nil_iff.2 ⟨_, hl1, rfl⟩)
        (List.Forall₂.cons (isItemAt_nil_iff.2 ⟨_, hl2, rfl⟩) List.Forall₂.nil)
    · intro z hz hzs
      exact ⟨hlevel u z hu hz (hoff z hz (fun e => hzs (by simp [e]))
        (fun e => hzs (by simp [e]))), fun m hm => absurd hm List.not_mem_nil⟩

/-- **The window of a tangency reads nothing or two crossings.** Let the family `G` pass a
tangency event at the time `e`, neither branch of which is horizontal, at a point of the plane
strictly between the bottom and the top of the box. Then at the times near `e` at which the
family is in Morse position, all small windows round the point of tangency read the empty word
or a word of two crossings of the two branches, one above the other: the branch with the larger
slope at the lower crossing has the smaller slope at the upper crossing, so that the two
crossings have the kinds `(p, s, t)` and `(!p, t, s)`. -/
theorem IsTangencyEvent.exists_isWordPairAt {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e : ℝ} {k₁ k₂ : Fin a ⊕ Fin c} {t₁ t₂ : ℝ} (h : IsTangencyEvent G e k₁ t₁ k₂ t₂)
    (hz₁ : (deriv (projCurve G k₁ e) t₁).2 ≠ 0) (hz₂ : (deriv (projCurve G k₂ e) t₂).2 ≠ 0)
    (hq : 0 < (projCurve G k₁ e t₁).2 ∧ (projCurve G k₁ e t₁).2 < (G e).height) :
    ∃ p s t, IsWordPairAt G e (projCurve G k₁ e t₁) []
      [⟨[], .box (p, s, t), []⟩, ⟨[], .box (!p, t, s), []⟩] := by
  have hq₂ : projCurve G k₂ e t₂ = projCurve G k₁ e t₁ := h.proj_eq.symm
  have hv : ∀ k t, (deriv ((G e).comp k) t).2.2 = (deriv (projCurve G k e) t).2 := by
    intro k t
    rw [deriv_projCurve, comp_eq_familyCurve]
    rfl
  have hv₁ : (deriv ((G e).comp k₁) t₁).2.2 ≠ 0 := by
    rw [hv]
    exact hz₁
  have hv₂ : (deriv ((G e).comp k₂) t₂).2.2 ≠ 0 := by
    rw [hv]
    exact hz₂
  have hh₁ : ((G e).comp k₁ t₁).2.2 = (projCurve G k₁ e t₁).2 := by
    rw [comp_eq_familyCurve]
    rfl
  have hh₂ : ((G e).comp k₂ t₂).2.2 = (projCurve G k₁ e t₁).2 := by
    rw [comp_eq_familyCurve, ← hq₂]
    rfl
  obtain ⟨J₁, U₁, τ₁, hb₁⟩ := exists_isBranch hG h.mem₁ hh₁ hq hv₁
  obtain ⟨J₂, U₂, τ₂, hb₂⟩ := exists_isBranch hG h.mem₂ hh₂ hq hv₂
  have hne := fderiv_slopeGap_ne_zero hG h hz₁ hz₂ hb₁.contDiffAt hb₂.contDiffAt hb₁.param_self
    hb₂.param_self (by rw [← hv]; exact hb₁.hasDerivAt) (by rw [← hv]; exact hb₂.hasDerivAt)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- the second branch is on the right: exchange the two branches
    have hpos' : 0 < fderiv ℝ (slopeGap G k₂ k₁ τ₂ τ₁) (e, (projCurve G k₁ e t₁).2) (0, 1) := by
      rw [slopeGap_swap, fderiv_fun_neg, neg_apply]
      exact neg_pos.2 hneg
    exact exists_isWordPairAt_of_pos hG (EventBigon.isTangencyEvent_symm h) hq₂ hv₂ hv₁ hb₂ hb₁
      hpos'
  · exact exists_isWordPairAt_of_pos hG h rfl hv₁ hv₂ hb₁ hb₂ hpos

end TangleB
