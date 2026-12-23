import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Standard
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.LinearAlgebra.Lagrange

/-!
# Turning the normal discs of a tube

The normal discs of a tube are turned by an angle which varies along the core, the turn fading out
away from it; this is the end of an isotopy with compact support fixing the core. The angle can be
chosen so that at finitely many points of the core none of finitely many directions becomes level
for a linear form, and one of them falls on a prescribed side.

## Main results

* `Canon.ThinPosition.exists_turn`: the turn as a diffeotopy of the three-sphere.
* `Canon.ThinPosition.exists_turn_transverse`: a turn after which chosen rays are not level.
-/

noncomputable section

open Set Filter Function Module Topology Metric
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.ThinPosition

attribute [local instance] finrank_real_complex_fact'

/-- A nonzero linear form of the plane is nonzero on a turn of finitely many given unit vectors,
positive on a chosen one. -/
theorem exists_angle {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) (Z : Finset Circle) (u₀ : Circle) :
    ∃ θ : ℝ, 0 < L (Circle.exp θ * u₀ : Circle) ∧
      ∀ u ∈ Z, L (Circle.exp θ * u : Circle) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, 0 < L v := by
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra! h
      exact hL (ContinuousLinearMap.ext fun v => by simpa using h v)
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨-v, by simpa using h⟩
    · exact ⟨v, h⟩
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  set θ₀ := Complex.arg (v * conj (u₀ : ℂ)) with hθ₀
  have h0 : ((Circle.exp θ₀ * u₀ : Circle) : ℂ) = ‖v‖⁻¹ • v := by
    have hu : conj (u₀ : ℂ) * (u₀ : ℂ) = 1 := by
      rw [mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    have h := Complex.norm_mul_exp_arg_mul_I (v * conj (u₀ : ℂ))
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one] at h
    rw [Circle.coe_mul, Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_eq_div, eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hv0)]
    calc Complex.exp (θ₀ * Complex.I) * u₀ * ‖v‖
        = (‖v‖ * Complex.exp (θ₀ * Complex.I)) * u₀ := by ring
      _ = v * conj (u₀ : ℂ) * u₀ := by rw [hθ₀, h]
      _ = v := by rw [mul_assoc, hu, mul_one]
  have hopen : IsOpen {θ : ℝ | 0 < L (Circle.exp θ * u₀ : Circle)} :=
    isOpen_lt continuous_const (by fun_prop)
  have hmem : θ₀ ∈ {θ : ℝ | 0 < L (Circle.exp θ * u₀ : Circle)} := by
    show 0 < L (Circle.exp θ₀ * u₀ : Circle)
    rw [h0, map_smul, smul_eq_mul]
    positivity
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen θ₀ hmem
  set ε' := min ε 1 with hε'
  -- in an interval shorter than half a turn each direction is level at most once
  have hbad : ({θ | θ ∈ Ioo θ₀ (θ₀ + ε') ∧
      ∃ u ∈ Z, L (Circle.exp θ * u : Circle) = 0}).Finite := by
    refine (Z.finite_toSet.biUnion (t := fun u =>
      {θ | θ ∈ Ioo θ₀ (θ₀ + ε') ∧ L (Circle.exp θ * u : Circle) = 0})
      fun u _ => Set.Subsingleton.finite fun a ha b hb => ?_).subset
        fun θ ⟨hθ, u, hu, h⟩ => mem_biUnion hu ⟨hθ, h⟩
    by_contra hab
    set w : ℂ := ((Circle.exp a * u : Circle) : ℂ) with hw
    have hwb : ((Circle.exp b * u : Circle) : ℂ) =
        Real.cos (b - a) • w + Real.sin (b - a) • (Complex.I * w) := by
      rw [show b = (b - a) + a by ring, Circle.exp_add, mul_assoc, Circle.coe_mul,
        Circle.coe_exp, Complex.exp_mul_I, add_sub_cancel_right, ← hw]
      simp only [Complex.real_smul, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_sub]
      ring
    have h1 : Real.sin (b - a) * L (Complex.I * w) = 0 := by
      have h := hb.2
      rw [hwb, map_add, map_smul, map_smul, ha.2] at h
      simpa using h
    have hsin : Real.sin (b - a) ≠ 0 := fun h => by
      rcases Real.sin_eq_zero_iff_of_lt_of_lt (x := b - a) (by
        linarith [ha.1.1, ha.1.2, hb.1.1, min_le_right ε 1, Real.two_le_pi]) (by
        linarith [ha.1.1, ha.1.2, hb.1.2, min_le_right ε 1, Real.two_le_pi]) |>.1 h with h'
      exact hab (by linarith)
    refine hL (ContinuousLinearMap.ext fun x => ?_)
    have hw0 : w ≠ 0 := Circle.coe_ne_zero _
    have hx : x = (x / w).re • w + (x / w).im • (Complex.I * w) := by
      simp only [Complex.real_smul]
      rw [← mul_assoc, ← add_mul, Complex.re_add_im, div_mul_cancel₀ _ hw0]
    rw [hx, map_add, map_smul, map_smul, ha.2, (mul_eq_zero.1 h1).resolve_left hsin]
    simp
  obtain ⟨θ, hθ, hθZ⟩ := ((Ioo_infinite (show θ₀ < θ₀ + ε' by
    linarith [lt_min hε one_pos])).sdiff hbad).nonempty
  refine ⟨θ, hball ?_, fun u hu h => hθZ ⟨hθ, u, hu, h⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hθ.1)]
  linarith [hθ.2, min_le_left ε 1]

/-- The fading factor of a turn: one on the disc of radius one, zero outside radius two. -/
private def fade (w : ℂ) : ℝ := Real.smoothTransition ((4 - ‖w‖ ^ 2) / 3)

variable {f : Circle × ℂ → SphereThree}

/-- The normal discs of a tube are turned by any smooth angle along the core by the end of a
diffeotopy fixing the core. -/
theorem exists_turn (hfo : IsOpenEmbedding f)
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {a : Circle → ℝ}
    (ha : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ a) :
    ∃ Φ : SphereThree → SphereThree, IsIsotopicToIdIn (𝓡 3) univ Φ ∧
      (∀ z, Φ (f (z, 0)) = f (z, 0)) ∧
      ∀ z (w : ℂ), ‖w‖ ≤ 1 → Φ (f (z, w)) = f (z, Circle.exp (a z) * w) := by
  let g : ℝ → Circle × ℂ → Circle × ℂ := fun s p =>
    (p.1, (Circle.exp (s * (a p.1 * fade p.2)) : ℂ) * p.2)
  have hnorm : ∀ (t : ℝ) (w : ℂ), ‖(Circle.exp t : ℂ) * w‖ = ‖w‖ := fun t w => by simp
  have hgg : ∀ s t p, g s (g t p) = g (s + t) p := fun s t p => by
    refine Prod.ext rfl ?_
    simp only [g, fade, hnorm, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
    ring_nf
  have hg0 : ∀ p, g 0 p = p := fun p => by simp [g]
  have hg : ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun q : ℝ × Circle × ℂ => g q.1 q.2 := by
    have hfade : ContDiff ℝ ∞ fade :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
    have hang : ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ) ∞
        fun q : ℝ × Circle × ℂ => q.1 * (a q.2.1 * fade q.2.2) :=
      contMDiff_fst.mul ((ha.comp (contMDiff_fst.comp contMDiff_snd)).mul
        (hfade.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))
    exact (contMDiff_fst.comp contMDiff_snd).prodMk
      ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
        ((contMDiff_coe_sphere.comp (contMDiff_circleExp.comp hang)).prodMk_space
          (contMDiff_snd.comp contMDiff_snd)))
  let D : ℝ → (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) := fun s =>
    { toFun := g s
      invFun := g (-s)
      left_inv := fun p => by rw [hgg, neg_add_cancel, hg0]
      right_inv := fun p => by rw [hgg, add_neg_cancel, hg0]
      contMDiff_toFun := hg.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hg.comp (contMDiff_const.prodMk contMDiff_id) }
  have hC : IsCompact ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 2) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hout : ∀ s p, p ∉ (univ : Set Circle) ×ˢ closedBall (0 : ℂ) 2 → g s p = p := fun s p hp => by
    have h2 : 2 < ‖p.2‖ := not_le.1 fun h => hp ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩
    have h4 : fade p.2 = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith)
    simp [g, h4]
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  obtain ⟨Φ, hΦ, hin, hid, hfix⟩ := exists_diffeomorph_extend (I := 𝓡 3)
    (J := (𝓡 1).prod 𝓘(ℝ, ℂ)) hfo hf.contMDiff
    (fun p => bijective_differential (E := EuclideanSpace ℝ (Fin 1) × ℂ)
      (F := EuclideanSpace ℝ (Fin 3)) (hf p) (by simp))
    hg (fun s => (D s).bijective)
    (fun s p => bijective_differential (E := EuclideanSpace ℝ (Fin 1) × ℂ)
      (F := EuclideanSpace ℝ (Fin 1) × ℂ) ((D s).isLocalDiffeomorph p) (by simp))
    hC hout
  have hΦΦ : ∀ s x, Φ s (Φ (-s) x) = x := fun s x => by
    by_cases hx : x ∈ f '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 2)
    · obtain ⟨p, -, rfl⟩ := hx
      rw [hin, hin, hgg, add_neg_cancel, hg0]
    · rw [hfix _ _ hx, hfix _ _ hx]
  refine ⟨Φ 1, ⟨Φ, hΦ, ?_, hid 0 (funext hg0), rfl, _, hC.image hfo.continuous, subset_univ _,
    hfix⟩, fun z => by rw [hin]; simp [g], fun z w hw => ?_⟩
  · refine (hΦ.comp (contMDiff_fst.neg.prodMk contMDiff_snd)).congr fun p => ?_
    exact ((Φ p.1).symm_apply_eq).2 (hΦΦ p.1 p.2).symm
  · rw [hin]
    have h1 : fade w = 1 := Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w])
    simp [g, h1]

/-- After a turn fixing the core, at given critical points of the height on the core no chosen
ray is level, and one of them climbs or falls as wished. -/
theorem exists_turn_transverse (hfo : IsOpenEmbedding f)
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hpole : ∀ z : Circle, (f (z, 0)).1 3 ^ 2 ≠ 1)
    (hfin : (Circle.exp '' {s | deriv (fun s => tubeHeight f (s, 0)) s = 0}).Finite)
    (Z : Finset Circle) (u₀ : Circle) {σ : Circle → ℝ} (hσ : ∀ z, σ z ≠ 0) :
    ∃ Φ : SphereThree → SphereThree, IsIsotopicToIdIn (𝓡 3) univ Φ ∧
      (∀ z, Φ (f (z, 0)) = f (z, 0)) ∧
      (∀ s, tubeHeight (Φ ∘ f) (s, 0) = tubeHeight f (s, 0)) ∧
      ∀ s, deriv (fun s => tubeHeight f (s, 0)) s = 0 →
        (∀ u ∈ Z, fderiv ℝ (tubeHeight (Φ ∘ f)) (s, 0) (0, (u : ℂ)) ≠ 0) ∧
          0 < σ (Circle.exp s) * fderiv ℝ (tubeHeight (Φ ∘ f)) (s, 0) (0, (u₀ : ℂ)) := by
  classical
  have hG := contDiff_tubeHeight hf.contMDiff
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Circle → ℝ, ∀ z, Circle.exp (ρ z) = z :=
    ⟨fun z => Complex.arg z, Circle.exp_arg⟩
  let L : Circle → ℂ →L[ℝ] ℝ := fun z =>
    σ z • (fderiv ℝ (tubeHeight f) (ρ z, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have hperD : ∀ s, fderiv ℝ (tubeHeight f) (s, 0) =
      fderiv ℝ (tubeHeight f) (ρ (Circle.exp s), 0) := fun s => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hρ (Circle.exp s))
    have hp : Periodic (fun t => fderiv ℝ (tubeHeight f) (t, 0)) (2 * Real.pi) := fun t => by
      show fderiv ℝ (tubeHeight f) (t + 2 * Real.pi, 0) = _
      rw [show ((t + 2 * Real.pi, 0) : ℝ × ℂ) = (t, 0) + (2 * Real.pi, 0) by simp,
        ← fderiv_comp_add_right (f := tubeHeight f)]
      simp only [tubeHeight_add_two_pi]
    exact ((hp.int_mul m) s).symm.trans (by rw [hm])
  let S := hfin.toFinset
  have key : ∀ z ∈ S, ∃ θ : ℝ, 0 < L z (Circle.exp θ * u₀ : Circle) ∧
      ∀ u ∈ Z, L z (Circle.exp θ * u : Circle) ≠ 0 := fun z hz => by
    obtain ⟨s, hs, rfl⟩ := hfin.mem_toFinset.1 hz
    refine exists_angle (fun h => ?_) Z u₀
    have hne := fderiv_tubeHeight_ne_zero hf (q := (s, 0)) (hpole _)
    refine hne (ContinuousLinearMap.ext fun q => ?_)
    have h1 : fderiv ℝ (tubeHeight f) (s, 0) (1, 0) = 0 :=
      (hasDerivAt_tubeHeight_core hf.contMDiff s).deriv.symm.trans hs
    have h2 : fderiv ℝ (tubeHeight f) (s, 0) (0, q.2) = 0 := by
      have := DFunLike.congr_fun h q.2
      simp [L, ← hperD, hσ] at this
      exact this
    rw [show q = q.1 • ((1, 0) : ℝ × ℂ) + (0, q.2) by simp, map_add, map_smul, h1, h2]
    simp
  choose! θ hθ₀ hθ using key
  let P := Lagrange.interpolate S (fun z : Circle => (z : ℂ)) fun z => (θ z : ℂ)
  let a : Circle → ℝ := fun z => (P.eval (z : ℂ)).re
  have ha : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ a :=
    (Complex.reCLM.contDiff.comp (((Polynomial.contDiff_aeval (𝕜 := ℂ) P ∞)).restrict_scalars
      ℝ)).contMDiff.comp contMDiff_coe_sphere
  have haθ : ∀ z ∈ S, a z = θ z := fun z hz => by
    simp only [a, P, Lagrange.eval_interpolate_at_node (v := fun z : Circle => (z : ℂ)) _
      Subtype.coe_injective.injOn hz, Complex.ofReal_re]
  obtain ⟨Φ, hΦ, hcore, hin⟩ := exists_turn hfo hf ha
  refine ⟨Φ, hΦ, hcore, fun s => by simp [tubeHeight, hcore], fun s hs => ?_⟩
  have hz : Circle.exp s ∈ S := hfin.mem_toFinset.2 ⟨s, hs, rfl⟩
  have hray : ∀ u : Circle, fderiv ℝ (tubeHeight (Φ ∘ f)) (s, 0) (0, (u : ℂ)) =
      fderiv ℝ (tubeHeight f) (s, 0) (0, ((Circle.exp (θ (Circle.exp s)) * u : Circle) : ℂ)) :=
    fun u => by
      refine (hasDerivAt_tubeHeight_ray (hΦ.contMDiff.comp hf.contMDiff) s u).unique ?_
      refine (hasDerivAt_tubeHeight_ray hf.contMDiff s _).congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with r hr
      have hr' : ‖r • (u : ℂ)‖ ≤ 1 := by
        rw [norm_smul, Circle.norm_coe, mul_one]
        exact mem_closedBall_zero_iff.1 hr
      show (Φ (f (Circle.exp s, r • (u : ℂ)))).1 3 = (f (Circle.exp s, r • _)).1 3
      rw [hin _ _ hr', haθ _ hz, mul_smul_comm, Circle.coe_mul]
  have hL : ∀ v : ℂ, L (Circle.exp s) v =
      σ (Circle.exp s) * fderiv ℝ (tubeHeight f) (s, 0) (0, v) := fun v => by
    simp [L, ← hperD]
  refine ⟨fun u hu h => hθ _ hz u hu ?_, ?_⟩
  · rw [hL, ← hray, h, mul_zero]
  · rw [hray, ← hL]
    exact hθ₀ _ hz

end Canon.ThinPosition
