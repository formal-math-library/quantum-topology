/-
The resolution of the crossings of two sheets.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.WindowBand

/-!
# The resolution of the crossings of two sheets

The product of the two collapsed maps, turned by a half, is in the class of the product and has
as sheet the resolution of the crossings: near each sheet it is that sheet, and the real part of
the first collapsed map cuts it into copies of the two sheets cut along each other.

## Main definitions

* `Manifold3.DoubleSum.resolvedTurn`, `Manifold3.DoubleSum.resolved`

## Main results

* `Manifold3.DoubleSum.isSideSheet_resolved`
* `Manifold3.DoubleSum.WindowBand.exists_homeomorph_half`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type}

/-- The exponent that carries the product of two maps to their resolution. -/
def resolvedTurn (w : ℝ) (φ ψ : N → ℂ) : N → ℝ :=
  fun x => collapse w (φ x) + collapse w (ψ x) + 1 / 2

/-- The resolution of two maps. -/
def resolved (w : ℝ) (φ ψ : N → ℂ) : N → ℂ :=
  turn (fun x => φ x * ψ x) (resolvedTurn w φ ψ)

/-- The resolution is symmetric in the two maps. -/
theorem resolved_comm (w : ℝ) (φ ψ : N → ℂ) : resolved w φ ψ = resolved w ψ φ := by
  funext x
  simp only [resolved, resolvedTurn, turn, mul_comm (φ x), add_comm (collapse w (φ x))]

/-- The resolution is minus the product of the two collapsed maps. -/
theorem resolved_apply (w : ℝ) (φ ψ : N → ℂ) (x : N) :
    resolved w φ ψ x = -(collapsed w φ x * collapsed w ψ x) := by
  show φ x * ψ x * (Circle.exp (2 * π * (collapse w (φ x) + collapse w (ψ x) + 1 / 2)) : ℂ) =
    -(φ x * (Circle.exp (2 * π * collapse w (φ x)) : ℂ) *
      (ψ x * (Circle.exp (2 * π * collapse w (ψ x)) : ℂ)))
  rw [mul_add, mul_add, Circle.exp_add, Circle.exp_add, Circle.coe_mul, Circle.coe_mul,
    show 2 * π * (1 / 2) = π by ring, show (Circle.exp π : ℂ) = -1 by
      rw [Circle.coe_exp]; exact Complex.exp_pi_mul_I]
  ring

/-- The sheet of the resolution is where the product of the collapsed maps is `-1`. -/
theorem resolved_eq_one_iff (w : ℝ) (φ ψ : N → ℂ) (x : N) :
    resolved w φ ψ x = 1 ↔ collapsed w φ x * collapsed w ψ x = -1 := by
  rw [resolved_apply, neg_eq_iff_eq_neg]

/-- Near `1` the real part of a collapsed map is the cosine of the stepped turn. -/
theorem re_collapsed {w : ℝ} (hw : IsWindow w) {φ : N → ℂ} {x : N} (hn : ‖φ x‖ = 1)
    (h : 1 / 4 ≤ (φ x).re) :
    (collapsed w φ x).re = cos (2 * π * windowStep w (nearTurn (φ x))) := by
  rw [collapsed_eq_exp hw hn h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- On the resolution the two collapsed maps have opposite real parts. -/
theorem re_collapsed_of_resolved {w : ℝ} {φ ψ : N → ℂ} (hn : ∀ x, ‖φ x‖ = 1) {x : N}
    (hx : resolved w φ ψ x = 1) : (collapsed w ψ x).re = -(collapsed w φ x).re := by
  have h1 := (resolved_eq_one_iff w φ ψ x).1 hx
  have h2 : collapsed w ψ x = -(starRingEnd ℂ) (collapsed w φ x) := by
    have hnorm : ‖collapsed w φ x‖ = 1 := norm_turn hn _ x
    have h3 : (starRingEnd ℂ) (collapsed w φ x) * collapsed w φ x = 1 := by
      rw [Complex.conj_mul', hnorm]; simp
    calc collapsed w ψ x
        = (starRingEnd ℂ) (collapsed w φ x) * (collapsed w φ x * collapsed w ψ x) := by
          rw [← mul_assoc, h3, one_mul]
      _ = -(starRingEnd ℂ) (collapsed w φ x) := by rw [h1]; ring
  rw [h2, Complex.neg_re, Complex.conj_re]

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  {φ ψ : N → ℂ} {w : ℝ}

/-- The turn of the resolution is smooth. -/
theorem contMDiff_resolvedTurn (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (resolvedTurn w φ ψ) :=
  ((contMDiff_collapse hφ w).add (contMDiff_collapse hψ w)).add contMDiff_const

/-- The resolution is smooth. -/
theorem contMDiff_resolved (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (resolved w φ ψ) :=
  contMDiff_turn (contDiff_mul.contMDiff.comp (hφ.prodMk_space hψ))
    (contMDiff_resolvedTurn hφ hψ)

/-- The real part of a collapsed map is smooth. -/
theorem contMDiff_re_collapsed (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (collapsed w φ x).re :=
  Complex.reCLM.contMDiff.comp (contMDiff_turn hφ (contMDiff_collapse hφ w))

variable [IsManifold (𝓡 3) ∞ N]

namespace WindowBand

variable (B : WindowBand h φ ψ w) (hc : IsCrossing h φ ψ)
include B hc

/-- Where the first collapsed map is not one, the field moves the resolution and keeps the edge;
where its real part vanishes on the resolution, the resolution and that real part are
transversal, also on the edge. -/
theorem exists_vectors {x : N} (hx : x ∈ sheet h (resolved w φ ψ))
    (hne : collapsed w φ x ≠ 1) :
    ∃ v, mvfderiv (𝓡 3) (fun y => nearTurn (resolved w φ ψ y)) x v ≠ 0 ∧
      (h x = 0 → mvfderiv (𝓡 3) h x v = 0) ∧
      ((collapsed w φ x).re = 0 →
        mvfderiv (𝓡 3) (fun y => (collapsed w φ y).re) x v ≠ 0 ∧
        ∃ v', mvfderiv (𝓡 3) (fun y => nearTurn (resolved w φ ψ y)) x v' ≠ 0 ∧
          mvfderiv (𝓡 3) (fun y => (collapsed w φ y).re) x v' = 0 ∧
          (h x = 0 → mvfderiv (𝓡 3) h x v' = 0)) := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hφ := hc.left
  have hψn := hc.right.norm_eq_one
  have hh := hφ.isCompactSide.contMDiff
  have hF := hφ.contMDiff_nearTurn
  have hΘ := hc.right.contMDiff_nearTurn
  have hwin : 7 / 8 < (φ x).re ∧ |nearTurn (φ x)| < w := by
    by_contra hn
    exact hne (collapsed_eq_one B.isWindow (hφ.norm_eq_one x) hn)
  obtain ⟨h78, hFw⟩ := hwin
  have hxb := B.mem x hx.1 h78 hFw
  obtain ⟨θ, hθ, hθe, hθf, hθc⟩ := B.exists_angle hc hxb hx.1 hFw.le
  set P : N → ℝ := fun y => windowStep w (nearTurn (φ y))
  have hP : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P := (contDiff_windowStep w).contMDiff.comp hF
  have hPe : ∀ᶠ y in 𝓝 x, collapsed w φ y = (Circle.exp (2 * π * P y) : ℂ) :=
    ((Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt.eventually_const_lt
      (show 1 / 4 < (φ x).re by linarith)).mono fun y hy =>
        collapsed_eq_exp B.isWindow (hφ.norm_eq_one y) hy.le
  have hang : ∀ᶠ y in 𝓝 x,
      resolved w φ ψ y = (Circle.exp (2 * π * (P y + θ y + 1 / 2)) : ℂ) := by
    filter_upwards [hPe, hθe] with y h1 h2
    rw [resolved_apply, h1, h2, mul_add, mul_add, Circle.exp_add, Circle.exp_add, Circle.coe_mul,
      Circle.coe_mul, show 2 * π * (1 / 2) = π by ring, show (Circle.exp π : ℂ) = -1 by
        rw [Circle.coe_exp]; exact Complex.exp_pi_mul_I]
    ring
  obtain ⟨n, hn⟩ : ∃ n : ℤ, P x + θ x + 1 / 2 = 0 + n := by
    refine (exp_two_pi_eq_iff (s := P x + θ x + 1 / 2) (t := 0)).1 ?_
    rw [mul_zero, Circle.exp_zero]
    exact Circle.coe_eq_one.1 (hang.self_of_nhds.symm.trans hx.2)
  rw [zero_add] at hn
  set α : N → ℝ := fun y => P y + θ y + (1 / 2 - n)
  have hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ α := (hP.add hθ).add contMDiff_const
  have hαe : (fun y => nearTurn (resolved w φ ψ y)) =ᶠ[𝓝 x] α := by
    refine nearTurn_eventuallyEq_angle (hang.mono fun y hy => hy.trans ?_)
      hα.continuous.continuousAt (show P x + θ x + (1 / 2 - n) = 0 by linarith)
    exact congrArg Subtype.val (exp_two_pi_eq_iff.2 ⟨n, by simp only [α]; ring⟩)
  set k := deriv smoothTransition ((nearTurn (φ x) + w) / (2 * w)) / (2 * w)
  have hk : 0 < k := deriv_windowStep_pos hFw
  have hdQ : ∀ v, mvfderiv (𝓡 3) (fun y => nearTurn (resolved w φ ψ y)) x v =
      k * mvfderiv (𝓡 3) (fun y => nearTurn (φ y)) x v + mvfderiv (𝓡 3) θ x v := fun v => by
    have h1 : mvfderiv (𝓡 3) (fun y => nearTurn (resolved w φ ψ y)) x v =
        mvfderiv (𝓡 3) α x v :=
      DFunLike.congr_fun (hαe.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))) v
    have h2 := ((hP x).mdifferentiableAt hd).hasMFDerivAt.add
      ((hθ x).mdifferentiableAt hd).hasMFDerivAt
    have h3 := h2.add (hasMFDerivAt_const (1 / 2 - (n : ℝ)) x)
    have h4 : mvfderiv (𝓡 3) α x v =
        mvfderiv (𝓡 3) P x v + mvfderiv (𝓡 3) θ x v + 0 := DFunLike.congr_fun h3.mfderiv v
    rw [h1, h4, add_zero, show mvfderiv (𝓡 3) P x v = k * mvfderiv (𝓡 3)
      (fun y => nearTurn (φ y)) x v from mvfderiv_comp_real (hasDerivAt_windowStep w _)
        ((hF x).mdifferentiableAt hd) v]
  have hfld : mvfderiv (𝓡 3) (fun y => nearTurn (φ y)) x (B.band.field x) = 1 :=
    B.band.field_fst x hxb
  refine ⟨B.band.field x, ?_, fun h0 => B.band.mvfderiv_height_field hF hh hxb h0,
    fun hs0 => ?_⟩
  · refine ne_of_eq_of_ne (hdQ (B.band.field x)) ?_
    erw [hfld, hθf]
    simpa using hk.ne'
  have hre0 := re_collapsed B.isWindow (hφ.norm_eq_one x) (by linarith : 1 / 4 ≤ (φ x).re)
  set s := fun y => (collapsed w φ y).re
  have hds : ∀ v, mvfderiv (𝓡 3) s x v =
      -(2 * π * sin (2 * π * P x) * k) * mvfderiv (𝓡 3) (fun y => nearTurn (φ y)) x v := fun v => by
    have hev : s =ᶠ[𝓝 x] fun y => cos (2 * π * P y) := hPe.mono fun y hy => by
      show (collapsed w φ y).re = _
      rw [hy, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have h1 : mvfderiv (𝓡 3) s x v = mvfderiv (𝓡 3) (fun y => cos (2 * π * P y)) x v :=
      DFunLike.congr_fun (hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))) v
    refine h1.trans ((mvfderiv_comp_real (a := fun t => cos (2 * π * windowStep w t)) ?_
      ((hF x).mdifferentiableAt hd) v))
    exact (((hasDerivAt_windowStep w _).const_mul (2 * π)).cos).congr_deriv (by ring)
  have hcos0 : cos (2 * π * P x) = 0 := hre0.symm.trans hs0
  have hsin : sin (2 * π * P x) ≠ 0 := fun h0 => by
    have := sin_sq_add_cos_sq (2 * π * P x)
    rw [h0, hcos0] at this
    norm_num at this
  refine ⟨?_, ?_⟩
  · refine ne_of_eq_of_ne (hds (B.band.field x)) ?_
    erw [hfld]
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_pi_pos.ne' hsin) hk.ne'))
      one_ne_zero
  -- the second collapsed map is not one either, so its turn is kept by the orbits
  have hψ0 : (collapsed w ψ x).re = 0 := by
    rw [re_collapsed_of_resolved hφ.norm_eq_one hx.2, hs0, neg_zero]
  obtain ⟨hcore, hreψ, rfl⟩ := hθc fun e => by rw [e, Complex.one_re] at hψ0; norm_num at hψ0
  set Θ := fun y => nearTurn (ψ y)
  have hψwin : |Θ x| < w := by
    by_contra hn'
    rw [collapsed_eq_one B.isWindow (hψn x) fun h' => hn' h'.2, Complex.one_re] at hψ0
    exact one_ne_zero hψ0
  have hk' := deriv_windowStep_pos hψwin
  obtain ⟨hp, -, -⟩ := B.band.foot_flow_eq hxb hx.1
  obtain ⟨hpair, htriple⟩ := B.transverse _ hp (interior_subset hcore)
  set p := B.band.foot x with hpdef
  obtain ⟨v, hv1, hv2, hv3⟩ : ∃ v : TangentSpace (𝓡 3) p,
      mvfderiv (𝓡 3) (fun y => nearTurn (φ y)) p v = 0 ∧ mvfderiv (𝓡 3) Θ p v = 1 ∧
      (h p = 0 → mvfderiv (𝓡 3) h p v = 0) := by
    by_cases he : h p = 0
    · obtain ⟨v, a, b', c'⟩ := exists_triple_vector ((hF p).mdifferentiableAt hd)
        ((hΘ p).mdifferentiableAt hd) ((hh p).mdifferentiableAt hd) (htriple he) 0 1 0
      exact ⟨v, a, b', fun _ => c'⟩
    · obtain ⟨v, a, b'⟩ := exists_pair_vector ((hF p).mdifferentiableAt hd)
        ((hΘ p).mdifferentiableAt hd) hpair 0 1
      exact ⟨v, a, b', fun h' => absurd h' he⟩
  obtain ⟨v', w1, w2, w3⟩ := B.band.exists_lift_vector hF hh hxb hx.1 hv1
  have hev : Θ =ᶠ[𝓝 x] fun y => Θ (B.band.foot y) := by
    filter_upwards [B.band.isOpen_band.mem_nhds hxb,
      (B.band.contMDiff_foot hF).continuous.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds hcore)] with y hy hyA
    exact B.band.eq_on y hy (interior_subset hyA)
  have hΘv : mvfderiv (𝓡 3) Θ x v' = 1 :=
    (DFunLike.congr_fun (hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))) v' :).trans
      ((w3 Θ ((hΘ _).mdifferentiableAt hd)).trans hv2)
  refine ⟨v', ?_, ?_, fun he => ?_⟩
  · rw [hdQ, w1, mul_zero, zero_add,
      show mvfderiv (𝓡 3) (fun y => windowStep w (nearTurn (ψ y))) x v' = _ from
        mvfderiv_comp_real (hasDerivAt_windowStep w _) ((hΘ x).mdifferentiableAt hd) v', hΘv,
      mul_one]
    exact hk'.ne'
  · rw [hds, w1, mul_zero]
  · exact (w2 he).trans (hv3 ((B.band.sign_iff x hxb).1.1 he))

end WindowBand

/-- The resolution has a sheet in the side. -/
theorem isSideSheet_resolved (hc : IsCrossing h φ ψ) (B : WindowBand h φ ψ w)
    (B' : WindowBand h ψ φ w) : IsSideSheet h (resolved w φ ψ) := by
  have hh := hc.left.isCompactSide
  have hQ := contMDiff_resolved (w := w) hc.left.contMDiff hc.right.contMDiff
  have hnQ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => nearTurn (resolved w φ ψ y) :=
    contDiff_nearTurn.contMDiff.comp hQ
  have key : ∀ x ∈ sheet h (resolved w φ ψ), ∃ v,
      mvfderiv (𝓡 3) (fun y => nearTurn (resolved w φ ψ y)) x v ≠ 0 ∧
        (h x = 0 → mvfderiv (𝓡 3) h x v = 0) := fun x hx => by
    by_cases h1 : collapsed w φ x = 1
    · have h2 : collapsed w ψ x ≠ 1 := fun h2 => by
        have := (resolved_eq_one_iff w φ ψ x).1 hx.2
        rw [h1, h2] at this
        norm_num at this
      rw [resolved_comm] at hx ⊢
      obtain ⟨v, h3, h4, -⟩ := B'.exists_vectors hc.symm hx h2
      exact ⟨v, h3, h4⟩
    · obtain ⟨v, h3, h4, -⟩ := B.exists_vectors hc hx h1
      exact ⟨v, h3, h4⟩
  refine ⟨hh, hQ, norm_turn (fun x => ?_) _, fun x hx => ?_, fun x hx he => ?_⟩
  · rw [norm_mul, hc.left.norm_eq_one, hc.right.norm_eq_one, one_mul]
  · obtain ⟨v, hv, -⟩ := key x hx
    exact mfderiv_ne_zero_of_vector hv
  · obtain ⟨v, hv, hv0⟩ := key x hx
    obtain ⟨u, hu⟩ := exists_vector_ne_zero (hh.regular x he)
    exact surjective_pair_of_vectors ((hnQ x).mdifferentiableAt (by simp))
      ((hh.contMDiff x).mdifferentiableAt (by simp)) hv (hv0 he) hu

/-- A closed and relatively open part of the resolution is cut transversally by the real part of
the first collapsed map. -/
theorem isCut_resolved (hc : IsCrossing h φ ψ) (B : WindowBand h φ ψ w)
    (B' : WindowBand h ψ φ w) {Z W : Set N} (hZ : IsClosed Z) (hW : IsOpen W)
    (hZe : Z = sheet h (resolved w φ ψ) ∩ W) :
    IsCut Z ({x | 3 / 4 < (resolved w φ ψ x).re} ∩ W) h
      (fun y => nearTurn (resolved w φ ψ y)) (fun x => (collapsed w φ x).re) := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hQ := isSideSheet_resolved hc B B'
  have hs := contMDiff_re_collapsed (w := w) hc.left.contMDiff
  have hh := hc.left.isCompactSide
  have hvec : ∀ x ∈ Z, (collapsed w φ x).re = 0 → ∃ v v',
      mvfderiv (𝓡 3) (fun y => (collapsed w φ y).re) x v ≠ 0 ∧
      mvfderiv (𝓡 3) (fun y => nearTurn (resolved w φ ψ y)) x v' ≠ 0 ∧
      mvfderiv (𝓡 3) (fun y => (collapsed w φ y).re) x v' = 0 ∧
      (h x = 0 → mvfderiv (𝓡 3) h x v = 0 ∧ mvfderiv (𝓡 3) h x v' = 0) := fun x hx h0 => by
    obtain ⟨v, -, hv, hrest⟩ := B.exists_vectors hc (hZe.subset hx).1
      (fun e => by rw [e, Complex.one_re] at h0; exact one_ne_zero h0)
    obtain ⟨hv', v', h1, h2, h3⟩ := hrest h0
    exact ⟨v, v', hv', h1, h2, fun he => ⟨hv he, h3 he⟩⟩
  refine ⟨hQ.isLevelPart.restrict hZ hW hZe, hs, fun x hx h0 => ?_, fun x hx h0 he => ?_⟩
  · obtain ⟨v, v', h1, h2, h3, -⟩ := hvec x hx h0
    exact surjective_pair_of_vectors ((hQ.contMDiff_nearTurn x).mdifferentiableAt hd)
      ((hs x).mdifferentiableAt hd) h2 h3 h1
  · obtain ⟨v, v', h1, h2, h3, h4⟩ := hvec x hx h0
    obtain ⟨h5, h6⟩ := h4 he
    obtain ⟨u, hu⟩ := exists_vector_ne_zero (hh.regular x he)
    refine (surjective_mfderiv_triple_iff ((hQ.contMDiff_nearTurn x).mdifferentiableAt hd)
      ((hs x).mdifferentiableAt hd) ((hh.contMDiff x).mdifferentiableAt hd)).2 fun a b c => ?_
    set q := fun y => nearTurn (resolved w φ ψ y)
    set s := fun y => (collapsed w φ y).re
    set γ := c / mvfderiv (𝓡 3) h x u
    set β := (b - γ * mvfderiv (𝓡 3) s x u) / mvfderiv (𝓡 3) s x v
    refine ⟨((a - γ * mvfderiv (𝓡 3) q x u - β * mvfderiv (𝓡 3) q x v) /
      mvfderiv (𝓡 3) q x v') • v' + β • v + γ • u, ?_, ?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h2]; ring
    · simp only [map_add, map_smul, smul_eq_mul, h3, β, div_mul_cancel₀ _ h1]; ring
    · simp only [map_add, map_smul, smul_eq_mul, h5, h6, γ, div_mul_cancel₀ _ hu]; ring

variable [T2Space N]

namespace WindowBand

variable (B : WindowBand h φ ψ w) (hc : IsCrossing h φ ψ)
include B hc

/-- The half of a part of the resolution near the first sheet is a copy of a part of that sheet
cut by the second, with the same zeros. -/
theorem exists_homeomorph_half {Z W : Set N} (hZ : IsClosed Z) (hW : IsOpen W)
    (hZe : Z = sheet h (resolved w φ ψ) ∩ W) :
    ∃ P W' : Set N, IsClosed P ∧ IsOpen W' ∧
      P = sheet h φ ∩ {p | 0 ≤ (collapsed w ψ p).re} ∩ W' ∧
      Nonempty (↥(Z ∩ {x | (collapsed w φ x).re ≤ 0}) ≃ₜ P) ∧
      Nonempty (↥(Z ∩ {x | (collapsed w φ x).re = 0}) ≃ₜ
        ↥(P ∩ {p | (collapsed w ψ p).re = 0})) := by
  have hφn := hc.left.norm_eq_one
  have hψn := hc.right.norm_eq_one
  have hF := hc.left.contMDiff_nearTurn
  have hs := (contMDiff_re_collapsed (w := w) hc.left.contMDiff).continuous
  have hQc : IsCompact (sheet h (resolved w φ ψ)) :=
    hc.left.isCompactSide.isCompact.of_isClosed_subset
      ((isClosed_le continuous_const hc.left.isCompactSide.contMDiff.continuous).inter
        (isClosed_eq (contMDiff_resolved (w := w) hc.left.contMDiff hc.right.contMDiff).continuous
          continuous_const)) fun x hx => hx.1
  set T := sheet h (resolved w φ ψ)
  set neg : Set N := {x | (collapsed w φ x).re ≤ 0}
  have hfc := (B.band.contMDiff_foot hF).continuous
  -- the feet
  have hfacts : ∀ x ∈ T ∩ neg, x ∈ B.band.band ∧ |nearTurn (φ x)| < w ∧ 1 / 4 ≤ (φ x).re ∧
      B.band.foot x ∈ sheet h φ ∧ collapsed w ψ x = collapsed w ψ (B.band.foot x) ∧
      (collapsed w ψ (B.band.foot x)).re = -(collapsed w φ x).re := fun x hx => by
    have hwin : 7 / 8 < (φ x).re ∧ |nearTurn (φ x)| < w := by
      by_contra hn
      have h0 : (collapsed w φ x).re ≤ 0 := hx.2
      rw [collapsed_eq_one B.isWindow (hφn x) hn, Complex.one_re] at h0
      norm_num at h0
    have hb := B.mem x hx.1.1 hwin.1 hwin.2
    have he := B.collapsed_foot hψn hb hx.1.1 hwin.2.le
    exact ⟨hb, hwin.2, by linarith [hwin.1], (B.band.foot_flow_eq hb hx.1.1).1, he,
      by rw [← he, re_collapsed_of_resolved hφn hx.1.2]⟩
  have hinj : InjOn B.band.foot (T ∩ neg) := fun x hx y hy hxy => by
    obtain ⟨hxb, hxw, hxre, -, hxe, -⟩ := hfacts x hx
    obtain ⟨hyb, hyw, hyre, -, hye, -⟩ := hfacts y hy
    have h1 := (resolved_eq_one_iff w φ ψ x).1 hx.1.2
    have h2 := (resolved_eq_one_iff w φ ψ y).1 hy.1.2
    rw [hxe, hxy, ← hye] at h1
    have hne : collapsed w ψ y ≠ 0 := fun h' => by rw [h', mul_zero] at h2; norm_num at h2
    have heq : collapsed w φ x = collapsed w φ y := mul_right_cancel₀ hne (h1.trans h2.symm)
    rw [collapsed_eq_exp B.isWindow (hφn x) hxre, collapsed_eq_exp B.isWindow (hφn y) hyre] at heq
    obtain ⟨n, hn⟩ := exp_two_pi_eq_iff.1 (Subtype.ext heq : Circle.exp _ = Circle.exp _)
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hxw
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hyw
    have hm := strictMonoOn_windowStep B.isWindow.1
    have hlt : ∀ {t}, -w < t → t < w → 0 < windowStep w t ∧ windowStep w t < 1 := fun {t} a b => by
      have hlo := hm (left_mem_Icc.2 (by linarith)) ⟨a.le, b.le⟩ a
      have hhi := hm ⟨a.le, b.le⟩ (right_mem_Icc.2 (by linarith)) b
      rw [windowStep_of_le B.isWindow.1 le_rfl] at hlo
      rw [windowStep_of_ge B.isWindow.1 le_rfl] at hhi
      exact ⟨hlo, hhi⟩
    obtain ⟨a1, a2⟩ := hlt hx1 hx2
    obtain ⟨b1, b2⟩ := hlt hy1 hy2
    have h5 : (-1 : ℤ) < n := by
      exact_mod_cast (show ((-1 : ℤ) : ℝ) < n by push_cast; linarith)
    have h6 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith)
    obtain rfl : n = 0 := by omega
    rw [Int.cast_zero, add_zero] at hn
    have ht := hm.injOn ⟨hx1.le, hx2.le⟩ ⟨hy1.le, hy2.le⟩ hn
    rw [← B.band.flow_foot x, ← B.band.flow_foot y, hxy, show nearTurn (φ x) = _ from ht]
  have hsurj : ∀ p ∈ sheet h φ ∩ {p | 0 ≤ (collapsed w ψ p).re},
      p ∈ B.band.foot '' (T ∩ neg) := by
    rintro p ⟨hp, hpre : 0 ≤ (collapsed w ψ p).re⟩
    set ζ := -(starRingEnd ℂ) (collapsed w ψ p)
    have hnorm : ‖collapsed w ψ p‖ = 1 := norm_turn hψn _ p
    have hζn : ‖ζ‖ = 1 := by rw [norm_neg, Complex.norm_conj, hnorm]
    obtain ⟨hζ1, hlo, hhi⟩ := (turnWidth_le_normSq_sub_one_iff hζn (η := 1 / 4) (by norm_num)
      (by norm_num)).1 (by
        rw [normSq_sub_one hζn, turnWidth, show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two,
          Complex.neg_re, Complex.conj_re]
        linarith)
    have hw0 := B.isWindow.1
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc (by linarith : -w ≤ w)
      (contDiff_windowStep w).continuous.continuousOn (show sheetTurn ζ ∈
        Icc (windowStep w (-w)) (windowStep w w) by
          rw [windowStep_of_le hw0 le_rfl, windowStep_of_ge hw0 le_rfl]
          constructor <;> linarith)
    have ht' : |t| ≤ w := abs_le.2 ht
    have htr : |t| < B.band.radius := ht'.trans_lt B.lt_radius
    obtain ⟨hzb, hzF⟩ := B.band.mem_band p hp t htr
    have hzf := B.band.foot_flow hp htr
    set z := B.band.flow t p
    have hzh : 0 ≤ h z := B.band.height_nonneg_flow hp htr hp.1
    have hzw : |nearTurn (φ z)| ≤ w := by rw [show nearTurn (φ z) = t from hzF]; exact ht'
    have hzre := B.re_left z hzb hzh hzw
    have hzφ : collapsed w φ z = ζ := by
      rw [collapsed_eq_exp B.isWindow (hφn z) (by linarith), show nearTurn (φ z) = t from hzF, htv,
        exp_sheetTurn hζn hζ1]
    have hzψ : collapsed w ψ z = collapsed w ψ p := by
      rw [B.collapsed_foot hψn hzb hzh hzw, hzf]
    refine ⟨z, ⟨⟨hzh, (resolved_eq_one_iff w φ ψ z).2 ?_⟩, ?_⟩, hzf⟩
    · rw [hzφ, hzψ, show ζ * collapsed w ψ p = -((starRingEnd ℂ) (collapsed w ψ p) *
        collapsed w ψ p) by simp [ζ], Complex.conj_mul', hnorm]
      simp
    · show (collapsed w φ z).re ≤ 0
      rw [hzφ, Complex.neg_re, Complex.conj_re]
      linarith
  set X := Z ∩ neg
  have hXT : X ⊆ T ∩ neg := fun x hx => ⟨(hZe.subset hx.1).1, hx.2⟩
  have hXc : IsCompact X := hQc.of_isClosed_subset (hZ.inter (isClosed_le hs continuous_const))
    fun x hx => (hXT hx).1
  set X' := (T \ W) ∩ neg
  have hX'c : IsCompact X' := (hQc.diff hW).inter_right (isClosed_le hs continuous_const)
  set P := B.band.foot '' X
  have hPe : P = sheet h φ ∩ {p | 0 ≤ (collapsed w ψ p).re} ∩ (B.band.foot '' X')ᶜ := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨-, -, -, hfS, -, hre⟩ := hfacts x (hXT hx)
      refine ⟨⟨hfS, ?_⟩, fun ⟨y, hy, hye⟩ => hy.1.2 ?_⟩
      · show 0 ≤ (collapsed w ψ (B.band.foot x)).re
        rw [hre]
        linarith [show (collapsed w φ x).re ≤ 0 from hx.2]
      · rw [hinj ⟨hy.1.1, hy.2⟩ (hXT hx) hye]
        exact (hZe.subset hx.1).2
    · rintro ⟨hp, hn⟩
      obtain ⟨x, hx, rfl⟩ := hsurj p hp
      refine ⟨x, ⟨?_, hx.2⟩, rfl⟩
      by_contra hxZ
      exact hn ⟨x, ⟨⟨hx.1, fun hxW => hxZ (hZe.superset ⟨hx.1, hxW⟩)⟩, hx.2⟩, rfl⟩
  refine ⟨P, (B.band.foot '' X')ᶜ, (hXc.image hfc).isClosed,
    (hX'c.image hfc).isClosed.isOpen_compl, hPe, ?_⟩
  have := isCompact_iff_compactSpace.1 hXc
  have hbij : BijOn B.band.foot X P := (hinj.mono hXT).bijOn_image
  have hf : Continuous (hbij.equiv B.band.foot) := (hfc.comp continuous_subtype_val).subtype_mk _
  refine ⟨⟨hf.homeoOfEquivCompactToT2⟩, ?_⟩
  have hX0c : IsCompact (Z ∩ {x | (collapsed w φ x).re = 0}) :=
    hQc.of_isClosed_subset (hZ.inter (isClosed_eq hs continuous_const))
      fun x hx => (hZe.subset hx.1).1
  have := isCompact_iff_compactSpace.1 hX0c
  have hbij₀ : BijOn B.band.foot (Z ∩ {x | (collapsed w φ x).re = 0})
      (P ∩ {p | (collapsed w ψ p).re = 0}) := by
    refine ⟨fun x hx => ?_, (hinj.mono hXT).mono (show Z ∩ {x | (collapsed w φ x).re = 0} ⊆ X from
      fun x hx => ⟨hx.1, le_of_eq hx.2⟩), ?_⟩
    · have hxX : x ∈ X := ⟨hx.1, le_of_eq hx.2⟩
      refine ⟨mem_image_of_mem _ hxX, ?_⟩
      show (collapsed w ψ (B.band.foot x)).re = 0
      rw [(hfacts x (hXT hxX)).2.2.2.2.2, show (collapsed w φ x).re = 0 from hx.2, neg_zero]
    · rintro p ⟨⟨x, hx, rfl⟩, h0⟩
      refine ⟨x, ⟨hx.1, ?_⟩, rfl⟩
      have h1 := (hfacts x (hXT hx)).2.2.2.2.2
      show (collapsed w φ x).re = 0
      rw [show (collapsed w ψ (B.band.foot x)).re = 0 from h0] at h1
      linarith
  have hf₀ : Continuous (hbij₀.equiv B.band.foot) :=
    (hfc.comp continuous_subtype_val).subtype_mk _
  exact ⟨hf₀.homeoOfEquivCompactToT2⟩

end WindowBand

end Manifold3.DoubleSum

end
