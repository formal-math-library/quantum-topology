import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.Collared
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.TurnWeight
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.EdgeRegular

/-!
# A rim circle turned into a band

A sheet map constant along a collar is turned, in the collar, by a weight on the edge times a
profile that falls from one at the edge to zero at half the depth. The circle of the strip moves to
a level in the band of the suture, the rest of the rim stays, and the sheet is homeomorphic to the
one before, with the same class.

## Main definitions

* `Canon.Sutured.Piece.bandTurn`

## Main results

* `Canon.Sutured.Piece.IsTurnWeight.isSheet_bandTurn`
* `Canon.Sutured.Piece.IsTurnWeight.rim_bandTurn`
* `Canon.Sutured.Piece.IsCollarTurn.exists_class_bandTurn`
* `Canon.Sutured.Piece.IsTurnWeight.nonempty_homeomorph_bandTurn`
-/

noncomputable section

open Set Metric Function Filter Topology Real
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The profile that falls from one at height zero to zero at half the depth. -/
def turnProfile (η t : ℝ) : ℝ :=
  smoothTransition ((η / 2 - t) / (η / 2))

/-- The map turned in the collar by the weight of the foot times the profile. -/
def bandTurn (P : Piece N) (ψ : N → ℂ) (Φ : ℝ → N → N) (η : ℝ) (H : N → ℝ) (y : N) : ℂ :=
  ψ y * (Circle.exp (2 * π * (turnProfile η (P.height y) * H (Φ (-P.height y) y))) : ℂ)

theorem turnProfile_mem_Icc (η t : ℝ) : turnProfile η t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

variable {η t : ℝ}

theorem turnProfile_zero (hη : 0 < η) : turnProfile η 0 = 1 := by
  simp [turnProfile, hη.ne']

theorem turnProfile_of_le (hη : 0 < η) (ht : η / 2 ≤ t) : turnProfile η t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem strictAntiOn_turnProfile (hη : 0 < η) :
    StrictAntiOn (turnProfile η) (Icc 0 (η / 2)) := fun a ha b hb hab => by
  have hI : ∀ t ∈ Icc 0 (η / 2), (η / 2 - t) / (η / 2) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg (by linarith [ht.2]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [ht.1])⟩
  exact smoothTransition_strictMonoOn (hI b hb) (hI a ha)
    (div_lt_div_of_pos_right (by linarith) (by linarith))

theorem exists_turnProfile_eq (hη : 0 < η) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc 0 (η / 2), turnProfile η t = l := by
  refine intermediate_value_Icc' (by linarith) ?_ ?_
  · exact (smoothTransition.continuous.comp
      ((continuous_const.sub continuous_id).div_const _)).continuousOn
  · rwa [turnProfile_zero hη, turnProfile_of_le hη le_rfl]

/-- The profile moves strictly in the middle and is flat from half the depth on. -/
theorem exists_hasDerivAt_turnProfile (hη : 0 < η) (t : ℝ) :
    ∃ k, HasDerivAt (turnProfile η) k t ∧ (t ∈ Ioo 0 (η / 2) → k < 0) ∧ (η / 2 ≤ t → k = 0) := by
  have h := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    ((η / 2 - t) / (η / 2))).hasDerivAt.comp t
      (((hasDerivAt_id' t).const_sub (η / 2)).div_const (η / 2))
  refine ⟨_, h, fun ht => ?_, fun ht => ?_⟩
  · refine mul_neg_of_pos_of_neg (deriv_smoothTransition_pos ?_ ?_)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith))
    · exact div_pos (by linarith [ht.2]) (by linarith)
    · rw [div_lt_one (by linarith)]
      linarith [ht.1]
  · rw [deriv_smoothTransition_eq_zero (Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))), zero_mul]

namespace IsCollarTurn

variable {P : Piece N} {φ ψ : N → ℂ} {H : N → ℝ} {Φ : ℝ → N → N} (hC : P.IsCollarTurn φ ψ Φ η)
include hC

/-- The turned map is smooth. -/
theorem contMDiff_bandTurn (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (P.bandTurn ψ Φ η H) := by
  have hh := P.isCompactSide.contMDiff
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y =>
      2 * π * (turnProfile η (P.height y) * H (Φ (-P.height y) y)) :=
    contMDiff_const.mul (((smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _)).contMDiff.comp hh).mul
        (hH.comp (hC.contMDiff_flow.comp (hh.neg.prodMk contMDiff_id))))
  have he : ContDiff ℝ ∞ fun s : ℝ => ((Circle.exp s : Circle) : ℂ) := by
    simp only [Circle.coe_exp]
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  exact (contDiff_fst.mul (he.comp contDiff_snd)).contMDiff.comp (hC.contMDiff.prodMk_space hθ)

/-- The turned map has values on the circle over the piece. -/
theorem norm_bandTurn {y : N} (hy : y ∈ P.side) : ‖P.bandTurn ψ Φ η H y‖ = 1 := by
  rw [bandTurn, norm_mul, hC.norm_eq_one y hy, Circle.norm_coe, one_mul]

/-- In the collar the turned map is a turn of the foot. -/
theorem bandTurn_eq {y : N} (hy : y ∈ P.side) (h : P.height y ≤ η) :
    P.bandTurn ψ Φ η H y = weightTurn φ H (turnProfile η (P.height y)) (Φ (-P.height y) y) := by
  rw [bandTurn, (hC.collar y hy h).2, weightTurn]

/-- From half the depth on nothing changes. -/
theorem bandTurn_of_le {y : N} (h : η / 2 ≤ P.height y) : P.bandTurn ψ Φ η H y = ψ y := by
  rw [bandTurn, turnProfile_of_le hC.pos h]
  simp

/-- Near a point of the collar the feet are in the edge. -/
theorem eventually_foot_collar {y : N} (hy : y ∈ P.side) (h : P.height y < η) :
    ∀ᶠ z in 𝓝 y, Φ (-P.height z) z ∈ P.edge ∧ ψ z = φ (Φ (-P.height z) z) := by
  rcases (show 0 ≤ P.height y from hy).eq_or_lt with h0 | h0
  · exact hC.eventually_foot y h0.symm
  filter_upwards [(isOpen_Ioo.preimage P.continuous_height).mem_nhds
    (show P.height y ∈ Ioo 0 η from ⟨h0, h⟩)] with z hz
  exact hC.collar z hz.1.le hz.2.le

/-- The turned map is regular from half the depth on. -/
theorem regular_of_le (hφ : P.IsSheet φ) (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) {y : N}
    (hy : y ∈ P.side) (h : η / 2 ≤ P.height y) (h1 : φ y = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (P.bandTurn ψ Φ η H z).im) y ≠ 0 := by
  have hh := P.isCompactSide.contMDiff
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => 2 * π * H (Φ (-P.height z) z) :=
    contMDiff_const.mul (hH.comp (hC.contMDiff_flow.comp (hh.neg.prodMk contMDiff_id)))
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => turnProfile η (P.height z) :=
    (smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _)).contMDiff.comp hh
  have hθ := hl.mul hg
  set θ : N → ℝ := fun z => turnProfile η (P.height z) * (2 * π * H (Φ (-P.height z) z))
  have hdl : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => turnProfile η (P.height z)) y = 0 := by
    obtain ⟨k, hk, -, hk0⟩ := exists_hasDerivAt_turnProfile hC.pos (P.height y)
    rw [hk0 h] at hk
    have := hk.hasFDerivAt.hasMFDerivAt.comp y
      ((hh y).mdifferentiableAt (by simp)).hasMFDerivAt
    refine this.mfderiv.trans ?_
    rw [show ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) = 0 by ext; simp]
    exact ContinuousLinearMap.zero_comp _
  have hdθ : ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ y v) = 0 := fun v => by
    have hm := ((hl y).mdifferentiableAt (by simp)).hasMFDerivAt.mul
      ((hg y).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [hdl, turnProfile_of_le hC.pos h] at hm
    rw [show θ = (fun z => turnProfile η (P.height z)) * fun z => 2 * π * H (Φ (-P.height z) z)
      from rfl, hm.mfderiv]
    erw [zero_smul]
    exact (by rw [smul_zero, add_zero]; rfl : ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      (2 * π * H (Φ (-P.height y) y)) • (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) v = 0)
  have hfun : (fun z => (P.bandTurn ψ Φ η H z).im) =
      fun z => (ψ z * (Circle.exp (θ z) : ℂ)).im := funext fun z => by
    simp only [bandTurn, θ]
    ring_nf
  have hψ1 : ψ y = 1 := (hC.eq_one_iff y hy).2 h1
  intro hzero
  refine hφ.regular y hy h1 (ContinuousLinearMap.ext fun v => ?_)
  have hv := mfderiv_im_mul_exp (θ := θ) hC.contMDiff hθ (by rw [hψ1, norm_one])
    (x := y) (by simp [θ, hψ1, turnProfile_of_le hC.pos h]) v
  rw [← hfun, hzero] at hv
  have himd := (Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp y
    ((hC.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [EventuallyEq.mfderiv_eq (show (fun z => (φ z).im) =ᶠ[𝓝 y] (Complex.imCLM ∘ ψ) from
    (hC.eventually_im y hy h1).mono fun z hz => hz.symm), himd]
  have hv' : (0 : ℝ) = _ := hv
  rw [hψ1, hdθ v] at hv'
  simp at hv'
  exact hv'.symm

/-- The class is kept. -/
theorem exists_class_bandTurn (hH : Continuous H) : ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
    ∀ y ∈ P.side, Complex.exp (θ y * Complex.I) * φ y = P.bandTurn ψ Φ η H y := by
  obtain ⟨α, hα, hαe⟩ := hC.exists_lift
  have hθ : Continuous fun y => 2 * π * (turnProfile η (P.height y) * H (Φ (-P.height y) y)) :=
    continuous_const.mul ((smoothTransition.continuous.comp
      ((continuous_const.sub P.continuous_height).div_const _)).mul
        (hH.comp (hC.contMDiff_flow.continuous.comp
          (P.continuous_height.neg.prodMk continuous_id))))
  refine ⟨_, hα.add hθ.continuousOn, fun y hy => ?_⟩
  rw [bandTurn, ← hαe y hy, Circle.coe_exp, Pi.add_apply, Complex.ofReal_add, add_mul,
    Complex.exp_add]
  ring

/-- On the edge the turned map is the whole turn. -/
theorem bandTurn_edge {x : N} (hx : x ∈ P.edge) :
    P.bandTurn ψ Φ η H x = weightTurn φ H 1 x := by
  have h0 : P.height x = 0 := hx
  rw [hC.bandTurn_eq (edge_subset_side hx) (by linarith [hC.pos]), h0, neg_zero, hC.map_zero,
    turnProfile_zero hC.pos]

end IsCollarTurn

namespace IsTurnWeight

variable {P : Piece N} {φ ψ : N → ℂ} {c : Circle × ℝ → N} {d w : ℝ}
  {H : N → ℝ} {Φ : ℝ → N → N}
  (hW : P.IsTurnWeight φ c d w H) (hC : P.IsCollarTurn φ ψ Φ η) (hφ : P.IsSheet φ)
include hW hC hφ

omit hφ in
/-- Where the foot is off the strip the sheet stays. -/
theorem bandTurn_eq_one_iff_of_notMem {y : N} (hy : y ∈ P.side) (h : P.height y ≤ η)
    (hs : Φ (-P.height y) y ∉ c '' (univ ×ˢ Icc 0 1)) :
    P.bandTurn ψ Φ η H y = 1 ↔ φ y = 1 := by
  obtain ⟨hE, hψ⟩ := hC.collar y hy h
  rw [← hC.eq_one_iff y hy, hψ, hC.bandTurn_eq hy h]
  refine ⟨fun h1 => hW.apply_outside _ hE hs _ (turnProfile_mem_Icc _ _) h1, fun h1 => ?_⟩
  rw [weightTurn, h1, (hW.eventually_zero _ ⟨hE, h1⟩ hs).self_of_nhdsWithin hE]
  simp

omit hφ in
/-- The rim after the turn: the circle of the strip moves to the level. -/
theorem rim_bandTurn : P.rim (P.bandTurn ψ Φ η H) =
    P.rim φ \ c '' (univ ×ˢ Icc 0 1) ∪ {x ∈ c '' (univ ×ˢ Icc 0 1) | P.sign x = d} ∩ P.edge := by
  ext x
  by_cases hxE : x ∈ P.edge
  swap
  · exact iff_of_false (fun h => hxE h.1) fun h => h.elim (fun h => hxE h.1.1) fun h => hxE h.2
  by_cases hs : x ∈ c '' (univ ×ˢ Icc 0 1)
  · refine ⟨fun h => Or.inr ⟨⟨hs, (hW.top_iff x hs).1 ?_⟩, hxE⟩, ?_⟩
    · rw [← hC.bandTurn_edge hxE]
      exact h.2
    · rintro (h | h)
      · exact absurd hs h.2
      · exact ⟨hxE, (hC.bandTurn_edge hxE).trans ((hW.top_iff x hs).2 h.1.2)⟩
  have key := hW.bandTurn_eq_one_iff_of_notMem hC (edge_subset_side hxE)
    (by rw [show P.height x = 0 from hxE]; exact hC.pos.le)
    (by rwa [show P.height x = 0 from hxE, neg_zero, hC.map_zero])
  exact ⟨fun h => Or.inl ⟨⟨hxE, key.1 h.2⟩, hs⟩,
    fun h => ⟨hxE, key.2 (h.elim (fun h => h.1.2) fun h => absurd h.1.1 hs)⟩⟩

omit hφ in
/-- Where the foot is off the strip the imaginary part is that of the sheet map. -/
theorem eventually_im_bandTurn {y : N} (hy : y ∈ P.side) (h : P.height y < η)
    (hs : Φ (-P.height y) y ∉ c '' (univ ×ˢ Icc 0 1)) (h1 : φ y = 1) :
    ∀ᶠ z in 𝓝 y, (P.bandTurn ψ Φ η H z).im = (φ z).im := by
  obtain ⟨hE, hψ⟩ := hC.collar y hy h.le
  have hz := hW.eventually_zero _ ⟨hE, hψ.symm.trans ((hC.eq_one_iff y hy).2 h1)⟩ hs
  have hr : Continuous fun z => Φ (-P.height z) z :=
    hC.contMDiff_flow.continuous.comp (P.continuous_height.neg.prodMk continuous_id)
  filter_upwards [hC.eventually_foot_collar hy h, hC.eventually_im y hy h1,
    (hr.tendsto y).eventually (eventually_nhdsWithin_iff.1 hz)] with z hz1 hz2 hz3
  rw [← hz2, bandTurn, hz3 hz1.1]
  simp

/-- In the strip inside the collar the turn moves along the lines. -/
theorem regular_of_mem {y : N} (hy : y ∈ P.side) (h : P.height y ∈ Ioo 0 (η / 2))
    (hs : Φ (-P.height y) y ∈ c '' (univ ×ˢ Icc 0 1)) (h1 : P.bandTurn ψ Φ η H y = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (P.bandTurn ψ Φ η H z).im) y ≠ 0 := by
  have hlt : P.height y < η := by linarith [h.2, hC.pos]
  obtain ⟨hE, -⟩ := hC.collar y hy hlt.le
  set x := Φ (-P.height y) y with hx
  have hyx : Φ (P.height y) x = y := by rw [hx, ← hC.map_add, add_neg_cancel, hC.map_zero]
  rw [hC.bandTurn_eq hy hlt.le] at h1
  obtain ⟨-, hHx⟩ := hW.le_sign x hs _ (turnProfile_mem_Icc _ _) h1
  set G : N → ℝ := fun z => (P.bandTurn ψ Φ η H z).im
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G :=
    Complex.imCLM.contMDiff.comp (hC.contMDiff_bandTurn hW.contMDiff)
  obtain ⟨k, hk, hkneg, -⟩ := exists_hasDerivAt_turnProfile hC.pos (P.height y)
  -- along the line through the point
  have hline : HasDerivAt (fun t => G (Φ t x))
      (2 * π * (k * H x)) (P.height y) := by
    set a := Complex.arg (φ x)
    have hn : ‖φ x‖ = 1 := hφ.norm_eq_one x (le_of_eq hE.symm)
    have ha : (Circle.exp a : ℂ) = φ x := by
      rw [Circle.coe_exp]
      simpa [hn] using Complex.norm_mul_exp_arg_mul_I (φ x)
    have hev : ∀ᶠ t in 𝓝 (P.height y),
        G (Φ t x) = Real.sin (a + 2 * π * (turnProfile η t * H x)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show P.height y ∈ Ioo 0 η from ⟨h.1, hlt⟩)] with t ht
      have hht := hC.line x hE t ⟨ht.1.le, ht.2.le⟩
      show (P.bandTurn ψ Φ η H _).im = _
      rw [hC.bandTurn_eq (show 0 ≤ P.height _ from hht.symm ▸ ht.1.le) (hht.trans_le ht.2.le),
        hht, ← hC.map_add, neg_add_cancel, hC.map_zero, weightTurn, ← ha, ← Circle.coe_mul,
        ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    refine ((((hk.mul_const (H x)).const_mul (2 * π)).const_add a).sin).congr_deriv ?_
    have hcos : Real.cos (a + 2 * π * (turnProfile η (P.height y) * H x)) = 1 := by
      have := congrArg Complex.re h1
      rwa [weightTurn, ← ha, ← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.one_re] at this
    rw [hcos, one_mul]
  intro hzero
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => Φ t x) (P.height y) :=
    ((hC.contMDiff_flow.comp (contMDiff_id.prodMk contMDiff_const)) _).mdifferentiableAt (by simp)
  have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (Φ (P.height y) x) = 0 := hyx.symm ▸ hzero
  have hcomp := ((hG _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (P.height y) hγ.hasMFDerivAt
  rw [hd, ContinuousLinearMap.zero_comp] at hcomp
  have hf0 : HasFDerivAt (fun t => G (Φ t x)) (0 : ℝ →L[ℝ] ℝ) (P.height y) := hcomp.hasFDerivAt
  have hc0 : HasDerivAt (fun t => G (Φ t x)) 0 (P.height y) := hf0.hasDerivAt
  exact mul_ne_zero (by positivity) (mul_ne_zero (hkneg h).ne hHx.ne')
    (hline.unique hc0)

omit hφ in
/-- At the level the turn is a function of the height and the suture function. -/
theorem surjective_level (hd : d < η) {x : N} (hx : x ∈ P.edge)
    (hs : x ∈ c '' (univ ×ˢ Icc 0 1)) (hxd : P.sign x = d) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun z => (P.height z, (P.bandTurn ψ Φ η H z).im)) x) := by
  have h0 : P.height x = 0 := hx
  set g : ℝ × ℝ → ℝ := fun p =>
    -Real.sin (2 * π * (turnProfile η p.1 * smoothTransition (p.2 / (2 * d))))
  have hgc : ContDiff ℝ ∞ g :=
    (Real.contDiff_sin.comp (contDiff_const.mul (((smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _)).comp contDiff_fst).mul
        (smoothTransition.contDiff.comp (contDiff_snd.div_const (2 * d)))))).neg
  have hsnd : HasDerivAt (fun v => g (0, v)) (2 * π / d) d := by
    have hhalf : d / (2 * d) = 1 / 2 := by field_simp [hW.pos.ne']
    have h1 : HasDerivAt smoothTransition 2 (d / (2 * d)) :=
      hhalf ▸ smoothTransition_hasDerivAt_half
    have h2 := ((h1.comp d ((hasDerivAt_id' d).div_const (2 * d))).const_mul (2 * π)).sin.neg
    simp only [g, turnProfile_zero hC.pos, one_mul]
    refine h2.congr_deriv ?_
    rw [comp_apply, hhalf, smoothTransition_half, show 2 * π * (1 / 2) = π by ring, Real.cos_pi]
    field_simp [hW.pos.ne']
  set D : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ g (0, d)
  have hD : D (0, 1) = 2 * π / d := by
    have h2 : HasDerivAt (fun v : ℝ => g (0, v)) (D (0, 1)) d :=
      ((hgc.differentiable (by simp) (0, d)).hasFDerivAt).comp_hasDerivAt d
        ((hasDerivAt_const d (0 : ℝ)).prodMk (hasDerivAt_id' d))
    exact h2.unique hsnd
  set p : N → ℝ × ℝ := fun z => (P.height z, P.sign z)
  have hev : (fun z => (P.height z, (P.bandTurn ψ Φ η H z).im)) =ᶠ[𝓝 x]
      (fun q : ℝ × ℝ => (q.1, g q)) ∘ p := by
    have hr : Tendsto (fun z => Φ (-P.height z) z) (𝓝 x) (𝓝 x) := by
      have := (hC.contMDiff_flow.continuous.comp
        (P.continuous_height.neg.prodMk continuous_id)).tendsto x
      simpa [h0, hC.map_zero, comp_def] using this
    filter_upwards [hC.eventually_foot x hx, hC.eventually_sign x hx
      (by rwa [hxd, abs_of_pos hW.pos]),
      hr.eventually (eventually_nhdsWithin_iff.1 (hW.level x hs hxd))] with z hz hz2 hz3
    obtain ⟨h1, h2⟩ := hz3 hz.1
    simp only [comp_apply, p, g, bandTurn, hz.2, h1, h2, hz2, neg_one_mul, Complex.neg_im,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [hev.mfderiv_eq]
  have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) p x :=
    (P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign x).mdifferentiableAt (by simp)
  have hpx : p x = (0, d) := by simp [p, h0, hxd]
  have hF : HasFDerivAt (fun q : ℝ × ℝ => (q.1, g q))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod D) (p x) := by
    rw [hpx]
    exact hasFDerivAt_fst.prodMk (hgc.differentiable (by simp) (0, d)).hasFDerivAt
  have hcomp := hF.hasMFDerivAt.comp x hp.hasMFDerivAt
  rw [hcomp.mfderiv]
  intro v
  obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ, (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D u = v := by
    refine ⟨(v.1, (v.2 - v.1 * D (1, 0)) / (2 * π / d)), Prod.ext rfl ?_⟩
    show D _ = v.2
    rw [show ((v.1, (v.2 - v.1 * D (1, 0)) / (2 * π / d)) : ℝ × ℝ) =
      v.1 • ((1 : ℝ), (0 : ℝ)) + ((v.2 - v.1 * D (1, 0)) / (2 * π / d)) • ((0 : ℝ), (1 : ℝ)) by
        simp,
      map_add, map_smul, map_smul, hD, smul_eq_mul, smul_eq_mul,
      div_mul_cancel₀ _ (div_pos Real.two_pi_pos hW.pos).ne']
    ring
  obtain ⟨t, ht⟩ := P.transverse x hx (by
    rw [hxd, abs_of_pos hW.pos]
    linarith [hW.two_mul_le, hW.le_one, hW.pos]) u
  exact ⟨t, (congrArg ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod D) ht).trans hu⟩

/-- The turned map is a sheet. -/
theorem isSheet_bandTurn (hd : d < η) :
    P.IsSheet (P.bandTurn ψ Φ η H) := by
  have hm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (P.bandTurn ψ Φ η H) := hC.contMDiff_bandTurn hW.contMDiff
  have hpair : ∀ x, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun z => (P.height z, (P.bandTurn ψ Φ η H z).im)) x) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (P.bandTurn ψ Φ η H z).im) x ≠ 0 := fun x hx h => by
    obtain ⟨v, hv⟩ := hx (0, 1)
    have h' := (mfderiv_pair_apply ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
      (((Complex.imCLM.contMDiff.comp hm) x).mdifferentiableAt (by simp)) v).symm.trans hv
    exact (one_ne_zero : (1 : ℝ) ≠ 0) ((congrArg Prod.snd h').symm.trans (DFunLike.congr_fun h v))
  have hedge : ∀ x, P.height x = 0 → P.bandTurn ψ Φ η H x = 1 →
      (φ x = 1 ∧ ∀ᶠ z in 𝓝 x, (P.bandTurn ψ Φ η H z).im = (φ z).im) ∨
      (P.sign x ≠ 0 ∧ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun z => (P.height z, (P.bandTurn ψ Φ η H z).im)) x)) := fun x hx h1 => by
    rcases (hW.rim_bandTurn hC).le ⟨hx, h1⟩ with ⟨hr, hs⟩ | ⟨⟨hs, hxd⟩, -⟩
    · refine Or.inl ⟨hr.2, hW.eventually_im_bandTurn hC (edge_subset_side hx)
        (hx.trans_lt hC.pos) (by rwa [hx, neg_zero, hC.map_zero]) hr.2⟩
    · exact Or.inr ⟨hxd ▸ hW.pos.ne', hW.surjective_level hC hd hx hs hxd⟩
  refine ⟨hm, fun y hy => hC.norm_bandTurn hy, fun y hy h1 => ?_, fun x hx h1 => ?_,
    fun x hx h0 h1 => ?_, fun x hx h1 => ?_⟩
  · rcases le_or_gt (η / 2) (P.height y) with h | h
    · exact hC.regular_of_le hφ hW.contMDiff hy h ((hC.eq_one_iff y hy).1
        ((hC.bandTurn_of_le h).symm.trans h1))
    have hlt : P.height y < η := by linarith [hC.pos]
    by_cases hs : Φ (-P.height y) y ∈ c '' (univ ×ˢ Icc 0 1)
    · rcases (show 0 ≤ P.height y from hy).eq_or_lt with h0 | h0
      · rcases hedge y h0.symm h1 with ⟨h2, h3⟩ | h2
        · rw [EventuallyEq.mfderiv_eq h3]
          exact hφ.regular y hy h2
        · exact hpair y h2.2
      · exact hW.regular_of_mem hC hφ hy ⟨h0, h⟩ hs h1
    · have h2 := (hW.bandTurn_eq_one_iff_of_notMem hC hy hlt.le hs).1 h1
      rw [EventuallyEq.mfderiv_eq (hW.eventually_im_bandTurn hC hy hlt hs h2)]
      exact hφ.regular y hy h2
  · rcases hedge x hx h1 with ⟨h2, h3⟩ | h2
    · rw [((EventuallyEq.refl _ P.height).prodMk h3).mfderiv_eq]
      exact hφ.transverse x hx h2
    · exact h2.2
  · rcases hedge x hx h1 with ⟨h2, h3⟩ | h2
    · rw [((EventuallyEq.refl _ P.height).prodMk
        ((EventuallyEq.refl _ P.sign).prodMk h3)).mfderiv_eq]
      exact hφ.transverse_sutures x hx h0 h2
    · exact absurd h0 h2.1
  · have hx' := P.filled_subset hx
    have hmem : x ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ w} x :=
      mem_connectedComponentIn ⟨hx'.1, by
        rw [show P.sign x = 0 from hx'.2, abs_zero]; linarith [hW.two_mul_le, hW.pos]⟩
    rw [hC.bandTurn_edge hx'.1, weightTurn] at h1
    rcases hW.band x hx with h | h <;> obtain ⟨h2, h3⟩ := h x hmem <;>
      simp [h2, h3, show P.sign x = 0 from hx'.2] at h1 <;> norm_num at h1

/-- The sheet is homeomorphic to the one before. -/
theorem nonempty_homeomorph_bandTurn [T2Space N] (hS : P.IsRimStrip φ c)
    (hrest : IsClosed (P.rim φ \ c '' (univ ×ˢ Icc 0 1))) {q : N → N}
    (hq : ContinuousOn q (c '' (univ ×ˢ Icc 0 1))) (hqi : InjOn q (c '' (univ ×ˢ Icc 0 1)))
    (hqim : q '' (c '' (univ ×ˢ Icc 0 1)) = {x ∈ c '' (univ ×ˢ Icc 0 1) | d ≤ P.sign x})
    (hq0 : ∀ θ, q (c (θ, 0)) = c (θ, 0)) :
    Nonempty (P.sheet φ ≃ₜ P.sheet (P.bandTurn ψ Φ η H)) := by
  classical
  set S := c '' (univ ×ˢ Icc (0 : ℝ) 1)
  set φ' := P.bandTurn ψ Φ η H
  set r : N → N := fun y => Φ (-P.height y) y
  have hr : Continuous r :=
    hC.contMDiff_flow.continuous.comp (P.continuous_height.neg.prodMk continuous_id)
  have hη := hC.pos
  set K' := {y | 0 ≤ P.height y ∧ P.height y ≤ η / 2 ∧ r y ∈ S ∧ φ' y = 1}
  set C₀ := {y | 0 ≤ P.height y ∧ P.height y ≤ η / 2 ∧ r y ∈ S ∧ φ y = 1}
  set A := {y ∈ P.sheet φ | η / 2 ≤ P.height y ∨
    (P.height y ≤ η / 2 ∧ r y ∈ P.rim φ \ S)}
  have hside : IsCompact P.side := P.isCompactSide.isCompact
  have hKc : IsCompact K' := hside.of_isClosed_subset
    ((isClosed_le continuous_const P.continuous_height).inter
      ((isClosed_le P.continuous_height continuous_const).inter
        ((hS.isCompact.isClosed.preimage hr).inter
          (isClosed_eq (hC.contMDiff_bandTurn hW.contMDiff).continuous continuous_const))))
    fun y hy => hy.1
  have hCc : IsClosed C₀ := (isClosed_le continuous_const P.continuous_height).inter
      ((isClosed_le P.continuous_height continuous_const).inter
        ((hS.isCompact.isClosed.preimage hr).inter
          (isClosed_eq hφ.contMDiff.continuous continuous_const)))
  have hsheet : IsClosed (P.sheet φ) := (isClosed_le continuous_const P.continuous_height).inter
    (isClosed_eq hφ.contMDiff.continuous continuous_const)
  have hAc : IsClosed A := hsheet.inter ((isClosed_le continuous_const P.continuous_height).union
    ((isClosed_le P.continuous_height continuous_const).inter (hrest.preimage hr)))
  have hfoot : ∀ y, 0 ≤ P.height y → P.height y ≤ η / 2 → φ y = 1 → r y ∈ P.rim φ :=
    fun y h1 h2 h3 =>
    let ⟨hE, hψ⟩ := hC.collar y h1 (by linarith)
    ⟨hE, hψ.symm.trans ((hC.eq_one_iff y h1).2 h3)⟩
  have hsplit : P.sheet φ = A ∪ C₀ := Set.ext fun y => ⟨fun hy => by
    rcases le_or_gt (η / 2) (P.height y) with h | h
    · exact Or.inl ⟨hy, Or.inl h⟩
    by_cases hs : r y ∈ S
    · exact Or.inr ⟨hy.1, h.le, hs, hy.2⟩
    · exact Or.inl ⟨hy, Or.inr ⟨h.le, hfoot y hy.1 h.le hy.2, hs⟩⟩,
    fun h => h.elim (fun h => h.1) fun h => ⟨h.1, h.2.2.2⟩⟩
  have hA' : ∀ y ∈ A, φ' y = 1 := fun y hy => by
    rcases hy.2 with h | ⟨h, -, hs⟩
    · exact (hC.bandTurn_of_le h).trans ((hC.eq_one_iff y hy.1.1).2 hy.1.2)
    · exact (hW.bandTurn_eq_one_iff_of_notMem hC hy.1.1 (by linarith) hs).2 hy.1.2
  have hsplit' : P.sheet φ' = A ∪ K' := Set.ext fun y => ⟨fun hy => by
    rcases le_or_gt (η / 2) (P.height y) with h | h
    · exact Or.inl ⟨⟨hy.1, (hC.eq_one_iff y hy.1).1 ((hC.bandTurn_of_le h).symm.trans hy.2)⟩,
        Or.inl h⟩
    by_cases hs : r y ∈ S
    · exact Or.inr ⟨hy.1, h.le, hs, hy.2⟩
    · have h1 := (hW.bandTurn_eq_one_iff_of_notMem hC hy.1 (by linarith) hs).1 hy.2
      exact Or.inl ⟨⟨hy.1, h1⟩, Or.inr ⟨h.le, hfoot y hy.1 h.le h1, hs⟩⟩,
    fun h => h.elim (fun h => ⟨h.1.1, hA' y h⟩) fun h => ⟨h.1, h.2.2.2⟩⟩
  -- a point of the strip as a parameter
  set X := ↥((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1)
  have : CompactSpace X := isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  have hcX : Continuous fun p : X => c p.1 := hS.continuousOn.domRestrict
  let a : X → N := fun p => Φ ((1 - p.1.2) * (η / 2)) (c (p.1.1, 0))
  have hmem0 : ∀ p : X, c (p.1.1, 0) ∈ S := fun p =>
    mem_image_of_mem c ⟨trivial, le_rfl, zero_le_one⟩
  have hE0 : ∀ p : X, c (p.1.1, 0) ∈ P.edge := fun p => hS.mapsTo ⟨trivial, le_rfl, zero_le_one⟩
  have hat : ∀ p : X, (1 - p.1.2) * (η / 2) ∈ Icc 0 (η / 2) := fun p =>
    ⟨mul_nonneg (by linarith [p.2.2.2]) (by linarith),
      mul_le_of_le_one_left (by linarith) (by linarith [p.2.2.1])⟩
  have hah : ∀ p : X, P.height (a p) = (1 - p.1.2) * (η / 2) := fun p =>
    hC.line _ (hE0 p) _ ⟨(hat p).1, (hat p).2.trans (by linarith)⟩
  have har : ∀ p : X, r (a p) = c (p.1.1, 0) := fun p => by
    show Φ (-P.height (a p)) (a p) = _
    rw [hah p, show a p = Φ ((1 - p.1.2) * (η / 2)) (c (p.1.1, 0)) from rfl, ← hC.map_add,
      neg_add_cancel, hC.map_zero]
  have haC : ∀ p : X, a p ∈ C₀ := fun p => by
    have hy : a p ∈ P.side := show 0 ≤ P.height (a p) from (hah p).symm ▸ (hat p).1
    refine ⟨hy, (hah p).trans_le (hat p).2, (har p).symm ▸ hmem0 p, (hC.eq_one_iff _ hy).1 ?_⟩
    rw [(hC.collar _ hy (by rw [hah p]; linarith [(hat p).2])).2]
    exact (congrArg φ (har p)).trans (hS.apply_zero _)
  have hai : Injective a := fun p p' h => by
    have h1 := congrArg P.height h
    rw [hah, hah] at h1
    have h2 := congrArg r h
    rw [har, har] at h2
    have h3 : ((p.1.1, 0) : Circle × ℝ) = (p'.1.1, 0) :=
      hS.injOn ⟨trivial, le_rfl, zero_le_one⟩ ⟨trivial, le_rfl, zero_le_one⟩ h2
    exact Subtype.ext (Prod.ext (Prod.ext_iff.1 h3).1
      (by linarith [mul_right_cancel₀ (show η / 2 ≠ 0 by linarith) h1]))
  have hac : Continuous a := hC.contMDiff_flow.continuous.comp
    (((continuous_const.sub (continuous_snd.comp continuous_subtype_val)).mul
      continuous_const).prodMk (hS.continuousOn.comp_continuous
        ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)
        fun p => ⟨trivial, le_rfl, zero_le_one⟩))
  have hasurj : ∀ y ∈ C₀, ∃ p, a p = y := fun y ⟨h1, h2, h3, h4⟩ => by
    obtain ⟨θ, hθ⟩ : ∃ θ, r y = c (θ, 0) := by
      have hry := (hfoot y h1 h2 h4).2
      rcases IsRimStrip.mem_cases h3 with ⟨⟨θ, s⟩, ⟨-, hs⟩, he⟩ | h | ⟨θ, he⟩
      · exact absurd (he ▸ hry) (hS.ne_one θ s hs)
      · exact h
      · exact absurd (he ▸ hry) (hφ.ne_one_of_filled _ (hS.apply_one θ))
    refine ⟨⟨(θ, 1 - P.height y / (η / 2)), trivial, ?_, ?_⟩, ?_⟩
    · linarith [(div_le_one (by linarith : (0 : ℝ) < η / 2)).2 h2]
    · linarith [div_nonneg h1 (by linarith : (0 : ℝ) ≤ η / 2)]
    · show Φ ((1 - (1 - P.height y / (η / 2))) * (η / 2)) (c (θ, 0)) = y
      rw [sub_sub_cancel, div_mul_cancel₀ _ (by linarith : η / 2 ≠ 0), ← hθ,
        show r y = Φ (-P.height y) y from rfl, ← hC.map_add, add_neg_cancel, hC.map_zero]
  have hKi : InjOn r K' := fun y ⟨h1, h2, h3, h4⟩ z ⟨g1, g2, g3, g4⟩ h => by
    rw [show φ' y = _ from hC.bandTurn_eq h1 (by linarith)] at h4
    rw [show φ' z = _ from hC.bandTurn_eq g1 (by linarith)] at g4
    change weightTurn φ H _ (r y) = 1 at h4
    change weightTurn φ H _ (r z) = 1 at g4
    rw [← h] at g4
    have hh := (strictAntiOn_turnProfile hη).injOn ⟨h1, h2⟩ ⟨g1, g2⟩
      (hW.turn_inj _ h3 _ (turnProfile_mem_Icc _ _) _ (turnProfile_mem_Icc _ _) h4 g4)
    have := congrArg (Φ (P.height y)) h
    simp only [r, ← hC.map_add, add_neg_cancel, hC.map_zero] at this
    rwa [hh, add_neg_cancel, hC.map_zero] at this
  have hKS : r '' K' = {x ∈ S | d ≤ P.sign x} := Subset.antisymm (by
      rintro _ ⟨y, ⟨h1, h2, h3, h4⟩, rfl⟩
      rw [show φ' y = _ from hC.bandTurn_eq h1 (by linarith)] at h4
      exact ⟨h3, (hW.le_sign _ h3 _ (turnProfile_mem_Icc _ _) h4).1⟩) fun x ⟨hxs, hxd⟩ => by
    obtain ⟨l, hl, hl1⟩ := hW.exists_turn x hxs hxd
    obtain ⟨t, ht, rfl⟩ := exists_turnProfile_eq hη hl
    have hh := hC.line x (hS.mapsTo.image_subset hxs) t ⟨ht.1, ht.2.trans (by linarith)⟩
    have hrt : r (Φ t x) = x := by
      simp only [r, hh, ← hC.map_add, neg_add_cancel, hC.map_zero]
    refine ⟨Φ t x, ⟨hh.symm ▸ ht.1, hh.trans_le ht.2, hrt.symm ▸ hxs, ?_⟩, hrt⟩
    show P.bandTurn ψ Φ η H _ = 1
    rw [hC.bandTurn_eq (show 0 ≤ P.height _ from hh.symm ▸ ht.1) (by linarith [ht.2]), hh]
    rwa [← hC.map_add, neg_add_cancel, hC.map_zero]
  -- the new strip with the same parameter
  have hb' : ∀ p : X, ∃ y ∈ K', r y = q (c p.1) := fun p =>
    hKS.ge (hqim.le (mem_image_of_mem q (mem_image_of_mem c p.2)))
  choose b hbK hbr using hb'
  have hbc : Continuous b := by
    have : CompactSpace ↥K' := isCompact_iff_compactSpace.1 hKc
    have hemb : IsClosedEmbedding fun y : ↥K' => r y :=
      (hr.comp continuous_subtype_val).isClosedEmbedding fun y z h =>
        Subtype.ext (hKi y.2 z.2 h)
    have : Continuous fun p => (⟨b p, hbK p⟩ : ↥K') := hemb.isEmbedding.continuous_iff.2 (by
      rw [show ((fun y : ↥K' => r y) ∘ fun p => (⟨b p, hbK p⟩ : ↥K')) = fun p => q (c p.1) from
        funext hbr]
      exact hq.comp_continuous hcX fun p => mem_image_of_mem c p.2)
    exact continuous_subtype_val.comp this
  have hbi : Injective b := fun p p' h => Subtype.ext (hS.injOn p.2 p'.2
    (hqi (mem_image_of_mem c p.2) (mem_image_of_mem c p'.2) (by rw [← hbr, ← hbr, h])))
  have hbsurj : ∀ y ∈ K', ∃ p, b p = y := fun y hy => by
    obtain ⟨_, ⟨p, hp, rfl⟩, hqp⟩ := hqim.ge (hKS.le (mem_image_of_mem r hy))
    exact ⟨⟨p, hp⟩, hKi (hbK _) hy ((hbr _).trans hqp)⟩
  have hmeet : ∀ p : X, a p ∈ A → b p = a p := fun p hp => by
    have h1 := haC p
    have hh : P.height (a p) = η / 2 := by
      rcases hp.2 with h | ⟨-, -, h⟩
      · exact le_antisymm h1.2.1 h
      · exact absurd h1.2.2.1 h
    have hp0 : p.1.2 = 0 := by
      rw [hah p] at hh
      linarith [mul_right_cancel₀ (show η / 2 ≠ 0 by linarith) (hh.trans (one_mul _).symm)]
    refine hKi (hbK p) ⟨h1.1, h1.2.1, h1.2.2.1, hA' _ hp⟩ ?_
    rw [hbr, har, show (p.1 : Circle × ℝ) = (p.1.1, 0) from Prod.ext rfl hp0]
    exact hq0 _
  have hback : ∀ p : X, b p ∈ A → a p = b p := fun p hp => by
    have h1 := hbK p
    have hmemC : b p ∈ C₀ := ⟨h1.1, h1.2.1, h1.2.2.1, hp.1.2⟩
    obtain ⟨p', hp'⟩ := hasurj _ hmemC
    have := hmeet p' (hp'.symm ▸ hp)
    rw [hp'] at this
    rwa [hbi this] at hp'
  -- the map of the sheets
  let G : N → N := fun y => if h : ∃ p, a p = y then b h.choose else y
  have hGa : ∀ p, G (a p) = b p := fun p => by
    have h : ∃ p', a p' = a p := ⟨p, rfl⟩
    simp only [G, dif_pos h, hai h.choose_spec]
  have hGA : ∀ y ∈ A, G y = y := fun y hy => by
    by_cases h : ∃ p, a p = y
    · obtain ⟨p, rfl⟩ := h
      rw [hGa]
      exact hmeet p hy
    · exact dif_neg h
  have hmaps : MapsTo G (P.sheet φ) (P.sheet φ') := fun y hy => by
    rcases hsplit.le hy with h | h
    · exact hsplit'.ge (Or.inl ((hGA y h).symm ▸ h))
    · obtain ⟨p, rfl⟩ := hasurj y h
      exact hsplit'.ge (Or.inr ((hGa p).symm ▸ hbK p))
  have hGc : ContinuousOn G (P.sheet φ) := by
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed (continuousOn_id.congr hGA) ?_ hAc hCc
    have hemb : IsClosedEmbedding a := hac.isClosedEmbedding hai
    have hran : range a = C₀ := Subset.antisymm (range_subset_iff.2 haC) fun y hy => hasurj y hy
    rw [← hran, continuousOn_iff_continuous_domRestrict]
    refine (hbc.comp hemb.isEmbedding.toHomeomorph.symm.continuous).congr fun y => ?_
    obtain ⟨_, p, rfl⟩ := y
    simp only [comp_apply, Set.domRestrict_apply, hGa]
    exact congrArg b (hemb.isEmbedding.toHomeomorph.symm_apply_apply p)
  have hGi : InjOn G (P.sheet φ) := by
    rw [hsplit]
    rintro y hy z hz he
    rcases hy with hy | hy <;> rcases hz with hz | hz
    · rwa [hGA y hy, hGA z hz] at he
    · obtain ⟨p, rfl⟩ := hasurj z hz
      rw [hGA y hy, hGa] at he
      rw [he]
      exact (hback p (he ▸ hy)).symm
    · obtain ⟨p, rfl⟩ := hasurj y hy
      rw [hGA z hz, hGa] at he
      rw [← he]
      exact hback p (he.symm ▸ hz)
    · obtain ⟨p, rfl⟩ := hasurj y hy
      obtain ⟨p', rfl⟩ := hasurj z hz
      rw [hGa, hGa] at he
      rw [hbi he]
  have hGs : SurjOn G (P.sheet φ) (P.sheet φ') := fun z hz => by
    rcases hsplit'.le hz with h | h
    · exact ⟨z, h.1, hGA z h⟩
    · obtain ⟨p, rfl⟩ := hbsurj z h
      exact ⟨a p, hsplit.ge (Or.inr (haC p)), hGa p⟩
  have : CompactSpace ↥(P.sheet φ) :=
    isCompact_iff_compactSpace.1 (hside.of_isClosed_subset hsheet fun y hy => hy.1)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (hmaps.restrict G _ _)
    ⟨fun u v h =>
      Subtype.ext (hGi u.2 v.2 (congrArg Subtype.val h)),
      fun v => let ⟨y, hy, he⟩ := hGs v.2; ⟨⟨y, hy⟩, Subtype.ext he⟩⟩)
    (hGc.mapsToRestrict hmaps)⟩

end IsTurnWeight

end Canon.Sutured.Piece

end
