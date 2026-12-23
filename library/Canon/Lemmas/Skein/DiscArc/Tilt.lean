/-
Tilting a vertical band over an arc of the plane into a horizontal one.
-/
import Canon.Lemmas.Skein.DiscArc.Zone
import Canon.Lemmas.Knot.SumConcordance.Tube
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Tilting a vertical band into a horizontal one

The vertical band over an arc `γ` of the plane, with the slope `σ`, is turned into the ruled
band whose rulings are horizontal, in the directions of a field `N`, between the parameters
`2 δ` and `1 - 2 δ`: the tilt `θ · tiltCut δ` grows with `θ` from `0` to `tiltCut δ`.  Near the
ends the rulings stay orthogonal to a direction along which the arc advances.  In the middle the
bands are thin tubes about the core `t ↦ (γ t, σ t)`, which is embedded because of its slope;
they are embedded when thin enough provided that their rulings are never tangent to the core:
for no `κ ∈ [0, 1]` the vector `(κ N t, 1 - κ)` is parallel to `(γ' t, σ)`.

## Main statements

* `Skein.DiscArc.exists_pos_tilt_mid`: the middle zone, by compactness.
* `Skein.DiscArc.exists_isPlanarPath_ruled_tilt`: the tilt is a planar path when the bands are
  thin enough.
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set

noncomputable section

namespace Skein.DiscArc

/-- The map `(θ, t, r) ↦ (θ, γ t + r θ N t, σ t + r (1 - θ))`, which contains all the tilted
bands over the part of the arc where the cut-off function of the tilt is `1`. -/
def tiltMap (γ N : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ) (q : ℝ × ℝ × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (q.1, γ q.2.1 + (q.2.2 * q.1) • N q.2.1, σ * q.2.1 + q.2.2 * (1 - q.1))

variable {γ N : ℝ → EuclideanSpace ℝ (Fin 2)} {σ : ℝ}

/-- The map of the tilted bands is smooth. -/
theorem contDiff_tiltMap (hγ : ContDiff ℝ ∞ γ) (hN : ContDiff ℝ ∞ N) (σ : ℝ) :
    ContDiff ℝ ∞ (tiltMap γ N σ) := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) := contDiff_snd.comp contDiff_snd
  exact contDiff_fst.prodMk (((hγ.comp h1).add ((h2.mul contDiff_fst).smul (hN.comp h1))).prodMk
    ((contDiff_const.mul h1).add (h2.mul (contDiff_const.sub contDiff_fst))))

/-- The differential of the map of the tilted bands at a point of the core. -/
theorem fderiv_tiltMap_zero (hγ : ContDiff ℝ ∞ γ) (hN : ContDiff ℝ ∞ N) (σ θ t : ℝ)
    (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (tiltMap γ N σ) (θ, t, 0) v =
      (v.1, v.2.1 • deriv γ t + (v.2.2 * θ) • N t, σ * v.2.1 + v.2.2 * (1 - θ)) := by
  have hΦ : HasFDerivAt (tiltMap γ N σ) (fderiv ℝ (tiltMap γ N σ) (θ, t, 0)) (θ, t, 0) :=
    ((contDiff_tiltMap hγ hN σ).differentiable (by simp)).differentiableAt.hasFDerivAt
  have e1 : fderiv ℝ (tiltMap γ N σ) (θ, t, 0) (1, 0, 0) = (1, 0, 0) := by
    have h : HasDerivAt _ _ _ := HasFDerivAt.hasLineDerivAt hΦ (1, 0, 0)
    have h' : HasDerivAt (fun τ : ℝ => ((θ + τ, γ t, σ * t) :
        ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)) (1, 0, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add θ).prodMk
        ((hasDerivAt_const (0 : ℝ) (γ t)).prodMk (hasDerivAt_const (0 : ℝ) (σ * t)))
    refine h.unique (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_))
    simp [tiltMap]
  have e2 : fderiv ℝ (tiltMap γ N σ) (θ, t, 0) (0, 1, 0) = (0, deriv γ t, σ) := by
    have h : HasDerivAt _ _ _ := HasFDerivAt.hasLineDerivAt hΦ (0, 1, 0)
    have hγ' : HasDerivAt (fun τ : ℝ => γ (t + τ)) (deriv γ t) 0 := by
      have h0 : HasDerivAt γ (deriv γ t) (t + 0) := by
        rw [add_zero]
        exact (hγ.differentiable (by simp)).differentiableAt.hasDerivAt
      simpa using h0.comp_const_add t 0
    have h' : HasDerivAt (fun τ : ℝ => ((θ, γ (t + τ), σ * (t + τ)) :
        ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)) (0, deriv γ t, σ) 0 := by
      have h3 : HasDerivAt (fun τ : ℝ => σ * (t + τ)) (σ * 1) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add t).const_mul σ
      rw [mul_one] at h3
      exact (hasDerivAt_const (0 : ℝ) θ).prodMk (hγ'.prodMk h3)
    refine h.unique (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_))
    simp [tiltMap]
  have e3 : fderiv ℝ (tiltMap γ N σ) (θ, t, 0) (0, 0, 1) = (0, θ • N t, 1 - θ) := by
    have h : HasDerivAt _ _ _ := HasFDerivAt.hasLineDerivAt hΦ (0, 0, 1)
    have h' : HasDerivAt (fun τ : ℝ => ((θ, γ t + (τ * θ) • N t, σ * t + τ * (1 - θ)) :
        ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)) (0, θ • N t, 1 - θ) 0 := by
      have h2 : HasDerivAt (fun τ : ℝ => γ t + (τ * θ) • N t) ((1 * θ) • N t) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const θ).smul_const (N t)).const_add (γ t)
      have h3 : HasDerivAt (fun τ : ℝ => σ * t + τ * (1 - θ)) (1 * (1 - θ)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (1 - θ)).const_add (σ * t)
      rw [one_mul] at h2 h3
      exact (hasDerivAt_const (0 : ℝ) θ).prodMk (h2.prodMk h3)
    refine h.unique (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_))
    simp [tiltMap]
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul, e1, e2, e3]
  ext <;> simp [mul_comm, smul_smul]

/-- The differential of the map of the tilted bands is injective at a point of the core where
no ruling is tangent to the core. -/
theorem injective_fderiv_tiltMap_zero (hγ : ContDiff ℝ ∞ γ) (hN : ContDiff ℝ ∞ N) {θ t : ℝ}
    (hσ : σ ≠ 0) (hTC : (θ * σ) • N t ≠ (1 - θ) • deriv γ t) :
    Function.Injective (fderiv ℝ (tiltMap γ N σ) (θ, t, 0)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_tiltMap_zero hγ hN] at hv
  have h1 : v.1 = 0 := congrArg Prod.fst hv
  have h2 : v.2.1 • deriv γ t + (v.2.2 * θ) • N t = 0 := congrArg (fun x => x.2.1) hv
  have h3 : σ * v.2.1 + v.2.2 * (1 - θ) = 0 := congrArg (fun x => x.2.2) hv
  have h4 : v.2.2 • ((θ * σ) • N t - (1 - θ) • deriv γ t) = 0 := by
    have e : v.2.2 • ((θ * σ) • N t - (1 - θ) • deriv γ t) =
        σ • (v.2.1 • deriv γ t + (v.2.2 * θ) • N t) -
          (σ * v.2.1 + v.2.2 * (1 - θ)) • deriv γ t := by
      simp only [smul_sub, smul_add, smul_smul, add_smul]
      rw [mul_comm σ (v.2.2 * θ), mul_assoc]
      abel
    rw [e, h2, h3, smul_zero, zero_smul, sub_zero]
  have h5 : v.2.2 = 0 := (smul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 hTC)
  have h6 : v.2.1 = 0 := by
    rw [h5, zero_mul, add_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left hσ
  exact Prod.ext h1 (Prod.ext h6 h5)

/-- **The middle zone of the tilted bands.**  If no ruling of the tilted bands is tangent to
the core over the parameters of `[2 δ, 1 - 2 δ]`, then the tilted bands are injective, with
injective differential, over these parameters as soon as they are thin enough. -/
theorem exists_pos_tilt_mid {δ : ℝ} (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hσ : σ ≠ 0)
    (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hN : ContDiffOn ℝ ∞ N (Icc 0 1))
    (hTC : ∀ t ∈ Icc (2 * δ) (1 - 2 * δ), ∀ κ ∈ Icc (0 : ℝ) 1,
      (κ * σ) • N t ≠ (1 - κ) • derivWithin γ (Icc 0 1) t) :
    ∃ ρ > 0, ∀ ε ∈ Ioc 0 ρ, ∀ θ ∈ Icc (0 : ℝ) 1,
      InjOver (ruledFst γ N (fun t => θ * tiltCut δ t) ε)
        (ruledSnd (fun t => θ * tiltCut δ t) σ ε) (Icc (2 * δ) (1 - 2 * δ)) ∧
      ImmOver (ruledFst γ N (fun t => θ * tiltCut δ t) ε)
        (ruledSnd (fun t => θ * tiltCut δ t) σ ε) (Ioo (2 * δ) (1 - 2 * δ)) := by
  have hclamp : ∀ t, clampCore δ t ∈ Icc (0 : ℝ) 1 := fun t =>
    Icc_subset_Icc (by linarith) (by linarith) (clampCore_mem hδ (by linarith) t)
  have hγ' : ContDiff ℝ ∞ (γ ∘ clampCore δ) :=
    contDiffOn_univ.1 (hγ.comp (contDiff_clampCore δ).contDiffOn fun t _ => hclamp t)
  have hN' : ContDiff ℝ ∞ (N ∘ clampCore δ) :=
    contDiffOn_univ.1 (hN.comp (contDiff_clampCore δ).contDiffOn fun t _ => hclamp t)
  -- on the middle zone the clamped arc is the arc
  have hmid : ∀ t ∈ Icc (2 * δ) (1 - 2 * δ), (γ ∘ clampCore δ) t = γ t ∧
      (N ∘ clampCore δ) t = N t ∧
      deriv (γ ∘ clampCore δ) t = derivWithin γ (Icc 0 1) t := by
    intro t ht
    have hc : clampCore δ t = t := clampCore_of_mem hδ (by linarith [ht.1]) (by linarith [ht.2])
    refine ⟨by rw [Function.comp_apply, hc], by rw [Function.comp_apply, hc], ?_⟩
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    have hev : (γ ∘ clampCore δ) =ᶠ[𝓝 t] γ := by
      filter_upwards [Ioo_mem_nhds (show δ < t by linarith [ht.1])
        (show t < 1 - δ by linarith [ht.2])] with x hx
      rw [Function.comp_apply, clampCore_of_mem hδ hx.1.le hx.2.le]
    rw [hev.deriv_eq, derivWithin_of_mem_nhds hnhds]
  have hΦ : ContDiff ℝ ∞ (tiltMap (γ ∘ clampCore δ) (N ∘ clampCore δ) σ) :=
    contDiff_tiltMap hγ' hN' σ
  have hC : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (2 * δ) (1 - 2 * δ) ×ˢ ({0} : Set ℝ))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hcore : InjOn (tiltMap (γ ∘ clampCore δ) (N ∘ clampCore δ) σ)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (2 * δ) (1 - 2 * δ) ×ˢ ({0} : Set ℝ))) := by
    rintro ⟨θ, t, r⟩ ⟨_, _, hr⟩ ⟨θ', t', r'⟩ ⟨_, _, hr'⟩ h
    have hr0 : r = 0 := hr
    have hr0' : r' = 0 := hr'
    subst hr0 hr0'
    simp only [tiltMap, Prod.mk.injEq, zero_mul, add_zero] at h
    rw [h.1, mul_left_cancel₀ hσ h.2.2]
  have hder : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (2 * δ) (1 - 2 * δ) ×ˢ ({0} : Set ℝ)),
      Function.Injective (fderiv ℝ (tiltMap (γ ∘ clampCore δ) (N ∘ clampCore δ) σ) p) := by
    rintro ⟨θ, t, r⟩ ⟨hθ, ht, hr⟩
    have hr0 : r = 0 := hr
    subst hr0
    obtain ⟨-, e2, e3⟩ := hmid t ht
    refine injective_fderiv_tiltMap_zero hγ' hN' hσ ?_
    rw [e2, e3]
    exact hTC t ht θ hθ
  obtain ⟨r, hr, hinjT, himmT⟩ :=
    NormalBand.exists_pos_injOn_thickening (hΦ.of_le (by norm_cast)) hC hcore hder
  refine ⟨r / 2, by positivity, fun ε hε θ hθ => ?_⟩
  have hthick : ∀ t ∈ Icc (2 * δ) (1 - 2 * δ), ∀ s ∈ Icc (-1 : ℝ) 1,
      ((θ, t, ε * s) : ℝ × ℝ × ℝ) ∈ Metric.thickening r
        (Icc (0 : ℝ) 1 ×ˢ (Icc (2 * δ) (1 - 2 * δ) ×ˢ ({0} : Set ℝ))) := by
    intro t ht s hs
    refine Metric.mem_thickening_iff.2 ⟨(θ, t, 0), ⟨hθ, ht, rfl⟩, ?_⟩
    have h1 : |ε * s| ≤ ε := by
      rw [abs_mul, abs_of_pos hε.1]
      exact mul_le_of_le_one_right hε.1.le (abs_le.2 hs)
    have h2 : ε ≤ r / 2 := hε.2
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero]
    exact max_lt hr (max_lt hr (by linarith))
  have hΦG : ∀ q : ℝ × ℝ, q.1 ∈ Icc (2 * δ) (1 - 2 * δ) →
      tiltMap (γ ∘ clampCore δ) (N ∘ clampCore δ) σ (θ, q.1, ε * q.2) =
        (θ, ruledFst γ N (fun t => θ * tiltCut δ t) ε q,
          ruledSnd (fun t => θ * tiltCut δ t) σ ε q) := by
    intro q hq
    obtain ⟨e1, e2, -⟩ := hmid q.1 hq
    simp only [tiltMap, ruledFst, ruledSnd, e1, e2, tiltCut_of_mem hδ hq.1 hq.2, mul_one]
  constructor
  · intro p hp q hq hpI hqI h1 h2
    have e : tiltMap (γ ∘ clampCore δ) (N ∘ clampCore δ) σ (θ, p.1, ε * p.2) =
        tiltMap (γ ∘ clampCore δ) (N ∘ clampCore δ) σ (θ, q.1, ε * q.2) := by
      rw [hΦG p hpI, hΦG q hqI, h1, h2]
    have e' := hinjT (hthick p.1 hpI p.2 hp.2) (hthick q.1 hqI q.2 hq.2) e
    simp only [Prod.mk.injEq, true_and] at e'
    exact Prod.ext e'.1 (mul_left_cancel₀ hε.1.ne' e'.2)
  · intro p hp hpI v h1 h2
    have hpI' : p.1 ∈ Icc (2 * δ) (1 - 2 * δ) := Ioo_subset_Icc_self hpI
    have hβ : ContDiff ℝ ∞ (fun t => θ * tiltCut δ t) :=
      contDiff_const.mul (contDiff_tiltCut δ)
    have hG : DifferentiableWithinAt ℝ (ruledFst γ N (fun t => θ * tiltCut δ t) ε) bandRect p :=
      (contDiffOn_ruledFst hγ hN hβ ε).differentiableOn (by simp) p hp
    have hZ : DifferentiableWithinAt ℝ (ruledSnd (fun t => θ * tiltCut δ t) σ ε) bandRect p :=
      ((contDiff_ruledSnd hβ σ ε).differentiable (by simp)).differentiableAt.differentiableWithinAt
    -- the affine map of the rectangle into the domain of the map of the tilted bands
    have hι : HasFDerivAt (fun q : ℝ × ℝ => ((θ, q.1, ε * q.2) : ℝ × ℝ × ℝ))
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ε • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
      (hasFDerivAt_const θ p).prodMk (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul ε))
    have hΦp : HasFDerivAt (tiltMap (γ ∘ clampCore δ) (N ∘ clampCore δ) σ)
        (fderiv ℝ (tiltMap (γ ∘ clampCore δ) (N ∘ clampCore δ) σ) (θ, p.1, ε * p.2))
        (θ, p.1, ε * p.2) :=
      (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hcomp := (hΦp.comp p hι).hasFDerivWithinAt (s := bandRect)
    have htriple : HasFDerivWithinAt (fun q : ℝ × ℝ =>
        ((θ, ruledFst γ N (fun t => θ * tiltCut δ t) ε q,
          ruledSnd (fun t => θ * tiltCut δ t) σ ε q) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
          ((fderivWithin ℝ (ruledFst γ N (fun t => θ * tiltCut δ t) ε) bandRect p).prod
            (fderivWithin ℝ (ruledSnd (fun t => θ * tiltCut δ t) σ ε) bandRect p)))
        bandRect p :=
      (hasFDerivWithinAt_const θ p bandRect).prodMk
        (hG.hasFDerivWithinAt.prodMk hZ.hasFDerivWithinAt)
    have hopen : {q : ℝ × ℝ | q.1 ∈ Ioo (2 * δ) (1 - 2 * δ)} ∈ 𝓝 p :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds hpI
    have hcomp' := hcomp.congr_of_eventuallyEq (f₁ := fun q : ℝ × ℝ =>
        ((θ, ruledFst γ N (fun t => θ * tiltCut δ t) ε q,
          ruledSnd (fun t => θ * tiltCut δ t) σ ε q) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
      (by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hopen] with q hq
        exact (hΦG q (Ioo_subset_Icc_self hq)).symm) (hΦG p hpI').symm
    have heq := (HalfPlaneBand.uniqueDiffOn_bandRect p hp).eq htriple hcomp'
    have hker : fderiv ℝ (tiltMap (γ ∘ clampCore δ) (N ∘ clampCore δ) σ) (θ, p.1, ε * p.2)
        ((0 : ℝ), v.1, ε * v.2) = 0 := by
      have h3 := DFunLike.congr_fun heq v
      simp only [ContinuousLinearMap.prod_apply, zero_apply, h1, h2,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul] at h3
      exact h3.symm
    have hz := himmT _ (hthick p.1 hpI' p.2 hp.2) (hker.trans (map_zero _).symm)
    simp only [Prod.mk_eq_zero] at hz
    exact Prod.ext hz.2.1 ((mul_eq_zero.1 hz.2.2).resolve_left hε.1.ne')

/-- **The tilt is a planar path when the bands are thin enough.**  The arc `γ` of the open set
`K` advances near each end along a direction to which the field of directions `N` is
orthogonal, the field does not vanish, and between the parameters `2 δ` and `1 - 2 δ` no
ruling of a tilted band is tangent to the core.  Then the ruled bands with the tilts
`θ · tiltCut δ`, `θ ∈ [0, 1]`, form a planar path from the vertical band to the band which is
horizontal between `2 δ` and `1 - 2 δ`. -/
theorem exists_isPlanarPath_ruled_tilt {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsOpen K)
    {P Q : EuclideanSpace ℝ (Fin 2)} (ord : Prop) {δ : ℝ}
    {ν₀ ν₁ : EuclideanSpace ℝ (Fin 2)} (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hσ : σ ≠ 0)
    (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hN : ContDiffOn ℝ ∞ N (Icc 0 1)) (hP : γ 0 = P)
    (hQ : γ 1 = Q) (hmem : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ K)
    (hν₀ : ∀ t ∈ Icc 0 (3 * δ), ⟪ν₀, N t⟫_ℝ = 0)
    (hpos₀ : ∀ t ∈ Icc 0 (3 * δ), 0 < ⟪ν₀, derivWithin γ (Icc 0 1) t⟫_ℝ)
    (hν₁ : ∀ t ∈ Icc (1 - 3 * δ) 1, ⟪ν₁, N t⟫_ℝ = 0)
    (hpos₁ : ∀ t ∈ Icc (1 - 3 * δ) 1, 0 < ⟪ν₁, derivWithin γ (Icc 0 1) t⟫_ℝ)
    (hNne : ∀ t ∈ Icc (0 : ℝ) 1, N t ≠ 0)
    (hTC : ∀ t ∈ Icc (2 * δ) (1 - 2 * δ), ∀ κ ∈ Icc (0 : ℝ) 1,
      (κ * σ) • N t ≠ (1 - κ) • derivWithin γ (Icc 0 1) t) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, IsPlanarPath K P Q ord
      (fun θ => ruledFst γ N (fun t => θ * tiltCut δ t) ε)
      (fun θ => ruledSnd (fun t => θ * tiltCut δ t) σ ε) := by
  have hσpos : 0 < |σ| := abs_pos.2 hσ
  have hΓ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hγ.comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hNN : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => N q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hN.comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hB : ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.1 * tiltCut δ q.2) :=
    contDiff_fst.mul ((contDiff_tiltCut δ).comp contDiff_snd)
  have hB0 : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t, 0 ≤ θ * tiltCut δ t := fun θ hθ t =>
    mul_nonneg hθ.1 (tiltCut_nonneg δ t)
  have hB1 : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t, θ * tiltCut δ t ≤ 1 := fun θ hθ t =>
    mul_le_one₀ hθ.2 (tiltCut_nonneg δ t) (tiltCut_le_one δ t)
  have hBl : ∀ θ : ℝ, ∀ t, t ≤ δ → θ * tiltCut δ t = 0 := fun θ t ht => by
    rw [tiltCut_of_le hδ ht, mul_zero]
  have hBr : ∀ θ : ℝ, ∀ t, 1 - δ ≤ t → θ * tiltCut δ t = 0 := fun θ t ht => by
    rw [tiltCut_of_ge hδ ht, mul_zero]
  obtain ⟨ε₁, hε₁, hmem'⟩ := exists_pos_ruledFst_mem (Γ := fun _ => γ) (N := fun _ => N)
    (B := fun θ t => θ * tiltCut δ t) hK hΓ.continuousOn hNN.continuousOn (fun _ _ => hmem)
    hB0 hB1 (fun θ _ => hBl θ) (fun θ _ => hBr θ) hδ
  obtain ⟨ρ, hρ, hmidz⟩ := exists_pos_tilt_mid hδ hδ' hσ hγ hN hTC
  refine ⟨min (min ε₁ ρ) (|σ| * δ / 4), lt_min (lt_min hε₁ hρ) (by positivity), fun ε hε => ?_⟩
  have hε1 : ε ≤ ε₁ := hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε1' : ε ≤ ρ := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε2 : 4 * ε ≤ |σ| * δ := by linarith [hε.2.trans (min_le_right _ _)]
  have hε3 : 2 * ε < |σ| := by nlinarith
  refine isPlanarPath_ruled (Γ := fun _ => γ) (N := fun _ => N)
    (B := fun θ t => θ * tiltCut δ t) ord hΓ hNN hB (fun θ => hBl θ 0 hδ.le)
    (fun θ => hBr θ 1 (by linarith)) hε.1.le hε3 fun θ hθ => ?_
  have hβ : ContDiff ℝ ∞ (fun t => θ * tiltCut δ t) := contDiff_const.mul (contDiff_tiltCut δ)
  obtain ⟨z1, z2, z3, z4⟩ := ruled_end_zones (β := fun t => θ * tiltCut δ t) (σ := σ) hδ hδ' hγ
    hN hβ hν₀ hpos₀ hν₁ hpos₁ hε.1.ne' hNne
  obtain ⟨m1, m2⟩ := hmidz ε ⟨hε.1, hε1'⟩ θ hθ
  exact isPlanarBand_ruled hγ hN hβ (hB0 θ hθ) (hB1 θ hθ) (hBl θ) (hBr θ) hδ hε.1 hε2 hP hQ
    (hmem' ε ⟨hε.1, hε1⟩ θ hθ) z1 m1 z2 z3 m2 z4

end Skein.DiscArc
