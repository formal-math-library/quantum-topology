import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Height
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.CrossingChart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.LocalFraming
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.ModelSlide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Ringed

/-!
# Switching a crossing over a meridian

At a crossing of a link the branch `b` slides over a zero-framed meridian of the other branch `a`
and comes out on the other side of it. So a framed link with a zero-framed meridian of `a` is
Kirby equivalent to the one with this crossing switched, and every component but `b` keeps its
framing number; so does `b` if it is not the component `a`.

## Main results

* `Canon.SpatialFramedLink.exists_switch`
-/

noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace Link

variable {M : Link} {a b : Fin M.numComponents} {t₀ u₀ c : ℝ}

/-- The map of the meridian disc of `a` at the crossing. -/
private def switchDisc (M : Link) (a b : Fin M.numComponents) (t₀ u₀ c : ℝ) (z : ℂ) : E :=
  crossingLift M a b t₀ u₀ c !₂[z.re, z.im, 0]

private lemma contDiff_switchDisc : ContDiff ℝ ∞ (switchDisc M a b t₀ u₀ c) :=
  contDiff_crossingLift.comp (contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp
    exacts [reCLM_contDiff, imCLM_contDiff, contDiff_const])
where
  reCLM_contDiff : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  imCLM_contDiff : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff

private lemma flat_mem_slab {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (!₂[z.re, z.im, 0] : E) ∈ crossingSlab := by
  rw [mem_closedBall_zero_iff] at hz
  refine ⟨?_, ?_, ?_⟩ <;> simp
  · linarith [Complex.abs_re_le_norm z]
  · linarith [Complex.abs_im_le_norm z]

private lemma fderiv_switchDisc (z v : ℂ) :
    fderiv ℝ (switchDisc M a b t₀ u₀ c) z v =
      fderiv ℝ (crossingLift M a b t₀ u₀ c) !₂[z.re, z.im, 0] !₂[v.re, v.im, 0] := by
  let F : ℂ →L[ℝ] E :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => !₂[z.re, z.im, 0]
        map_add' := fun x y => by ext j; fin_cases j <;> simp
        map_smul' := fun r x => by ext j; fin_cases j <;> simp }
  exact DFunLike.congr_fun ((contDiff_crossingLift.differentiable (by simp) (F z)).hasFDerivAt.comp
    z F.hasFDerivAt).fderiv v

/-- The new height of `b`: it dips below the crossing along the detour. -/
private def switchHeight (M : Link) (a b : Fin M.numComponents) (t₀ u₀ c : ℝ)
    (k : Fin M.numComponents) (u : ℝ) : ℝ :=
  M.curve k u 2 + if k = b then
    periodicContinuation one_pos (fun v => (M.curve b (u₀ + (v - 1 / 2)) 2 - M.curve a t₀ 2) *
      (SlideModel.detour ((v - 1 / 2) / c) / 3 - 1)) (u - u₀ + 1 / 2)
  else 0

variable (h : IsCrossingChart M a b t₀ u₀ c)
include h

private lemma bump_eq_zero {v : ℝ} (hv : 2 * c ≤ |v - 1 / 2|) :
    SlideModel.detour ((v - 1 / 2) / c) / 3 - 1 = 0 := by
  rw [SlideModel.detour_of_le (by
    rw [abs_div, abs_of_pos h.pos, le_div_iff₀ h.pos]; linarith [h.pos])]
  norm_num

private lemma contDiff_switchHeight (k : Fin M.numComponents) :
    ContDiff ℝ ∞ (switchHeight M a b t₀ u₀ c k) := by
  refine (contDiff_euclidean.1 (M.smooth k) 2).add ?_
  by_cases hk : k = b
  · simp only [hk, if_pos]
    refine (contDiff_periodicContinuation one_pos (((contDiff_euclidean.1 (M.smooth b) 2).comp
      (contDiff_const.add (contDiff_id.sub contDiff_const))).sub contDiff_const |>.mul
        (((SlideModel.contDiff_detour.comp ((contDiff_id.sub contDiff_const).div_const c)).div_const
          3).sub contDiff_const)) ?_).comp ((contDiff_id.sub contDiff_const).add contDiff_const)
    filter_upwards [ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)] with v hv
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hv
    have h0 := bump_eq_zero h (v := v) (by
      rw [abs_of_nonpos (by linarith)]; linarith [h.small, h.pos])
    have h1 := bump_eq_zero h (v := v + 1) (by
      rw [abs_of_nonneg (by linarith)]; linarith [h.small, h.pos])
    simp only [comp_apply, id_eq, h0, h1, mul_zero]
  · simp only [hk, if_false]
    exact contDiff_const

omit h in
private lemma periodic_switchHeight (k : Fin M.numComponents) :
    Periodic (switchHeight M a b t₀ u₀ c k) 1 := fun u => by
  simp only [switchHeight, M.periodic k u, show u + 1 - u₀ + 1 / 2 = u - u₀ + 1 / 2 + 1 by ring,
    periodicContinuation_periodic one_pos _ _]

/-- The new height along the piece of `b` in the slab. -/
private lemma switchHeight_window {y : ℝ} (hy : |y| < 400) (m : ℤ) :
    switchHeight M a b t₀ u₀ c b (u₀ + c * y + m) = M.curve a t₀ 2 +
      (M.curve b (u₀ + c * y) 2 - M.curve a t₀ 2) * (SlideModel.detour y / 3) := by
  have hc : |c * y| < 1 / 4 := by
    rw [abs_mul, abs_of_pos h.pos]
    nlinarith [h.small, h.pos]
  have hper := (periodicContinuation_periodic one_pos
    (fun v => (M.curve b (u₀ + (v - 1 / 2)) 2 - M.curve a t₀ 2) *
      (SlideModel.detour ((v - 1 / 2) / c) / 3 - 1))).int_mul m (c * y + 1 / 2)
  simp only [mul_one] at hper
  simp only [switchHeight, if_true, M.curve_add_int]
  rw [show u₀ + c * y + m - u₀ + 1 / 2 = c * y + 1 / 2 + m by ring, hper,
    periodicContinuation_eq one_pos _ ⟨by linarith [(abs_lt.1 hc).1],
      by linarith [(abs_lt.1 hc).2]⟩]
  simp only [add_sub_cancel_right, mul_div_cancel_left₀ _ h.pos.ne']
  ring

omit h in
private lemma switchHeight_of_ne {k : Fin M.numComponents} (hk : k ≠ b) (u : ℝ) :
    switchHeight M a b t₀ u₀ c k u = M.curve k u 2 := by
  simp [switchHeight, hk]

/-- Off the slab the height does not change. -/
private lemma switchHeight_off {k : Fin M.numComponents} {u : ℝ}
    (hu : k = b → ∀ y, |y| < 400 → ∀ m : ℤ, u ≠ u₀ + c * y + m) :
    switchHeight M a b t₀ u₀ c k u = M.curve k u 2 := by
  rcases ne_or_eq k b with hk | hk
  · exact switchHeight_of_ne hk u
  subst hk
  simp only [switchHeight, if_true, add_eq_left, periodicContinuation]
  set v := toIcoMod one_pos 0 (u - u₀ + 1 / 2)
  refine mul_eq_zero_of_right _ (bump_eq_zero h ?_)
  by_contra hlt
  refine hu rfl ((v - 1 / 2) / c) ?_ (toIcoDiv one_pos 0 (u - u₀ + 1 / 2)) ?_
  · rw [abs_div, abs_of_pos h.pos, div_lt_iff₀ h.pos]
    linarith [h.pos]
  · have e := self_sub_toIcoDiv_zsmul one_pos 0 (u - u₀ + 1 / 2)
    rw [zsmul_one] at e
    rw [mul_div_cancel₀ _ h.pos.ne']
    simp only [v]
    linarith

/-- The new height keeps every height over a double point except that at `(b, u₀)`. -/
private lemma switchHeight_double (hs : M.shadow a t₀ = M.shadow b u₀) {k : Fin M.numComponents}
    {t : ℝ} (hd : M.IsDoublePoint (k, t)) (hne : ¬(k = b ∧ ∃ m : ℤ, t = u₀ + m)) :
    switchHeight M a b t₀ u₀ c k t = M.curve k t 2 := by
  refine switchHeight_off h fun hk y hy m e => ?_
  subst hk e
  obtain ⟨⟨l, s⟩, -, hls, hsh⟩ := hd
  rcases h.shadow_inter !₂[y, 3, 0] ⟨by simpa using hy, by simp; norm_num, by simp⟩ l s (by
    rw [hsh, M.shadow_add_int]
    simp [shadow] at hs
    simp [crossingLift, shadow, hs.1, hs.2]) with ⟨-, h0, -⟩ | ⟨rfl, -, m', hm'⟩
  · simp at h0
    exact hne ⟨rfl, m, by rw [h0, mul_zero, add_zero]⟩
  · simp at hm'
    exact hls ⟨rfl, m - m', by push_cast; linarith⟩

/-- The new heights separate the double points. -/
private lemma separates_switchHeight (hne : ¬SameParam (a, t₀) (b, u₀))
    (hs : M.shadow a t₀ = M.shadow b u₀) :
    M.SeparatesDoublePoints (switchHeight M a b t₀ u₀ c) := by
  intro p q hp hq hsh e
  by_contra hpq
  have hd : ∀ {p q : Fin M.numComponents × ℝ}, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 → p ≠ q →
      M.shadow p.1 p.2 = M.shadow q.1 q.2 → M.IsDoublePoint q := fun {p q} hp hq hne hsh =>
    ⟨p, hp, fun ⟨h1, m, hm⟩ => hne (M.eq_of_sameParam_of_mem hp hq ⟨h1, m, hm⟩), hsh⟩
  have hfix : ∀ {p q : Fin M.numComponents × ℝ}, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 → p ≠ q →
      M.shadow p.1 p.2 = M.shadow q.1 q.2 → (q.1 = b ∧ ∃ m : ℤ, q.2 = u₀ + m) →
      switchHeight M a b t₀ u₀ c p.1 p.2 ≠ switchHeight M a b t₀ u₀ c q.1 q.2 := by
    rintro ⟨k, t⟩ ⟨l, s⟩ hp hq hne' hsh ⟨rfl, m, rfl⟩
    rcases h.shadow_inter (0 : E) ⟨by simp, by simp, by simp⟩ k t (by
      rw [hsh, M.shadow_add_int, ← hs]
      simp [crossingLift, shadow]) with ⟨rfl, -, m', hm'⟩ | ⟨rfl, -, m', hm'⟩
    · simp at hm'
      subst hm'
      have h0 := switchHeight_window h (y := 0) (by norm_num) m
      rw [mul_zero, add_zero] at h0
      rw [h0, switchHeight_double h hs (t := t₀ + m')
        (hd hq hp hne'.symm hsh.symm) fun ⟨hk, m'', e⟩ =>
        hne ⟨hk, m' - m'', by push_cast; linarith⟩]
      rw [SlideModel.detour_zero, M.curve_add_int]
      intro e
      exact h.height_ne 0 (by norm_num) (by rw [mul_zero, add_zero]; linarith)
    · simp at hm'
      subst hm'
      exact absurd (M.eq_of_sameParam_of_mem hp hq ⟨rfl, m - m', by push_cast; ring⟩) hne'
  by_cases h1 : q.1 = b ∧ ∃ m : ℤ, q.2 = u₀ + m
  · exact hfix hp hq hpq hsh h1 e
  by_cases h2 : p.1 = b ∧ ∃ m : ℤ, p.2 = u₀ + m
  · exact hfix hq hp (Ne.symm hpq) hsh.symm h2 e.symm
  rw [switchHeight_double h hs (hd hp hq hpq hsh) h1,
    switchHeight_double h hs (hd hq hp (Ne.symm hpq) hsh.symm) h2] at e
  refine hpq (M.eq_of_sameParam_of_mem hp hq (M.eq_imp _ _ _ _ ?_))
  ext j
  fin_cases j
  exacts [congrArg Prod.fst hsh, congrArg Prod.snd hsh, e]

/-- The window of the new height is the detour in the coordinates. -/
private lemma switchHeight_curve (hs : M.shadow a t₀ = M.shadow b u₀) {y : ℝ} (hy : |y| < 400)
    (m : ℤ) (j : Fin 3) :
    (!₂[M.curve b (u₀ + c * y + m) 0, M.curve b (u₀ + c * y + m) 1,
      switchHeight M a b t₀ u₀ c b (u₀ + c * y + m)] : E) j =
      crossingLift M a b t₀ u₀ c !₂[y, SlideModel.detour y, 0] j := by
  rw [switchHeight_window h hy, M.curve_add_int]
  simp [shadow] at hs
  fin_cases j <;> simp [crossingLift, hs.1, hs.2]

omit h in
private lemma crossingLift_line (hs : M.shadow a t₀ = M.shadow b u₀) (y : ℝ) :
    crossingLift M a b t₀ u₀ c !₂[y, 3, 0] = M.curve b (u₀ + c * y) := by
  simp [shadow] at hs
  ext j
  fin_cases j <;> simp [crossingLift, hs.1, hs.2]

omit h in
private lemma switchDisc_zero :
    switchDisc M a b t₀ u₀ c 0 = M.curve a t₀ := by
  ext j
  fin_cases j <;> simp [switchDisc, crossingLift]

private lemma switchDisc_eq_imp {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {k : Fin M.numComponents}
    {t : ℝ} (e : switchDisc M a b t₀ u₀ c z = M.curve k t) : z = 0 := by
  rw [mem_closedBall_zero_iff] at hz
  rcases h.inter _ (flat_mem_slab (by simpa using hz)) k t e.symm with ⟨-, h0, h1, -⟩ | ⟨-, h1, -⟩
  · exact Complex.ext (by simpa using h0) (by simpa using h1)
  · simp at h1
    linarith [Complex.abs_im_le_norm z, le_abs_self z.im]

/-- The disc at the crossing is a meridian disc in any link with the same point and horizontal
velocity there that misses the rest of the disc. -/
private lemma isMeridianDisc_switchDisc {N : Link}
    {i : Fin N.numComponents} (h0 : N.curve i t₀ = M.curve a t₀)
    (hd : deriv (N.shadow i) t₀ = deriv (M.shadow a) t₀)
    (hav : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → ∀ k t,
      switchDisc M a b t₀ u₀ c z ≠ N.curve k t) :
    N.IsMeridianDisc i (switchDisc M a b t₀ u₀ c) := by
  refine ⟨contDiff_switchDisc, fun z hz v v' e => ?_, fun z hz z' hz' e => ?_,
    ⟨t₀, switchDisc_zero.trans h0.symm, fun z e => ?_⟩, fun z hz hz0 hm => ?_⟩
  · rw [fderiv_switchDisc, fderiv_switchDisc] at e
    have e' := h.immersed _ (flat_mem_slab hz) e
    exact Complex.ext (by simpa using congrArg (fun p : E => p 0) e')
      (by simpa using congrArg (fun p : E => p 1) e')
  · have e' := h.injOn (flat_mem_slab hz) (flat_mem_slab hz') e
    exact Complex.ext (by simpa using congrArg (fun p : E => p 0) e')
      (by simpa using congrArg (fun p : E => p 1) e')
  · have hne : M.curve b u₀ 2 - M.curve a t₀ 2 ≠ 0 := by
      simpa [sub_eq_zero] using h.height_ne 0 (by norm_num)
    rw [deriv_shadow, deriv_shadow, Prod.mk.injEq, ← e, fderiv_switchDisc,
      fderiv_crossingLift] at hd
    simp at hd
    set w := 3 * deriv (M.curve a) t₀ 2 / (M.curve b u₀ 2 - M.curve a t₀ 2) with hw
    have h2 := h.immersed (!₂[0, 0, 0] : E) ⟨by simp, by simp, by simp⟩
      (a₁ := !₂[z.re, w, -c⁻¹]) (a₂ := 0) (by
        rw [map_zero, fderiv_crossingLift]
        ext j
        fin_cases j <;> simp [h.pos.ne', hd.1, hd.2]
        rw [hw]
        field_simp
        ring)
    simpa [h.pos.ne'] using congrArg (fun p : E => p 2) h2
  · obtain ⟨k, t, e⟩ := mem_iUnion.1 hm
    exact hav z hz hz0 k t e.symm

end Link

namespace SpatialFramedLink

open Link in
/-- A crossing of `a` with `b` switches over a zero-framed meridian of `a`. -/
theorem exists_switch {M : Link} (hM : M.IsGeneric) {a b : Fin M.numComponents} {t₀ u₀ : ℝ}
    (hne : ¬SameParam (a, t₀) (b, u₀)) (hs : M.shadow a t₀ = M.shadow b u₀)
    (g : Fin M.numComponents → ℤ) :
    ∃ (f : Fin M.numComponents → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
      (hp : ∀ i, Periodic (f i) 1) (hsep : M.SeparatesDoublePoints f),
      (∀ k t, M.IsDoublePoint (k, t) → ¬(k = b ∧ ∃ m : ℤ, t = u₀ + m) →
        f k t = M.curve k t 2) ∧
      (f b u₀ - M.curve a t₀ 2) * (M.curve b u₀ 2 - M.curve a t₀ 2) < 0 ∧
      ∀ L : SpatialFramedLink, L.IsRinged M a g 0 →
        ∃ (g' : Fin M.numComponents → ℤ) (L' : SpatialFramedLink),
          (∀ k, k ≠ b → g' k = g k) ∧ (b ≠ a → g' b = g b) ∧
          L'.IsRinged (M.withHeight hM f hf hp hsep) a g' 0 ∧ L.IsKirbyEquivalent L' := by
  have hcr := eventually_isCrossingChart hM hne hs
  set A := deriv (M.curve a) t₀
  obtain ⟨c₁, hc₁⟩ := hcr.exists
  have hA : ∀ r : ℝ, A ≠ r • deriv (M.curve b) u₀ := fun r e => by
    have h2 := hc₁.immersed (!₂[0, 3, 0] : E) ⟨by simp, by simp; norm_num, by simp⟩
      (a₁ := !₂[-r, 0, 1]) (a₂ := 0) (by
        rw [map_zero, fderiv_crossingLift]
        ext j
        have ej := congrArg (fun p : E => p j) e
        fin_cases j <;> simp [A] at ej ⊢ <;> linear_combination c₁ * ej)
    simpa using congrArg (fun p : E => p 2) h2
  obtain ⟨w, hwf, hwn, δ, hδ, hwA⟩ := M.exists_hasPushOffLinking_eq_near b (g b) u₀ hA
  obtain ⟨c, hc, hcδ⟩ := (hcr.and (Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 400 by positivity))).exists
  refine ⟨switchHeight M a b t₀ u₀ c, contDiff_switchHeight hc, periodic_switchHeight,
    separates_switchHeight hc hne hs, fun k t => switchHeight_double hc hs, ?_, fun L hL => ?_⟩
  · have h0 := switchHeight_window hc (y := 0) (by norm_num) 0
    simp only [mul_zero, add_zero, Int.cast_zero] at h0
    rw [h0, SlideModel.detour_zero]
    have hd : M.curve b u₀ 2 - M.curve a t₀ 2 ≠ 0 := by
      simpa [sub_eq_zero] using hc.height_ne 0 (by norm_num)
    nlinarith [mul_self_pos.2 hd]
  set Ψ := crossingLift M a b t₀ u₀ c
  set η := switchDisc M a b t₀ u₀ c
  set e₂ : E := EuclideanSpace.single 2 1
  have hbox : SlideModel.box ⊆ crossingSlab := fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩
  have hinter : ∀ q ∈ SlideModel.box, ∀ k t, M.curve k t = Ψ q →
      k = b ∧ q 1 = 3 ∧ q 2 = 0 ∧ ∃ m : ℤ, t = u₀ + c * q 0 + m := fun q hq k t e =>
    (hc.inter q (hbox hq) k t e).resolve_left fun ⟨_, h0, h1, _⟩ => by
      have h4 := hq.2.2.2
      simp [h0, h1] at h4
      linarith
  have hline : ∀ y : ℝ, |y| < 400 → (!₂[y, 3, 0] : E) ∈ SlideModel.box := fun y hy =>
    ⟨by simpa using hy, by simp; norm_num, by simp, by simp; nlinarith⟩
  have hvert : ∀ q, q 2 = 0 → fderiv ℝ Ψ q e₂ = c • A := fun q hq => by
    rw [fderiv_crossingLift, hq, mul_zero, add_zero]
    ext j
    fin_cases j <;> simp [e₂, A]
  have hrim : ∀ u, η (rimPoint u) = Ψ (SlideModel.baseCircle u) := fun u => by
    simp only [η, switchDisc, Ψ, SlideModel.baseCircle, rimPoint_eq, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  -- the link with the meridian at the crossing
  have hdisc : M.IsMeridianDisc a η := isMeridianDisc_switchDisc hc rfl rfl
    fun z hz hz0 k t e => hz0 (switchDisc_eq_imp hc hz e)
  have hx : M.IsExtraCurve fun u => η (rimPoint u) := by
    simpa using hdisc.isExtraCurve (right_mem_Ioc.2 one_pos)
  have hout : ∀ t z, fderiv ℝ η (rimPoint t) z ≠ c • A := fun t z e => by
    rw [fderiv_switchDisc, ← hvert !₂[(rimPoint t).re, (rimPoint t).im, 0] (by simp)] at e
    simpa [e₂] using congrArg (fun p : E => p 2)
      (hc.immersed _ (flat_mem_slab (rimPoint_mem t)) e)
  obtain ⟨v, hv, hvn⟩ := exists_framingNumber_eq_apply M g
  set N := Link.snoc hx
  set F : Fin N.numComponents → ℝ → E := Fin.snoc (α := fun _ => ℝ → E)
    (update v b fun t => c • w t) fun _ => c • A
  have hcast : ∀ k : Fin M.numComponents, N.curve k.castSucc = M.curve k := fun k =>
    Fin.snoc_castSucc (α := fun _ => ℝ → E) ..
  have hlast : N.curve (Fin.last _) = fun u => η (rimPoint u) :=
    Fin.snoc_last (α := fun _ => ℝ → E) ..
  have hwc : IsFraming (M.curve b) fun t => c • w t :=
    ⟨hwf.smooth.const_smul c, fun t => by simp [hwf.periodic t], fun t r e =>
      hwf.ne_smul_deriv t (c⁻¹ * r) (by rw [mul_smul, ← e, inv_smul_smul₀ hc.pos.ne'])⟩
  have hF : ∀ k, IsFraming (N.curve k) (F k) := fun k => by
    cases k using Fin.lastCases with
    | last =>
      rw [hlast, show F (Fin.last _) = fun _ => c • A from Fin.snoc_last (α := fun _ => ℝ → E) ..]
      refine ⟨contDiff_const, fun _ => rfl, fun t r e => hout t
        (r • (2 * Real.pi : ℝ) • (rimPoint t * Complex.I)) ?_⟩
      have hη : Differentiable ℝ η := contDiff_switchDisc.differentiable (by simp)
      have hd := (hη (rimPoint t)).hasFDerivAt.comp_hasDerivAt t (deriv_rimPoint t)
      rw [map_smul, ← show deriv (fun u => η (rimPoint u)) t = _ from hd.deriv, ← e]
    | cast k =>
      rw [hcast, show F k.castSucc = _ from Fin.snoc_castSucc (α := fun _ => ℝ → E) ..]
      rcases eq_or_ne k b with rfl | hk
      · rwa [update_self]
      · rw [update_of_ne hk]
        exact hv k
  let L₁ : SpatialFramedLink := ⟨N, F, hF⟩
  have hnum : ∀ k, L₁.framingNumber (Fin.castSucc k) = g k := fun k => by
    refine framingNumber_eq_of_hasPushOffLinking L₁ _ ?_
    show HasPushOffLinking (N.curve k.castSucc) (F k.castSucc) (g k)
    rw [hcast, show F k.castSucc = _ from Fin.snoc_castSucc (α := fun _ => ℝ → E) ..]
    rcases eq_or_ne k b with rfl | hk
    · rw [update_self]
      exact hwn.smul_pos hc.pos
    · rw [update_of_ne hk]
      have h1 := hasPushOffLinking_framingNumber ⟨M, v, hv⟩ k
      rwa [hvn k] at h1
  have hnum0 : L₁.framingNumber (Fin.last _) = 0 := by
    refine framingNumber_eq_of_hasPushOffLinking L₁ _ ?_
    show HasPushOffLinking (N.curve (Fin.last _)) (F (Fin.last _)) 0
    rw [hlast, show F (Fin.last _) = fun _ => c • A from Fin.snoc_last (α := fun _ => ℝ → E) ..]
    exact hasPushOffLinking_rim_zero contDiff_switchDisc hdisc.immersed hdisc.injOn contDiff_const
      (fun _ => rfl) hout
  have hsome : ∀ k, (finSuccEquivLast (n := M.numComponents)).symm (some k) = k.castSucc :=
    fun k => finSuccEquivLast_symm_some k
  have hnone : (finSuccEquivLast (n := M.numComponents)).symm none = Fin.last _ :=
    finSuccEquivLast_symm_none
  have hlast' : range (N.curve (Fin.last _)) = η '' sphere 0 1 := by
    rw [hlast, ← range_rimPoint, ← range_comp]
    rfl
  have hL₁ : L₁.IsRinged M a g 0 :=
    ⟨finSuccEquivLast.symm, fun k =>
      ⟨(congrArg (fun j => range (N.curve j)) (hsome k)).trans (congrArg range (hcast k)),
        (congrArg L₁.framingNumber (hsome k)).trans (hnum k)⟩,
      ⟨η, hdisc, (congrArg (fun j => range (N.curve j)) hnone).trans hlast'⟩,
      (congrArg L₁.framingNumber hnone).trans hnum0⟩
  -- the slide
  obtain ⟨L', e, hslide, hkeep, hrange, σ, hσ⟩ := SlideModel.exists_isHandleSlide (L := L₁)
    (i := b.castSucc) (j := Fin.last _) (Fin.castSucc_lt_last b).ne
    (Ψ := Ψ) contDiff_crossingLift.contDiffOn (hc.injOn.mono hbox)
    (fun q hq => hc.immersed q (hbox hq)) (hlast.trans (funext hrim))
    (by
      show F (Fin.last _) = _
      rw [show F (Fin.last _) = fun _ => c • A from Fin.snoc_last (α := fun _ => ℝ → E) ..]
      exact funext fun t => (hvert _ (by simp [SlideModel.baseCircle])).symm)
    (by
      ext q
      show q ∈ SlideModel.box ∧ Ψ q ∈ range (N.curve b.castSucc) ↔ _
      rw [hcast]
      refine and_congr_right fun hq => ⟨fun ⟨t, ht⟩ => ?_, fun ⟨h1, h2⟩ => ⟨u₀ + c * q 0, ?_⟩⟩
      · exact ⟨(hinter q hq b t ht).2.1, (hinter q hq b t ht).2.2.1⟩
      · rw [← crossingLift_line hs]
        congr 1
        ext j
        fin_cases j <;> simp [h1, h2])
    (fun t q hq e => by
      change Ψ q = N.curve b.castSucc t at e
      rw [hcast] at e
      obtain ⟨-, h1, h2, m, rfl⟩ := hinter q hq b t e.symm
      show F b.castSucc _ = _
      rw [show F b.castSucc = _ from Fin.snoc_castSucc (α := fun _ => ℝ → E) .., update_self,
        hvert q h2]
      show c • w (u₀ + c * q 0 + m) = _
      rw [show w (u₀ + c * q 0 + m) = w (u₀ + c * q 0) by
        simpa using hwf.periodic.int_mul m (u₀ + c * q 0), hwA _ (by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hc.pos]
          nlinarith [hq.1, hcδ.1, hcδ.2])])
    (fun k hki hkj => by
      cases k using Fin.lastCases with
      | last => exact absurd rfl hkj
      | cast k =>
        refine disjoint_left.2 ?_
        rintro x ⟨t, rfl⟩ ⟨q, hq, hqe⟩
        change Ψ q = N.curve k.castSucc t at hqe
        rw [hcast] at hqe
        exact hki (congrArg Fin.castSucc (hinter q hq k t hqe.symm).1))
  -- its outcome
  set f := switchHeight M a b t₀ u₀ c
  set M' := M.withHeight hM f (contDiff_switchHeight hc) periodic_switchHeight
    (separates_switchHeight hc hne hs)
  have hcurve : ∀ k t, M'.curve k t = !₂[M.curve k t 0, M.curve k t 1, f k t] := fun _ _ => rfl
  have hoff : ∀ k t, (k = b → ∀ y, |y| < 400 → ∀ m : ℤ, t ≠ u₀ + c * y + m) →
      M'.curve k t = M.curve k t := fun k t hu => by
    refine (hcurve k t).trans ?_
    rw [show f k t = _ from switchHeight_off hc hu]
    ext j
    fin_cases j <;> rfl
  have hwin : ∀ y, |y| < 400 → ∀ m : ℤ,
      M'.curve b (u₀ + c * y + m) = Ψ !₂[y, SlideModel.detour y, 0] := fun y hy m => by
    refine (hcurve _ _).trans ?_
    ext j
    exact switchHeight_curve hc hs hy m j
  have hrange' : range (M'.curve b) =
      (range (M.curve b) \ Ψ '' SlideModel.box) ∪ Ψ '' SlideModel.detourLine := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      by_cases hu : ∀ y, |y| < 400 → ∀ m : ℤ, t ≠ u₀ + c * y + m
      · refine Or.inl ⟨⟨t, (hoff b t fun _ => hu).symm⟩, fun ⟨q, hq, hqe⟩ => ?_⟩
        rw [hoff b t fun _ => hu] at hqe
        obtain ⟨-, -, -, m, hm⟩ := hinter q hq b t hqe.symm
        exact hu _ hq.1 m hm
      · push Not at hu
        obtain ⟨y, hy, m, rfl⟩ := hu
        exact Or.inr ⟨_, ⟨by simpa using hy, rfl, rfl⟩, (hwin y hy m).symm⟩
    · rintro (⟨⟨t, rfl⟩, hx⟩ | ⟨q, ⟨hy, h1, h2⟩, rfl⟩)
      · refine ⟨t, hoff b t fun _ y hy m het => hx ⟨!₂[y, 3, 0], hline y hy, ?_⟩⟩
        subst het
        rw [M.curve_add_int, ← crossingLift_line hs]
      · refine ⟨u₀ + c * q 0 + (0 : ℤ), (hwin _ hy 0).trans (congrArg Ψ ?_)⟩
        ext j
        fin_cases j <;> simp [h1, h2]
  have hdisc' : M'.IsMeridianDisc a η := by
    refine isMeridianDisc_switchDisc hc ?_ ?_ fun z hz hz0 k t e => ?_
    · refine hoff a t₀ fun hab y hy m het => ?_
      have h0 : (!₂[(0 : ℂ).re, (0 : ℂ).im, 0] : E) = !₂[y, 3, 0] := by
        refine hc.injOn (flat_mem_slab (mem_closedBall_self zero_le_one)) (hbox (hline y hy)) ?_
        rw [crossingLift_line hs, ← M.curve_add_int b _ m, ← het, ← hab]
        exact switchDisc_zero
      simpa using congrArg (fun p : E => p 1) h0
    · exact congrArg (deriv · t₀) (funext fun t => rfl)
    · by_cases hu : k = b → ∀ y, |y| < 400 → ∀ m : ℤ, t ≠ u₀ + c * y + m
      · rw [hoff k t hu] at e
        exact hz0 (switchDisc_eq_imp hc hz e)
      · push Not at hu
        obtain ⟨hkb, y, hy, m, ht⟩ := hu
        replace e := e.trans ((congrArg₂ M'.curve hkb ht).trans (hwin y hy m))
        have e' := hc.injOn (flat_mem_slab hz) ⟨by simpa using hy, by
          simp; linarith [SlideModel.abs_detour_le y], by simp⟩ e
        have h0 := congrArg (fun p : E => p 0) e'
        have h1 := congrArg (fun p : E => p 1) e'
        simp at h0 h1
        have h2 := SlideModel.one_lt_sq_add_sq_detour y
        rw [mem_closedBall_zero_iff] at hz
        have h3 := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply] at h3
        subst h0
        rw [← h1] at h2
        nlinarith [norm_nonneg z]
  refine ⟨fun k => L'.framingNumber (e k.castSucc), L', fun k hk => ?_, fun hba => ?_,
    ⟨finSuccEquivLast.symm.trans e, fun k => ?_, ?_, ?_⟩, ?_⟩
  · exact ((hkeep _ ((Fin.castSucc_injective _).ne hk)).2).trans (hnum k)
  · refine hσ.trans ?_
    rw [hnum, hnum0, show L₁.toLink.linkingNumber (Fin.castSucc_lt_last b).ne = 0 from ?_]
    · simp
    refine linkingNumber_eq_of_eq_intCast _ (k := 0) ?_
    show gaussLinkingIntegral (N.curve b.castSucc) (N.curve (Fin.last _)) = _
    rw [gaussLinkingIntegral_comm (N.areDisjointLoops (Fin.castSucc_lt_last b).ne).symm, hlast,
      hcast, Int.cast_zero]
    refine gaussLinkingIntegral_eq_zero_of_disc contDiff_switchDisc ((M.smooth b).of_le (by simp))
      (M.periodic b) fun z hz t e => ?_
    obtain rfl := switchDisc_eq_imp hc hz e
    exact hba (M.eq_imp b a t t₀ (e.symm.trans switchDisc_zero)).1
  · have he : (finSuccEquivLast.symm.trans e) (some k) = e k.castSucc := congrArg e (hsome k)
    refine ⟨(congrArg (fun j => range (L'.curve j)) he).trans ?_, congrArg L'.framingNumber he⟩
    by_cases hk : k = b
    · refine (congrArg (fun k : Fin M.numComponents => range (L'.curve (e k.castSucc))) hk).trans
        ((hrange.trans (Eq.trans ?_ hrange'.symm)).trans
          (congrArg (fun k => range (M'.curve k)) hk).symm)
      show (range (N.curve b.castSucc) \ _) ∪ _ = _
      rw [hcast]
    · refine ((hkeep _ ((Fin.castSucc_injective _).ne hk)).1).trans
        (congrArg range ((hcast k).trans (funext fun t => (hoff k t fun h => absurd h hk).symm)))
  · exact ⟨η, hdisc', ((congrArg (fun j => range (L'.curve (e j))) hnone).trans
      (hkeep _ (Fin.castSucc_lt_last b).ne').1).trans hlast'⟩
  · exact ((congrArg (fun j => L'.framingNumber (e j)) hnone).trans
      (hkeep _ (Fin.castSucc_lt_last b).ne').2).trans hnum0
  · exact .trans _ L₁ _ (.rel _ _ (.inl (hL.isIsotopicUnoriented hL₁)))
      (.rel _ _ (.inr (.inr (.inr hslide))))

end SpatialFramedLink

end Canon
