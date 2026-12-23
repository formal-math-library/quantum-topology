/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelTwist.Angle
import Canon.Lemmas.Skein.TwistCount

/-!
# Strips along the axis turn by an angle

A germ of a strip of the standard ball of `ℝ³` whose centre line is the first axis, flat outside
of the window `|t| < 2`, leaves the axis at the point `t` in a direction which is not the
direction of the axis.  The angle `θ t` of this direction in the plane of the last two
coordinates is a smooth function of `t`, it vanishes before the window and is a whole number
`k` of full turns after it, and the germ is joined to the strip `Skein.StripSurgery.angleStrip θ`
turning by this angle through germs of strips
(`Skein.StripSurgery.exists_stripIsotopic_angleStrip`).  So a surgery along such a strip is, up
to isotopy, the surgery along a strip making `k` full turns.

The family is `Skein.StripSurgery.turnFamily`: the cross-sections of the given strip are shrunk
towards the axis by the factor `1 - u` while the cross-sections of the turning strip grow by the
factor `u`.  Along the axis the two strips leave in the same direction, so the sum is a germ of
a strip at all times.

## Main definitions

* `Skein.StripSurgery.turnFamily S θ`: the family of strips from `S` to the strip turning by
  `θ`.

## Main results

* `Skein.StripSurgery.eq_of_forall_cos_eq_one`: a continuous angle whose cosine is `1` on a
  preconnected set is constant there.
* `Skein.StripSurgery.exists_stripIsotopic_angleStrip`: a germ of a strip along the axis is
  joined to a strip turning by an angle.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripSurgery

/-- A continuous function whose cosine is `1` at the points of a preconnected set is constant on
the set: its values there are multiples of `2π`, and it cannot pass from one to another. -/
theorem eq_of_forall_cos_eq_one {φ : ℝ → ℝ} (hφ : Continuous φ) {s : Set ℝ}
    (hs : IsPreconnected s) (h : ∀ t ∈ s, Real.cos (φ t) = 1) {a b : ℝ} (ha : a ∈ s)
    (hb : b ∈ s) : φ a = φ b := by
  have key : ∀ a ∈ s, ∀ b ∈ s, φ a ≤ φ b → φ a = φ b := by
    intro a ha b hb hab
    by_contra hne
    have hlt : φ a < φ b := lt_of_le_of_ne hab hne
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 (h a ha)
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 (h b hb)
    have hpi := Real.pi_pos
    have hnm : (n : ℝ) < m := by
      by_contra hcon
      have h1 : (m : ℝ) ≤ n := not_lt.1 hcon
      nlinarith
    have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.2 (Int.cast_lt.1 hnm)
    have hmem : φ a + Real.pi ∈ Icc (φ a) (φ b) := ⟨by linarith, by nlinarith⟩
    obtain ⟨t, ht, hteq⟩ := hs.intermediate_value ha hb hφ.continuousOn hmem
    have h1 := h t ht
    rw [hteq, Real.cos_add_pi, h a ha] at h1
    norm_num at h1
  rcases le_total (φ a) (φ b) with hab | hab
  · exact key a ha b hb hab
  · exact (key b hb a ha hab).symm

/-- The family of strips from the strip `S` to the strip turning by the angle `θ`: at the time
`u` the cross-sections of `S` are shrunk towards its centre line by the factor `1 - u`, and the
cross-sections of the strip turning by `θ`, shrunk by the factor `u`, are added. -/
def turnFamily (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (θ : ℝ → ℝ) (u : ℝ) (q : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  S (q.1, (1 - u) * q.2) + (u * q.2 / 4) • !₂[0, Real.cos (θ q.1), Real.sin (θ q.1)]

variable {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {θ : ℝ → ℝ}

/-- The family starts at the given strip. -/
theorem turnFamily_zero (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (θ : ℝ → ℝ) :
    turnFamily S θ 0 = S := by
  funext q
  simp [turnFamily]

/-- The family of a strip along the axis ends at the strip turning by the angle. -/
theorem turnFamily_one (haxis : ∀ t, S (t, 0) = !₂[t, 0, 0]) (θ : ℝ → ℝ) :
    turnFamily S θ 1 = angleStrip θ := by
  funext q
  rw [turnFamily, sub_self, zero_mul, haxis]
  ext k
  fin_cases k <;> simp [angleStrip]

/-- The centre lines do not move. -/
theorem turnFamily_apply_zero (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (θ : ℝ → ℝ) (u t : ℝ) :
    turnFamily S θ u (t, 0) = S (t, 0) := by
  simp [turnFamily]

/-- The unit vector at a smooth angle depends smoothly on the point of the axis. -/
theorem contDiff_turnDir {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x : X =>
      (!₂[0, Real.cos (f x), Real.sin (f x)] : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : X => (0 : ℝ))
  · simpa using hf.cos
  · simpa using hf.sin

/-- The family is smooth, jointly in the time and the point. -/
theorem contDiff_turnFamily (hS : ContDiff ℝ ∞ S) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => turnFamily S θ p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S (p.2.1, (1 - p.1) * p.2.2) :=
    hS.comp (contDiff_snd.fst.prodMk ((contDiff_const.sub contDiff_fst).mul contDiff_snd.snd))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 * p.2.2 / 4 :=
    (contDiff_fst.mul contDiff_snd.snd).div_const 4
  exact h1.add (h2.smul (contDiff_turnDir (hθ.comp contDiff_snd.fst)))

/-- The differential of the family at a point of the centre line. -/
theorem fderiv_turnFamily (hS : ContDiff ℝ ∞ S) (hθ : ContDiff ℝ ∞ θ) (u t : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (turnFamily S θ u) (t, 0) v =
      fderiv ℝ S (t, 0) (v.1, (1 - u) * v.2) +
        (u * v.2 / 4) • !₂[0, Real.cos (θ t), Real.sin (θ t)] := by
  have hSd : Differentiable ℝ S := hS.differentiable (by simp)
  have hA : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, (1 - u) * q.2) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 - u) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, 0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul (1 - u))
  have hS' : HasFDerivAt S (fderiv ℝ S (t, 0))
      ((fun q : ℝ × ℝ => ((q.1, (1 - u) * q.2) : ℝ × ℝ)) (t, 0)) := by
    simp only [mul_zero]
    exact (hSd (t, 0)).hasFDerivAt
  have h1 := hS'.comp (t, 0) hA
  have hW : Differentiable ℝ fun q : ℝ × ℝ =>
      (!₂[0, Real.cos (θ q.1), Real.sin (θ q.1)] : EuclideanSpace ℝ (Fin 3)) :=
    (contDiff_turnDir (hθ.comp contDiff_fst)).differentiable (by simp)
  have hc : HasFDerivAt (fun q : ℝ × ℝ => u * q.2 / 4)
      ((u / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, 0) := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, (0 : ℝ)))).const_mul (u / 4)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    show u * q.2 / 4 = u / 4 * q.2
    ring
  have h2 := hc.smul (hW (t, 0)).hasFDerivAt
  have h3 : fderiv ℝ (turnFamily S θ u) (t, 0) = _ := (h1.add h2).fderiv
  rw [h3]
  simp
  ring_nf

/-- **A germ of a strip along the axis is joined to a strip turning by an angle.**  Let `S` be a
germ of a strip of the standard ball, flat for `2 ≤ |t|`, whose centre line is the first axis.
There are a smooth angle `θ`, vanishing up to `-2` and equal to a whole number `k` of full turns
from `2` on, and a smooth family of germs of strips, flat for `2 ≤ |t|`, from `S` to the strip
turning by `θ`. -/
theorem exists_stripIsotopic_angleStrip (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hS : IsStripOn 0 S ℓ) (hcore : ∀ t ∈ Icc (-3 : ℝ) 3, S (t, 0) = !₂[t, 0, 0]) :
    ∃ (θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧ (∀ t, t ≤ -2 → θ t = 0) ∧
      (∀ t, 2 ≤ t → θ t = k * (2 * Real.pi)) ∧ StripIsotopic S ℓ (angleStrip θ) ℓ := by
  have hSs := hS.contDiff
  -- the centre line is the axis, also outside of the window
  have haxis : ∀ t, S (t, 0) = !₂[t, 0, 0] := by
    intro t
    rcases le_or_gt 2 |t| with ht | ht
    · rw [hS.flat t 0 ht, zero_div]
    · have h1 := abs_lt.1 ht
      exact hcore t ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hSd : Differentiable ℝ S := hSs.differentiable (by simp)
  -- the velocity along the axis
  have hT : ∀ t, fderiv ℝ S (t, 0) (1, 0) = !₂[1, 0, 0] := by
    intro t
    have h1 : HasDerivAt (fun τ : ℝ => S (τ, 0)) (fderiv ℝ S (t, 0) (1, 0)) t :=
      (hSd (t, 0)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
    have h2 : (fun τ : ℝ => S (τ, 0)) =
        fun τ : ℝ => τ • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
      funext τ
      rw [haxis]
      ext k
      fin_cases k <;> simp
    rw [h2] at h1
    have h3 := h1.unique ((hasDerivAt_id t).smul_const (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)))
    rw [h3, one_smul]
  -- the velocity across the strip
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ → EuclideanSpace ℝ (Fin 3), V = fun t => fderiv ℝ S (t, 0) (0, 1) :=
    ⟨_, rfl⟩
  have hVapp : ∀ t, V t = fderiv ℝ S (t, 0) (0, 1) := fun t => by rw [hVdef]
  have hVs : ContDiff ℝ ∞ V := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ S) := hSs.fderiv_right (by simp)
    have h2 : ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ S (t, 0) :=
      h1.comp (contDiff_id.prodMk contDiff_const)
    rw [hVdef]
    exact h2.clm_apply contDiff_const
  have hsplit : ∀ t (v : ℝ × ℝ), fderiv ℝ S (t, 0) v = v.1 • !₂[1, 0, 0] + v.2 • V t := by
    intro t v
    have h1 : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul, hT, hVapp]
  have hVflat : ∀ t, 2 ≤ |t| → V t = !₂[0, 1 / 4, 0] := by
    intro t ht
    have h1 : HasDerivAt (fun σ : ℝ => S (t, σ)) (V t) 0 := by
      rw [hVapp]
      exact (hSd (t, 0)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))
    have h2 : (fun σ : ℝ => S (t, σ)) = fun σ : ℝ =>
        (!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3)) + σ • !₂[0, 1 / 4, 0] := by
      funext σ
      rw [hS.flat t σ ht]
      ext k
      fin_cases k <;> simp
      ring
    rw [h2] at h1
    have h3 := h1.unique (((hasDerivAt_id (0 : ℝ)).smul_const
      (!₂[0, 1 / 4, 0] : EuclideanSpace ℝ (Fin 3))).const_add
      (!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3)))
    rw [h3, one_smul]
  -- its last two coordinates
  have hx : ContDiff ℝ ∞ fun t => V t 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hVs
  have hy : ContDiff ℝ ∞ fun t => V t 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hVs
  have hxflat : ∀ t, 2 ≤ |t| → V t 1 = 1 / 4 := fun t ht => by rw [hVflat t ht]; simp
  have hyflat : ∀ t, 2 ≤ |t| → V t 2 = 0 := fun t ht => by rw [hVflat t ht]; simp
  have hxy : ∀ t, V t 1 ≠ 0 ∨ V t 2 ≠ 0 := by
    intro t
    rcases le_or_gt 2 |t| with ht | ht
    · left
      rw [hxflat t ht]
      norm_num
    · by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      have htI : t ∈ Icc (-3 : ℝ) 3 := by
        have := abs_lt.1 ht
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      have h1 : fderiv ℝ S (t, 0) (0, 1) = fderiv ℝ S (t, 0) (V t 0, 0) := by
        rw [hsplit t (0, 1), hsplit t (V t 0, 0)]
        ext k
        fin_cases k <;> simp [hcon.1, hcon.2]
      have h2 := hS.injective_fderiv t htI 0 (by simp) h1
      exact one_ne_zero (Prod.mk.inj h2).2
  -- polar coordinates
  obtain ⟨ρ, φ, -, hρ, hφ, hxρ, hyρ, -, -⟩ :=
    RelTwist.exists_polar_lift (T := 0) hx hy hxy (by simp) (by simp)
  have hflat : ∀ t, 2 ≤ |t| →
      Real.cos (φ t) = 1 ∧ Real.sin (φ t) = 0 ∧ Real.exp (ρ t) = 1 / 4 := by
    intro t ht
    have h1 := hxρ t
    have h2 := hyρ t
    simp only [hxflat t ht, hyflat t ht] at h1 h2
    have hsin : Real.sin (φ t) = 0 :=
      (mul_eq_zero.1 h2.symm).resolve_left (Real.exp_pos _).ne'
    have hcos : 0 < Real.cos (φ t) :=
      (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 (by rw [← h1]; norm_num)
    have hcos1 : Real.cos (φ t) = 1 := by
      have h3 := Real.cos_sq_add_sin_sq (φ t)
      rw [hsin] at h3
      nlinarith
    refine ⟨hcos1, hsin, ?_⟩
    rw [hcos1, mul_one] at h1
    exact h1.symm
  have hm2 : (2 : ℝ) ≤ |(-2 : ℝ)| := by norm_num
  have h22 : (2 : ℝ) ≤ |(2 : ℝ)| := by norm_num
  have hleft : ∀ t, t ≤ -2 → φ t = φ (-2) := fun t ht =>
    eq_of_forall_cos_eq_one hφ.continuous isPreconnected_Iic
      (fun t' ht' => (hflat t' (le_abs'.2 (Or.inl ht'))).1) ht (mem_Iic.2 le_rfl)
  have hright : ∀ t, 2 ≤ t → φ t = φ 2 := fun t ht =>
    eq_of_forall_cos_eq_one hφ.continuous isPreconnected_Ici
      (fun t' ht' => (hflat t' (le_abs'.2 (Or.inr ht'))).1) ht (mem_Ici.2 le_rfl)
  obtain ⟨n₀, hn₀⟩ := (Real.cos_eq_one_iff _).1 (hflat (-2) hm2).1
  obtain ⟨n₁, hn₁⟩ := (Real.cos_eq_one_iff _).1 (hflat 2 h22).1
  -- the angle
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ → ℝ, θ = fun t => φ t - φ (-2) := ⟨_, rfl⟩
  have hθapp : ∀ t, θ t = φ t - n₀ * (2 * Real.pi) := fun t => by rw [hθdef, hn₀]
  have hθs : ContDiff ℝ ∞ θ := by
    rw [hθdef]
    exact hφ.sub contDiff_const
  have hcosθ : ∀ t, Real.cos (θ t) = Real.cos (φ t) := fun t => by
    rw [hθapp, Real.cos_sub_int_mul_two_pi]
  have hsinθ : ∀ t, Real.sin (θ t) = Real.sin (φ t) := fun t => by
    rw [hθapp, Real.sin_sub_int_mul_two_pi]
  have hθflat : ∀ t, 2 ≤ |t| → Real.cos (θ t) = 1 ∧ Real.sin (θ t) = 0 := fun t ht => by
    rw [hcosθ, hsinθ]
    exact ⟨(hflat t ht).1, (hflat t ht).2.1⟩
  have hθ0 : ∀ t, t ≤ -2 → θ t = 0 := fun t ht => by
    rw [hθdef]
    simp only
    rw [hleft t ht, sub_self]
  have hθ1 : ∀ t, 2 ≤ t → θ t = ((n₁ - n₀ : ℤ) : ℝ) * (2 * Real.pi) := fun t ht => by
    rw [hθapp, hright t ht, ← hn₁]
    push_cast
    ring
  -- the family is flat outside of the window
  have hfamflat : ∀ u t s, 2 ≤ |t| → turnFamily S θ u (t, s) = !₂[t, s / 4, 0] := by
    intro u t s ht
    rw [turnFamily, hS.flat t _ ht, (hθflat t ht).1, (hθflat t ht).2]
    ext k
    fin_cases k <;> simp
    ring
  -- the germs of the family
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsStripOn 0 (turnFamily S θ u) ℓ := by
    intro u hu
    refine ⟨(contDiff_turnFamily hSs hθs).comp (contDiff_const.prodMk contDiff_id),
      hfamflat u, fun j => j.elim0, fun j => j.elim0, fun t ht s hs => ?_,
      fun t ht t' ht' s s' hs hs' heq => ?_, fun t ht s hs => ?_, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
    · have hs0 : s = 0 := abs_eq_zero.1 (le_antisymm hs (abs_nonneg s))
      rw [hs0, turnFamily_apply_zero]
      exact hS.mem t ht 0 (by simp)
    · have hs0 : s = 0 := abs_eq_zero.1 (le_antisymm hs (abs_nonneg s))
      have hs0' : s' = 0 := abs_eq_zero.1 (le_antisymm hs' (abs_nonneg s'))
      rw [hs0, hs0', turnFamily_apply_zero, turnFamily_apply_zero] at heq
      rw [hs0, hs0']
      exact ⟨(hS.inj t ht t' ht' 0 0 (by simp) (by simp) heq).1, rfl⟩
    · have hs0 : s = 0 := abs_eq_zero.1 (le_antisymm hs (abs_nonneg s))
      rw [hs0]
      refine (injective_iff_map_eq_zero (fderiv ℝ (turnFamily S θ u) (t, 0))).2 fun v hv => ?_
      rw [fderiv_turnFamily hSs hθs, hsplit] at hv
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hv
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hv
      have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hv
      simp at h0 h1 h2
      rw [hxρ t, hcosθ] at h1
      rw [hyρ t, hsinθ] at h2
      have hR : 0 < (1 - u) * Real.exp (ρ t) + u / 4 := by
        have hexp := Real.exp_pos (ρ t)
        rcases hu.1.eq_or_lt with h | h
        · rw [← h]
          simpa using hexp
        · have := mul_nonneg (sub_nonneg.2 hu.2) hexp.le
          linarith
      have hcs := Real.cos_sq_add_sin_sq (φ t)
      have hv2 : v.2 * ((1 - u) * Real.exp (ρ t) + u / 4) = 0 := by
        linear_combination Real.cos (φ t) * h1 + Real.sin (φ t) * h2 -
          v.2 * ((1 - u) * Real.exp (ρ t) + u / 4) * hcs
      have hv2' : v.2 = 0 := (mul_eq_zero.1 hv2).resolve_right hR.ne'
      rw [hv2'] at h0
      simp at h0
      exact Prod.ext h0 hv2'
  exact ⟨θ, n₁ - n₀, hθs, hθ0, hθ1, turnFamily S θ, fun _ => ℓ, contDiff_turnFamily hSs hθs,
    hfamflat, fun j => j.elim0, hgerm, turnFamily_zero S θ, rfl,
    turnFamily_one haxis θ, rfl⟩

end Skein.StripSurgery
