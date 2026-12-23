/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.BaryGerm

/-!
# Vertical transversals near the ends of a germ of arcs

The third stage of the collar normal form of the germs of arcs over an ideal triangle, in
barycentric coordinates: a germ whose cores leave the sides at constant speed is joined, by a
family of germs with the same cores, to a germ whose transversals near the ends are vertical
lines run through at unit speed.

The family turns the transversals of the germ into the vertical lines through the points of the
cores, by an amount which is a cut-off in the parameter of the arc, supported near the two ends.
At an end the transversal is already vertical and upward, so that every vector of the segment
from the derivative across the core to the vertical unit vector is independent of the velocity
of the core there, hence near the end; elsewhere nothing is changed.

## Main definitions

* `Skein.baryVertical χ β u`: the germs `β` with their transversals turned into vertical lines
  by the amount `u * χ t`.

## Main results

* `Skein.IsBaryGerm.isBaryGerm_baryVertical`: the turned germs are germs, if the cut-off vanishes
  where the turned transversal vectors could be parallel to the velocity of the core.
* `Skein.IsBaryGerm.exists_family_isVerticalEnds`: a germ of arcs whose cores leave the sides at
  constant speed is joined by a family of germs to one with vertical transversals near the ends.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {m : ℕ} {Z : Set ((Fin 3 → ℝ) × ℝ)} {β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ}
  {χ : ℝ → ℝ} {j : Fin m}

/-! ### The turned germs -/

/-- The germs `β j` with their transversals turned into the vertical lines through the points of
the cores: the transversal at the parameter `t` is the combination, with the weights
`1 - u * χ t` and `u * χ t`, of the transversal of `β j` and of the vertical line through the
point `β j (t, 0)`, run through at unit speed. -/
def baryVertical (χ : ℝ → ℝ) (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (u : ℝ) (j : Fin m)
    (p : ℝ × ℝ) : (Fin 3 → ℝ) × ℝ :=
  β j (p.1, 0) + (1 - u * χ p.1) • (β j p - β j (p.1, 0)) + (u * χ p.1) • ((0 : Fin 3 → ℝ), p.2)

/-- At the time `0` nothing is turned. -/
theorem baryVertical_zero (χ : ℝ → ℝ) (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) :
    baryVertical χ β 0 = β := by
  funext j p
  simp [baryVertical]

/-- The cores of the turned germs are the cores of the germs. -/
theorem baryVertical_core (χ : ℝ → ℝ) (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (u : ℝ) (j : Fin m)
    (t : ℝ) : baryVertical χ β u j (t, 0) = β j (t, 0) := by
  simp [baryVertical]

/-- The barycentric coordinates of a point of a turned germ: a combination of those of the point
of the core and of the point of the germ. -/
theorem baryVertical_fst (χ : ℝ → ℝ) (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (u : ℝ) (j : Fin m)
    (t s : ℝ) : (baryVertical χ β u j (t, s)).1 =
      (u * χ t) • (β j (t, 0)).1 + (1 - u * χ t) • (β j (t, s)).1 := by
  simp only [baryVertical, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_zero, add_zero]
  module

/-- The height of a point of a turned germ. -/
theorem baryVertical_snd (χ : ℝ → ℝ) (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (u : ℝ) (j : Fin m)
    (t s : ℝ) : (baryVertical χ β u j (t, s)).2 =
      (β j (t, 0)).2 + (1 - u * χ t) * ((β j (t, s)).2 - (β j (t, 0)).2) + u * χ t * s := by
  simp [baryVertical]

/-- Where the cut-off is `1`, the turned germ of the time `1` is the vertical line through the
point of the core, run through at unit speed. -/
theorem baryVertical_one_of_eq_one (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (j : Fin m) {t : ℝ}
    (h : χ t = 1) (s : ℝ) :
    baryVertical χ β 1 j (t, s) = ((β j (t, 0)).1, (β j (t, 0)).2 + s) := by
  ext : 1
  · rw [baryVertical_fst, h]
    simp
  · rw [baryVertical_snd, h]
    simp

/-- The turned germs are jointly smooth in the time and the point of the plane. -/
theorem contDiff_baryVertical (hχ : ContDiff ℝ ∞ χ) (hβ : ContDiff ℝ ∞ (β j)) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => baryVertical χ β q.1 j q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => β j (q.2.1, 0) :=
    hβ.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => β j q.2 := hβ.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 * χ q.2.1 :=
    contDiff_fst.mul (hχ.comp (contDiff_fst.comp contDiff_snd))
  have h4 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((0 : Fin 3 → ℝ), q.2.2) :=
    contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)
  exact (h1.add ((contDiff_const.sub h3).smul (h2.sub h1))).add (h3.smul h4)

/-- A turned germ is smooth. -/
theorem contDiff_baryVertical_slice (hχ : ContDiff ℝ ∞ χ) (hβ : ContDiff ℝ ∞ (β j)) (u : ℝ) :
    ContDiff ℝ ∞ (baryVertical χ β u j) :=
  (contDiff_baryVertical hχ hβ).comp (contDiff_const.prodMk contDiff_id)

/-! ### The differential along the cores -/

/-- The differential of a turned germ at a point of its core: the velocity of the core is kept,
the derivative across the core is turned towards the vertical unit vector. -/
theorem fderiv_baryVertical_apply (hχ : ContDiff ℝ ∞ χ) (hβ : ContDiff ℝ ∞ (β j)) (u t : ℝ)
    (p : ℝ × ℝ) :
    fderiv ℝ (baryVertical χ β u j) (t, 0) p = p.1 • fderiv ℝ (β j) (t, 0) (1, 0) +
      p.2 • ((1 - u * χ t) • fderiv ℝ (β j) (t, 0) (0, 1) +
        (u * χ t) • ((0 : Fin 3 → ℝ), (1 : ℝ))) := by
  have hF : HasFDerivAt (baryVertical χ β u j) (fderiv ℝ (baryVertical χ β u j) (t, 0)) (t, 0) :=
    ((contDiff_baryVertical_slice hχ hβ u).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hB : HasFDerivAt (β j) (fderiv ℝ (β j) (t, 0)) (t, 0) :=
    (hβ.differentiable (by simp)).differentiableAt.hasFDerivAt
  -- along the core
  have hl : HasDerivAt (fun τ : ℝ => (τ, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  have e1 : fderiv ℝ (baryVertical χ β u j) (t, 0) (1, 0) = fderiv ℝ (β j) (t, 0) (1, 0) := by
    have h1 := hF.comp_hasDerivAt t hl
    have h2 := hB.comp_hasDerivAt t hl
    have hfun : baryVertical χ β u j ∘ (fun τ : ℝ => (τ, (0 : ℝ))) =
        β j ∘ fun τ : ℝ => (τ, (0 : ℝ)) := funext fun τ => baryVertical_core χ β u j τ
    rw [hfun] at h1
    exact h1.unique h2
  -- across the core
  have hm : HasDerivAt (fun σ : ℝ => (t, σ)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0)
  have e2 : fderiv ℝ (baryVertical χ β u j) (t, 0) (0, 1) =
      (1 - u * χ t) • fderiv ℝ (β j) (t, 0) (0, 1) + (u * χ t) • ((0 : Fin 3 → ℝ), (1 : ℝ)) := by
    have h1 := hF.comp_hasDerivAt (0 : ℝ) hm
    have h2 := hB.comp_hasDerivAt (0 : ℝ) hm
    have h4 : HasDerivAt (fun σ : ℝ => ((0 : Fin 3 → ℝ), σ)) ((0 : Fin 3 → ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0)
    have h3 := (((h2.sub_const (β j (t, 0))).const_smul (1 - u * χ t)).const_add
      (β j (t, 0))).add (h4.const_smul (u * χ t))
    exact h1.unique h3
  have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, e1, e2]

/-- Two vectors of the coordinate space are linearly independent as soon as the minor of a
barycentric coordinate and the height does not vanish. -/
theorem linearIndependent_pair_of_baryVertical_minor_ne_zero {v w : (Fin 3 → ℝ) × ℝ} (i : Fin 3)
    (h : v.1 i * w.2 - v.2 * w.1 i ≠ 0) : LinearIndependent ℝ ![v, w] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 : a * v.1 i + b * w.1 i = 0 := by
    simpa using congrArg (fun y : (Fin 3 → ℝ) × ℝ => y.1 i) hab
  have h2 : a * v.2 + b * w.2 = 0 := by
    simpa using congrArg (fun y : (Fin 3 → ℝ) × ℝ => y.2) hab
  have ha : a * (v.1 i * w.2 - v.2 * w.1 i) = 0 := by linear_combination w.2 * h1 - w.1 i * h2
  have hb : b * (v.1 i * w.2 - v.2 * w.1 i) = 0 := by linear_combination v.1 i * h2 - v.2 * h1
  exact ⟨(mul_eq_zero.1 ha).resolve_right h, (mul_eq_zero.1 hb).resolve_right h⟩

/-- **Near an end, no turned transversal vector is parallel to the velocity of the core.**  For
the parameters near an end of an arc of a germ, every vector of the segment from the derivative
across the core to the vertical unit vector is independent of the velocity of the core. -/
theorem IsBaryGerm.exists_pos_forall_linearIndependent_baryVertical (hβ : IsBaryGerm Z β)
    (j : Fin m) (b : Bool) :
    ∃ δ > 0, ∀ t, |t - endParam b| < δ → ∀ l ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![fderiv ℝ (β j) (t, 0) (1, 0),
        (1 - l) • fderiv ℝ (β j) (t, 0) (0, 1) + l • ((0 : Fin 3 → ℝ), (1 : ℝ))] := by
  set e : ℝ := endParam b with he
  set K : ℝ → (Fin 3 → ℝ) × ℝ := fun t => fderiv ℝ (β j) (t, 0) (1, 0)
  set N : ℝ → (Fin 3 → ℝ) × ℝ := fun t => fderiv ℝ (β j) (t, 0) (0, 1)
  have hB : HasFDerivAt (β j) (fderiv ℝ (β j) (e, 0)) (e, 0) :=
    ((hβ.contDiff j).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hm : HasDerivAt (fun σ : ℝ => (e, σ)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 e).prodMk (hasDerivAt_id 0)
  have hN' : HasDerivAt (fun σ : ℝ => β j (e, σ)) (N e) 0 := hB.comp_hasDerivAt (0 : ℝ) hm
  -- at the end the derivative across the core is vertical and upward
  have hN1 : (N e).1 = 0 := by
    have h1 : HasDerivAt (fun σ : ℝ => (β j (e, σ)).1) (N e).1 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := Prod.fst)
        (l' := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ) hasFDerivAt_fst hN'
    have h2 : HasDerivAt (fun σ : ℝ => (β j (e, σ)).1) 0 0 := by
      have : (fun σ : ℝ => (β j (e, σ)).1) = fun _ => (β j (e, 0)).1 :=
        funext fun σ => hβ.end_vertical j b σ
      rw [this]
      exact hasDerivAt_const _ _
    exact h1.unique h2
  have hN2 : 0 < (N e).2 := by
    have h1 : HasDerivAt (fun σ : ℝ => (β j (e, σ)).2) (N e).2 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := Prod.snd)
        (l' := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ) hasFDerivAt_snd hN'
    have := hβ.end_upward j b
    rwa [h1.deriv] at this
  -- so the velocity of the core is not vertical there
  have hK1 : (K e).1 ≠ 0 := by
    intro h0
    have hinj := hβ.injective_fderiv j e (by rw [he]; cases b <;> simp [endParam])
    have hz : fderiv ℝ (β j) (e, 0) ((N e).2, -(K e).2) = 0 := by
      have hp : (((N e).2, -(K e).2) : ℝ × ℝ) =
          (N e).2 • ((1 : ℝ), (0 : ℝ)) + (-(K e).2) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hp, map_add, map_smul, map_smul]
      ext : 1
      · show ((N e).2 • K e + (-(K e).2) • N e).1 = 0
        simp [h0, hN1]
      · show ((N e).2 • K e + (-(K e).2) • N e).2 = 0
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    have := hinj (hz.trans (map_zero _).symm)
    exact hN2.ne' (congrArg Prod.fst this)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hK1
  have hi' : (K e).1 i ≠ 0 := by simpa using hi
  -- the two minors at the ends of the segment are continuous
  have hcK : Continuous K :=
    (((hβ.contDiff j).continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hcN : Continuous N :=
    (((hβ.contDiff j).continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hcKi : Continuous fun t => (K t).1 i := (continuous_apply i).comp hcK.fst
  have hcNi : Continuous fun t => (N t).1 i := (continuous_apply i).comp hcN.fst
  have hc0 : Continuous fun t => (K e).1 i * ((K t).1 i * (N t).2 - (K t).2 * (N t).1 i) :=
    continuous_const.mul ((hcKi.mul hcN.snd).sub (hcK.snd.mul hcNi))
  have hc1 : Continuous fun t => (K e).1 i * (K t).1 i := continuous_const.mul hcKi
  have h0e : 0 < (K e).1 i * ((K e).1 i * (N e).2 - (K e).2 * (N e).1 i) := by
    have : (N e).1 i = 0 := by rw [hN1]; rfl
    rw [this, mul_zero, sub_zero, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 hi') hN2
  have h1e : 0 < (K e).1 i * (K e).1 i := mul_self_pos.2 hi'
  have hev : ∀ᶠ t in 𝓝 e, 0 < (K e).1 i * ((K t).1 i * (N t).2 - (K t).2 * (N t).1 i) ∧
      0 < (K e).1 i * (K t).1 i :=
    ((hc0.tendsto e).eventually_const_lt h0e).and ((hc1.tendsto e).eventually_const_lt h1e)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun t ht l hl => ?_⟩
  obtain ⟨g0, g1⟩ := hball (by rwa [Real.dist_eq])
  refine linearIndependent_pair_of_baryVertical_minor_ne_zero i fun hzero => ?_
  have hzero' : (K t).1 i * ((1 - l) * (N t).2 + l) - (K t).2 * ((1 - l) * (N t).1 i) = 0 := by
    simpa using hzero
  have hcomb : (1 - l) * ((K e).1 i * ((K t).1 i * (N t).2 - (K t).2 * (N t).1 i)) +
      l * ((K e).1 i * (K t).1 i) = 0 := by
    linear_combination (K e).1 i * hzero'
  rcases hl.1.eq_or_lt with h | h
  · rw [← h] at hcomb
    simp only [sub_zero, one_mul, zero_mul, add_zero] at hcomb
    exact g0.ne' hcomb
  · have := mul_nonneg (sub_nonneg.2 hl.2) g0.le
    have := mul_pos h g1
    linarith

/-- Near the ends of the arcs of a germ, uniformly in the arcs, no turned transversal vector is
parallel to the velocity of the core. -/
theorem IsBaryGerm.exists_pos_forall_forall_linearIndependent_baryVertical
    (hβ : IsBaryGerm Z β) :
    ∃ δ > 0, ∀ (j : Fin m) (b : Bool) (t : ℝ), |t - endParam b| < δ → ∀ l ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![fderiv ℝ (β j) (t, 0) (1, 0),
        (1 - l) • fderiv ℝ (β j) (t, 0) (0, 1) + l • ((0 : Fin 3 → ℝ), (1 : ℝ))] := by
  have hev : ∀ j : Fin m, ∀ b : Bool, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t, |t - endParam b| < δ →
      ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![fderiv ℝ (β j) (t, 0) (1, 0),
        (1 - l) • fderiv ℝ (β j) (t, 0) (0, 1) + l • ((0 : Fin 3 → ℝ), (1 : ℝ))] := by
    intro j b
    obtain ⟨δ₀, hδ₀, h⟩ := hβ.exists_pos_forall_linearIndependent_baryVertical j b
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ t ht
    exact h t (ht.trans hδ.2)
  have hall := Filter.eventually_all.2 fun j => Filter.eventually_all.2 (hev j)
  obtain ⟨δ, hδ, hδpos⟩ := (hall.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδpos, hδ⟩

/-! ### The cut-off -/

/-- A cut-off at the two ends of the unit interval: a smooth function with values in `[0, 1]`
which is `1` at the parameters within `δ / 2` of an end and vanishes at the parameters of the
interval at least `δ` away from both ends. -/
theorem exists_baryVertical_cutoff {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ b t, |t - endParam b| ≤ δ / 2 → χ t = 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, χ t ≠ 0 → ∃ b, |t - endParam b| < δ := by
  have hfirst : ∀ t : ℝ, δ ≤ t → Real.smoothTransition (2 - 2 * t / δ) = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by
      have : 1 ≤ t / δ := (one_le_div hδ).2 ht
      rw [mul_div_assoc]
      linarith)
  have hfirst' : ∀ t : ℝ, t ≤ δ / 2 → Real.smoothTransition (2 - 2 * t / δ) = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by
      have : t / δ ≤ 1 / 2 := by
        rw [div_le_iff₀ hδ]
        linarith
      rw [mul_div_assoc]
      linarith)
  refine ⟨fun t => Real.smoothTransition (2 - 2 * t / δ) +
    Real.smoothTransition (2 - 2 * (1 - t) / δ), ?_, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const δ))).add
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const δ)))
  · exact add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · beta_reduce
    rcases le_total δ t with h | h
    · rw [hfirst t h, zero_add]
      exact Real.smoothTransition.le_one _
    · rw [hfirst (1 - t) (by linarith), add_zero]
      exact Real.smoothTransition.le_one _
  · intro b t ht
    rw [abs_le] at ht
    cases b
    · have ht' : t ≤ δ / 2 := by simpa [endParam] using ht.2
      show Real.smoothTransition (2 - 2 * t / δ) + Real.smoothTransition (2 - 2 * (1 - t) / δ) = 1
      rw [hfirst' t ht', hfirst (1 - t) (by linarith), add_zero]
    · have ht' : 1 - t ≤ δ / 2 := by
        have := ht.1
        simp only [endParam, cond_true] at this
        linarith
      show Real.smoothTransition (2 - 2 * t / δ) + Real.smoothTransition (2 - 2 * (1 - t) / δ) = 1
      rw [hfirst' (1 - t) ht', hfirst t (by linarith), zero_add]
  · intro t ht hne
    by_contra hfar
    push Not at hfar
    have h0 : δ ≤ t := by simpa [endParam, abs_of_nonneg ht.1] using hfar false
    have h1 : δ ≤ 1 - t := by
      have := hfar true
      simp only [endParam, cond_true] at this
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at this
    exact hne (by
      show Real.smoothTransition (2 - 2 * t / δ) + Real.smoothTransition (2 - 2 * (1 - t) / δ) = 0
      rw [hfirst t h0, hfirst (1 - t) h1, add_zero])

/-! ### The turned germs are germs -/

/-- **The turned germs are germs.**  If the cut-off has its values in `[0, 1]` and vanishes at the
parameters at which a vector of the segment from the derivative across the core to the vertical
unit vector is parallel to the velocity of the core, then the germs turned for a time of
`[0, 1]` are germs of arcs, with the same cores. -/
theorem IsBaryGerm.isBaryGerm_baryVertical (hβ : IsBaryGerm Z β) (hχ : ContDiff ℝ ∞ χ)
    (h01 : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hli : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, χ t ≠ 0 → ∀ l ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![fderiv ℝ (β j) (t, 0) (1, 0),
        (1 - l) • fderiv ℝ (β j) (t, 0) (0, 1) + l • ((0 : Fin 3 → ℝ), (1 : ℝ))])
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : IsBaryGerm Z (baryVertical χ β u) := by
  have hl0 : ∀ t, 0 ≤ u * χ t := fun t => mul_nonneg hu.1 (h01 t).1
  have hl1 : ∀ t, u * χ t ≤ 1 := fun t => mul_le_one₀ hu.2 (h01 t).1 (h01 t).2
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, ¬(t ≠ 0 ∧ t ≠ 1) → ∃ b, t = endParam b := by
    intro t _ h
    by_cases h0 : t = 0
    · exact ⟨false, h0⟩
    · exact ⟨true, not_not.1 fun h1 => h ⟨h0, h1⟩⟩
  refine ⟨fun j => contDiff_baryVertical_slice hχ (hβ.contDiff j) u, fun j t ht s => ?_,
    fun j t ht s => ⟨fun h => ?_, fun h i => ?_⟩, fun j t ht => ?_, fun j j' t ht t' ht' h => ?_,
    fun j t ht => ?_, fun j b s => ?_, fun j b => ?_, fun j b j' b' k h h' he => ?_⟩
  · rw [baryVertical_fst]
    exact Surface.convex_idealTriangle (hβ.mem j t ht 0) (hβ.mem j t ht s) (hl0 t)
      (sub_nonneg.2 (hl1 t)) (by ring)
  · by_contra hne
    obtain ⟨b, rfl⟩ := hend t ht hne
    rw [baryVertical_fst, hβ.end_vertical j b s, ← add_smul,
      show u * χ (endParam b) + (1 - u * χ (endParam b)) = 1 by ring, one_smul] at h
    exact hne ((hβ.pos_iff j _ ht 0).1 h)
  · have h1 := (hβ.pos_iff j t ht 0).2 h i
    have h2 := (hβ.pos_iff j t ht s).2 h i
    rw [baryVertical_fst]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases (hl0 t).eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using h2
    · have := mul_pos h0 h1
      have := mul_nonneg (sub_nonneg.2 (hl1 t)) h2.le
      linarith
  · by_cases h0 : χ t = 0
    · have : fderiv ℝ (baryVertical χ β u j) (t, 0) = fderiv ℝ (β j) (t, 0) := by
        refine ContinuousLinearMap.ext fun p => ?_
        rw [fderiv_baryVertical_apply hχ (hβ.contDiff j), h0, mul_zero, sub_zero, one_smul,
          zero_smul, add_zero, ← map_smul, ← map_smul, ← map_add]
        congr 1
        ext <;> simp
      rw [this]
      exact hβ.injective_fderiv j t ht
    · refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      rw [fderiv_baryVertical_apply hχ (hβ.contDiff j)] at hp
      obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1
        (hli j t ht h0 (u * χ t) ⟨hl0 t, hl1 t⟩) _ _ hp
      exact Prod.ext ha hb
  · rw [baryVertical_core, baryVertical_core] at h
    exact hβ.injective j j' t ht t' ht' h
  · rw [baryVertical_core]
    exact hβ.notMem j t ht
  · rw [baryVertical_core, baryVertical_fst, hβ.end_vertical j b s, ← add_smul,
      show u * χ (endParam b) + (1 - u * χ (endParam b)) = 1 by ring, one_smul]
  · have hd : HasDerivAt (fun s : ℝ => (β j (endParam b, s)).2)
        (deriv (fun s : ℝ => (β j (endParam b, s)).2) 0) 0 := by
      have hB : DifferentiableAt ℝ (β j) (endParam b, 0) :=
        ((hβ.contDiff j).differentiable (by simp)).differentiableAt
      exact ((differentiableAt_snd.comp _ hB).comp (0 : ℝ)
        ((differentiableAt_const _).prodMk differentiableAt_id)).hasDerivAt
    have hd' : HasDerivAt (fun s : ℝ => (baryVertical χ β u j (endParam b, s)).2)
        ((1 - u * χ (endParam b)) * deriv (fun s : ℝ => (β j (endParam b, s)).2) 0 +
          u * χ (endParam b) * 1) 0 := by
      simp only [baryVertical_snd]
      exact (((hd.sub_const (β j (endParam b, 0)).2).const_mul
        (1 - u * χ (endParam b))).const_add (β j (endParam b, 0)).2).add
        ((hasDerivAt_id' (0 : ℝ)).const_mul (u * χ (endParam b)))
    rw [hd'.deriv, mul_one]
    have hup := hβ.end_upward j b
    rcases (hl0 (endParam b)).eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hup
    · have := mul_nonneg (sub_nonneg.2 (hl1 (endParam b))) hup.le
      linarith
  · simp only [baryVertical_core] at h h' he
    exact hβ.end_height j b j' b' k h h' he

/-! ### The family -/

/-- **Vertical transversals.**  A germ of arcs whose cores leave the sides at constant speed is
joined by a family of germs with the same cores to one whose transversals near the ends are
vertical lines. -/
theorem IsBaryGerm.exists_family_isVerticalEnds (hβ : IsBaryGerm Z β) {c : Fin m → Bool → ℝ}
    {η : ℝ} (hu : IsUniformEnds β c η) :
    ∃ (B : ℝ → Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (η' : ℝ),
      IsBaryGermFamily Z B ∧ B 0 = β ∧ IsUniformEnds (B 1) c η' ∧ IsVerticalEnds (B 1) η' := by
  obtain ⟨δ₀, hδ₀, hind⟩ := hβ.exists_pos_forall_forall_linearIndependent_baryVertical
  obtain ⟨hη, hc, hspeed⟩ := hu
  set δ : ℝ := min δ₀ (min (1 / 2) η) with hδ
  have hδpos : 0 < δ := lt_min hδ₀ (lt_min (by norm_num) hη)
  have hδ₁ : δ ≤ δ₀ := min_le_left _ _
  have hδ₂ : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨χ, hχ, h01, hone, hzero⟩ := exists_baryVertical_cutoff hδpos hδ₂
  refine ⟨baryVertical χ β, δ / 2, ⟨fun j => contDiff_baryVertical hχ (hβ.contDiff j),
    fun u hu => hβ.isBaryGerm_baryVertical hχ h01 (fun j t ht hne => ?_) hu⟩,
    baryVertical_zero χ β, ⟨by positivity, hc, fun j b k hk t ht htη => ?_⟩,
    fun j b t ht htη s => ?_⟩
  · obtain ⟨b, hb⟩ := hzero t ht hne
    exact hind j b t (hb.trans_le hδ₁)
  · rw [baryVertical_core] at hk ⊢
    exact hspeed j b k hk t ht (htη.trans (by linarith))
  · rw [baryVertical_core]
    exact baryVertical_one_of_eq_one β j (hone b t htη) s

end Skein
