/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndNormal.Vertical
import Canon.Lemmas.Skein.Wall.FramingHomotopy

/-!
# Germs of tangles whose heights run at unit speed along the transversals near the ends

Where a transversal of a band is a vertical line run through upwards, its height may be replaced
by the height of the point of the core plus the transversal variable: the band does not change
as a germ of a surface along the core, only the parameter across it.  With a factor `μ` of the
lengthwise parameter which interpolates between the old heights (`μ = 0`) and the new ones
(`μ = 1`) this gives a framing of the same cores in the same class.

## Main definitions

* `Skein.KRel.unitHeight μ b`: the band `b` with the height
  `(1 - μ t) * h (t, s) + μ t * (h (t, 0) + s)` at the parameter `(t, s)`, `h` the height of `b`.

## Main results

* `Skein.KRel.mfderivWithin_unitHeight`: the differential along the core.
* `Skein.KRel.injective_unitHeightL`: it is injective where the band has injective differential
  and, unless `μ` vanishes, a vertical upward transversal.
* `Skein.KRel.IsTangleGerm.unitHeight`: the bands with the new heights are a germ of a tangle
  with the same cores.
* `Skein.KRel.IsTangleGerm.isTangleGermFamily_unitHeight`: the germs over the factors `u * χ`,
  `u` in `[0, 1]`, form a family of germs of tangles, which joins the two framings.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### Heights at unit speed along the transversals -/

/-- The band `b` with its heights interpolated, by the factor `μ` of the lengthwise parameter,
between the heights of `b` and the heights at unit speed along the transversals: the point of
parameter `(t, s)` has the shadow of `b (t, s)` and the height
`(1 - μ t) * h (t, s) + μ t * (h (t, 0) + s)`, where `h` is the height of `b`. -/
def unitHeight (μ : ℝ → ℝ) (b : ℝ × ℝ → S × ℝ) (p : ℝ × ℝ) : S × ℝ :=
  ((b p).1, (1 - μ p.1) * (b p).2 + μ p.1 * ((b (p.1, 0)).2 + p.2))

omit [TopologicalSpace S] in
/-- The point of parameter `(t, s)` of the band with interpolated heights: the shadow of `b (t, s)`
and the height `(1 - μ t) * h (t, s) + μ t * (h (t, 0) + s)`, where `h` is the height of `b`. -/
theorem unitHeight_apply (μ : ℝ → ℝ) (b : ℝ × ℝ → S × ℝ) (t s : ℝ) :
    unitHeight μ b (t, s) =
      ((b (t, s)).1, (1 - μ t) * (b (t, s)).2 + μ t * ((b (t, 0)).2 + s)) :=
  rfl

omit [TopologicalSpace S] in
/-- The core does not move. -/
@[simp]
theorem unitHeight_core (μ : ℝ → ℝ) (b : ℝ × ℝ → S × ℝ) (t : ℝ) :
    unitHeight μ b (t, 0) = b (t, 0) := by
  refine Prod.ext rfl ?_
  simp only [unitHeight_apply, add_zero]
  ring

omit [TopologicalSpace S] in
/-- With the factor `0` nothing changes. -/
theorem unitHeight_of_eq_zero {μ : ℝ → ℝ} (b : ℝ × ℝ → S × ℝ) {t : ℝ} (h : μ t = 0) (s : ℝ) :
    unitHeight μ b (t, s) = b (t, s) := by
  refine Prod.ext rfl ?_
  simp [unitHeight_apply, h]

omit [TopologicalSpace S] in
/-- With the factor `1` the height runs at unit speed along the transversal. -/
theorem unitHeight_of_eq_one {μ : ℝ → ℝ} (b : ℝ × ℝ → S × ℝ) {t : ℝ} (h : μ t = 1) (s : ℝ) :
    unitHeight μ b (t, s) = ((b (t, s)).1, (b (t, 0)).2 + s) := by
  refine Prod.ext rfl ?_
  simp [unitHeight_apply, h]

/-- The differential of `unitHeight μ b` in terms of the differential `L` of the band, for the
value `r` of the factor at the point. -/
def unitHeightL (L : ℝ × ℝ →L[ℝ] E × ℝ) (r : ℝ) : ℝ × ℝ →L[ℝ] E × ℝ :=
  ((ContinuousLinearMap.fst ℝ E ℝ).comp L).prod
    ((1 - r) • (ContinuousLinearMap.snd ℝ E ℝ).comp L +
      r • (((ContinuousLinearMap.snd ℝ E ℝ).comp L).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)) +
          ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The value of the differential on a vector `v`: the shadow part of `L v` and the height
`(1 - r) * (L v).2 + r * ((L (v.1, 0)).2 + v.2)`. -/
theorem unitHeightL_apply (L : ℝ × ℝ →L[ℝ] E × ℝ) (r : ℝ) (v : ℝ × ℝ) :
    unitHeightL L r v = ((L v).1, (1 - r) * (L v).2 + r * ((L (v.1, 0)).2 + v.2)) :=
  rfl

/-- **The differential stays injective.**  If `L` is injective and either `r = 0` or the
transverse derivative `L (0, 1)` is vertical and upward, then for `0 ≤ r ≤ 1` the differential
`unitHeightL L r` is injective. -/
theorem injective_unitHeightL {L : ℝ × ℝ →L[ℝ] E × ℝ} (hL : Injective L) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (h : r ≠ 0 → (L (0, 1)).1 = 0 ∧ 0 < (L (0, 1)).2) :
    Injective (unitHeightL L r) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [unitHeightL_apply] at hv
  have h1 : (L v).1 = 0 := congrArg Prod.fst hv
  have h2 : (1 - r) * (L v).2 + r * ((L (v.1, 0)).2 + v.2) = 0 := congrArg Prod.snd hv
  by_cases hr0 : r = 0
  · rw [hr0] at h2
    have h3 : (L v).2 = 0 := by simpa using h2
    exact (injective_iff_map_eq_zero L).1 hL v (Prod.ext h1 h3)
  · obtain ⟨hv1, hup⟩ := h hr0
    set Hs : ℝ := (L (0, 1)).2 with hHs
    have hdec : v = (v.1, (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hLv : L v = L (v.1, 0) + v.2 • L (0, 1) := by
      conv_lhs => rw [hdec]
      rw [map_add, map_smul]
    have h4 : (L (v.1, 0)).1 = 0 := by
      have := h1
      rw [hLv, Prod.fst_add, Prod.smul_fst, hv1, smul_zero, add_zero] at this
      exact this
    set g : ℝ := (L (v.1, 0)).2 with hg
    -- the two columns of `L` are independent
    have hu : L (Hs • (v.1, (0 : ℝ)) - g • ((0 : ℝ), (1 : ℝ))) = 0 := by
      rw [map_sub, map_smul, map_smul]
      refine Prod.ext ?_ ?_
      · simp [h4, hv1]
      · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
        rw [← hg, ← hHs]
        ring
    have hu0 := (injective_iff_map_eq_zero L).1 hL _ hu
    have hv1' : v.1 = 0 := by
      have := congrArg Prod.fst hu0
      simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_zero, sub_zero,
        Prod.fst_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hup.ne'
    have hg0 : g = 0 := by
      rw [hg, hv1']
      have : ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) := rfl
      rw [this, map_zero]
      rfl
    have hLv2 : (L v).2 = v.2 * Hs := by
      rw [hLv, Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← hg, hg0, zero_add]
    rw [hLv2, hg0, zero_add] at h2
    have h5 : ((1 - r) * Hs + r) * v.2 = 0 := by linarith
    have hpos : 0 < (1 - r) * Hs + r := by
      have h6 : 0 ≤ (1 - r) * Hs := mul_nonneg (sub_nonneg.2 hr.2) hup.le
      have h7 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      linarith
    exact Prod.ext hv1' ((mul_eq_zero.1 h5).resolve_left hpos.ne')

/-- **The differential of a band with interpolated heights at a point of the core.**  Within a
product `T ×ˢ univ`, it is obtained from the differential of the band as in
`Skein.KRel.unitHeightL`, for the value of the factor at the point. -/
theorem mfderivWithin_unitHeight {T : Set ℝ} (hT : UniqueDiffOn ℝ (T ×ˢ (univ : Set ℝ)))
    {b : ℝ × ℝ → S × ℝ} {μ : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (t₀, 0))
    (hμ : DifferentiableAt ℝ μ t₀) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (unitHeight μ b) (T ×ˢ univ) (t₀, 0) =
      unitHeightL (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (t₀, 0)) (μ t₀) := by
  set D : Set (ℝ × ℝ) := T ×ˢ (univ : Set ℝ) with hD
  have hxD : ((t₀, 0) : ℝ × ℝ) ∈ D := ⟨ht₀, mem_univ _⟩
  have hx : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) D (t₀, 0) := (hT _ hxD).uniqueMDiffWithinAt
  -- the shadow and the height of the band
  have hf1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I (Prod.fst ∘ b) D (t₀, 0) :=
    mdifferentiableAt_fst.comp_mdifferentiableWithinAt _ hb
  have e3 := mfderiv_comp_mfderivWithin (I'' := I) (g := Prod.fst) (t₀, (0 : ℝ))
    mdifferentiableAt_fst hb hx
  have hf2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd ∘ b) D (t₀, 0) :=
    mdifferentiableAt_snd.comp_mdifferentiableWithinAt _ hb
  have e4 := mfderiv_comp_mfderivWithin (I'' := 𝓘(ℝ, ℝ)) (g := Prod.snd) (t₀, (0 : ℝ))
    mdifferentiableAt_snd hb hx
  set L : ℝ × ℝ →L[ℝ] E × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b D (t₀, 0) with hL
  set M : ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E ℝ).comp L with hM
  have hh : HasFDerivWithinAt (Prod.snd ∘ b) M D (t₀, 0) := by
    have h1 := hf2.differentiableWithinAt.hasFDerivWithinAt
    have h2 : fderivWithin ℝ (Prod.snd ∘ b) D (t₀, 0) = M := by
      rw [← mfderivWithin_eq_fderivWithin, e4, mfderiv_snd]
      rfl
    rwa [h2] at h1
  -- the new height
  set K : ℝ × ℝ → ℝ :=
    fun p => (1 - μ p.1) * (b p).2 + μ p.1 * ((b (p.1, 0)).2 + p.2) with hK
  have hm : HasFDerivWithinAt (fun p : ℝ × ℝ => μ p.1)
      (deriv μ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) D (t₀, 0) :=
    hμ.hasDerivAt.comp_hasFDerivWithinAt (t₀, (0 : ℝ)) hasFDerivWithinAt_fst
  have hι : HasFDerivWithinAt (fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)) D (t₀, 0) :=
    hasFDerivWithinAt_fst.prodMk (hasFDerivWithinAt_const (0 : ℝ) _ _)
  have hh₀ : HasFDerivWithinAt ((Prod.snd ∘ b) ∘ fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
      (M.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))) D (t₀, 0) :=
    HasFDerivWithinAt.comp (t₀, (0 : ℝ)) hh hι
      fun p hp => (⟨hp.1, mem_univ _⟩ : ((p.1, (0 : ℝ)) : ℝ × ℝ) ∈ D)
  have hs : HasFDerivWithinAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) D (t₀, 0) :=
    hasFDerivWithinAt_snd
  have hKd : HasFDerivWithinAt K ((1 - μ t₀) • M + μ t₀ •
      (M.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)) +
        ContinuousLinearMap.snd ℝ ℝ ℝ)) D (t₀, 0) := by
    have h1 := (((hasFDerivWithinAt_const (1 : ℝ) (t₀, (0 : ℝ)) D).sub hm).mul hh).add
      (hm.mul (hh₀.add hs))
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [add_apply, smul_apply, sub_apply, zero_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, Pi.sub_apply,
      Pi.add_apply, add_zero]
    ring
  have hK2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) K D (t₀, 0) :=
    hKd.differentiableWithinAt.mdifferentiableWithinAt
  have e5 := mfderivWithin_prodMk hf1 hK2 hx
  have e6 : unitHeight μ b = fun p => ((Prod.fst ∘ b) p, K p) := rfl
  have e7 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) K D (t₀, 0) = (1 - μ t₀) • M + μ t₀ •
      (M.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)) +
        ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hKd.fderivWithin (hT _ hxD)
  rw [e6, e5, e3, e7, mfderiv_fst]
  rfl

/-- A smooth band with heights interpolated by a factor which depends smoothly on a time and the
lengthwise parameter is a smooth family of bands. -/
theorem contMDiffOn_unitHeight_family {T : Set ℝ} {b : ℝ × ℝ → S × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ b (T ×ˢ univ)) {ν : ℝ × ℝ → ℝ}
    (hν : ContDiff ℝ ∞ ν) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => unitHeight (fun t => ν (q.1, t)) b q.2) (univ ×ˢ (T ×ˢ univ)) := by
  set D : Set (ℝ × ℝ × ℝ) := univ ×ˢ (T ×ˢ univ) with hD
  have hb1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => b q.2) D :=
    hb.comp contDiff_snd.contMDiff.contMDiffOn fun _ hq => hq.2
  have hι : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.2.1, (0 : ℝ)) : ℝ × ℝ) :=
    (contDiff_fst.comp contDiff_snd).prodMk contDiff_const
  have hb0 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => b (q.2.1, 0)) D :=
    hb.comp hι.contMDiff.contMDiffOn fun q hq => ⟨hq.2.1, mem_univ _⟩
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => (b q.2).1) D :=
    contMDiff_fst.comp_contMDiffOn hb1
  have hh : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => (b q.2).2) D :=
    (contMDiff_snd.comp_contMDiffOn hb1).contDiffOn
  have hh₀ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => (b (q.2.1, 0)).2) D :=
    (contMDiff_snd.comp_contMDiffOn hb0).contDiffOn
  have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ν (q.1, q.2.1) :=
    hν.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      (1 - ν (q.1, q.2.1)) * (b q.2).2 + ν (q.1, q.2.1) * ((b (q.2.1, 0)).2 + q.2.2)) D :=
    ((contDiff_const.sub hm).contDiffOn.mul hh).add
      (hm.contDiffOn.mul (hh₀.add (contDiff_snd.comp contDiff_snd).contDiffOn))
  exact h1.prodMk h2.contMDiffOn

/-- A smooth band with interpolated heights is smooth. -/
theorem contMDiffOn_unitHeight {T : Set ℝ} {b : ℝ × ℝ → S × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ b (T ×ˢ univ)) {μ : ℝ → ℝ}
    (hμ : ContDiff ℝ ∞ μ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (unitHeight μ b) (T ×ˢ univ) := by
  have h := contMDiffOn_unitHeight_family hb (ν := fun q => μ q.2) (hμ.comp contDiff_snd)
  have hι : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ => ((0 : ℝ), p) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  exact h.comp hι.contMDiffOn fun p hp => ⟨mem_univ _, hp⟩

/-! ### Germs of tangles with interpolated heights -/

section Germ

variable {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **A germ of a tangle with interpolated heights.**  Let `μ` be a smooth function of the
lengthwise parameter with values in `[0, 1]`, and suppose that at every parameter of an arc at
which `μ` does not vanish the transversal is a vertical line and the transverse derivative
points upwards.  Then the arcs with their heights interpolated by `μ` form, with the same closed
components, a germ of a tangle with the same cores. -/
theorem IsTangleGerm.unitHeight (hg : IsTangleGerm I X c a) {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hμ01 : ∀ t, μ t ∈ Icc (0 : ℝ) 1)
    (hstr : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, μ t ≠ 0 → (∀ s, (a j (t, s)).1 = (a j (t, 0)).1) ∧
      0 < ContinuousLinearMap.snd ℝ E ℝ (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j)
        (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (0, 1))) :
    IsTangleGerm I X c fun j => KRel.unitHeight μ (a j) := by
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine hg.of_sameCores (γ := Sum.elim c fun j => KRel.unitHeight μ (a j)) (fun k => ?_)
    (fun i s t => hg.closed.2.1 i s t) (fun k s hs => ?_) (fun k s hs => ?_)
    (fun j t ht s => ?_) (fun j t ht s => (hg.end_vertical j t ht s).1) (fun j t ht => ?_)
  · rcases k with i | j
    · exact (hg.closed.1 i).contMDiffOn
    · exact contMDiffOn_unitHeight (hg.contMDiffOn j) hμ
  · rcases k with i | j
    · rfl
    · exact unitHeight_core μ (a j) s
  · rcases k with i | j
    · show Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i)
        ((univ : Set ℝ) ×ˢ (univ : Set ℝ)) (s, 0))
      rw [univ_prod_univ, mfderivWithin_univ]
      exact hg.closed.2.2.1 i s
    · have hs' : s ∈ Icc (0 : ℝ) 1 := hs
      have hbd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j)
          (Icc (0 : ℝ) 1 ×ˢ univ) (s, 0) :=
        (hg.contMDiffOn j _ ⟨hs', mem_univ _⟩).mdifferentiableWithinAt (by simp)
      show Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (KRel.unitHeight μ (a j))
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (s, 0))
      rw [mfderivWithin_unitHeight uniqueDiffOn_strip hs' hbd (hμ.differentiable (by simp) s)]
      exact injective_unitHeightL (hg.injective_mfderivWithin j s hs') (hμ01 s) fun h0 =>
        ⟨fst_mfderivWithin_eq_zero_of_forall_fst_eq hs' hbd (hstr j s hs' h0).1,
          (hstr j s hs' h0).2⟩
  · show KRel.unitHeight μ (a j) (t, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ t = 0 ∨ t = 1
    rw [← hg.mem_boundary_iff j t ht s, TangleStack.mem_boundary_prod_real_iff,
      TangleStack.mem_boundary_prod_real_iff]
    rfl
  · -- the height along an end
    have ht' := hend t ht
    set Hh : ℝ → ℝ := fun s => (a j (t, s)).2 with hHh
    have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((t, s) : ℝ × ℝ) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    have hHd : DifferentiableAt ℝ Hh 0 := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Hh univ :=
        contMDiff_snd.comp_contMDiffOn ((hg.contMDiffOn j).comp hline.contMDiffOn
          fun s _ => ⟨ht', mem_univ _⟩)
      rw [contMDiffOn_univ] at h1
      exact (h1.contDiff.differentiable (by simp)) 0
    have hup := hg.end_upward j t ht
    have hd : HasDerivAt (fun s => (1 - μ t) * Hh s + μ t * (Hh 0 + s))
        ((1 - μ t) * deriv Hh 0 + μ t * 1) 0 :=
      (hHd.hasDerivAt.const_mul (1 - μ t)).add
        (((hasDerivAt_id (0 : ℝ)).const_add (Hh 0)).const_mul (μ t))
    show 0 < deriv (fun s => (1 - μ t) * Hh s + μ t * (Hh 0 + s)) 0
    rw [hd.deriv]
    obtain ⟨h0, h1⟩ := hμ01 t
    have h2 : 0 ≤ (1 - μ t) * deriv Hh 0 := mul_nonneg (sub_nonneg.2 h1) hup.le
    rcases h0.eq_or_lt with h3 | h3
    · rw [← h3]
      simpa using hup
    · linarith

/-- **The family of germs with interpolated heights.**  With the factors `u * χ`, `0 ≤ u ≤ 1`,
for a smooth function `χ` with values in `[0, 1]` as in `Skein.KRel.IsTangleGerm.unitHeight`,
the germs with interpolated heights form a family of germs of tangles. -/
theorem IsTangleGerm.isTangleGermFamily_unitHeight (hg : IsTangleGerm I X c a) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hstr : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, χ t ≠ 0 → (∀ s, (a j (t, s)).1 = (a j (t, 0)).1) ∧
      0 < ContinuousLinearMap.snd ℝ E ℝ (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j)
        (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (0, 1))) :
    IsTangleGermFamily I X (fun _ => c) fun u j => KRel.unitHeight (fun t => u * χ t) (a j) :=
  ⟨fun i => (hg.closed.1 i).comp contDiff_snd.contMDiff,
    fun j => contMDiffOn_unitHeight_family (hg.contMDiffOn j) (ν := fun q => q.1 * χ q.2)
      (contDiff_fst.mul (hχ.comp contDiff_snd)),
    fun u hu => hg.unitHeight (μ := fun t => u * χ t) (contDiff_const.mul hχ)
      (fun t => ⟨mul_nonneg hu.1 (hχ01 t).1, mul_le_one₀ hu.2 (hχ01 t).1 (hχ01 t).2⟩)
      fun j t ht h => hstr j t ht (right_ne_zero_of_mul h)⟩

end Germ

end Skein.KRel
