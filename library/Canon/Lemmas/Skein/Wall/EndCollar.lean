/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.RectInverse
import Canon.Lemmas.Skein.Wall.RectTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The collar of the end of an embedded strand

Let `E` be an embedding of the rectangle `[0, 1] × [-1, 1]` into itself, smooth on the closed
rectangle with injective derivative, which maps the end `t = 0` into the end `t = 0`, upwards,
and whose image is a neighbourhood in the rectangle of the images of the points with
`0 < t < 1`: the change of parameters from a strand inside a band, ending in an end of the band,
to the band.  Near the end `E` can be straightened: there are a diffeomorphism `Θ` of the
rectangle and `0 < lam ≤ 1` with `Θ (t, s) = E (lam * t, s)` for `t ≤ 1/4` and `Θ = id` where
`t ≥ 1/2` (`Skein.exists_endCollar_diffeo`).

The diffeomorphism is the composition of two shears.  Write `E = (τ, σ)`.  In a collar of the
end, `σ` increases across the rectangle, the two sides `s = ± 1` go to the two sides, and `τ`
increases along the rectangle.  The first shear `(t, s) ↦ (t, (1 - χ t) σ (lam t, s) + χ t s)`
moves the points across the rectangle, the second one
`(t, s') ↦ ((1 - χ t) τ (lam t, w) + χ t t, s')`, where `σ (lam t, w) = s'`, moves them
along it; `χ` is a smooth step from `0` on `[0, 1/4]` to `1` on `[1/2, 1]`.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Skein

namespace EndCollar

/-! ### Calculus in the plane -/

/-- The value of a linear functional of the plane at a vector, from its values at the two basis
vectors. -/
theorem clm_apply_eq (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  have h : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul]

/-- The derivative of a function of the plane along a line `s = const`. -/
theorem hasDerivAt_line_fst {g : ℝ × ℝ → ℝ} {x s : ℝ} (hg : DifferentiableAt ℝ g (x, s)) :
    HasDerivAt (fun x' => g (x', s)) (fderiv ℝ g (x, s) (1, 0)) x :=
  hg.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x s))

/-- The derivative of a function of the plane along a line `t = const`. -/
theorem hasDerivAt_line_snd {g : ℝ × ℝ → ℝ} {x s : ℝ} (hg : DifferentiableAt ℝ g (x, s)) :
    HasDerivAt (fun s' => g (x, s')) (fderiv ℝ g (x, s) (0, 1)) s :=
  hg.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s x).prodMk (hasDerivAt_id' s))

/-- The partial derivatives of a smooth function of the plane are continuous. -/
theorem continuous_fderiv_apply {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (v : ℝ × ℝ) :
    Continuous fun p => fderiv ℝ g p v :=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Two maps which agree on the rectangle have the same derivative at its points. -/
theorem fderiv_eq_of_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g h : ℝ × ℝ → F} {p : ℝ × ℝ} (hp : p ∈ bandRect) (hg : DifferentiableAt ℝ g p)
    (hh : DifferentiableAt ℝ h p) (heq : EqOn g h bandRect) : fderiv ℝ g p = fderiv ℝ h p := by
  have hu := uniqueDiffOn_bandRect p hp
  rw [← hg.fderivWithin hu, ← hh.fderivWithin hu]
  exact fderivWithin_congr heq (heq hp)

/-! ### Shears of the rectangle -/

/-- A continuous strictly increasing function maps an interval onto the interval between its
end values. -/
theorem bijOn_Icc_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    BijOn f (Icc a b) (Icc (f a) (f b)) :=
  ⟨fun _ hx => ⟨hm.monotoneOn (left_mem_Icc.2 hab) hx hx.1,
    hm.monotoneOn hx (right_mem_Icc.2 hab) hx.2⟩, hm.injOn, intermediate_value_Icc hab hf⟩

/-- **A shear across the rectangle.**  A map `(t, s) ↦ (t, S (t, s))`, for a smooth function
`S` which increases across the rectangle and is `± 1` on the sides `s = ± 1`, is a bijection of
the rectangle with injective derivative. -/
theorem bijOn_shear_snd {S : ℝ × ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (hpos : ∀ p ∈ bandRect, 0 < fderiv ℝ S p (0, 1))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, S (t, -1) = -1) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, S (t, 1) = 1) :
    BijOn (fun p : ℝ × ℝ => (p.1, S p)) bandRect bandRect ∧
      ∀ p ∈ bandRect, Injective (fderivWithin ℝ (fun p : ℝ × ℝ => (p.1, S p)) bandRect p) := by
  have hd : ∀ p, DifferentiableAt ℝ S p := fun p => hS.differentiable (by simp) p
  have hbij : ∀ t ∈ Icc (0 : ℝ) 1, BijOn (fun s => S (t, s)) (Icc (-1) 1) (Icc (-1) 1) := by
    intro t ht
    have hc : Continuous fun s : ℝ => S (t, s) := by fun_prop
    have hmono : StrictMonoOn (fun s => S (t, s)) (Icc (-1) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun s hs => ?_
      rw [(hasDerivAt_line_snd (hd (t, s))).deriv]
      exact hpos (t, s) ⟨ht, interior_subset hs⟩
    have h := bijOn_Icc_of_strictMonoOn (by norm_num : (-1 : ℝ) ≤ 1) hc.continuousOn hmono
    simpa only [hm t ht, h1 t ht] using h
  refine ⟨⟨fun p hp => ⟨hp.1, (hbij p.1 hp.1).mapsTo hp.2⟩, fun p hp q hq hpq => ?_,
    fun q hq => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj hpq
    have e2' : S (p.1, p.2) = S (p.1, q.2) := by rw [e2, e1]
    exact Prod.ext e1 ((hbij p.1 hp.1).injOn hp.2 hq.2 e2')
  · obtain ⟨s, hs, hsq⟩ := (hbij q.1 hq.1).surjOn hq.2
    exact ⟨(q.1, s), ⟨hq.1, hs⟩, Prod.ext rfl hsq⟩
  · have hΦ : DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.1, S p)) p :=
      differentiableAt_fst.prodMk (hd p)
    rw [hΦ.fderivWithin (uniqueDiffOn_bandRect p hp)]
    exact injective_fderiv_prodMk_fst (hd p) (hpos p hp).ne'

/-- **A shear along the rectangle.**  A map `(t, s) ↦ (T (t, s), s)`, for a smooth function
`T` which increases along the rectangle and is `0` and `1` on the ends `t = 0` and `t = 1`, is a
bijection of the rectangle with injective derivative. -/
theorem bijOn_shear_fst {T : ℝ × ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hpos : ∀ p ∈ bandRect, 0 < fderiv ℝ T p (1, 0))
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, T (0, s) = 0) (h1 : ∀ s ∈ Icc (-1 : ℝ) 1, T (1, s) = 1) :
    BijOn (fun p : ℝ × ℝ => (T p, p.2)) bandRect bandRect ∧
      ∀ p ∈ bandRect, Injective (fderivWithin ℝ (fun p : ℝ × ℝ => (T p, p.2)) bandRect p) := by
  have hd : ∀ p, DifferentiableAt ℝ T p := fun p => hT.differentiable (by simp) p
  have hbij : ∀ s ∈ Icc (-1 : ℝ) 1, BijOn (fun t => T (t, s)) (Icc 0 1) (Icc 0 1) := by
    intro s hs
    have hc : Continuous fun t : ℝ => T (t, s) := by fun_prop
    have hmono : StrictMonoOn (fun t => T (t, s)) (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun t ht => ?_
      rw [(hasDerivAt_line_fst (hd (t, s))).deriv]
      exact hpos (t, s) ⟨interior_subset ht, hs⟩
    have h := bijOn_Icc_of_strictMonoOn (zero_le_one' ℝ) hc.continuousOn hmono
    simpa only [h0 s hs, h1 s hs] using h
  refine ⟨⟨fun p hp => ⟨(hbij p.2 hp.2).mapsTo hp.1, hp.2⟩, fun p hp q hq hpq => ?_,
    fun q hq => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj hpq
    have e1' : T (p.1, p.2) = T (q.1, p.2) := by
      rw [show ((q.1, p.2) : ℝ × ℝ) = q from Prod.ext rfl e2]
      exact e1
    exact Prod.ext ((hbij p.2 hp.2).injOn hp.1 hq.1 e1') e2
  · obtain ⟨t, ht, htq⟩ := (hbij q.2 hq.2).surjOn hq.1
    exact ⟨(t, q.2), ⟨ht, hq.2⟩, Prod.ext htq rfl⟩
  · have hΦ : HasFDerivAt (fun p : ℝ × ℝ => (T p, p.2))
        ((fderiv ℝ T p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (hd p).hasFDerivAt.prodMk hasFDerivAt_snd
    rw [hΦ.differentiableAt.fderivWithin (uniqueDiffOn_bandRect p hp), hΦ.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
      Prod.mk_eq_zero] at hv
    obtain ⟨hv1, hv2⟩ := hv
    rw [clm_apply_eq, hv2, zero_mul, add_zero] at hv1
    rcases mul_eq_zero.1 hv1 with h | h
    · exact Prod.ext h hv2
    · exact absurd h (hpos p hp).ne'

/-- The partial derivatives of a function of the plane after a dilation of the first variable. -/
theorem fderiv_scale_fst {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (lam : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => g (lam * q.1, q.2)) p (1, 0) =
        lam * fderiv ℝ g (lam * p.1, p.2) (1, 0) ∧
      fderiv ℝ (fun q : ℝ × ℝ => g (lam * q.1, q.2)) p (0, 1) =
        fderiv ℝ g (lam * p.1, p.2) (0, 1) := by
  have hL : HasFDerivAt (fun q : ℝ × ℝ => (lam * q.1, q.2))
      ((lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasFDerivAt_fst.const_mul lam).prodMk hasFDerivAt_snd
  have hc : HasFDerivAt (fun q : ℝ × ℝ => g (lam * q.1, q.2))
      ((fderiv ℝ g (lam * p.1, p.2)).comp
        ((lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    (hg (lam * p.1, p.2)).hasFDerivAt.comp p hL
  rw [hc.fderiv]
  constructor
  · have h1 : ((lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((1 : ℝ), (0 : ℝ)) = lam • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    rw [ContinuousLinearMap.comp_apply, h1, map_smul, smul_eq_mul]
  · have h1 : ((lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [ContinuousLinearMap.comp_apply, h1]

/-! ### The derivative at the end -/

/-- At the points of the end `t = 0`, the first coordinate of the embedding increases along the
rectangle and the second one across it. -/
theorem end_derivs {τ σ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hσ : ContDiff ℝ ∞ σ)
    (hR : ∀ p ∈ bandRect, ((τ p, σ p) : ℝ × ℝ) ∈ bandRect)
    (hD : ∀ p ∈ bandRect, ∀ v : ℝ × ℝ, fderiv ℝ τ p v = 0 → fderiv ℝ σ p v = 0 → v = 0)
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, τ (0, s) = 0)
    (hmono : StrictMonoOn (fun s => σ (0, s)) (Icc (-1) 1)) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    fderiv ℝ τ (0, s) (0, 1) = 0 ∧ 0 < fderiv ℝ τ (0, s) (1, 0) ∧
      0 < fderiv ℝ σ (0, s) (0, 1) := by
  have hp : ((0, s) : ℝ × ℝ) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  have hdτ : DifferentiableAt ℝ τ (0, s) := hτ.differentiable (by simp) _
  have hdσ : DifferentiableAt ℝ σ (0, s) := hσ.differentiable (by simp) _
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) s := uniqueDiffOn_Icc (by norm_num) s hs
  have e1 : fderiv ℝ τ (0, s) (0, 1) = 0 := by
    have hA : HasDerivWithinAt (fun s' => τ (0, s')) (fderiv ℝ τ (0, s) (0, 1))
        (Icc (-1) 1) s := (hasDerivAt_line_snd hdτ).hasDerivWithinAt
    have hB : HasDerivWithinAt (fun s' => τ (0, s')) 0 (Icc (-1) 1) s :=
      (hasDerivWithinAt_const s (Icc (-1 : ℝ) 1) (0 : ℝ)).congr (fun s' hs' => h0 s' hs')
        (h0 s hs)
    exact hu.eq_deriv _ hA hB
  have e2 : 0 ≤ fderiv ℝ τ (0, s) (1, 0) := by
    have hmin : IsLocalMinOn τ bandRect (0, s) := by
      refine IsMinOn.localize (isMinOn_iff.2 fun q hq => ?_)
      rw [h0 s hs]
      exact (hR q hq).1.1
    have hcone : ((1 : ℝ), (0 : ℝ)) ∈ posTangentConeAt bandRect ((0, s) : ℝ × ℝ) := by
      refine mem_posTangentConeAt_of_segment_subset (convex_bandRect.segment_subset hp ?_)
      show ((0, s) : ℝ × ℝ) + (1, 0) ∈ bandRect
      exact ⟨by simp, by simpa using hs⟩
    exact hmin.hasFDerivWithinAt_nonneg hdτ.hasFDerivAt.hasFDerivWithinAt hcone
  have e3 : 0 ≤ fderiv ℝ σ (0, s) (0, 1) := by
    have hA : HasDerivWithinAt (fun s' => σ (0, s')) (fderiv ℝ σ (0, s) (0, 1))
        (Icc (-1) 1) s := (hasDerivAt_line_snd hdσ).hasDerivWithinAt
    rw [← hA.derivWithin hu]
    exact hmono.monotoneOn.derivWithin_nonneg
  have e4 : fderiv ℝ σ (0, s) (0, 1) ≠ 0 := by
    intro h
    have h1 := hD _ hp (0, 1) e1 h
    simp at h1
  have e5 : fderiv ℝ τ (0, s) (1, 0) ≠ 0 := by
    intro h
    have hv := hD _ hp (fderiv ℝ σ (0, s) (0, 1), -fderiv ℝ σ (0, s) (1, 0))
      (by rw [clm_apply_eq, h, e1]; ring) (by rw [clm_apply_eq]; ring)
    exact e4 (congrArg Prod.fst hv)
  exact ⟨e1, lt_of_le_of_ne e2 (Ne.symm e5), lt_of_le_of_ne e3 (Ne.symm e4)⟩

/-- **The collar.**  In a collar of the end `t = 0` the first coordinate of the embedding
increases along the rectangle, the second one across it, the Jacobian is positive, and the
embedding stays off the end `t = 1`. -/
theorem exists_collar {τ σ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hσ : ContDiff ℝ ∞ σ)
    (hend : ∀ s ∈ Icc (-1 : ℝ) 1, fderiv ℝ τ (0, s) (0, 1) = 0 ∧
      0 < fderiv ℝ τ (0, s) (1, 0) ∧ 0 < fderiv ℝ σ (0, s) (0, 1))
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, τ (0, s) = 0) :
    ∃ x₂ : ℝ, 0 < x₂ ∧ x₂ ≤ 1 / 2 ∧ ∀ x ∈ Icc 0 x₂, ∀ s ∈ Icc (-1 : ℝ) 1,
      0 < fderiv ℝ τ (x, s) (1, 0) ∧ 0 < fderiv ℝ σ (x, s) (0, 1) ∧
      0 < fderiv ℝ τ (x, s) (1, 0) * fderiv ℝ σ (x, s) (0, 1) -
        fderiv ℝ τ (x, s) (0, 1) * fderiv ℝ σ (x, s) (1, 0) ∧ τ (x, s) < 1 := by
  have c1 := continuous_fderiv_apply hτ (1, 0)
  have c2 := continuous_fderiv_apply hσ (0, 1)
  have c3 := continuous_fderiv_apply hτ (0, 1)
  have c4 := continuous_fderiv_apply hσ (1, 0)
  set O : Set (ℝ × ℝ) := {p | 0 < fderiv ℝ τ p (1, 0)} ∩ {p | 0 < fderiv ℝ σ p (0, 1)} ∩
    {p | 0 < fderiv ℝ τ p (1, 0) * fderiv ℝ σ p (0, 1) -
      fderiv ℝ τ p (0, 1) * fderiv ℝ σ p (1, 0)} ∩ {p | τ p < 1} with hO
  have hOo : IsOpen O :=
    (((isOpen_lt continuous_const c1).inter (isOpen_lt continuous_const c2)).inter
      (isOpen_lt continuous_const ((c1.mul c2).sub (c3.mul c4)))).inter
      (isOpen_lt hτ.continuous continuous_const)
  have hsub : ({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ O := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    have hx0 : x = 0 := hx
    subst hx0
    obtain ⟨e1, e2, e3⟩ := hend s hs
    refine ⟨⟨⟨e2, e3⟩, ?_⟩, ?_⟩
    · show 0 < fderiv ℝ τ (0, s) (1, 0) * fderiv ℝ σ (0, s) (0, 1) -
        fderiv ℝ τ (0, s) (0, 1) * fderiv ℝ σ (0, s) (1, 0)
      rw [e1, zero_mul, sub_zero]
      exact mul_pos e2 e3
    · show τ (0, s) < 1
      rw [h0 s hs]
      exact one_pos
  obtain ⟨U, V, hU, -, hsU, htV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hOo hsub
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU 0 (hsU rfl)
  refine ⟨min (ε / 2) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _,
    fun x hx s hs => ?_⟩
  have hxU : x ∈ U := by
    refine hεU ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2, min_le_left (ε / 2) (1 / 2)]
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hUV (mk_mem_prod hxU (htV hs))
  exact ⟨a1, a2, a3, a4⟩

/-! ### The sides -/

/-- **Boundary points go to boundary points.**  An injective smooth map of the rectangle whose
image is a neighbourhood in the rectangle of the image of a point `p`, at which its derivative
is injective, maps `p` to a point which is not interior to the rectangle, unless `p` is
interior. -/
theorem notMem_interior_of_notMem_interior {E : ℝ × ℝ → ℝ × ℝ} (hE : ContDiff ℝ ∞ E)
    (hinj : InjOn E bandRect) {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hder : Injective (fderiv ℝ E p)) (hopen : E '' bandRect ∈ 𝓝[bandRect] (E p))
    (hpi : p ∉ interior bandRect) : E p ∉ interior bandRect := by
  intro hint
  have hR : bandRect ∈ 𝓝 (E p) := mem_interior_iff_mem_nhds.1 hint
  have hnE : E '' bandRect ∈ 𝓝 (E p) := by
    rwa [nhdsWithin_eq_nhds.2 hR] at hopen
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_of_injective _ hder
  have hd : HasFDerivAt E (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
    rw [hA]
    exact (hE.differentiable (by simp) p).hasFDerivAt
  have hstrict := hE.contDiffAt.hasStrictFDerivAt' hd (by simp)
  set φ := hstrict.toOpenPartialHomeomorph E with hφ
  have hφc : ⇑φ = E := hstrict.toOpenPartialHomeomorph_coe
  have hpφ : p ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hK : IsCompact (bandRect \ φ.source) := isCompact_bandRect.diff φ.open_source
  have hcl : IsClosed (E '' (bandRect \ φ.source)) := (hK.image hE.continuous).isClosed
  have hnot : E p ∉ E '' (bandRect \ φ.source) := by
    rintro ⟨q, ⟨hq, hqs⟩, hqe⟩
    exact hqs (hinj hq hp hqe ▸ hpφ)
  have hW : (E '' (bandRect \ φ.source))ᶜ ∈ 𝓝 (E p) := hcl.isOpen_compl.mem_nhds hnot
  have h1 : E ⁻¹' ((E '' (bandRect \ φ.source))ᶜ ∩ E '' bandRect) ∈ 𝓝 p :=
    hE.continuous.continuousAt.preimage_mem_nhds (inter_mem hW hnE)
  have h2 : φ.source ∈ 𝓝 p := φ.open_source.mem_nhds hpφ
  refine hpi (mem_interior_iff_mem_nhds.2 (mem_of_superset (inter_mem h1 h2) ?_))
  rintro p' ⟨⟨hW', q, hq, hqe⟩, hp'⟩
  have hqs : q ∈ φ.source := by
    by_contra hqs
    exact hW' ⟨q, ⟨hq, hqs⟩, hqe⟩
  have hqp : q = p' := φ.injOn hqs hp' (by rw [hφc]; exact hqe)
  exact hqp ▸ hq

/-- **The sides correspond in the collar.**  In the collar of the end `t = 0`, the embedding
maps the lower side `s = -1` of the rectangle into the lower side and the upper side into the
upper side. -/
theorem collar_sides {τ σ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hσ : ContDiff ℝ ∞ σ)
    (hR : ∀ p ∈ bandRect, ((τ p, σ p) : ℝ × ℝ) ∈ bandRect)
    (hinj : InjOn (fun p : ℝ × ℝ => (τ p, σ p)) bandRect)
    (hD : ∀ p ∈ bandRect, ∀ v : ℝ × ℝ, fderiv ℝ τ p v = 0 → fderiv ℝ σ p v = 0 → v = 0)
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, τ (0, s) = 0)
    (hmono : StrictMonoOn (fun s => σ (0, s)) (Icc (-1) 1))
    (hopen : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 →
      (fun p : ℝ × ℝ => (τ p, σ p)) '' bandRect ∈ 𝓝[bandRect] (τ p, σ p))
    {x₂ : ℝ} (hx₂ : 0 < x₂) (hx₂' : x₂ ≤ 1 / 2)
    (hcol : ∀ x ∈ Icc 0 x₂, ∀ s ∈ Icc (-1 : ℝ) 1,
      0 < fderiv ℝ τ (x, s) (1, 0) ∧ τ (x, s) < 1) :
    ∀ x ∈ Icc 0 x₂, σ (x, -1) = -1 ∧ σ (x, 1) = 1 := by
  have hE : ContDiff ℝ ∞ fun p : ℝ × ℝ => (τ p, σ p) := hτ.prodMk hσ
  have hτd : ∀ p, DifferentiableAt ℝ τ p := fun p => hτ.differentiable (by simp) p
  have hσd : ∀ p, DifferentiableAt ℝ σ p := fun p => hσ.differentiable (by simp) p
  have hder : ∀ p ∈ bandRect, Injective (fderiv ℝ (fun p : ℝ × ℝ => (τ p, σ p)) p) := by
    intro p hp
    have hd : HasFDerivAt (fun p : ℝ × ℝ => (τ p, σ p)) ((fderiv ℝ τ p).prod (fderiv ℝ σ p)) p :=
      (hτd p).hasFDerivAt.prodMk (hσd p).hasFDerivAt
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
    exact hD p hp v hv.1 hv.2
  -- off the end, the first coordinate is positive
  have hτpos : ∀ x ∈ Ioc 0 x₂, ∀ s ∈ Icc (-1 : ℝ) 1, 0 < τ (x, s) := by
    intro x hx s hs
    have hc : Continuous fun x' : ℝ => τ (x', s) := by
      have := hτ.continuous
      fun_prop
    have hm : StrictMonoOn (fun x' : ℝ => τ (x', s)) (Icc 0 x₂) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun x' hx' => ?_
      rw [(hasDerivAt_line_fst (hτd (x', s))).deriv]
      exact (hcol x' (interior_subset hx') s hs).1
    have h1 := hm (left_mem_Icc.2 hx₂.le) ⟨hx.1.le, hx.2⟩ hx.1
    simpa only [h0 s hs] using h1
  -- off the end, the sides go to the sides
  have habs : ∀ e : ℝ, |e| = 1 → ∀ x ∈ Ioc 0 x₂, |σ (x, e)| = 1 := by
    intro e he x hx
    have heI : e ∈ Icc (-1 : ℝ) 1 := abs_le.1 he.le
    have hx1 : x < 1 := lt_of_le_of_lt (hx.2.trans hx₂') (by norm_num)
    have hp : ((x, e) : ℝ × ℝ) ∈ bandRect := ⟨⟨hx.1.le, hx1.le⟩, heI⟩
    have hpi : ((x, e) : ℝ × ℝ) ∉ interior bandRect := by
      rw [interior_bandRect]
      rintro ⟨-, h2⟩
      have h3 : |e| < 1 := abs_lt.2 h2
      linarith
    have hni := notMem_interior_of_notMem_interior hE hinj hp (hder _ hp)
      (hopen _ hp hx.1 hx1) hpi
    have hq := hR _ hp
    by_contra hne
    have hlt : |σ (x, e)| < 1 := lt_of_le_of_ne (abs_le.2 hq.2) hne
    apply hni
    rw [interior_bandRect]
    exact ⟨⟨hτpos x hx e heI, (hcol x ⟨hx.1.le, hx.2⟩ e heI).2⟩, abs_lt.1 hlt⟩
  -- by continuity, also at the end
  have habs' : ∀ e : ℝ, |e| = 1 → ∀ x ∈ Icc 0 x₂, |σ (x, e)| = 1 := by
    intro e he x hx
    have hc : Continuous fun x' : ℝ => |σ (x', e)| := by
      have := hσ.continuous
      fun_prop
    have hcl : IsClosed {x' : ℝ | |σ (x', e)| = 1} := isClosed_eq hc continuous_const
    have hsub : Ioc 0 x₂ ⊆ {x' : ℝ | |σ (x', e)| = 1} := fun x' hx' => habs e he x' hx'
    have h1 := hcl.closure_subset_iff.2 hsub
    rw [closure_Ioc hx₂.ne] at h1
    exact h1 hx
  have h00 : (0 : ℝ) ∈ Icc 0 x₂ := left_mem_Icc.2 hx₂.le
  -- along a side the second coordinate is constant
  have hconst : ∀ e : ℝ, |e| = 1 → ∀ x ∈ Icc 0 x₂, σ (x, e) = σ (0, e) := by
    intro e he x hx
    have hc : Continuous fun x' : ℝ => σ (x', e) := by
      have := hσ.continuous
      fun_prop
    by_contra hne
    have hsubI : uIcc 0 x ⊆ Icc 0 x₂ := uIcc_subset_Icc h00 hx
    have hv0 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 (habs' e he 0 h00)
    have hvx := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 (habs' e he x hx)
    have hmid : (0 : ℝ) ∈ uIcc (σ (0, e)) (σ (x, e)) := by
      rcases hv0 with h1 | h1 <;> rcases hvx with h2 | h2
      · exact absurd (h2.trans h1.symm) hne
      · rw [h1, h2, mem_uIcc]
        norm_num
      · rw [h1, h2, mem_uIcc]
        norm_num
      · exact absurd (h2.trans h1.symm) hne
    obtain ⟨y, hy, hy2⟩ := intermediate_value_uIcc (f := fun x' : ℝ => σ (x', e))
      hc.continuousOn hmid
    have h3 := habs' e he y (hsubI hy)
    simp only at hy2
    rw [hy2] at h3
    norm_num at h3
  -- the corners of the end
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1' : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hlt : σ (0, -1) < σ (0, 1) := hmono hm1 h1' (by norm_num)
  have hb1 := (hR (0, -1) ⟨⟨le_rfl, zero_le_one⟩, hm1⟩).2
  have hb2 := (hR (0, 1) ⟨⟨le_rfl, zero_le_one⟩, h1'⟩).2
  have hv1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 (habs' (-1) (by simp) 0 h00)
  have hv2 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 (habs' 1 (by simp) 0 h00)
  intro x hx
  constructor
  · rw [hconst (-1) (by simp) x hx]
    rcases hv1 with h | h
    · rw [h] at hlt
      exact absurd hb2.2 (not_le.2 hlt)
    · exact h
  · rw [hconst 1 (by simp) x hx]
    rcases hv2 with h | h
    · exact h
    · rw [h] at hlt
      exact absurd hb1.1 (not_le.2 hlt)

/-! ### The two shears -/

/-- The normal form in a collar of the end, for an embedding `(τ, σ)` which is smooth on the
plane. -/
theorem exists_diffeo_of_contDiff {τ σ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hσ : ContDiff ℝ ∞ σ)
    (hR : ∀ p ∈ bandRect, ((τ p, σ p) : ℝ × ℝ) ∈ bandRect)
    (hinj : InjOn (fun p : ℝ × ℝ => (τ p, σ p)) bandRect)
    (hD : ∀ p ∈ bandRect, ∀ v : ℝ × ℝ, fderiv ℝ τ p v = 0 → fderiv ℝ σ p v = 0 → v = 0)
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, τ (0, s) = 0)
    (hmono : StrictMonoOn (fun s => σ (0, s)) (Icc (-1) 1))
    (hopen : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 →
      (fun p : ℝ × ℝ => (τ p, σ p)) '' bandRect ∈ 𝓝[bandRect] (τ p, σ p)) :
    ∃ (lam : ℝ) (Θ Θ' : ℝ × ℝ → ℝ × ℝ), 0 < lam ∧ lam ≤ 1 ∧
      ContDiffOn ℝ ∞ Θ bandRect ∧ ContDiffOn ℝ ∞ Θ' bandRect ∧
      MapsTo Θ bandRect bandRect ∧ MapsTo Θ' bandRect bandRect ∧
      (∀ p ∈ bandRect, Θ' (Θ p) = p) ∧ (∀ p ∈ bandRect, Θ (Θ' p) = p) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ s ∈ Icc (-1 : ℝ) 1,
        Θ (t, s) = (τ (lam * t, s), σ (lam * t, s))) ∧
      (∀ p ∈ bandRect, 1 / 2 ≤ p.1 → Θ p = p) ∧ σ (0, -1) = -1 ∧ σ (0, 1) = 1 := by
  have hτd : Differentiable ℝ τ := hτ.differentiable (by simp)
  have hσd : Differentiable ℝ σ := hσ.differentiable (by simp)
  have hend := fun s hs => end_derivs hτ hσ hR hD h0 hmono (s := s) hs
  obtain ⟨x₂, hx₂, hx₂', hcol⟩ := exists_collar hτ hσ hend h0
  have hsides := collar_sides hτ hσ hR hinj hD h0 hmono hopen hx₂ hx₂'
    (fun x hx s hs => ⟨(hcol x hx s hs).1, (hcol x hx s hs).2.2.2⟩)
  -- a bound for the derivative of `τ` along the collar
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ Icc 0 x₂, ∀ s ∈ Icc (-1 : ℝ) 1,
      fderiv ℝ τ (x, s) (1, 0) ≤ B := by
    have hK : IsCompact (Icc 0 x₂ ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (continuous_fderiv_apply hτ (1, 0)).continuousOn
    refine ⟨max C 1, le_max_right _ _, fun x hx s hs => ?_⟩
    exact (le_abs_self _).trans ((hC (x, s) ⟨hx, hs⟩).trans (le_max_left _ _))
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB1
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = x₂ / B := ⟨_, rfl⟩
  have hlam0 : 0 < lam := hlam ▸ div_pos hx₂ hB0
  have hlamx : lam ≤ x₂ := hlam ▸ div_le_self hx₂.le hB1
  have hlam1 : lam ≤ 1 := hlamx.trans (hx₂'.trans (by norm_num))
  have hlamB : lam * B ≤ 1 := by
    rw [hlam, div_mul_cancel₀ _ hB0.ne']
    exact hx₂'.trans (by norm_num)
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, lam * t ∈ Icc 0 x₂ := fun t ht =>
    ⟨mul_nonneg hlam0.le ht.1, (mul_le_of_le_one_right hlam0.le ht.2).trans hlamx⟩
  -- `τ (lam t, s) ≤ t`
  have hτle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, τ (lam * t, s) ≤ t := by
    intro t ht s hs
    have hc : Continuous fun x : ℝ => B * x - τ (x, s) := by
      have := hτ.continuous
      fun_prop
    have hdiff : ∀ x, HasDerivAt (fun x : ℝ => B * x - τ (x, s))
        (B - fderiv ℝ τ (x, s) (1, 0)) x := fun x => by
      have h1 : HasDerivAt (fun x : ℝ => B * x) B x := by
        simpa using (hasDerivAt_id x).const_mul B
      exact h1.sub (hasDerivAt_line_fst (hτd (x, s)))
    have hmon : MonotoneOn (fun x : ℝ => B * x - τ (x, s)) (Icc 0 x₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
        (fun x _ => (hdiff x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hdiff x).deriv]
      exact sub_nonneg.2 (hB x (interior_subset hx) s hs)
    have h1 := hmon (left_mem_Icc.2 hx₂.le) (hK t ht) (hK t ht).1
    simp only [mul_zero, h0 s hs, sub_zero] at h1
    have h2 : B * (lam * t) ≤ t := by
      calc B * (lam * t) = (lam * B) * t := by ring
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right hlamB ht.1
        _ = t := one_mul t
    linarith
  -- the step
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ → ℝ, χ = fun t => Real.smoothTransition (4 * t - 1) := ⟨_, rfl⟩
  have hχs : ContDiff ℝ ∞ χ := by
    rw [hχdef]
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχ0 : ∀ t, t ≤ 1 / 4 → χ t = 0 := fun t ht => by
    rw [hχdef]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ t, 1 / 2 ≤ t → χ t = 1 := fun t ht => by
    rw [hχdef]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hχnn : ∀ t, 0 ≤ χ t := fun t => by
    rw [hχdef]
    exact Real.smoothTransition.nonneg _
  have hχle : ∀ t, χ t ≤ 1 := fun t => by
    rw [hχdef]
    exact Real.smoothTransition.le_one _
  have hχmono : Monotone χ := fun a b hab => by
    rw [hχdef]
    exact Real.smoothTransition.monotone (by linarith)
  have hχd : ∀ t, 0 ≤ deriv χ t := fun t => hχmono.deriv_nonneg
  have hχfst : ContDiff ℝ ∞ fun p : ℝ × ℝ => χ p.1 := hχs.comp contDiff_fst
  -- the first shear
  have hσl : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ (lam * p.1, p.2) :=
    hσ.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ × ℝ → ℝ,
      S = fun p => (1 - χ p.1) * σ (lam * p.1, p.2) + χ p.1 * p.2 := ⟨_, rfl⟩
  have hS : ContDiff ℝ ∞ S := by
    rw [hSdef]
    exact ((contDiff_const.sub hχfst).mul hσl).add (hχfst.mul contDiff_snd)
  have hSds : ∀ p : ℝ × ℝ, fderiv ℝ S p (0, 1) =
      (1 - χ p.1) * fderiv ℝ σ (lam * p.1, p.2) (0, 1) + χ p.1 := by
    rintro ⟨t, s⟩
    have h1 : HasDerivAt (fun s' => σ (lam * t, s')) (fderiv ℝ σ (lam * t, s) (0, 1)) s :=
      hasDerivAt_line_snd (hσd _)
    have h2 := (h1.const_mul (1 - χ t)).add ((hasDerivAt_id s).const_mul (χ t))
    have h2' : HasDerivAt (fun s' => S (t, s'))
        ((1 - χ t) * fderiv ℝ σ (lam * t, s) (0, 1) + χ t * 1) s := by
      rw [hSdef]
      exact h2
    have h4 := hasDerivAt_line_snd (hS.differentiable (by simp) (t, s))
    show fderiv ℝ S (t, s) (0, 1) = (1 - χ t) * fderiv ℝ σ (lam * t, s) (0, 1) + χ t
    rw [h4.unique h2']
    ring
  have hSpos : ∀ p ∈ bandRect, 0 < fderiv ℝ S p (0, 1) := by
    intro p hp
    rw [hSds]
    have h1 := (hcol (lam * p.1) (hK p.1 hp.1) p.2 hp.2).2.1
    have h2 := hχnn p.1
    rcases eq_or_lt_of_le (hχle p.1) with h | h
    · rw [h]
      simp
    · have h3 : 0 < (1 - χ p.1) * fderiv ℝ σ (lam * p.1, p.2) (0, 1) :=
        mul_pos (by linarith) h1
      linarith
  have hSm : ∀ t ∈ Icc (0 : ℝ) 1, S (t, -1) = -1 := by
    intro t ht
    rw [hSdef]
    show (1 - χ t) * σ (lam * t, -1) + χ t * -1 = -1
    rw [(hsides _ (hK t ht)).1]
    ring
  have hS1 : ∀ t ∈ Icc (0 : ℝ) 1, S (t, 1) = 1 := by
    intro t ht
    rw [hSdef]
    show (1 - χ t) * σ (lam * t, 1) + χ t * 1 = 1
    rw [(hsides _ (hK t ht)).2]
    ring
  obtain ⟨hΘ₁bij, hΘ₁der⟩ := bijOn_shear_snd hS hSpos hSm hS1
  have hΘ₁s : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, S p) := contDiff_fst.prodMk hS
  obtain ⟨Θ₁', hΘ₁'s, hΘ₁'m, hΘ₁'l, hΘ₁'r⟩ :=
    exists_contDiffOn_rect_inverse hΘ₁s.contDiffOn hΘ₁bij hΘ₁der
  -- the shear `G` of the embedding itself, and its inverse `W`
  have hGpos : ∀ p ∈ bandRect, 0 < fderiv ℝ (fun p : ℝ × ℝ => σ (lam * p.1, p.2)) p (0, 1) := by
    intro p hp
    rw [(fderiv_scale_fst hσd lam p).2]
    exact (hcol _ (hK p.1 hp.1) p.2 hp.2).2.1
  obtain ⟨hGbij, hGder⟩ := bijOn_shear_snd hσl hGpos (fun t ht => (hsides _ (hK t ht)).1)
    (fun t ht => (hsides _ (hK t ht)).2)
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ × ℝ → ℝ × ℝ, G = fun p => (p.1, σ (lam * p.1, p.2)) := ⟨_, rfl⟩
  rw [← hGdef] at hGbij hGder
  have hGs : ContDiff ℝ ∞ G := by
    rw [hGdef]
    exact contDiff_fst.prodMk hσl
  obtain ⟨W, hWs, hWm, hWl, hWr⟩ := exists_contDiffOn_rect_inverse hGs.contDiffOn hGbij hGder
  have hG1 : ∀ p : ℝ × ℝ, (G p).1 = p.1 := fun p => by rw [hGdef]
  -- the first coordinate of the embedding, read in the sheared parameters
  have hτhat : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => τ (lam * q.1, (W q).2)) bandRect :=
    hτ.comp_contDiffOn (((contDiff_const.mul contDiff_fst).contDiffOn).prodMk
      (contDiff_snd.comp_contDiffOn hWs))
  obtain ⟨𝒯, h𝒯s, h𝒯eq⟩ :=
    SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn _ hτhat
  have hF1 : ∀ p ∈ bandRect, 𝒯 (G p) = τ (lam * p.1, p.2) := by
    intro p hp
    rw [h𝒯eq _ (hGbij.mapsTo hp)]
    show τ (lam * (G p).1, (W (G p)).2) = _
    rw [hWl p hp, hG1]
  have hτl : ContDiff ℝ ∞ fun p : ℝ × ℝ => τ (lam * p.1, p.2) :=
    hτ.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have hF2 : ∀ q ∈ bandRect, 0 < fderiv ℝ 𝒯 q (1, 0) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hGbij.surjOn hq
    have hcK := hcol (lam * p.1) (hK p.1 hp.1) p.2 hp.2
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = fderiv ℝ σ (lam * p.1, p.2) (0, 1) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = fderiv ℝ σ (lam * p.1, p.2) (1, 0) := ⟨_, rfl⟩
    have heq : EqOn (𝒯 ∘ G) (fun p : ℝ × ℝ => τ (lam * p.1, p.2)) bandRect :=
      fun p hp => hF1 p hp
    have hd1 : DifferentiableAt ℝ (𝒯 ∘ G) p := (h𝒯s.comp hGs).differentiable (by simp) p
    have hfd := fderiv_eq_of_eqOn hp hd1 (hτl.differentiable (by simp) p) heq
    have hchain : fderiv ℝ (𝒯 ∘ G) p = (fderiv ℝ 𝒯 (G p)).comp (fderiv ℝ G p) :=
      fderiv_comp p (h𝒯s.differentiable (by simp) _) (hGs.differentiable (by simp) p)
    have hGd : fderiv ℝ G p = (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (fderiv ℝ (fun p : ℝ × ℝ => σ (lam * p.1, p.2)) p) := by
      rw [hGdef]
      exact (hasFDerivAt_fst.prodMk (hσl.differentiable (by simp) p).hasFDerivAt).fderiv
    have hu : fderiv ℝ G p (a, -(lam * b)) = (a, 0) := by
      rw [hGd]
      refine Prod.ext rfl ?_
      show fderiv ℝ (fun p : ℝ × ℝ => σ (lam * p.1, p.2)) p (a, -(lam * b)) = 0
      rw [clm_apply_eq, (fderiv_scale_fst hσd lam p).1, (fderiv_scale_fst hσd lam p).2, ← ha,
        ← hb]
      ring
    have h1 : fderiv ℝ (𝒯 ∘ G) p (a, -(lam * b)) = a * fderiv ℝ 𝒯 (G p) (1, 0) := by
      rw [hchain, ContinuousLinearMap.comp_apply, hu, clm_apply_eq]
      ring
    have h2 : fderiv ℝ (fun p : ℝ × ℝ => τ (lam * p.1, p.2)) p (a, -(lam * b)) =
        lam * (fderiv ℝ τ (lam * p.1, p.2) (1, 0) * a -
          fderiv ℝ τ (lam * p.1, p.2) (0, 1) * b) := by
      rw [clm_apply_eq, (fderiv_scale_fst hτd lam p).1, (fderiv_scale_fst hτd lam p).2]
      ring
    have h3 : 0 < a * fderiv ℝ 𝒯 (G p) (1, 0) := by
      rw [← h1, hfd, h2, ha, hb]
      exact mul_pos hlam0 hcK.2.2.1
    have ha0 : 0 < a := ha ▸ hcK.2.1
    exact (mul_pos_iff_of_pos_left ha0).1 h3
  have hF3 : ∀ s ∈ Icc (-1 : ℝ) 1, 𝒯 (0, s) = 0 := by
    intro s hs
    obtain ⟨p, hp, hpe⟩ := hGbij.surjOn
      (show ((0, s) : ℝ × ℝ) ∈ bandRect from ⟨⟨le_rfl, zero_le_one⟩, hs⟩)
    have hp1 : p.1 = 0 := by
      rw [← hG1 p, hpe]
    rw [← hpe, hF1 p hp, hp1, mul_zero]
    exact h0 p.2 hp.2
  have hF4 : ∀ q ∈ bandRect, 𝒯 q ≤ q.1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hGbij.surjOn hq
    rw [hF1 p hp, hG1]
    exact hτle p.1 hp.1 p.2 hp.2
  -- the second shear
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ × ℝ → ℝ, T = fun p => (1 - χ p.1) * 𝒯 p + χ p.1 * p.1 :=
    ⟨_, rfl⟩
  have hT : ContDiff ℝ ∞ T := by
    rw [hTdef]
    exact ((contDiff_const.sub hχfst).mul h𝒯s).add (hχfst.mul contDiff_fst)
  have hTdt : ∀ p : ℝ × ℝ, fderiv ℝ T p (1, 0) =
      (1 - χ p.1) * fderiv ℝ 𝒯 p (1, 0) + χ p.1 + deriv χ p.1 * (p.1 - 𝒯 p) := by
    rintro ⟨t, s⟩
    have h1 : HasDerivAt (fun t' => 𝒯 (t', s)) (fderiv ℝ 𝒯 (t, s) (1, 0)) t :=
      hasDerivAt_line_fst (h𝒯s.differentiable (by simp) _)
    have hχ' : HasDerivAt χ (deriv χ t) t := (hχs.differentiable (by simp) t).hasDerivAt
    have h2 := (((hasDerivAt_const t (1 : ℝ)).sub hχ').mul h1).add (hχ'.mul (hasDerivAt_id t))
    have h2' : HasDerivAt (fun t' => T (t', s))
        ((0 - deriv χ t) * 𝒯 (t, s) + (1 - χ t) * fderiv ℝ 𝒯 (t, s) (1, 0) +
          (deriv χ t * t + χ t * 1)) t := by
      rw [hTdef]
      exact h2
    have h4 := hasDerivAt_line_fst (hT.differentiable (by simp) (t, s))
    show fderiv ℝ T (t, s) (1, 0) =
      (1 - χ t) * fderiv ℝ 𝒯 (t, s) (1, 0) + χ t + deriv χ t * (t - 𝒯 (t, s))
    rw [h4.unique h2']
    ring
  have hTpos : ∀ p ∈ bandRect, 0 < fderiv ℝ T p (1, 0) := by
    intro p hp
    rw [hTdt]
    have h1 := hF2 p hp
    have h6 : 0 ≤ deriv χ p.1 * (p.1 - 𝒯 p) := mul_nonneg (hχd p.1) (sub_nonneg.2 (hF4 p hp))
    have h2 := hχnn p.1
    rcases eq_or_lt_of_le (hχle p.1) with h | h
    · rw [h, sub_self, zero_mul, zero_add]
      linarith
    · have h3 : 0 < (1 - χ p.1) * fderiv ℝ 𝒯 p (1, 0) := mul_pos (by linarith) h1
      linarith
  have hT0 : ∀ s ∈ Icc (-1 : ℝ) 1, T (0, s) = 0 := by
    intro s hs
    rw [hTdef]
    show (1 - χ 0) * 𝒯 (0, s) + χ 0 * 0 = 0
    rw [hF3 s hs]
    ring
  have hT1 : ∀ s ∈ Icc (-1 : ℝ) 1, T (1, s) = 1 := by
    intro s hs
    rw [hTdef]
    show (1 - χ 1) * 𝒯 (1, s) + χ 1 * 1 = 1
    rw [hχ1 1 (by norm_num)]
    ring
  obtain ⟨hΘ₂bij, hΘ₂der⟩ := bijOn_shear_fst hT hTpos hT0 hT1
  have hΘ₂s : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T p, p.2) := hT.prodMk contDiff_snd
  obtain ⟨Θ₂', hΘ₂'s, hΘ₂'m, hΘ₂'l, hΘ₂'r⟩ :=
    exists_contDiffOn_rect_inverse hΘ₂s.contDiffOn hΘ₂bij hΘ₂der
  -- the composition
  refine ⟨lam, (fun p : ℝ × ℝ => (T p, p.2)) ∘ fun p : ℝ × ℝ => (p.1, S p), Θ₁' ∘ Θ₂', hlam0,
    hlam1, (hΘ₂s.comp hΘ₁s).contDiffOn, hΘ₁'s.comp hΘ₂'s hΘ₂'m,
    hΘ₂bij.mapsTo.comp hΘ₁bij.mapsTo, hΘ₁'m.comp hΘ₂'m, fun p hp => ?_, fun p hp => ?_,
    fun t ht s hs => ?_, fun p hp hp1 => ?_, (hsides 0 (left_mem_Icc.2 hx₂.le)).1,
    (hsides 0 (left_mem_Icc.2 hx₂.le)).2⟩
  · show Θ₁' (Θ₂' ((fun p : ℝ × ℝ => (T p, p.2)) ((fun p : ℝ × ℝ => (p.1, S p)) p))) = p
    rw [hΘ₂'l _ (hΘ₁bij.mapsTo hp), hΘ₁'l p hp]
  · show (fun p : ℝ × ℝ => (T p, p.2)) ((fun p : ℝ × ℝ => (p.1, S p)) (Θ₁' (Θ₂' p))) = p
    have e1 : (fun p : ℝ × ℝ => (p.1, S p)) (Θ₁' (Θ₂' p)) = Θ₂' p := hΘ₁'r _ (hΘ₂'m hp)
    rw [e1]
    exact hΘ₂'r p hp
  · have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have hp : ((t, s) : ℝ × ℝ) ∈ bandRect := ⟨ht1, hs⟩
    have hχt : χ t = 0 := hχ0 t ht.2
    have e1 : S (t, s) = σ (lam * t, s) := by
      rw [hSdef]
      show (1 - χ t) * σ (lam * t, s) + χ t * s = σ (lam * t, s)
      rw [hχt]
      ring
    have e2 : ((t, σ (lam * t, s)) : ℝ × ℝ) = G (t, s) := by rw [hGdef]
    have e3 : T (G (t, s)) = τ (lam * t, s) := by
      rw [hTdef]
      show (1 - χ (G (t, s)).1) * 𝒯 (G (t, s)) + χ (G (t, s)).1 * (G (t, s)).1 = τ (lam * t, s)
      rw [hG1, hχt, hF1 _ hp]
      ring
    show (T (t, S (t, s)), S (t, s)) = (τ (lam * t, s), σ (lam * t, s))
    rw [e1, e2, e3]
  · have hχp : χ p.1 = 1 := hχ1 p.1 hp1
    have e1 : S p = p.2 := by
      rw [hSdef]
      show (1 - χ p.1) * σ (lam * p.1, p.2) + χ p.1 * p.2 = p.2
      rw [hχp]
      ring
    have e2 : T p = p.1 := by
      rw [hTdef]
      show (1 - χ p.1) * 𝒯 p + χ p.1 * p.1 = p.1
      rw [hχp]
      ring
    show (T (p.1, S p), S p) = p
    rw [e1, e2]

end EndCollar

open EndCollar in
/-- **Normal form in a collar of the end.**  Let `E` be an embedding of the rectangle
`[0, 1] × [-1, 1]` into itself, smooth on the closed rectangle with injective derivative, which
maps the end `t = 0` into the end `t = 0`, upwards, and whose image is a neighbourhood in the
rectangle of the images of the points with `0 < t < 1`.  Then there are a diffeomorphism `Θ` of
the rectangle, with inverse `Θ'`, and `0 < lam ≤ 1` such that `Θ (t, s) = E (lam * t, s)` for
`t ≤ 1/4` and `Θ` is the identity where `t ≥ 1/2`; moreover `E` fixes the two corners of the end
`t = 0`. -/
theorem exists_endCollar_diffeo {E : ℝ × ℝ → ℝ × ℝ} (hE : ContDiffOn ℝ ∞ E bandRect)
    (hmaps : MapsTo E bandRect bandRect) (hinj : InjOn E bandRect)
    (hder : ∀ p ∈ bandRect, Injective (fderivWithin ℝ E bandRect p))
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, (E (0, s)).1 = 0)
    (hmono : StrictMonoOn (fun s => (E (0, s)).2) (Icc (-1) 1))
    (hopen : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 → E '' bandRect ∈ 𝓝[bandRect] (E p)) :
    ∃ (lam : ℝ) (Θ Θ' : ℝ × ℝ → ℝ × ℝ), 0 < lam ∧ lam ≤ 1 ∧
      ContDiffOn ℝ ∞ Θ bandRect ∧ ContDiffOn ℝ ∞ Θ' bandRect ∧
      MapsTo Θ bandRect bandRect ∧ MapsTo Θ' bandRect bandRect ∧
      (∀ p ∈ bandRect, Θ' (Θ p) = p) ∧ (∀ p ∈ bandRect, Θ (Θ' p) = p) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ s ∈ Icc (-1 : ℝ) 1, Θ (t, s) = E (lam * t, s)) ∧
      (∀ p ∈ bandRect, 1 / 2 ≤ p.1 → Θ p = p) ∧ E (0, -1) = (0, -1) ∧ E (0, 1) = (0, 1) := by
  obtain ⟨Et, hEt, hEteq⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn E hE
  have hEq : ∀ q ∈ bandRect, Et q = E q := hEteq
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ × ℝ → ℝ, τ = fun p => (Et p).1 := ⟨_, rfl⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ × ℝ → ℝ, σ = fun p => (Et p).2 := ⟨_, rfl⟩
  have hτ : ContDiff ℝ ∞ τ := hτdef ▸ contDiff_fst.comp hEt
  have hσ : ContDiff ℝ ∞ σ := hσdef ▸ contDiff_snd.comp hEt
  have hpair : ∀ p, ((τ p, σ p) : ℝ × ℝ) = Et p := fun p => by rw [hτdef, hσdef]
  have hpairE : ∀ p ∈ bandRect, ((τ p, σ p) : ℝ × ℝ) = E p := fun p hp => by
    rw [hpair, hEq p hp]
  have hR : ∀ p ∈ bandRect, ((τ p, σ p) : ℝ × ℝ) ∈ bandRect := fun p hp => by
    rw [hpairE p hp]
    exact hmaps hp
  have hinj' : InjOn (fun p : ℝ × ℝ => (τ p, σ p)) bandRect := fun p hp q hq hpq => by
    refine hinj hp hq ?_
    rw [← hpairE p hp, ← hpairE q hq]
    exact hpq
  have hD : ∀ p ∈ bandRect, ∀ v : ℝ × ℝ, fderiv ℝ τ p v = 0 → fderiv ℝ σ p v = 0 → v = 0 := by
    intro p hp v h1 h2
    have hdt : DifferentiableAt ℝ Et p := hEt.differentiable (by simp) p
    have hd : HasFDerivAt Et ((fderiv ℝ τ p).prod (fderiv ℝ σ p)) p := by
      have h3 := ((hτ.differentiable (by simp) p).hasFDerivAt).prodMk
        ((hσ.differentiable (by simp) p).hasFDerivAt)
      exact h3.congr_of_eventuallyEq (Eventually.of_forall fun q => (hpair q).symm)
    have h3 : fderivWithin ℝ E bandRect p = fderiv ℝ Et p := by
      rw [← hdt.fderivWithin (uniqueDiffOn_bandRect p hp)]
      exact fderivWithin_congr (fun q hq => (hEq q hq).symm) (hEq p hp).symm
    have h4 : fderivWithin ℝ E bandRect p v = fderivWithin ℝ E bandRect p 0 := by
      rw [h3, hd.fderiv, map_zero]
      exact Prod.ext h1 h2
    exact hder p hp h4
  have h0' : ∀ s ∈ Icc (-1 : ℝ) 1, τ (0, s) = 0 := fun s hs => by
    have hp : ((0, s) : ℝ × ℝ) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    exact (congrArg Prod.fst (hpairE _ hp)).trans (h0 s hs)
  have hmono' : StrictMonoOn (fun s => σ (0, s)) (Icc (-1) 1) := by
    refine hmono.congr fun s hs => ?_
    have hp : ((0, s) : ℝ × ℝ) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    exact (congrArg Prod.snd (hpairE _ hp)).symm
  have himg : (fun p : ℝ × ℝ => (τ p, σ p)) '' bandRect = E '' bandRect :=
    image_congr fun p hp => hpairE p hp
  have hopen' : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 →
      (fun p : ℝ × ℝ => (τ p, σ p)) '' bandRect ∈ 𝓝[bandRect] (τ p, σ p) := by
    intro p hp h1 h2
    rw [himg, hpairE p hp]
    exact hopen p hp h1 h2
  obtain ⟨lam, Θ, Θ', hlam0, hlam1, hΘ, hΘ', hm, hm', hl, hr, hnf, hid, hc1, hc2⟩ :=
    exists_diffeo_of_contDiff hτ hσ hR hinj' hD h0' hmono' hopen'
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1' : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨lam, Θ, Θ', hlam0, hlam1, hΘ, hΘ', hm, hm', hl, hr, fun t ht s hs => ?_, hid, ?_, ?_⟩
  · rw [hnf t ht s hs]
    exact hpairE _ ⟨⟨mul_nonneg hlam0.le ht.1,
      (mul_le_one₀ hlam1 ht.1 (ht.2.trans (by norm_num)))⟩, hs⟩
  · rw [← hpairE _ ⟨h00, hm1⟩, h0' _ hm1, hc1]
  · rw [← hpairE _ ⟨h00, h1'⟩, h0' _ h1', hc2]

end Skein
