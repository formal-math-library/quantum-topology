/-
The linking integral of a single ribbon over the centre of the square with its push-offs does
not depend on the way the ribbon is run through.
-/
import Canon.Lemmas.RibbonGraph.TwistIsotopy
import Canon.Lemmas.Analysis.ArcInverse

/-!
# The twist of a single ribbon is determined by its figure

A figure that is a single framed ribbon over the centre of the square has one linking integral
with its small push-offs along the framing, whatever curve and framing field are used to run
through it (`RibbonGraphB.Twist.hasTwist_unique`).

Two ways `(c, v)` and `(c', v')` of running through one figure differ by a change of parameter
`φ` of `[0, 1]`, smooth because `c` has a smooth left inverse, and with positive derivative
because the tangent directions of the figure are the same; and `v'` is, up to a positive factor
and a multiple of the velocity, the field `v ∘ φ`.  The linking integral is constant along the
family of framed arcs `(c ∘ φ_u, v ∘ φ_u)`, `φ_u = (1 - u) id + u φ`, and along the family
`(c', (1 - u) (v ∘ φ) + u v')`.
-/

open CategoryTheory Set
open scoped ContDiff Topology

universe v u

namespace GaussLinking

/-- A framed arc stays a framed arc under a change of parameter that fixes `0` and `1` and has
positive derivative on `[0, 1]`, the field following the change. -/
theorem IsFramedArc.comp_of_forall_mem_Icc {c v : ℝ → ℝ × ℝ × ℝ} (h : IsFramedArc c v)
    (hc : Differentiable ℝ c) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hφ' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    IsFramedArc (fun t => c (φ t)) fun t => v (φ t) := by
  have hmono : StrictMonoOn φ (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hφ.continuous.continuousOn
      fun t ht => hφ' t (interior_subset ht)
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨h0 ▸ hmono.monotoneOn h0m ht ht.1, h1 ▸ hmono.monotoneOn ht h1m ht.2⟩
  have hφe : ∀ e : ℝ, e = 0 ∨ e = 1 → φ e = e ∧ e ∈ Icc (0 : ℝ) 1 := by
    rintro e (rfl | rfl)
    · exact ⟨h0, h0m⟩
    · exact ⟨h1, h1m⟩
  refine ⟨fun s hs t ht hst => hmono.injOn hs ht (h.injOn (hmem s hs) (hmem t ht) hst),
    fun t ht => ?_, by simp only [h0, h.frame_zero], by simp only [h1, h.frame_one],
    by simp only [h0, h.snd_zero], by simp only [h1, h.snd_one],
    fun t ht => h.abs_snd_lt _ (hmem t ht), fun t ht e he e1 e3 => ?_⟩
  · have hd : deriv (fun t => c (φ t)) t = deriv φ t • deriv c (φ t) :=
      ((hc (φ t)).hasDerivAt.scomp t (hφ t).hasDerivAt).deriv
    have hind := h.indep (φ t) (hmem t ht)
    have hx : deriv c (φ t) ≠ 0 := hind.ne_zero 0
    rw [hd, LinearIndependent.pair_iff' (smul_ne_zero (hφ' t ht).ne' hx)]
    intro b hb
    rw [smul_smul] at hb
    exact (LinearIndependent.pair_iff' hx).1 hind _ hb
  · obtain ⟨hee, hem⟩ := hφe e he
    rw [hee] at e1 e3
    exact hmono.injOn ht hem ((h.eq_of_line (φ t) (hmem t ht) e he e1 e3).trans hee.symm)

end GaussLinking

namespace RibbonGraphB.Twist

variable {C : Type u} [Category.{v} C]

/-- The linear part of the quarter turn commutes with the multiplication by a number. -/
theorem turnL_smul (a : ℝ) (w : ℝ × ℝ × ℝ) : turnL (a • w) = a • turnL w := by
  simp only [turnL, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, mul_neg]

/-- The quarter turn is continuously differentiable. -/
theorem contDiff_turn : ContDiff ℝ 1 turn := by
  unfold turn
  fun_prop

/-- The linear part of the quarter turn is continuously differentiable. -/
theorem contDiff_turnL : ContDiff ℝ 1 turnL := by
  unfold turnL
  fun_prop

/-- The linking integral of a single ribbon over the centre of the square with its push-offs
does not depend on the way the ribbon is run through: a figure has at most one such value. -/
theorem hasTwist_unique {F : Figure C} {L L' : ℝ} (h : HasTwist F L) (h' : HasTwist F L') :
    L = L' := by
  obtain ⟨c, v, X, d, hp, hF, ε₀, hε₀, hL⟩ := h
  obtain ⟨c', v', X', d', hp', hF', ε₀', hε₀', hL'⟩ := h'
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcd : Differentiable ℝ c := hp.contDiff.differentiable (by simp)
  have hcd' : Differentiable ℝ c' := hp'.contDiff.differentiable (by simp)
  have hturn : ∀ γ : ℝ → ℝ × ℝ × ℝ, Differentiable ℝ γ → ∀ s,
      deriv (fun s => turn (γ s)) s = turnL (deriv γ s) :=
    fun γ hγ s => (hasDerivAt_turn (hγ s).hasDerivAt).deriv
  have hturnd : ∀ γ : ℝ → ℝ × ℝ × ℝ, Differentiable ℝ γ →
      Differentiable ℝ fun s => turn (γ s) :=
    fun γ hγ s => (hasDerivAt_turn (hγ s).hasDerivAt).differentiableAt
  have hinj : InjOn c (Icc 0 1) := fun s hs t ht hst =>
    hp.isFramedArc.injOn hs ht (congrArg turn hst)
  have hind : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![turnL (deriv c s), turnL (v s)] := by
    intro s hs
    have := hp.isFramedArc.indep s hs
    rwa [hturn c hcd] at this
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, deriv c s ≠ 0 := by
    intro s hs hzero
    have := (hind s hs).ne_zero 0
    simp only [Matrix.cons_val_zero] at this
    rw [hzero] at this
    exact this (by simp [turnL])
  obtain ⟨σ, hσ, hσc⟩ := ArcInverse.exists_contDiff_leftInverse hp.contDiff hinj hne
  -- the two descriptions of the figure
  have hset : (ribbonFigure c v X d).1 = (ribbonFigure c' v' X' d').1 := by rw [← hF, ← hF']
  have key : ∀ s' ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
      c' s' = c s ∧ outward d' • deriv c' s' = (a * outward d) • deriv c s ∧
        v' s' = b • v s + e • deriv c s := by
    intro s' hs'
    have hmem : (c' s', (1 * outward d') • deriv c' s', (1 : ℝ) • v' s' + (0 : ℝ) • deriv c' s',
        X') ∈ (ribbonFigure c v X d).1 := by
      rw [hset]
      exact ⟨s', hs', 1, one_pos, 1, one_pos, 0, rfl⟩
    obtain ⟨s, hs, a, ha, b, hb, e, heq⟩ := hmem
    simp only [Prod.mk.injEq, one_mul, one_smul, zero_smul, add_zero] at heq
    exact ⟨s, hs, a, ha, b, hb, e, heq.1, heq.2.1, heq.2.2.1⟩
  -- the change of parameter
  set φ : ℝ → ℝ := fun t => σ (c' t) with hφdef
  have hφs : ContDiff ℝ ∞ φ := hσ.comp hp'.contDiff
  have hφd : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hφmem : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc (0 : ℝ) 1 ∧ c (φ t) = c' t := by
    intro t ht
    obtain ⟨s, hs, -, -, -, -, -, hcs, -, -⟩ := key t ht
    have hφt : φ t = s := by
      change σ (c' t) = s
      rw [hcs, hσc s hs]
    rw [hφt]
    exact ⟨hs, hcs.symm⟩
  have hφ0 : φ 0 = 0 := by
    change σ (c' 0) = 0
    rw [hp'.start, ← hp.start]
    exact hσc 0 h0m
  have hφ1 : φ 1 = 1 := by
    change σ (c' 1) = 1
    rw [hp'.finish, ← hp.finish]
    exact hσc 1 h1m
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, deriv c' t = deriv φ t • deriv c (φ t) := by
    have hcont1 : Continuous (deriv c') := hp'.contDiff.continuous_deriv (by simp)
    have hcont2 : Continuous fun t => deriv φ t • deriv c (φ t) :=
      (hφs.continuous_deriv (by simp)).smul
        ((hp.contDiff.continuous_deriv (by simp)).comp hφd.continuous)
    have hIoo : EqOn (deriv c') (fun t => deriv φ t • deriv c (φ t)) (Ioo 0 1) := by
      intro t ht
      have hev : c' =ᶠ[𝓝 t] fun t => c (φ t) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
        exact ((hφmem τ ⟨hτ.1.le, hτ.2.le⟩).2).symm
      rw [hev.deriv_eq]
      exact ((hcd (φ t)).hasDerivAt.scomp t (hφd t).hasDerivAt).deriv
    exact hIoo.of_subset_closure hcont1.continuousOn hcont2.continuousOn Ioo_subset_Icc_self
      (by rw [closure_Ioo zero_ne_one])
  have hsign : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), deriv φ t = a * (outward d * outward d') := by
    intro t ht
    obtain ⟨s, hs, a, ha, b, hb, e, hcs, htan, -⟩ := key t ht
    have hs' : s = φ t := hinj hs (hφmem t ht).1 (hcs.symm.trans (hφmem t ht).2.symm)
    subst hs'
    rw [hderiv t ht, smul_smul] at htan
    have hmul := smul_left_injective ℝ (hne (φ t) (hφmem t ht).1) htan
    have hd' : outward d' * outward d' = 1 := by cases d' <;> simp [outward]
    refine ⟨a, ha, ?_⟩
    calc deriv φ t = outward d' * (outward d' * deriv φ t) := by rw [← mul_assoc, hd', one_mul]
      _ = outward d' * (a * outward d) := by rw [hmul]
      _ = a * (outward d * outward d') := by ring
  have hprod : outward d * outward d' = 1 ∨ outward d * outward d' = -1 := by
    cases d <;> cases d' <;> simp [outward]
  have hφpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t := by
    rcases hprod with h1 | h1
    · intro t ht
      obtain ⟨a, ha, e⟩ := hsign t ht
      rw [e, h1, mul_one]
      exact ha
    · exfalso
      have hneg : ∀ t ∈ interior (Icc (0 : ℝ) 1), deriv φ t < 0 := by
        intro t ht
        obtain ⟨a, ha, e⟩ := hsign t (interior_subset ht)
        rw [e, h1]
        linarith
      have hanti := strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1)
        hφd.continuous.continuousOn hneg
      have hlt := hanti h0m h1m zero_lt_one
      rw [hφ0, hφ1] at hlt
      linarith
  have hframe : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ e : ℝ,
      v' t = b • v (φ t) + e • deriv c (φ t) := by
    intro t ht
    obtain ⟨s, hs, a, ha, b, hb, e, hcs, -, hfr⟩ := key t ht
    have hs' : s = φ t := hinj hs (hφmem t ht).1 (hcs.symm.trans (hφmem t ht).2.symm)
    subst hs'
    exact ⟨b, hb, e, hfr⟩
  have hconv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p : ℝ, 0 < p → 0 < 1 - u + u * p := by
    intro u hu p hp0
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · rw [h1]
      simpa using hp0
    · have := mul_nonneg hu.1 hp0.le
      linarith
  have hc1 : ContDiff ℝ 1 c := hp.contDiff.of_le (by simp)
  have hc1' : ContDiff ℝ 1 c' := hp'.contDiff.of_le (by simp)
  have hv1 : ContDiff ℝ 1 v := hp.contDiff_frame.of_le (by simp)
  have hv1' : ContDiff ℝ 1 v' := hp'.contDiff_frame.of_le (by simp)
  have hφ1c : ContDiff ℝ 1 φ := hφs.of_le (by simp)
  -- the first family: the change of parameter
  have hΦs : ContDiff ℝ 1 fun p : ℝ × ℝ => (1 - p.1) * p.2 + p.1 * φ p.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hφ1c.comp contDiff_snd))
  have hfam1 : ∀ u ∈ Icc (0 : ℝ) 1,
      GaussLinking.IsFramedArc (fun t => turn (c ((1 - u) * t + u * φ t)))
        fun t => turnL (v ((1 - u) * t + u * φ t)) := by
    intro u hu
    have hΦd : Differentiable ℝ fun t => (1 - u) * t + u * φ t :=
      ((differentiable_const _).mul differentiable_id).add ((differentiable_const _).mul hφd)
    have hΦderiv : ∀ t, deriv (fun t => (1 - u) * t + u * φ t) t = 1 - u + u * deriv φ t := by
      intro t
      have e1 : HasDerivAt (fun t => (1 - u) * t) ((1 - u) * 1) t :=
        (hasDerivAt_id t).const_mul (1 - u)
      have e2 : HasDerivAt (fun t => u * φ t) (u * deriv φ t) t :=
        (hφd t).hasDerivAt.const_mul u
      have e3 : HasDerivAt (fun t => (1 - u) * t + u * φ t) ((1 - u) * 1 + u * deriv φ t) t :=
        e1.add e2
      rw [e3.deriv, mul_one]
    exact hp.isFramedArc.comp_of_forall_mem_Icc (hturnd c hcd) hΦd
      (fun t ht => by
        rw [hΦderiv]
        exact hconv u hu _ (hφpos t ht))
      (by simp [hφ0]) (by rw [hφ1]; ring)
  obtain ⟨ε₁, hε₁, hfam1eq⟩ := GaussLinking.exists_pos_forall_pushLinking_eq
    (c := fun u t => turn (c ((1 - u) * t + u * φ t)))
    (v := fun u t => turnL (v ((1 - u) * t + u * φ t)))
    (contDiff_turn.comp (hc1.comp hΦs)) (contDiff_turnL.comp (hv1.comp hΦs)) hfam1
  -- the second family: the change of the field
  have hfam2 : ∀ u ∈ Icc (0 : ℝ) 1, GaussLinking.IsFramedArc (fun t => turn (c' t))
      fun t => (1 - u) • turnL (v (φ t)) + u • turnL (v' t) := by
    intro u hu
    have hA := hp'.isFramedArc
    have hz : turnL (v 0) = (0, -1, 0) := hp.isFramedArc.frame_zero
    have hz' : turnL (v' 0) = (0, -1, 0) := hA.frame_zero
    have ho : turnL (v 1) = (0, -1, 0) := hp.isFramedArc.frame_one
    have ho' : turnL (v' 1) = (0, -1, 0) := hA.frame_one
    refine ⟨hA.injOn, fun t ht => ?_, ?_, ?_, hA.snd_zero, hA.snd_one, hA.abs_snd_lt,
      hA.eq_of_line⟩
    · obtain ⟨b, hb, e, hfr⟩ := hframe t ht
      have hi := hind (φ t) (hφmem t ht).1
      rw [hturn c' hcd', hderiv t ht, hfr]
      rw [LinearIndependent.pair_iff] at hi ⊢
      intro x y hxy
      simp only [turnL_add_smul, turnL_smul] at hxy
      have hκ := hconv u hu b hb
      obtain ⟨e1, e2⟩ := hi (x * deriv φ t + y * (u * e)) (y * (1 - u + u * b)) (by
        rw [← hxy]
        module)
      have hy : y = 0 := (mul_eq_zero.1 e2).resolve_right hκ.ne'
      rw [hy, zero_mul, add_zero] at e1
      exact ⟨(mul_eq_zero.1 e1).resolve_right (hφpos t ht).ne', hy⟩
    · simp only [hφ0, hz, hz', ← add_smul, sub_add_cancel, one_smul]
    · simp only [hφ1, ho, ho', ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨ε₂, hε₂, hfam2eq⟩ := GaussLinking.exists_pos_forall_pushLinking_eq
    (c := fun _ t => turn (c' t))
    (v := fun u t => (1 - u) • turnL (v (φ t)) + u • turnL (v' t))
    (contDiff_turn.comp (hc1'.comp contDiff_snd))
    (((contDiff_const.sub contDiff_fst).smul
      (contDiff_turnL.comp (hv1.comp (hφ1c.comp contDiff_snd)))).add
      (contDiff_fst.smul (contDiff_turnL.comp (hv1'.comp contDiff_snd)))) hfam2
  -- the chain of equalities at one small amount of push-off
  set ε := min (min ε₀ ε₀') (min ε₁ ε₂) with hε
  have hεpos : 0 < ε := lt_min (lt_min hε₀ hε₀') (lt_min hε₁ hε₂)
  have hm0 : ε ∈ Ioc (0 : ℝ) ε₀ := ⟨hεpos, (min_le_left _ _).trans (min_le_left _ _)⟩
  have hm0' : ε ∈ Ioc (0 : ℝ) ε₀' := ⟨hεpos, (min_le_left _ _).trans (min_le_right _ _)⟩
  have hm1 : ε ∈ Ioc (0 : ℝ) ε₁ := ⟨hεpos, (min_le_right _ _).trans (min_le_left _ _)⟩
  have hm2 : ε ∈ Ioc (0 : ℝ) ε₂ := ⟨hεpos, (min_le_right _ _).trans (min_le_right _ _)⟩
  have e1 := hfam1eq 0 h0m 1 h1m ε hm1 ε hm1
  have e2 := hfam2eq 0 h0m 1 h1m ε hm2 ε hm2
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at e1
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at e2
  have e3 : GaussLinking.pushLinking (fun t => turn (c' t)) (fun t => turnL (v (φ t))) ε =
      GaussLinking.pushLinking (fun t => turn (c (φ t))) (fun t => turnL (v (φ t))) ε :=
    GaussLinking.pushLinking_congr (hturnd (fun t => c (φ t)) (hcd.comp hφd)) (hturnd c' hcd')
      (fun t ht => by
        change turn (c' t) = turn (c (φ t))
        rw [(hφmem t ht).2])
      (fun t _ => rfl) ε
  rw [← hL ε hm0, ← hL' ε hm0', e1, ← e3, e2]

end RibbonGraphB.Twist
