/-
The self-linking number of a closed component.
-/
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.Analysis.GaussLinking.Monopole
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# The self-linking number of a closed component
-/

open Set Filter
open scoped ContDiff Topology

namespace FramedTangleB

open GaussLinking

/-! ### Pushing a family of closed curves off itself -/

/-- The Gram determinant of two vectors is positive when the second is not zero and the first is
not a multiple of it. -/
theorem gram_pos_of_ne_smul {a b : ℝ × ℝ × ℝ} (hb : b ≠ 0) (h : ∀ r : ℝ, a ≠ r • b) :
    0 < dot3 a a * dot3 b b - dot3 a b ^ 2 := by
  have hbb := dot3_self_pos hb
  have hne : a - (dot3 a b / dot3 b b) • b ≠ 0 := fun h0 => h _ (sub_eq_zero.1 h0)
  have hpos := dot3_self_pos hne
  have key : dot3 (a - (dot3 a b / dot3 b b) • b) (a - (dot3 a b / dot3 b b) • b) * dot3 b b =
      dot3 a a * dot3 b b - dot3 a b ^ 2 := by
    have e : ∀ r : ℝ, dot3 (a - r • b) (a - r • b) =
        dot3 a a - 2 * r * dot3 a b + r ^ 2 * dot3 b b := by
      intro r
      simp only [dot3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e]
    field_simp
    ring
  rw [← key]
  exact mul_pos hpos hbb

/-- The Gram determinant of a vector and a multiple of it vanishes. -/
theorem gram_smul_self (r : ℝ) (b : ℝ × ℝ × ℝ) :
    dot3 (r • b) (r • b) * dot3 b b - dot3 (r • b) b ^ 2 = 0 := by
  simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Pushing the curves of a smooth family of closed curves off themselves. Let `γ u` be
`1`-periodic curves with non-zero velocity, depending smoothly on `u`, that are injective on a
period for `u` between `a` and `b`, and let `ν u` be continuous `1`-periodic fields along them
that are nowhere tangent. Then there is a positive `ε₀` such that, for `u` between `a` and `b`
and `0 < ε ≤ ε₀`, the curve `γ u + ε • ν u` does not meet the curve `γ u`. -/
theorem exists_forall_pushOff_ne {γ ν : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ 2 fun p : ℝ × ℝ => γ p.1 p.2)
    (hν : Continuous fun p : ℝ × ℝ => ν p.1 p.2)
    (hγp : ∀ u t, γ u (t + 1) = γ u t) (hνp : ∀ u t, ν u (t + 1) = ν u t) {a b : ℝ}
    (hder : ∀ u ∈ Icc a b, ∀ t, deriv (γ u) t ≠ 0)
    (hinj : ∀ u ∈ Icc a b, ∀ t t', γ u t = γ u t' → ∃ n : ℤ, t' - t = n)
    (htan : ∀ u ∈ Icc a b, ∀ (t r : ℝ), ν u t ≠ r • deriv (γ u) t) :
    ∃ ε₀ > 0, ∀ u ∈ Icc a b, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ t t', γ u t + ε • ν u t ≠ γ u t' := by
  have hV : Continuous fun p : ℝ × ℝ => deriv (γ p.1) p.2 := continuous_deriv_family hγ
  have hγc : Continuous fun p : ℝ × ℝ => γ p.1 p.2 := hγ.continuous
  have hγd : ∀ u t, HasDerivAt (γ u) (deriv (γ u) t) t := fun u t => by
    have h1 : ContDiff ℝ 2 (γ u) :=
      hγ.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 fun t : ℝ => (u, t))
    exact (h1.differentiable (by norm_num) t).hasDerivAt
  -- periodicity under integer shifts
  have hγn : ∀ u t (n : ℤ), γ u (t + n) = γ u t := fun u t n => by
    have h := (show Function.Periodic (γ u) 1 from hγp u).int_mul n t
    rwa [mul_one] at h
  have hνn : ∀ u t (n : ℤ), ν u (t + n) = ν u t := fun u t n => by
    have h := (show Function.Periodic (ν u) 1 from hνp u).int_mul n t
    rwa [mul_one] at h
  -- the mean velocity between the parameters `t` and `t + h`
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ∀ q, D q =
      ∫ x in (0 : ℝ)..1, deriv (γ q.1) (q.2.1 + x * q.2.2) := ⟨_, fun _ => rfl⟩
  have hD : Continuous D := by
    have e : D = fun q : ℝ × ℝ × ℝ => ∫ x in (0 : ℝ)..1, deriv (γ q.1) (q.2.1 + x * q.2.2) :=
      funext hDdef
    rw [e]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ × ℝ) (x : ℝ) => deriv (γ q.1) (q.2.1 + x * q.2.2)) ?_ 0 1
    exact hV.comp ((continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp continuous_snd).comp continuous_fst).add
        (continuous_snd.mul ((continuous_snd.comp continuous_snd).comp continuous_fst))))
  have hD0 : ∀ u t, D (u, t, 0) = deriv (γ u) t := by
    intro u t
    rw [hDdef]
    simp
  have hDh : ∀ u t h, γ u (t + h) - γ u t = h • D (u, t, h) := by
    intro u t h
    have h1 : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => γ u (t + x * h))
        (h • deriv (γ u) (t + x * h)) x := by
      intro x _
      have hin : HasDerivAt (fun x : ℝ => t + x * h) h x := by
        simpa using ((hasDerivAt_id x).mul_const h).const_add t
      exact (hγd u (t + x * h)).scomp x hin
    have hc1 : Continuous fun x : ℝ => deriv (γ u) (t + x * h) :=
      hV.comp (f := fun x : ℝ => ((u, t + x * h) : ℝ × ℝ)) (by fun_prop)
    have hcont : Continuous fun x : ℝ => h • deriv (γ u) (t + x * h) := hc1.const_smul h
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hcont.intervalIntegrable 0 1)
    simp only [one_mul, zero_mul, add_zero] at h2
    rw [← h2, intervalIntegral.integral_smul, hDdef]
  -- near the diagonal the framing vector is not a multiple of the mean velocity
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > 0, ∀ u ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, ∀ h : ℝ, |h| < δ →
      0 < dot3 (ν u t) (ν u t) * dot3 (D (u, t, h)) (D (u, t, h)) -
        dot3 (ν u t) (D (u, t, h)) ^ 2 := by
    have hG : Continuous fun q : (ℝ × ℝ) × ℝ =>
        dot3 (ν q.1.1 q.1.2) (ν q.1.1 q.1.2) *
          dot3 (D (q.1.1, q.1.2, q.2)) (D (q.1.1, q.1.2, q.2)) -
        dot3 (ν q.1.1 q.1.2) (D (q.1.1, q.1.2, q.2)) ^ 2 := by
      have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => ν q.1.1 q.1.2 := hν.comp continuous_fst
      have h2 : Continuous fun q : (ℝ × ℝ) × ℝ => D (q.1.1, q.1.2, q.2) :=
        hD.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      exact ((continuous_dot3 h1 h1).mul (continuous_dot3 h2 h2)).sub
        ((continuous_dot3 h1 h2).pow 2)
    have hopen := isOpen_lt (continuous_const : Continuous fun _ : (ℝ × ℝ) × ℝ => (0 : ℝ)) hG
    obtain ⟨U, W, -, hW, hU, h0W, hUW⟩ := generalized_tube_lemma
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1))
      (isCompact_singleton : IsCompact ({0} : Set ℝ)) hopen (by
        rintro ⟨⟨u, t⟩, h⟩ ⟨⟨hu, -⟩, hh⟩
        obtain rfl : h = 0 := hh
        show 0 < dot3 (ν u t) (ν u t) * dot3 (D (u, t, 0)) (D (u, t, 0)) -
          dot3 (ν u t) (D (u, t, 0)) ^ 2
        rw [hD0]
        exact gram_pos_of_ne_smul (hder u hu t) (htan u hu t))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW 0 (h0W rfl)
    refine ⟨δ, hδ, fun u hu t ht h hh => ?_⟩
    exact hUW (show ((u, t), h) ∈ U ×ˢ W from ⟨hU ⟨hu, ht⟩, hball (by
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero])⟩)
  -- away from the diagonal the points of the curve are at a positive distance
  obtain ⟨m, hm, hfar⟩ : ∃ m > 0, ∀ u ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, ∀ h : ℝ, δ ≤ |h| →
      |h| ≤ 1 / 2 → m ≤ ‖γ u (t + h) - γ u t‖ := by
    set K : Set (ℝ × ℝ × ℝ) :=
      (Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) ∩ {q | δ ≤ |q.2.2|} with hK
    have hKc : IsCompact K :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
        (isClosed_le continuous_const (continuous_abs.comp (continuous_snd.comp continuous_snd)))
    have hf : Continuous fun q : ℝ × ℝ × ℝ => ‖γ q.1 (q.2.1 + q.2.2) - γ q.1 q.2.1‖ :=
      ((hγc.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).add
        (continuous_snd.comp continuous_snd)))).sub
        (hγc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).norm
    have hmemK : ∀ u ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, ∀ h : ℝ, δ ≤ |h| → |h| ≤ 1 / 2 →
        ((u, t, h) : ℝ × ℝ × ℝ) ∈ K := fun u hu t ht h h1 h2 =>
      ⟨⟨hu, ht, abs_le.1 h2⟩, h1⟩
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, one_pos, fun u hu t ht h h1 h2 => by
        have := hmemK u hu t ht h h1 h2
        rw [hKe] at this
        exact absurd this (notMem_empty _)⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hKc.exists_isMinOn hKne hf.continuousOn
      refine ⟨‖γ q₀.1 (q₀.2.1 + q₀.2.2) - γ q₀.1 q₀.2.1‖, norm_pos_iff.2 (sub_ne_zero.2 ?_),
        fun u hu t ht h h1 h2 => hmin (hmemK u hu t ht h h1 h2)⟩
      intro he
      obtain ⟨⟨hu, -, hh⟩, hh'⟩ := hq₀
      obtain ⟨n, hn⟩ := hinj q₀.1 hu _ _ he.symm
      have hn' : q₀.2.2 = n := by linarith
      have hlt : |(n : ℝ)| < 1 := by
        rw [← hn']
        exact lt_of_le_of_lt (abs_le.2 hh) (by norm_num)
      have hn0 : n = 0 := by
        have : |n| < 1 := by exact_mod_cast hlt
        exact Int.abs_lt_one_iff.1 this
      have hδ' : δ ≤ |q₀.2.2| := hh'
      rw [hn', hn0] at hδ'
      simp at hδ'
      linarith
  -- a bound for the framing vectors
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hν.continuousOn
  have hC' : 0 < max C 0 + 1 := by positivity
  refine ⟨m / (2 * (max C 0 + 1)), by positivity, fun u hu ε hε t t' he => ?_⟩
  -- reduce to parameters `t₀` in a period and `t₀ + h` with `|h| ≤ 1/2`
  obtain ⟨t₀, ht₀, hγt, hνt⟩ : ∃ t₀ ∈ Icc (0 : ℝ) 1, γ u t = γ u t₀ ∧ ν u t = ν u t₀ := by
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_, ?_⟩
    · conv_lhs => rw [← Int.fract_add_floor t]
      exact hγn u _ _
    · conv_lhs => rw [← Int.fract_add_floor t]
      exact hνn u _ _
  obtain ⟨h, hh, hγt'⟩ : ∃ h : ℝ, |h| ≤ 1 / 2 ∧ γ u t' = γ u (t₀ + h) := by
    refine ⟨t' - t₀ - round (t' - t₀), abs_sub_round _, ?_⟩
    have e : t' = t₀ + (t' - t₀ - round (t' - t₀)) + (round (t' - t₀) : ℤ) := by ring
    conv_lhs => rw [e]
    exact hγn u _ _
  rw [hγt, hνt, hγt'] at he
  have he' : ε • ν u t₀ = h • D (u, t₀, h) := by
    rw [← hDh, ← he]
    abel
  rcases lt_or_ge |h| δ with hlt | hge
  · -- near the diagonal
    have hpos := hnear u hu t₀ ht₀ h hlt
    have e2 : ν u t₀ = (h / ε) • D (u, t₀, h) := by
      rw [div_eq_inv_mul, mul_smul, ← he', smul_smul, inv_mul_cancel₀ hε.1.ne', one_smul]
    rw [e2, gram_smul_self] at hpos
    exact lt_irrefl _ hpos
  · -- away from the diagonal
    have h1 := hfar u hu t₀ ht₀ h hge hh
    have h2 : γ u (t₀ + h) - γ u t₀ = ε • ν u t₀ := by
      rw [← he]
      abel
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1] at h1
    have h3 : ‖ν u t₀‖ ≤ C := hC (u, t₀) ⟨hu, ht₀⟩
    have h4 : ε * ‖ν u t₀‖ ≤ m / (2 * (max C 0 + 1)) * (max C 0 + 1) :=
      mul_le_mul hε.2 (h3.trans ((le_max_left C 0).trans (by linarith))) (norm_nonneg _)
        (by positivity)
    have h5 : m / (2 * (max C 0 + 1)) * (max C 0 + 1) = m / 2 := by
      field_simp
    rw [h5] at h4
    linarith

/-- Along a smooth family of framed closed curves the Gauss linking integral of a curve with its
push-off does not change. Let `γ u` be `1`-periodic curves with non-zero velocity, injective on
a period for `u` between `a` and `b`, and `ν u` nowhere tangent `1`-periodic fields along them,
both depending smoothly on `u`. Then there is a positive `ε₀` such that, for `0 < ε ≤ ε₀`, the
Gauss linking integral of `γ u` and `γ u + ε • ν u` is the same for all `u` between `a` and
`b`. -/
theorem exists_forall_gaussLinking_pushOff_eq {γ ν : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ 2 fun p : ℝ × ℝ => γ p.1 p.2)
    (hν : ContDiff ℝ 2 fun p : ℝ × ℝ => ν p.1 p.2)
    (hγp : ∀ u t, γ u (t + 1) = γ u t) (hνp : ∀ u t, ν u (t + 1) = ν u t) {a b : ℝ}
    (hder : ∀ u ∈ Icc a b, ∀ t, deriv (γ u) t ≠ 0)
    (hinj : ∀ u ∈ Icc a b, ∀ t t', γ u t = γ u t' → ∃ n : ℤ, t' - t = n)
    (htan : ∀ u ∈ Icc a b, ∀ (t r : ℝ), ν u t ≠ r • deriv (γ u) t) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b,
      gaussLinking 1 (γ u) (fun t => γ u t + ε • ν u t) =
        gaussLinking 1 (γ u') (fun t => γ u' t + ε • ν u' t) := by
  obtain ⟨ε₀, hε₀, hne⟩ := exists_forall_pushOff_ne hγ hν.continuous hγp hνp hder hinj htan
  refine ⟨ε₀, hε₀, fun ε hε u hu u' hu' => ?_⟩
  exact gaussLinking_eq_of_disjoint_on_uIcc (c₁ := γ) (c₂ := fun u t => γ u t + ε • ν u t) hγ
    (hγ.add (hν.const_smul ε)) hγp (fun u t => by rw [hγp, hνp])
    (fun v hv s t h => hne v (uIcc_subset_Icc hu hu' hv) ε hε t s h.symm)

/-- The Gauss linking integral of a closed curve with its push-off by `ε` times a field along it
is the same for two values of `ε` when the push-off does not meet the curve for any value in
between. -/
theorem gaussLinking_pushOff_eq_of_forall_ne {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ 2 γ)
    (hν : ContDiff ℝ 2 ν) (hγp : ∀ t, γ (t + 1) = γ t) (hνp : ∀ t, ν (t + 1) = ν t) {ε ε' : ℝ}
    (hne : ∀ e ∈ uIcc ε ε', ∀ s t, γ s ≠ γ t + e • ν t) :
    gaussLinking 1 γ (fun t => γ t + ε • ν t) = gaussLinking 1 γ (fun t => γ t + ε' • ν t) :=
  gaussLinking_eq_of_disjoint_on_uIcc (c₁ := fun _ => γ) (c₂ := fun e t => γ t + e • ν t)
    (hγ.comp contDiff_snd)
    ((hγ.comp contDiff_snd).add (contDiff_fst.smul (hν.comp contDiff_snd)))
    (fun _ => hγp) (fun e t => by rw [hγp, hνp]) hne

/-! ### The self-linking number of a framed closed component -/

variable {a c : ℕ}

/-- The Gauss linking integral, divided by `4π`, of the `j`-th closed component of a framed
tangle and the curve obtained by pushing it off itself by `ε` times the framing vector. -/
noncomputable def pushOffLinking (T : FramedTangleB a c) (j : Fin c) (ε : ℝ) : ℝ :=
  gaussLinking 1 (T.circle j) (fun t => T.circle j t + ε • T.circleFrame j t) / (4 * Real.pi)

/-- The self-linking number of the `j`-th closed component of a framed tangle: the linking
number of the component with its push-off along the framing, computed by the Gauss integral for
all sufficiently small positive pushing distances (`FramedTangleB.eventually_pushOffLinking_eq`
shows that the value does not depend on the distance). -/
noncomputable def selfLinking (T : FramedTangleB a c) (j : Fin c) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (T.pushOffLinking j)

/-- A closed component of a framed tangle does not meet its push-offs along the framing by
small positive distances. -/
theorem exists_forall_circle_ne_pushOff (T : FramedTangleB a c) (j : Fin c) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ s t,
      T.circle j s ≠ T.circle j t + ε • T.circleFrame j t := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_forall_pushOff_ne (γ := fun _ => T.circle j)
    (ν := fun _ => T.circleFrame j) (a := 0) (b := 0)
    ((contDiff_infty.1 (T.circle_contDiff j) 2).comp contDiff_snd)
    ((T.circleFrame_contDiff j).continuous.comp continuous_snd)
    (fun _ => T.circle_periodic j) (fun _ => T.circleFrame_periodic j)
    (fun _ _ => T.circle_deriv_ne_zero j)
    (fun _ _ t t' e => by
      obtain ⟨n, hn⟩ := (T.circle_eq_imp e).2
      exact ⟨-n, by push_cast; linarith⟩)
    (fun _ _ t r => T.circleFrame_not_tangent j t r)
  exact ⟨ε₀, hε₀, fun ε hε s t e => h 0 (left_mem_Icc.2 le_rfl) ε hε t s e.symm⟩

/-- For all sufficiently small positive pushing distances the normalised Gauss integral of a
closed component and its push-off is the self-linking number of the component. -/
theorem eventually_pushOffLinking_eq (T : FramedTangleB a c) (j : Fin c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), T.pushOffLinking j ε = T.selfLinking j := by
  obtain ⟨ε₀, hε₀, hne⟩ := T.exists_forall_circle_ne_pushOff j
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), T.pushOffLinking j ε = T.pushOffLinking j ε₀ := by
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    unfold pushOffLinking
    rw [gaussLinking_pushOff_eq_of_forall_ne (contDiff_infty.1 (T.circle_contDiff j) 2)
      (contDiff_infty.1 (T.circleFrame_contDiff j) 2) (T.circle_periodic j)
      (T.circleFrame_periodic j) (ε := ε) (ε' := ε₀)]
    intro e he
    refine hne e ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (lt_min hε.1 hε₀) he.1
    · exact he.2.trans (max_le hε.2 le_rfl)
  have hlim : Tendsto (T.pushOffLinking j) (𝓝[>] (0 : ℝ)) (𝓝 (T.pushOffLinking j ε₀)) :=
    tendsto_const_nhds.congr' (hev.mono fun ε hε => hε.symm)
  have e : T.selfLinking j = T.pushOffLinking j ε₀ := hlim.limUnder_eq
  rw [e]
  exact hev

/-- Two framed closed components whose push-off linking integrals agree for all small positive
pushing distances have the same self-linking number. -/
theorem selfLinking_eq_of_eventually_eq {a' c' : ℕ} {T : FramedTangleB a c}
    {T' : FramedTangleB a' c'} {j : Fin c} {j' : Fin c'}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), T.pushOffLinking j ε = T'.pushOffLinking j' ε) :
    T.selfLinking j = T'.selfLinking j' := by
  obtain ⟨ε, h1, h2, h3⟩ :=
    ((T.eventually_pushOffLinking_eq j).and ((T'.eventually_pushOffLinking_eq j').and h)).exists
  rw [← h1, ← h2, h3]

/-- The self-linking number is the value of the normalised Gauss integral of a closed component
and its push-off at any pushing distance `ε₁ > 0` such that no push-off by a smaller positive
distance meets the component. -/
theorem selfLinking_eq_pushOffLinking (T : FramedTangleB a c) (j : Fin c) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hne : ∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ s t, T.circle j s ≠ T.circle j t + ε • T.circleFrame j t) :
    T.selfLinking j = T.pushOffLinking j ε₁ := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), T.pushOffLinking j ε = T.pushOffLinking j ε₁ := by
    filter_upwards [Ioc_mem_nhdsGT hε₁] with ε hε
    unfold pushOffLinking
    rw [gaussLinking_pushOff_eq_of_forall_ne (contDiff_infty.1 (T.circle_contDiff j) 2)
      (contDiff_infty.1 (T.circleFrame_contDiff j) 2) (T.circle_periodic j)
      (T.circleFrame_periodic j) (ε := ε) (ε' := ε₁)]
    intro e he
    refine hne e ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (lt_min hε.1 hε₁) he.1
    · exact he.2.trans (max_le hε.2 le_rfl)
  obtain ⟨ε, h1, h2⟩ := ((T.eventually_pushOffLinking_eq j).and hev).exists
  rw [← h1, h2]

/-! ### Invariance of the self-linking number -/

/-- A closed component of a framed tangle that is a closed component of another framed tangle in
another parametrisation, with the same framing vectors, has the same self-linking number: the
parametrisations differ by a map `ψ` of the line with `ψ (t + 1) = ψ t + 1`. -/
theorem selfLinking_eq_of_circle_comp {a' c' : ℕ} {T : FramedTangleB a c}
    {T' : FramedTangleB a' c'} {j : Fin c} {j' : Fin c'} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ1 : ∀ t, ψ (t + 1) = ψ t + 1) (hc : ∀ t, T'.circle j' t = T.circle j (ψ t))
    (hC : ∀ t, T'.circleFrame j' t = T.circleFrame j (ψ t)) :
    T'.selfLinking j' = T.selfLinking j := by
  obtain ⟨ε₀, hε₀, hne⟩ := T.exists_forall_circle_ne_pushOff j
  refine selfLinking_eq_of_eventually_eq ?_
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  have e1 : T'.circle j' = fun t => T.circle j (ψ t) := funext hc
  have e2 : (fun t => T'.circle j' t + ε • T'.circleFrame j' t) =
      fun t => T.circle j (ψ t) + ε • T.circleFrame j (ψ t) := by
    funext t
    rw [hc t, hC t]
  have key : gaussLinking 1 (fun t => T.circle j (ψ t))
      (fun t => T.circle j (ψ t) + ε • T.circleFrame j (ψ t)) =
      gaussLinking 1 (T.circle j) (fun s => T.circle j s + ε • T.circleFrame j s) :=
    gaussLinking_comp_reparam (c₁ := T.circle j)
      (c₂ := fun s => T.circle j s + ε • T.circleFrame j s) (φ₁ := ψ) (φ₂ := ψ)
      (contDiff_infty.1 (T.circle_contDiff j) 2)
      ((contDiff_infty.1 (T.circle_contDiff j) 2).add
        ((contDiff_infty.1 (T.circleFrame_contDiff j) 2).const_smul ε))
      (T.circle_periodic j)
      (fun t => by rw [T.circle_periodic j t, T.circleFrame_periodic j t])
      (hne ε hε) hψ hψ hψ1 hψ1
  show gaussLinking 1 (T'.circle j')
      (fun t => T'.circle j' t + ε • T'.circleFrame j' t) / (4 * Real.pi) =
    gaussLinking 1 (T.circle j) (fun s => T.circle j s + ε • T.circleFrame j s) / (4 * Real.pi)
  rw [e2, e1, key]

/-- A change of parametrisation of a framed tangle does not change the self-linking numbers of
its closed components. -/
theorem selfLinking_eq_of_isReparamVia {T T' : FramedTangleB a c} {σ : Equiv.Perm (Fin a)}
    {τ : Equiv.Perm (Fin c)} {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}
    (h : T.toTangleB.IsReparamVia T'.toTangleB σ τ φ ψ)
    (hC : ∀ j t, T'.circleFrame (τ j) t = T.circleFrame j (ψ j t)) (j : Fin c) :
    T'.selfLinking (τ j) = T.selfLinking j :=
  selfLinking_eq_of_circle_comp (contDiff_infty.1 (h.circle_diffeo j).contDiff 2)
    (h.circle_add_one j) (h.circle_eq j) (hC j)

/-- Along a smooth family of framed tangles the self-linking numbers of the closed components
are constant. -/
theorem IsSmoothFamily.selfLinking_eq {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F)
    (j : Fin c) (u u' : ℝ) : (F u).selfLinking j = (F u').selfLinking j := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_forall_gaussLinking_pushOff_eq
    (γ := fun u t => (F u).circle j t) (ν := fun u t => (F u).circleFrame j t)
    (a := min u u') (b := max u u')
    (contDiff_infty.1 (hF.1.2.2.2 j) 2) (contDiff_infty.1 (hF.2.2 j) 2)
    (fun u => (F u).circle_periodic j) (fun u => (F u).circleFrame_periodic j)
    (fun u _ => (F u).circle_deriv_ne_zero j)
    (fun u _ t t' e => by
      obtain ⟨n, hn⟩ := ((F u).circle_eq_imp e).2
      exact ⟨-n, by push_cast; linarith⟩)
    (fun u _ t r => (F u).circleFrame_not_tangent j t r)
  refine selfLinking_eq_of_eventually_eq ?_
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  unfold pushOffLinking
  rw [h ε hε u ⟨min_le_left _ _, le_max_left _ _⟩ u' ⟨min_le_right _ _, le_max_right _ _⟩]

/-- The image of a framed tangle under a stage of an ambient isotopy relative to its box has the
self-linking numbers of the framed tangle. -/
theorem selfLinking_stageImage (T : FramedTangleB a c) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox T.width T.height) H) (u : ℝ)
    (j : Fin c) : (T.stageImage H hH u).selfLinking j = T.selfLinking j := by
  have hfam : IsSmoothFamily fun s => T.stageImage H hH s :=
    ⟨⟨fun s => rfl, fun s => rfl,
      fun i => hH.1.comp (contDiff_fst.prodMk ((T.arc_contDiff i).comp contDiff_snd)),
      fun j => hH.1.comp (contDiff_fst.prodMk ((T.circle_contDiff j).comp contDiff_snd))⟩,
      fun i => contDiff_fderiv_stage hH.1 contDiff_fst ((T.arc_contDiff i).comp contDiff_snd)
        ((T.arcFrame_contDiff i).comp contDiff_snd),
      fun j => contDiff_fderiv_stage hH.1 contDiff_fst ((T.circle_contDiff j).comp contDiff_snd)
        ((T.circleFrame_contDiff j).comp contDiff_snd)⟩
  rw [hfam.selfLinking_eq j u 0]
  refine selfLinking_eq_of_circle_comp (ψ := fun t => t) contDiff_id (fun t => rfl)
    (fun t => hH.2.1 _) (fun t => ?_)
  show fderiv ℝ (H 0) (T.circle j t) (T.circleFrame j t) = T.circleFrame j t
  have e : H 0 = id := funext hH.2.1
  rw [e]
  simp

end FramedTangleB
