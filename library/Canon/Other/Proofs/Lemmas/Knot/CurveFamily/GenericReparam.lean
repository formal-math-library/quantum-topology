import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# General position of a link that follows another one

A link that near each of its parameters runs along another link, with the parameter changed
differentiably, is in general position if the other link is.

## Main results

* `Canon.Link.IsGeneric.of_follows`
-/

noncomputable section

open Filter Topology

namespace Canon.Link

/-- **General position passes to a link that follows one in general position.** -/
theorem IsGeneric.of_follows {M N : Link} (hN : N.IsGeneric)
    {e : Fin M.numComponents → Fin N.numComponents}
    (h : ∀ k t, ∃ T : ℝ → ℝ, DifferentiableAt ℝ T t ∧
      M.curve k =ᶠ[𝓝 t] fun u => N.curve (e k) (T u)) : M.IsGeneric := by
  have hpt : ∀ k t, ∃ t' c : ℝ, c ≠ 0 ∧ t' ∈ Set.Ico (0 : ℝ) 1 ∧
      M.curve k t = N.curve (e k) t' ∧
      deriv (M.shadow k) t = c • deriv (N.shadow (e k)) t' := by
    intro k t
    obtain ⟨T, hT, hev⟩ := h k t
    have hN' := ((N.smooth (e k)).differentiable (by simp) (T t)).hasDerivAt
    have hc := (hN'.scomp t hT.hasDerivAt).congr_of_eventuallyEq hev
    have hsh : M.shadow k =ᶠ[𝓝 t] fun u => N.shadow (e k) (T u) := hev.mono fun u hu => by
      simp [shadow, hu]
    have hd := (((N.contDiff_shadow_infty (e k)).differentiable (by simp) (T t)).hasDerivAt.scomp t
      hT.hasDerivAt).congr_of_eventuallyEq hsh
    refine ⟨Int.fract (T t), deriv T t, fun h0 => M.deriv_ne_zero k t ?_,
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
    · rw [hc.deriv, h0, zero_smul]
    · rw [hev.eq_of_nhds, ← N.curve_add_int (e k) (Int.fract (T t)) ⌊T t⌋, Int.fract_add_floor]
    · rw [hd.deriv, ← N.deriv_shadow_add_int (e k) (Int.fract (T t)) ⌊T t⌋,
        Int.fract_add_floor]
  choose t' c hc0 hmem hcurve hderiv using hpt
  have hsh : ∀ k t, M.shadow k t = N.shadow (e k) (t' k t) := fun k t => by
    simp [shadow, hcurve k t]
  let f : Fin M.numComponents × ℝ → Fin N.numComponents × ℝ := fun p => (e p.1, t' p.1 p.2)
  have hf : ∀ p q : Fin M.numComponents × ℝ, p.2 ∈ Set.Ico (0 : ℝ) 1 → q.2 ∈ Set.Ico (0 : ℝ) 1 →
      f p = f q → p = q := fun p q hp hq hpq => by
    simp only [f, Prod.mk.injEq] at hpq
    obtain ⟨hk, m, hm⟩ := M.eq_imp p.1 q.1 p.2 q.2 (by rw [hcurve, hcurve, hpq.1, hpq.2])
    have hm0 : m = 0 := by
      have : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith [hp.2, hq.1], by linarith [hp.1, hq.2]⟩
      have h1 : (-1 : ℤ) < m := by exact_mod_cast this.1
      have h2 : m < 1 := by exact_mod_cast this.2
      omega
    exact Prod.ext hk (by simp [hm, hm0])
  refine ⟨fun k t => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hne hpq => ?_⟩
  · rw [hderiv]
    exact smul_ne_zero (hc0 k t) (hN.immersed _ _)
  · rw [hsh, hsh] at hpq hpr
    rcases hN.double (f p) (f q) (f r) (hmem _ _) (hmem _ _) (hmem _ _) hpq hpr with h | h | h
    exacts [.inl (hf p q hp hq h), .inr (.inl (hf p r hp hr h)), .inr (.inr (hf q r hq hr h))]
  · rw [hsh, hsh] at hpq
    have := hN.transverse (f p) (f q) (hmem _ _) (hmem _ _) (fun h => hne (hf p q hp hq h)) hpq
    rw [hderiv, hderiv]
    simp only [planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    intro h0
    refine this ((mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (hc0 p.1 p.2) (hc0 q.1 q.2)))
    linear_combination h0

end Canon.Link

end
