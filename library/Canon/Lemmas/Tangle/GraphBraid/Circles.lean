/-
A tangle that lies on the strands of a braid of graphs has no closed components.
-/
import Canon.Lemmas.Tangle.GraphBraid.Basic
import Canon.Lemmas.Tangle.Components

/-!
# Tangles lying on a braid of graphs

`TangleB.IsGraphBraid.eq_zero_of_carrier_subset`: a tangle all of whose points lie on the strands
of a braid of graphs has no closed components. A closed component would stay on one strand near
its highest point, where its height is stationary, so its velocity would vanish there.
-/

open Set
open scoped ContDiff Topology

namespace TangleB

variable {n : ℕ} {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ}

/-- A tangle all of whose points lie on the strands of a braid of graphs has no closed
components. -/
theorem IsGraphBraid.eq_zero_of_carrier_subset (h : IsGraphBraid W H P) {a k : ℕ}
    {T : TangleB a k}
    (hT : ∀ p ∈ T.carrier, p.2.2 ∈ Icc (0 : ℝ) H ∧ ∃ i, (p.1, p.2.1) = P i p.2.2) : k = 0 := by
  by_contra hk
  obtain ⟨j⟩ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ × ℝ × ℝ, γ = T.circle j := ⟨_, rfl⟩
  have hcd : ContDiff ℝ ∞ γ := hγ ▸ T.circle_contDiff j
  have hdiff : Differentiable ℝ γ := hcd.differentiable (by simp)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => (γ t).2.2 := ⟨_, rfl⟩
  have hcont : Continuous f := hf ▸ hcd.continuous.snd.snd
  have hfract : ∀ t, f t = f (Int.fract t) := fun t => by
    rw [hf, hγ]
    show (T.circle j t).2.2 = (T.circle j (Int.fract t)).2.2
    rw [T.circle_fract]
  obtain ⟨tM, -, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    hcont.continuousOn
  have hMg : ∀ t, f t ≤ f tM := fun t => by
    rw [hfract t]
    exact hM ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hdM : deriv f tM = 0 := IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hMg)
  have hmem : ∀ t, γ t ∈ T.carrier := fun t =>
    Or.inr (Set.mem_iUnion.2 ⟨j, t, by rw [hγ]⟩)
  have hon : ∀ t, f t ∈ Icc (0 : ℝ) H ∧ ∃ i, ((γ t).1, (γ t).2.1) = P i (f t) := fun t => by
    rw [hf]
    exact hT _ (hmem t)
  obtain ⟨hz, i₀, hi₀⟩ := hon tM
  have hc1 : Continuous fun t => ((γ t).1, (γ t).2.1) :=
    hcd.continuous.fst.prodMk hcd.continuous.snd.fst
  -- near its highest point the curve stays on one strand
  have hev : ∀ᶠ t in 𝓝 tM, P i₀ (f t) = ((γ t).1, (γ t).2.1) := by
    have h2 : ∀ᶠ t in 𝓝 tM, ∀ i, i ≠ i₀ → ((γ t).1, (γ t).2.1) ≠ P i (f t) := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : i = i₀
      · exact Filter.Eventually.of_forall fun t hne => absurd hi hne
      · have hc2 : Continuous fun t => P i (f t) := (h.contDiff i).continuous.comp hcont
        have hne : ((γ tM).1, (γ tM).2.1) ≠ P i (f tM) := by
          rw [hi₀]
          exact fun e => hi (h.inj _ _ _ hz e.symm)
        have hopen : ∀ᶠ t in 𝓝 tM, ((γ t).1, (γ t).2.1) ≠ P i (f t) :=
          (isOpen_ne_fun hc1 hc2).mem_nhds hne
        exact hopen.mono fun t ht _ => ht
    refine h2.mono fun t ht => ?_
    obtain ⟨-, i, hi⟩ := hon t
    by_cases hii : i = i₀
    · rw [← hii]
      exact hi.symm
    · exact absurd hi (ht i hii)
  -- so its velocity vanishes there
  have hγd : HasDerivAt γ (deriv γ tM) tM := hdiff.differentiableAt.hasDerivAt
  have hfd : HasDerivAt f (deriv γ tM).2.2 tM := by
    rw [hf]
    exact hγd.snd.snd
  have h22 : (deriv γ tM).2.2 = 0 := by rw [← hdM, hfd.deriv]
  rw [h22] at hfd
  have hPd : HasDerivAt (fun t => P i₀ (f t)) 0 tM := by
    have hP := (((h.contDiff i₀).differentiable (by simp)).differentiableAt
      (x := f tM)).hasFDerivAt
    have h3 := hP.comp_hasDerivAt tM hfd
    rw [map_zero] at h3
    exact h3
  have hγ12 : HasDerivAt (fun t => ((γ t).1, (γ t).2.1)) ((deriv γ tM).1, (deriv γ tM).2.1) tM :=
    hγd.fst.prodMk hγd.snd.fst
  have h12 := (hPd.congr_of_eventuallyEq (hev.mono fun t ht => ht.symm)).unique hγ12
  have h0 : deriv γ tM = 0 :=
    Prod.ext (congrArg Prod.fst h12).symm
      (Prod.ext (congrArg Prod.snd h12).symm h22)
  exact T.circle_deriv_ne_zero j tM (hγ ▸ h0)

end TangleB
