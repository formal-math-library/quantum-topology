import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentTriple

/-!
# The top passing an event of a level

An event of a level of a sweep slope is a double point of the rest or a simple critical point of
the level, so that every passage of it over a small disc has a slide stretch.

## Main results

* `Link.FarArc.IsSweepSlope.eventually_exists_slide`.
-/

noncomputable section

open Set Function Filter
open scoped Topology Real

namespace Canon

namespace Link.FarArc

variable {L : Link} {F : L.FarArc} {a b e c : ℝ} {q : ℝ × ℝ}

/-- A passage of an event over a small disc has a stretch in which the top slides. -/
theorem IsSweepSlope.eventually_exists_slide (hS : F.IsSweepSlope e) (hT : F.IsTurnPair a b)
    (hL : L.IsGeneric) (hq : F.IsLevelEvent e c q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (h : F.IsBend π θ d) (s₀ s₁ τ : ℝ),
      F.IsPassage θ d e c q r s₀ s₁ τ →
        ∃ u v, s₀ ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ s₁ ∧ F.IsSlideStretch a b h u v := by
  have hqR := hS.abs_fst_lt hL hq
  obtain ⟨i, t, ht, hqt, hc, hev⟩ := hq
  by_cases hd : ∃ p : Fin L.numComponents × ℝ, ¬F.OnArc p.1 p.2 ∧ ¬SameParam (i, t) p ∧
      L.shadow p.1 p.2 = q
  · obtain ⟨p, hp, hne, hpq⟩ := hd
    have hcp : F.levelCoord e p.1 p.2 = c := by
      rw [← hc, levelCoord_eq, levelCoord_eq, hpq, hqt]
    have h₁ := hS.deriv_ne_zero_of_double (i, t) p ht hp hne (hqt.trans hpq.symm)
    have h₂ := hS.deriv_ne_zero_of_double p (i, t) hp ht (fun h => hne h.symm)
      (hpq.trans hqt.symm)
    rcases lt_trichotomy (L.curve p.1 p.2 2) (L.curve i t 2) with h | h | h
    · exact hT.eventually_exists_slide_of_double hL (v := (i, t)) (v' := p) ht hp hqt hpq h hqR hc
        h₁ h₂
    · refine absurd ?_ hne
      obtain ⟨hi, k, hk⟩ := L.eq_imp i p.1 t p.2 (by
        obtain ⟨e₀, e₁⟩ := Prod.ext_iff.1 (hqt.trans hpq.symm)
        ext l
        fin_cases l
        exacts [e₀, e₁, h.symm])
      exact ⟨hi, k, hk⟩
    · exact hT.eventually_exists_slide_of_double hL (v := p) (v' := (i, t)) hp ht hpq hqt h hqR hcp
        h₂ h₁
  · push Not at hd
    have h₁ : deriv (F.levelCoord e i) t = 0 :=
      hev.resolve_right fun ⟨p, hp, hne, hpq⟩ => hd p hp hne hpq
    exact hT.eventually_exists_slide_of_tangency hL ht hqt hqR hc h₁ (hS.second_ne_zero i t ht h₁)
      fun j t' hj hjq => by_contra fun hne => hd (j, t') hj hne hjq

end Link.FarArc

end Canon

end
