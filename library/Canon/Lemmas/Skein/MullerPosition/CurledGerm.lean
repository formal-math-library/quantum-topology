/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.TwistedGerm
import Canon.Lemmas.Skein.Wall.TwistCurlThin

/-!
# The turns traded for curls

Every window with one turn of a twisted germ is replaced by a vertical ribbon over a curl, so
that the germ is a vertical ribbon near all its cores.

## Main definitions and results

* `Skein.KRel.curlForm ν h`: the ribbon over the curl.
* `Skein.KRel.IsTangleGerm.exists_curledGerm`: the germ.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Manifold

noncomputable section

namespace Skein.KRel

/-- The vertical ribbon over the curl of the sense `ν` on the first axis with the heights `h`. -/
def curlForm (ν : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[curlFst p.1, ν * curlSnd p.1, h (curlFst p.1) + curlHeight 1 p.1 + p.2]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n m : ℕ} {X : Set S}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The turns traded for curls.**  A germ with generic shadows and vertical ends has thin bands
isotopic to those of a germ which is vertical near its cores, has the same cores off finitely
many windows, and is a curl in each of them. -/
theorem IsTangleGerm.exists_curledGerm [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) (hgen : IsGenericShadows c a) {w : ℝ} (hw : 0 < w)
    (hw4 : w ≤ 1 / 4)
    (hvert : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w ∨ 1 - w ≤ t → ∀ s,
      a j (t, s) = ((a j (t, 0)).1, (a j (t, 0)).2 + s)) (L : Type*) :
    ∃ (N : Fin n ⊕ Fin m → ℤ) (σ ℓ : TurnIndex N → ℝ)
      (e : TurnIndex N → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ : TurnIndex N → EuclideanSpace ℝ (Fin 3) → S × ℝ) (ν : TurnIndex N → ℝ)
      (h : TurnIndex N → ℝ → ℝ) (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
      (τ : ℝ),
      IsTurnWindows o c a (fun i : TurnIndex N => i.1) σ ℓ e ψ ∧
      (∀ i, 1 / 4 ≤ σ i - 4 * ℓ i ∧ σ i + 4 * ℓ i ≤ 3 / 4) ∧
      (∀ i, |ν i| = 1) ∧
      IsTangleGerm (𝓡∂ 2) X c' a' ∧ ThinIsotopic (𝓡∂ 2) X L c c' a a' ∧
      (∀ i : TurnIndex N,
        IsWindowForm c' a' i.1 (σ i) (ℓ i) (ψ i) (curlForm (ν i) (h i)) ∧
        IsAloneOver c' a' (e i) i.1 (σ i) (ℓ i)) ∧
      (∀ k, ∀ t ∈ coreDom (n := n) (m := m) k,
        (∀ i : TurnIndex N, ¬∃ s' ∈ Icc (σ i - 2 * ℓ i) (σ i + 2 * ℓ i), SameParam k i.1 t s') →
        core c' a' k t = core c a k t) ∧
      0 < τ ∧ ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t, |t| ≤ τ →
        Sum.elim c' a' k (s, t) = ((core c' a' k s).1, (core c' a' k s).2 + t) := by
  obtain ⟨N, σ, ℓ, e, ψ, ν, h, c₁, a₁, hW, hmarg, hνh, hg₁, hfr, hform, hoff₁⟩ :=
    hg.exists_twistedGerm o hgen hw hw4 hvert
  have hℓ : ∀ i, 0 < ℓ i := fun i => (hW.window i).len_pos
  obtain ⟨c₂, a₂, hg₂, hiso, hoff, hform₂, hal⟩ := hW.exists_modify hg hg₁
    (M₀ := fun i => twistForm (ν i) (h i)) (M₁ := fun i => curlForm (ν i) (h i))
    (fun i => (hform i).1) (fun i => (hform i).2)
    (P := fun c₂ a₂ => ThinIsotopic (𝓡∂ 2) X L c₁ c₂ a₁ a₂)
    (thinIsotopic_of_eq_near one_pos fun _ _ _ _ _ => rfl)
    (fun i c₂ a₂ hg₂ hiso hf hal => by
      obtain ⟨τ, hτ, hf⟩ := hf
      have hψ := (hW.window i).wallChart
      have h8 := (hW.window i).len_lt
      obtain ⟨hνi, hhi⟩ := hνh i
      obtain ⟨c₃, a₃, hg₃, hoff₃, hf₃, -, hiso₃⟩ :=
        exists_thinIsotopic_curl (L := L) hψ hg₂ (s₀ := σ i) (ℓ := ℓ i) (k₀ := i.1) (d := 0)
          (ν := ν i) (ε := ν i) (η := 1) (h := h i) (θ := rampTurn) hhi (hℓ i)
          (by linarith [hℓ i]) hτ hνi
          (by rw [← abs_mul_abs_self, hνi]; norm_num) one_pos
          (fun t ht => by
            have hx : (t - σ i) / ℓ i ∈ Icc (-4 : ℝ) 4 := by
              rw [mem_Icc, le_div_iff₀ (hℓ i), div_le_iff₀ (hℓ i)]
              constructor <;> linarith [ht.1, ht.2, hℓ i]
            simpa [mul_div_cancel₀ _ (hℓ i).ne'] using ((hW.window i).mem_interior hx).2)
          (fun k t ht hm => by
            simp only [zero_sub, zero_add] at hm ⊢
            exact hal.of_core_mem hψ ht hm)
          contDiff_rampTurn (fun x hx => rampTurn_of_le (by simpa using hx))
          (fun x hx => rampTurn_of_ge (by simpa using hx))
          fun x hx t ht => hf x (by simpa using hx) t ht
      refine ⟨c₃, a₃, hg₃, ?_, ⟨τ / 81, by positivity, fun x hx t ht => ?_⟩,
        hiso.trans hg₂ hiso₃⟩
      · rw [show σ i - 2 * ℓ i = σ i + ℓ i * (0 - 2) by ring,
          show σ i + 2 * ℓ i = σ i + ℓ i * (0 + 2) by ring]
        exact hoff₃
      · rw [hf₃ x (by simpa using hx) t ht]
        simp [curlForm])
  -- off the inner windows nothing but the band has changed
  have hoff₂ : ∀ k, ∀ t ∈ coreDom (n := n) (m := m) k,
      (∀ i : TurnIndex N, ¬∃ s' ∈ Icc (σ i - 2 * ℓ i) (σ i + 2 * ℓ i), SameParam k i.1 t s') →
      ∀ u, Sum.elim c₂ a₂ k (t, u) = ((core c a k t).1, (core c a k t).2 + u) :=
    fun k t ht hn u => (hoff k t ht hn u).trans (hoff₁ k t ht hn u)
  have hcore : ∀ k, ∀ t ∈ coreDom (n := n) (m := m) k,
      (∀ i : TurnIndex N, ¬∃ s' ∈ Icc (σ i - 2 * ℓ i) (σ i + 2 * ℓ i), SameParam k i.1 t s') →
      core c₂ a₂ k t = core c a k t := fun k t ht hn => by
    rw [core_eq_sumElim, hoff₂ k t ht hn 0, add_zero]
  choose τs hτs hf₂ using hform₂
  obtain ⟨τ, hτ, hτle⟩ : ∃ τ : ℝ, 0 < τ ∧ ∀ i, τ ≤ τs i := by
    rcases isEmpty_or_nonempty (TurnIndex N) with hN | hN
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min τs
      exact ⟨τs i₀, hτs i₀, hi₀⟩
  refine ⟨N, σ, ℓ, e, ψ, ν, h, c₂, a₂, τ, hW, hmarg, fun i => (hνh i).1, hg₂,
    hfr.thinIsotopic.trans hg₁ hiso, fun i => ⟨⟨τs i, hτs i, hf₂ i⟩, hal i⟩, hcore, hτ,
    fun k s hs t ht => ?_⟩
  by_cases hin : ∃ i : TurnIndex N, ∃ s' ∈ Icc (σ i - 2 * ℓ i) (σ i + 2 * ℓ i),
      SameParam k i.1 s s'
  · obtain ⟨i, s', hs', hsame⟩ := hin
    obtain ⟨y, hy, rfl⟩ := (hW.window i).exists_coord hs'
    have hy3 : y ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hsame.sumElim_eq hg₂, hsame.core_eq hg₂, core_eq_sumElim,
      hf₂ i y hy3 t (ht.trans (hτle i)), hf₂ i y hy3 0 (by simpa using (hτs i).le)]
    simp [curlForm, (hW.window i).wallChart.apply_eq]
  · push Not at hin
    have hn : ∀ i : TurnIndex N,
        ¬∃ s' ∈ Icc (σ i - 2 * ℓ i) (σ i + 2 * ℓ i), SameParam k i.1 s s' :=
      fun i ⟨s', h1, h2⟩ => hin i s' h1 h2
    rw [hoff₂ k s hs hn t, hcore k s hs hn]

end Skein.KRel
