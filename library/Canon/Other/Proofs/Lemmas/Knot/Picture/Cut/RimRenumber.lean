import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Runs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Changes of the numbering at a rim

Two numbered lists of the ends of one link over a circle differ by a bijection of the numbers. It
keeps the order round the circle, so it renumbers every list of as many ends, of any link.

## Main results

* `Link.IsRimList.exists_equiv`;
* `Link.IsRimList.comp_transfer`.
-/

noncomputable section

open Set

namespace Canon.Link

variable {L L' : Link} {c : ℝ × ℝ} {r : ℝ} {k k' : ℕ}

/-- Two lists of the ends over a circle differ by a bijection of their numbers. -/
theorem IsRimList.exists_equiv {e : Fin k → PictureEnd} {e' : Fin k' → PictureEnd}
    (hr : 0 < r) (he : L.IsRimList c r e) (he' : L.IsRimList c r e') :
    ∃ σ : Fin k' ≃ Fin k, e' = e ∘ σ := by
  have key : ∀ {k k' : ℕ} {e : Fin k → PictureEnd} {e' : Fin k' → PictureEnd},
      L.IsRimList c r e → L.IsRimList c r e' → ∀ j, ∃ i, e i = e' j := by
    intro k k' e e' he he' j
    obtain ⟨a, s, hs, -, hfl⟩ := he'.1 j
    obtain ⟨i, hi⟩ := he.2.1 a s (by simpa only [Link.shadow, hs] using he'.sq_add_sq j)
    obtain ⟨b, u, hu, -, hfl'⟩ := he.1 i
    have hp := L.eq_imp _ _ _ _ (hu.trans hi)
    have hv : L.radialSpeed c b u = L.radialSpeed c a s := by
      rw [radialSpeed, radialSpeed, L.shadow_eq_of_sameParam (p := (b, u)) (q := (a, s)) hp,
        L.deriv_shadow_eq_of_sameParam (p := (b, u)) (q := (a, s)) hp]
    exact ⟨i, Prod.ext (hi.trans hs) (Bool.eq_iff_iff.2 (hfl'.trans (hv ▸ hfl.symm)))⟩
  choose f hf using key he he'
  choose g hg using key he' he
  exact ⟨⟨f, g, fun j => he'.injective hr ((hg _).trans (hf j)),
    fun i => he.injective hr ((hf _).trans (hg i))⟩, funext fun j => (hf j).symm⟩

/-- A bijection of the numbers that renumbers one list of ends over a circle renumbers every
other list of as many ends. -/
theorem IsRimList.comp_transfer {e e₀ : Fin k → PictureEnd} {σ : Fin k ≃ Fin k} (hr : 0 < r)
    (he : L.IsRimList c r e) (he' : L.IsRimList c r (e ∘ σ)) (h₀ : L'.IsRimList c r e₀) :
    L'.IsRimList c r (e₀ ∘ σ) := by
  obtain ⟨θ, hmono, hspan, hθ⟩ := he.2.2
  obtain ⟨θ', hmono', hspan', hθ'⟩ := he'.2.2
  obtain ⟨φ, hφmono, hφspan, hφ⟩ := h₀.2.2
  refine ⟨fun j => h₀.1 (σ j), fun i s h => let ⟨j, hj⟩ := h₀.2.1 i s h
    ⟨σ.symm j, by simpa using hj⟩, ?_⟩
  have hturn : ∀ j, ∃ N : ℤ, θ' j - θ (σ j) = 2 * Real.pi * N := fun j => by
    have h := (hθ' j).symm.trans (hθ (σ j))
    simp only [Prod.mk.injEq, add_right_inj, mul_right_inj' hr.ne'] at h
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h.1 h.2)
  choose N hN using hturn
  have hpi := Real.pi_pos
  set ψ : Fin k → ℝ := fun j => φ (σ j) + 2 * Real.pi * N j with hψ
  have hgap : ∀ i j, i < j → ψ j - ψ i ∈ Ioo 0 (2 * Real.pi) := by
    intro i j hij
    set d : ℤ := N j - N i with hd
    have hsum : θ' j - θ' i = θ (σ j) - θ (σ i) + 2 * Real.pi * d := by
      rw [hd, Int.cast_sub]; linarith [hN i, hN j]
    have hlo : 0 < θ (σ j) - θ (σ i) + 2 * Real.pi * d := hsum ▸ sub_pos.2 (hmono' hij)
    have hhi : θ (σ j) - θ (σ i) + 2 * Real.pi * d < 2 * Real.pi := hsum ▸ by
      linarith [hspan' i j]
    have hψd : ψ j - ψ i = φ (σ j) - φ (σ i) + 2 * Real.pi * d := by
      simp only [hψ, hd, Int.cast_sub]; ring
    rw [mem_Ioo, hψd]
    rcases lt_trichotomy (σ i) (σ j) with h | h | h
    · have h₁ := hmono h
      have h₂ := hφmono h
      have hd₁ : ((-1 : ℤ) : ℝ) < d := by push_cast; nlinarith [hspan (σ i) (σ j)]
      have hd₂ : (d : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith
      rw [Int.cast_lt] at hd₁ hd₂
      have hd₀ : d = 0 := by omega
      rw [hd₀, Int.cast_zero]
      constructor <;> linarith [hφspan (σ i) (σ j)]
    · exact absurd (σ.injective h) hij.ne
    · have h₁ := hmono h
      have h₂ := hφmono h
      have hd₁ : ((0 : ℤ) : ℝ) < d := by push_cast; nlinarith
      have hd₂ : (d : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; nlinarith [hspan (σ j) (σ i)]
      rw [Int.cast_lt] at hd₁ hd₂
      have hd₀ : d = 1 := by omega
      rw [hd₀, Int.cast_one]
      constructor <;> linarith [hφspan (σ j) (σ i)]
  refine ⟨ψ, fun i j h => sub_pos.1 (hgap i j h).1, fun i j => ?_, fun j => ?_⟩
  · rcases lt_trichotomy i j with h | rfl | h
    · linarith [(hgap i j h).2]
    · linarith
    · linarith [(hgap j i h).1]
  · simp only [hψ, Function.comp_apply, hφ]
    rw [mul_comm (2 * Real.pi) (N j : ℝ), Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]

end Canon.Link

end
