import Canon.Other.Proofs.FiniteType.Kontsevich.MorseKnot
import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Basic

/-!
# A blown-up circle below the other components

A split unit circle can be carried below all other components, where it and the other components
may be replaced by any links isotopic to them.

## Main results

* `Canon.SpatialFramedLink.exists_isIsotopic_join_below`
* `Canon.SpatialFramedLink.isMorse_moved`
-/

noncomputable section

open scoped ContDiff
open Function Set

namespace Canon.SpatialFramedLink

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A translate of a Morse link is Morse. -/
theorem isMorse_moved {F : SpatialFramedLink} (h : F.toLink.IsMorse) (c : E) :
    (F.moved one_ne_zero c).toLink.IsMorse := by
  intro i s
  rw [show Kontsevich.height ∘ (F.moved one_ne_zero c).curve i =
      fun t => c 2 + (Kontsevich.height ∘ F.curve i) t from
    funext fun t => by simp [moved, Kontsevich.height]]
  simpa only [deriv_const_add'] using h i s

/-- The coordinates of a point are bounded by its norm. -/
private lemma abs_apply_le (x : E) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le (p := 2) x k

/-- A split unit circle and the other components are, up to isotopy, any links isotopic to them,
the circle's one a translate far below the others. -/
theorem exists_isIsotopic_join_below {A U G₁ G₂ : SpatialFramedLink} (hap : A.IsApart U)
    (hcirc : ∀ i t, ‖U.curve i t‖ = 1) (hout : ∀ k t, 2 < ‖A.curve k t‖) (h₁ : A.IsIsotopic G₁)
    (h₂ : U.IsIsotopic G₂) :
    ∃ (c : E) (h : G₁.IsApart (G₂.moved one_ne_zero c)),
      (A.join U hap).IsIsotopic (G₁.join (G₂.moved one_ne_zero c) h) ∧
      ∀ i j s t, (G₂.moved one_ne_zero c).curve j t 2 < G₁.curve i s 2 := by
  obtain ⟨R₁, hA, hG₁, hj₁⟩ := h₁.exists_join
  obtain ⟨R₂, hU, hG₂, hj₂⟩ := h₂.exists_join
  obtain ⟨v, hv, hline⟩ := exists_line_avoiding hout
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous) continuous_const)
    (⟨EuclideanSpace.single 2 (-1), by simp⟩ :
      {v : E | EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) v < (0 : ℝ)}.Nonempty)
  change v 2 < 0 at hv
  set S := max R₁ 0 + max R₂ 0 + 2 with hS
  set c := (S / -v 2) • v with hc
  have hc2 : c 2 = -S := by
    have := hv.ne
    simp only [hc, PiLp.smul_apply, smul_eq_mul]
    field_simp
  have hm := le_max_left R₁ 0
  have hm' := le_max_left R₂ 0
  have hp := le_max_right R₁ 0
  have hp' := le_max_right R₂ 0
  have hcn : S ≤ ‖c‖ := by linarith [abs_apply_le c 2, neg_abs_le (c 2)]
  obtain ⟨hapc, s₁⟩ := join_isIsotopic_join_moved hap hcirc hout (c := c)
    (fun x _ k t => by rw [hc, smul_smul]; exact hline _ k t) hA (by linarith)
  set Uc := U.moved one_ne_zero c
  have hUc : ∀ j t, R₁ < ‖Uc.curve j t - 0‖ := fun j t => by
    have h3 := norm_sub_le_norm_add c (U.curve j t)
    have h4 := hcirc j t
    simp only [Uc, moved, one_smul, sub_zero]
    linarith
  have q₂ : (G₁.moved one_ne_zero (0 : E)).IsApart Uc := fun i j s t e => by
    have h3 := hUc j t
    rw [← e, sub_zero] at h3
    simp only [moved, one_smul, zero_add] at h3
    linarith [hG₁ i s]
  have moved_zero : ∀ F : SpatialFramedLink, F.moved one_ne_zero (0 : E) = F := by
    rintro ⟨⟨n, γ, _, _, _, _⟩, w, _⟩
    simp only [moved]
    congr <;> simp
  have m₁ := hj₁ 0 Uc hUc (by rw [moved_zero]; exact hapc) q₂
  simp only [moved_zero] at m₁
  have hG : ∀ i s, R₂ < ‖G₁.curve i s - c‖ := fun i s => by
    have h1 := abs_apply_le (G₁.curve i s - c) 2
    have h2 := (abs_apply_le (G₁.curve i s) 2).trans (hG₁ i s)
    rw [PiLp.sub_apply, hc2] at h1
    linarith [le_abs_self (G₁.curve i s 2 - -S), neg_abs_le (G₁.curve i s 2)]
  have hlow : ∀ i j s t, (G₂.moved one_ne_zero c).curve j t 2 < G₁.curve i s 2 :=
    fun i j s t => by
    have h2 := (abs_apply_le (G₁.curve i s) 2).trans (hG₁ i s)
    have h3 := (abs_apply_le (G₂.curve j t) 2).trans (hG₂ j t)
    simp only [moved, one_smul, PiLp.add_apply, hc2]
    linarith [neg_abs_le (G₁.curve i s 2), le_abs_self (G₂.curve j t 2)]
  have q₄ : (G₂.moved one_ne_zero c).IsApart G₁ := fun i j s t e =>
    (hlow j i t s).ne (congrArg (fun p : E => p 2) e)
  have q₃ : Uc.IsApart G₁ := (moved_zero G₁ ▸ q₂).symm
  have m₂ := hj₂ c G₁ hG q₃ q₄
  exact ⟨c, q₄.symm,
    (((s₁.trans m₁).trans (join_isIsotopic_comm _)).trans m₂).trans (join_isIsotopic_comm _), hlow⟩

end Canon.SpatialFramedLink

end
