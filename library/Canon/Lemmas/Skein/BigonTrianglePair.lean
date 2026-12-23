/-
The height exchange move for two parallel arcs of the strip without a point of its right edge.
-/
import Canon.Lemmas.Skein.BigonTriangleExchange

/-!
# Height exchange for two parallel arcs with one common boundary edge

In the strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge, two parallel arcs at
the levels `0` and `1` have their left ends on the same boundary edge and their right ends on two
different boundary edges.  The crossing of `Canon.Lemmas.Skein.BigonTriangleExchange` and its two
smoothings give the class of the two arcs whose heights on the left edge increase with the level
in terms of the class of two caps and of the class of the two arcs whose left ends have exchanged
their places.

## Main statements

* `Skein.BigonTriangle.mk_pairTangle_flat`: the relation for any states.
* `Skein.BigonTriangle.mk_pairTangle_flat_same`: for two left ends with the same state the two
  caps vanish, and the exchange multiplies the class by `q⁻¹ = r⁻²`.
* `Skein.BigonTriangle.mk_capTangle_pos_neg`: the two caps are `r⁻¹` times the right cap when the
  higher end of the left cap has the state `+` and its lower end the state `-`.
* `Skein.BigonTriangle.mem_pairTangle_ends_iff`: the ends of two parallel arcs are the parts of
  their ribbons over the two edges.
* `Skein.BigonTriangle.mem_rightCapTangle_bands_iff`,
  `Skein.BigonTriangle.mem_rightCapTangle_ends_iff`: the points and the ends of the right cap.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **Exchange of two ends on the left edge.**  In the stated skein module of the strip without
the point `(1, 1/2)`, the class of two parallel arcs at the levels `0` and `1` with the left
heights `0` and `1` is `r²` times the class of the two caps plus `r⁻²` times the class of two
parallel arcs with the left heights `1` and `0`, whatever the heights of the right ends: the two
left ends have exchanged their places on the left edge, each with its height and its state. -/
theorem mk_pairTangle_flat (σ : Fin 2 → Bool → ℤˣ) (hr hr' : Fin 2 → ℝ) :
    StatedSkein.mk orientation R r (pairTangle ![0, 1] Bigon.separated_flat₂ hr σ) =
      ((r ^ 2 : Rˣ) : R) • StatedSkein.mk orientation R r (capTangle (Bigon.zeroLabels σ)) +
        (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r
          (pairTangle ![1, 0] Bigon.separated_twist₂ hr' (Bigon.inftyLabels σ)) := by
  have hmk : ∀ T T' : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ,
      (Quot.mk _ T : StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ) = Quot.mk _ T' →
      StatedSkein.mk orientation R r T = StatedSkein.mk orientation R r T' := by
    intro T T' h
    unfold StatedSkein.mk
    rw [h]
  have key : StatedSkein.mk orientation R r (crossTangle σ) -
      ((r ^ 2 : Rˣ) : R) • StatedSkein.mk orientation R r (zeroTangle σ) -
      (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r (inftyTangle σ) = 0 :=
    (Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule orientation R r)).2
      (Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨_, _, _, isSkeinTriple_crossTangle σ, rfl⟩)))))
  rw [hmk _ _ (mk_crossTangle σ), hmk _ _ (mk_zeroTangle σ), hmk _ _ (mk_inftyTangle σ),
    StatedSkein.mk_eq_of_isotopic (isotopic_pairTangle σ Bigon.separated_flat₂ ![0, 1] hr),
    StatedSkein.mk_eq_of_isotopic
      (isotopic_pairTangle (Bigon.inftyLabels σ) Bigon.separated_twist₂ ![0, 1] hr')] at key
  exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans key)

/-- **Height exchange for two ends with the same state.**  When the two left ends have the same
state `s`, the class of two parallel arcs with the left heights `0` and `1` is `q⁻¹ = r⁻²` times
the class of two parallel arcs with the left heights `1` and `0`, whatever the heights of the
right ends and their states. -/
theorem mk_pairTangle_flat_same (s μ₀ μ₁ : ℤˣ) (hr hr' : Fin 2 → ℝ) :
    StatedSkein.mk orientation R r
        (pairTangle ![0, 1] Bigon.separated_flat₂ hr (Bigon.endLabels ![s, s] ![μ₀, μ₁])) =
      (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r
        (pairTangle ![1, 0] Bigon.separated_twist₂ hr' (Bigon.endLabels ![s, s] ![μ₀, μ₁])) := by
  have hlab : Bigon.inftyLabels (Bigon.endLabels ![s, s] ![μ₀, μ₁]) =
      Bigon.endLabels ![s, s] ![μ₀, μ₁] := by
    funext j b
    fin_cases j <;> cases b <;> rfl
  rw [mk_pairTangle_flat R r _ hr hr', hlab, mk_capTangle_eq_zero R r _ rfl, smul_zero, zero_add]

/-- **The two caps with the states `+` and `-` on the left cap.**  When the higher end of the
left cap has the state `+` and its lower end the state `-`, the class of the two caps is `r⁻¹`
times the class of the right cap: the left cap is a trivial arc. -/
theorem mk_capTangle_pos_neg (σ : Fin 2 → Bool → ℤˣ) (h0 : σ 0 false = 1)
    (h1 : σ 0 true = -1) :
    StatedSkein.mk orientation R r (capTangle σ) =
      ((r⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r (rightCapTangle (σ 1)) := by
  have key := isTrivialArcUnion_capTangle σ
  rw [h0, h1] at key
  exact StatedSkein.mk_trivialArc key

/-- The ends with the label `l` of two parallel arcs are the parts of their ribbons over the two
edges of the strip: over the left edge the end of the `j`-th arc has the label `σ j false`, and
over the right edge the label `σ j true`. -/
theorem mem_pairTangle_ends_iff {L : Type*} (σ : Fin 2 → Bool → L) {hl : Fin 2 → ℝ}
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hr : Fin 2 → ℝ) (l : L) (q : surface × ℝ) :
    q ∈ (pairTangle hl hL hr σ).1.2 l ↔
      q ∈ (pairTangle hl hL hr σ).1.1 ∧
        ∃ j, (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) j ∧
          (((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧ σ j false = l ∨
            ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧ σ j true = l) := by
  rw [mem_pairTangle_ends, mem_pairTangle_bands]
  constructor
  · rintro ⟨j, ⟨hσ, hx, hy, hh⟩ | ⟨hσ, hx, hy, hh⟩⟩
    · exact ⟨⟨j, hy, by rw [hx, mul_zero, add_zero]; exact hh⟩, j, hy, Or.inl ⟨hx, hσ⟩⟩
    · exact ⟨⟨j, hy, by rw [hx, mul_one, add_sub_cancel]; exact hh⟩, j, hy, Or.inr ⟨hx, hσ⟩⟩
  · rintro ⟨⟨j', hy', hh⟩, j, hy, ⟨hx, hσ⟩ | ⟨hx, hσ⟩⟩
    · obtain rfl : j' = j := Bigon.injective_levels₂ (hy'.symm.trans hy)
      exact ⟨j', Or.inl ⟨hσ, hx, hy, by rw [hx, mul_zero, add_zero] at hh; exact hh⟩⟩
    · obtain rfl : j' = j := Bigon.injective_levels₂ (hy'.symm.trans hy)
      exact ⟨j', Or.inr ⟨hσ, hx, hy, by rw [hx, mul_one, add_sub_cancel] at hh; exact hh⟩⟩

/-- The points of the right cap: it is the vertical ribbon of half-width `1/4` around the height
`y / 16` over the arc `x (320 - y²) = 256`, `|y| ≤ 8`, which leaves the right edge at
`(1, -8)`, passes to the left of the removed point `(1, 1/2)` and returns to the right edge at
`(1, 8)`. -/
theorem mem_rightCapTangle_bands_iff {L : Type*} (τ : Bool → L) (q : surface × ℝ) :
    q ∈ (rightCapTangle τ).1.1 ↔
      |(q.1 : Icc (0 : ℝ) 1 × ℝ).2| ≤ 8 ∧
        ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) * (320 - (q.1 : Icc (0 : ℝ) 1 × ℝ).2 ^ 2) = 256 ∧
        |q.2 - (q.1 : Icc (0 : ℝ) 1 × ℝ).2 / 16| ≤ 1 / 4 := by
  have h1 : q ∈ (rightCapTangle τ).1.1 ↔
      ((q.1 : Icc (0 : ℝ) 1 × ℝ), q.2) ∈ (Bigon.rightCapTangle τ).1.1 :=
    mem_ribbonTangle_bands_iff _ _ _ q
  rw [h1, Bigon.mem_rightCapTangle_bands]
  simp only [Bigon.capX_one, Bigon.capY_apply, Bigon.capH_one]
  constructor
  · rintro ⟨t, ht, hx, hy, hh⟩
    have hpos : 0 < 1 + t * (1 - t) := by nlinarith [ht.1, ht.2]
    refine ⟨abs_le.2 ⟨by rw [hy]; linarith [ht.1], by rw [hy]; linarith [ht.2]⟩, ?_, ?_⟩
    · rw [hx, hy]
      field_simp
      ring
    · rw [hy]
      have e : t - 1 / 2 = (16 * t - 8) / 16 := by ring
      rw [← e]
      exact hh
  · rintro ⟨hy, hx, hh⟩
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    set y := (q.1 : Icc (0 : ℝ) 1 × ℝ).2 with hydef
    have hpos : 0 < 320 - y ^ 2 := by nlinarith
    refine ⟨(y + 8) / 16, ⟨by linarith, by linarith⟩, ?_, by ring, ?_⟩
    · have e : (1 : ℝ) + (y + 8) / 16 * (1 - (y + 8) / 16) = (320 - y ^ 2) / 256 := by ring
      rw [e, one_div_div, eq_div_iff hpos.ne']
      exact hx
    · have e : (y + 8) / 16 - 1 / 2 = y / 16 := by ring
      rw [e]
      exact hh

/-- The ends of the right cap with the label `l`: the end over `(1, -8)`, of heights within
`1/4` of `-1/2`, has the label `τ false`, and the end over `(1, 8)`, of heights within `1/4` of
`1/2`, has the label `τ true`. -/
theorem mem_rightCapTangle_ends_iff {L : Type*} (τ : Bool → L) (l : L) (q : surface × ℝ) :
    q ∈ (rightCapTangle τ).1.2 l ↔
      ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
        ((q.1 : Icc (0 : ℝ) 1 × ℝ).2 = -8 ∧ |q.2 + 1 / 2| ≤ 1 / 4 ∧ τ false = l ∨
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 8 ∧ |q.2 - 1 / 2| ≤ 1 / 4 ∧ τ true = l) := by
  have h1 : q ∈ (rightCapTangle τ).1.2 l ↔
      ((q.1 : Icc (0 : ℝ) 1 × ℝ), q.2) ∈ (Bigon.rightCapTangle τ).1.2 l :=
    mem_ribbonTangle_ends_iff _ _ _ l q
  rw [h1, Bigon.mem_rightCapTangle_ends]
  tauto

end BigonTriangle

end Skein
