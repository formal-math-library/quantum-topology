import Canon.Lemmas.Tangle.GlueCurves
import Canon.Lemmas.Tangle.Product

/-!
# Gluing tangles with straight ends

A tangle has *straight ends* (`TangleB.HasStraightEnds`) when each of its arcs is, near each of
its two end points, a straight segment run at constant velocity, with the same speed at both
end points.  The main result, `TangleB.exists_isProduct_of_hasStraightEnds`, says that two
tangles with straight ends, of the same width and with matching ends, have a product in the
sense of `TangleB.IsProduct`, which again has straight ends.

The proof goes through *weaves* (`TangleB.IsWeave`): finite families of arcs and closed curves in
a box that satisfy the conditions of a tangle except that the final point of an arc may be the
initial point of an arc, in the open box and with matching directions.  The upper tangle, moved
up, and the lower tangle form a weave (`TangleB.isWeave_of_hasStraightEnds`).  A junction of two
different arcs is removed by gluing them into one arc (`TangleB.IsWeave.merge`), a junction of an
arc with itself by closing the arc up into a closed curve (`TangleB.IsWeave.close`); neither step
changes the oriented image, and each lowers the number of arcs, so that after finitely many
steps a weave without junctions, that is, a tangle, is left (`TangleB.IsWeave.exists_tangle`).
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

/-! ### Weaves -/

section Weave

variable {ι κ : Type} {w h : ℝ} {S : Finset ι} {γ : ι → ℝ → ℝ × ℝ × ℝ}
  {δ : κ → ℝ → ℝ × ℝ × ℝ}

/-- The oriented image of a family of arcs and closed curves. -/
def weaveRays (S : Finset ι) (γ : ι → ℝ → ℝ × ℝ × ℝ) (δ : κ → ℝ → ℝ × ℝ × ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  (⋃ i ∈ S, curveRays (γ i) (Icc 0 1)) ∪ ⋃ k, curveRays (δ k) univ

/-- A weave in the box of width `w` and height `h`: arcs `γ i`, `i ∈ S`, and closed curves
`δ k` that satisfy the conditions of a tangle, except that the final point of an arc may be the
initial point of an arc.  Such a junction lies in the open box, the two velocities there point
the same way, every arc is straight near its two end points and has the same speed at both. -/
structure IsWeave (w h : ℝ) (S : Finset ι) (γ : ι → ℝ → ℝ × ℝ × ℝ) (δ : κ → ℝ → ℝ × ℝ × ℝ) :
    Prop where
  arc_contDiff : ∀ i ∈ S, ContDiff ℝ ∞ (γ i)
  circle_contDiff : ∀ k, ContDiff ℝ ∞ (δ k)
  circle_periodic : ∀ k, Function.Periodic (δ k) 1
  arc_deriv_ne_zero : ∀ i ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ i) t ≠ 0
  circle_deriv_ne_zero : ∀ k t, deriv (δ k) t ≠ 0
  arc_collar_zero : ∀ i ∈ S, ∃ ε > 0, ∀ t : ℝ, |t| < ε → γ i t = γ i 0 + t • deriv (γ i) 0
  arc_collar_one : ∀ i ∈ S, ∃ ε > 0, ∀ t : ℝ, |t| < ε →
    γ i (1 + t) = γ i 1 + t • deriv (γ i) 1
  arc_speed : ∀ i ∈ S, ‖deriv (γ i) 0‖ = ‖deriv (γ i) 1‖
  arc_injective : ∀ i ∈ S, ∀ i' ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    γ i t = γ i' t' → (i = i' ∧ t = t') ∨ (t = 1 ∧ t' = 0) ∨ (t = 0 ∧ t' = 1)
  junction : ∀ i ∈ S, ∀ i' ∈ S, γ i 1 = γ i' 0 →
    γ i 1 ∈ openBox w h ∧ ∃ c : ℝ, 0 < c ∧ deriv (γ i) 1 = c • deriv (γ i') 0
  circle_injective : ∀ k k', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    δ k t = δ k' t' → k = k' ∧ t = t'
  arc_ne_circle : ∀ i ∈ S, ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', γ i t ≠ δ k t'
  arc_mem_openBox : ∀ i ∈ S, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∈ openBox w h
  circle_mem_openBox : ∀ k t, δ k t ∈ openBox w h
  arc_zero_mem : ∀ i ∈ S, γ i 0 ∈ endLines w h ∨ ∃ i' ∈ S, γ i' 1 = γ i 0
  arc_one_mem : ∀ i ∈ S, γ i 1 ∈ endLines w h ∨ ∃ i' ∈ S, γ i 1 = γ i' 0

/-- Two arcs of a weave with the same initial point are the same arc. -/
theorem IsWeave.eq_of_zero_eq_zero (hW : IsWeave w h S γ δ) {i i' : ι} (hi : i ∈ S)
    (hi' : i' ∈ S) (e : γ i 0 = γ i' 0) : i = i' := by
  rcases hW.arc_injective i hi i' hi' 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ e with
    ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
  · exact e
  · exact absurd e zero_ne_one
  · exact absurd e zero_ne_one

/-- Two arcs of a weave with the same final point are the same arc. -/
theorem IsWeave.eq_of_one_eq_one (hW : IsWeave w h S γ δ) {i i' : ι} (hi : i ∈ S)
    (hi' : i' ∈ S) (e : γ i 1 = γ i' 1) : i = i' := by
  rcases hW.arc_injective i hi i' hi' 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ e with
    ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩
  · exact e
  · exact absurd e one_ne_zero
  · exact absurd e one_ne_zero

/-- Where the point at time `s` of the arc `k'` of a weave goes when the arc `j` is appended to
the arc `i` with break point `τ`: to the time `t` of the new arc `k`. -/
def MergePos (i j : ι) (τ : ℝ) (k' : ι) (s : ℝ) (k : ι) (t : ℝ) : Prop :=
  (k' ≠ i ∧ k' ≠ j ∧ k = k' ∧ t = s) ∨ (k' = i ∧ k = i ∧ t = τ * s) ∨
    (k' = j ∧ k = i ∧ t = τ + (1 - τ) * s)

namespace MergePos

variable {i j k k' k₁ k₂ : ι} {τ s t t₁ t₂ : ℝ}

theorem eq_one (hp : MergePos i j τ k' s k t) (hs : s = 1) (hk : k' ≠ i) : t = 1 := by
  rcases hp with ⟨-, -, -, e⟩ | ⟨e, -, -⟩ | ⟨-, -, e⟩
  · rw [e, hs]
  · exact absurd e hk
  · rw [e, hs]
    ring

theorem eq_zero (hp : MergePos i j τ k' s k t) (hs : s = 0) (hk : k' ≠ j) : t = 0 := by
  rcases hp with ⟨-, -, -, e⟩ | ⟨-, -, e⟩ | ⟨e, -, -⟩
  · rw [e, hs]
  · rw [e, hs, mul_zero]
  · exact absurd e hk

theorem of_left_one (hp : MergePos i j τ k' s k t) (hk : k' = i) (hs : s = 1) (hij : i ≠ j) :
    k = i ∧ t = τ := by
  rcases hp with ⟨e, -, -, -⟩ | ⟨-, e₁, e₂⟩ | ⟨e, -, -⟩
  · exact absurd hk e
  · exact ⟨e₁, by rw [e₂, hs, mul_one]⟩
  · exact absurd (hk.symm.trans e) hij

theorem of_right_zero (hp : MergePos i j τ k' s k t) (hk : k' = j) (hs : s = 0) (hij : i ≠ j) :
    k = i ∧ t = τ := by
  rcases hp with ⟨-, e, -, -⟩ | ⟨e, -, -⟩ | ⟨-, e₁, e₂⟩
  · exact absurd hk e
  · exact absurd (e.symm.trans hk) hij
  · exact ⟨e₁, by rw [e₂, hs, mul_zero, add_zero]⟩

theorem unique (hp₁ : MergePos i j τ k' s k₁ t₁) (hp₂ : MergePos i j τ k' s k₂ t₂)
    (hij : i ≠ j) : k₁ = k₂ ∧ t₁ = t₂ := by
  rcases hp₁ with ⟨a₁, b₁, c₁, d₁⟩ | ⟨a₁, c₁, d₁⟩ | ⟨b₁, c₁, d₁⟩ <;>
    rcases hp₂ with ⟨a₂, b₂, c₂, d₂⟩ | ⟨a₂, c₂, d₂⟩ | ⟨b₂, c₂, d₂⟩
  · exact ⟨c₁.trans c₂.symm, d₁.trans d₂.symm⟩
  · exact absurd a₂ a₁
  · exact absurd b₂ b₁
  · exact absurd a₁ a₂
  · exact ⟨c₁.trans c₂.symm, d₁.trans d₂.symm⟩
  · exact absurd (a₁.symm.trans b₂) hij
  · exact absurd b₁ b₂
  · exact absurd (a₂.symm.trans b₁) hij
  · exact ⟨c₁.trans c₂.symm, d₁.trans d₂.symm⟩

end MergePos

/-- At a junction of two arcs of a weave, the two arcs can be glued. -/
theorem IsWeave.isGluable (hW : IsWeave w h S γ δ) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hjoin : γ i 1 = γ j 0) : ∃ τ, Curve.IsGluable τ (γ i) (γ j) := by
  obtain ⟨-, c, hc, hv⟩ := hW.junction i hi j hj hjoin
  have h1c : 0 < 1 + c := by linarith
  refine ⟨c / (1 + c), div_pos hc h1c, (div_lt_one h1c).2 (by linarith), hW.arc_contDiff i hi,
    hW.arc_contDiff j hj, hjoin, hW.arc_collar_one i hi, hW.arc_collar_zero j hj, ?_⟩
  have e1 : (c / (1 + c))⁻¹ * c = 1 + c := by
    rw [inv_div]
    field_simp
  have e2 : 1 - c / (1 + c) = (1 + c)⁻¹ := by
    field_simp
    ring
  rw [hv, smul_smul, e1, e2, inv_inv]

variable [DecidableEq ι]

/-- Appending the arc `j` of a weave to the arc `i` that ends where `j` starts gives a weave
with one arc less. -/
theorem IsWeave.merge_aux (hW : IsWeave w h S γ δ) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (hjoin : γ i 1 = γ j 0) {τ : ℝ} (G : Curve.IsGluable τ (γ i) (γ j))
    {γ' : ι → ℝ → ℝ × ℝ × ℝ} (hγi : γ' i = Curve.glue τ (γ i) (γ j))
    (hγ : ∀ k, k ≠ i → γ' k = γ k) : IsWeave w h (S.erase j) γ' δ := by
  have hτ := G.pos
  have hτ' := G.one_sub_pos
  have hbox : γ i 1 ∈ openBox w h := (hW.junction i hi j hj hjoin).1
  have src : ∀ k ∈ S.erase j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ k' ∈ S, ∃ s ∈ Icc (0 : ℝ) 1,
      γ' k t = γ k' s ∧ (∃ m : ℝ, 0 < m ∧ deriv (γ' k) t = m • deriv (γ k') s) ∧
        MergePos i j τ k' s k t := by
    intro k hk t ht
    by_cases hki : k = i
    · obtain ⟨s, hs, ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩⟩ := G.exists_param ht
      · exact ⟨i, hi, s, hs, by rw [hki, hγi, e₂], ⟨τ⁻¹, inv_pos.2 hτ, by rw [hki, hγi, e₃]⟩,
          Or.inr (Or.inl ⟨rfl, hki, e₁⟩)⟩
      · exact ⟨j, hj, s, hs, by rw [hki, hγi, e₂],
          ⟨(1 - τ)⁻¹, inv_pos.2 hτ', by rw [hki, hγi, e₃]⟩, Or.inr (Or.inr ⟨rfl, hki, e₁⟩)⟩
    · exact ⟨k, Finset.mem_of_mem_erase hk, t, ht, by rw [hγ k hki],
        ⟨1, one_pos, by rw [hγ k hki, one_smul]⟩,
        Or.inl ⟨hki, Finset.ne_of_mem_erase hk, rfl, rfl⟩⟩
  have start : ∀ k ∈ S.erase j, γ' k 0 = γ k 0 ∧
      ∃ m : ℝ, 0 < m ∧ deriv (γ' k) 0 = m • deriv (γ k) 0 := by
    intro k hk
    by_cases hki : k = i
    · rw [hki, hγi, G.glue_zero, G.deriv_glue_zero]
      exact ⟨rfl, τ⁻¹, inv_pos.2 hτ, rfl⟩
    · rw [hγ k hki]
      exact ⟨rfl, 1, one_pos, (one_smul _ _).symm⟩
  have fin : ∀ k ∈ S.erase j, ∃ k' ∈ S, γ' k 1 = γ k' 1 ∧
      (∃ m : ℝ, 0 < m ∧ deriv (γ' k) 1 = m • deriv (γ k') 1) ∧ k' ≠ i := by
    intro k hk
    by_cases hki : k = i
    · exact ⟨j, hj, by rw [hki, hγi, G.glue_one],
        ⟨(1 - τ)⁻¹, inv_pos.2 hτ', by rw [hki, hγi, G.deriv_glue_one]⟩, hij.symm⟩
    · exact ⟨k, Finset.mem_of_mem_erase hk, by rw [hγ k hki],
        ⟨1, one_pos, by rw [hγ k hki, one_smul]⟩, hki⟩
  refine
    { arc_contDiff := ?_
      circle_contDiff := hW.circle_contDiff
      circle_periodic := hW.circle_periodic
      arc_deriv_ne_zero := ?_
      circle_deriv_ne_zero := hW.circle_deriv_ne_zero
      arc_collar_zero := ?_
      arc_collar_one := ?_
      arc_speed := ?_
      arc_injective := ?_
      junction := ?_
      circle_injective := hW.circle_injective
      arc_ne_circle := ?_
      arc_mem_openBox := ?_
      circle_mem_openBox := hW.circle_mem_openBox
      arc_zero_mem := ?_
      arc_one_mem := ?_ }
  · intro k hk
    by_cases hki : k = i
    · rw [hki, hγi]
      exact G.contDiff_glue
    · rw [hγ k hki]
      exact hW.arc_contDiff k (Finset.mem_of_mem_erase hk)
  · intro k hk t ht
    obtain ⟨k', hk', s, hs, -, ⟨m, hm, e⟩, -⟩ := src k hk t ht
    rw [e]
    exact smul_ne_zero hm.ne' (hW.arc_deriv_ne_zero k' hk' s hs)
  · intro k hk
    by_cases hki : k = i
    · rw [hki, hγi]
      exact G.collar_zero (hW.arc_collar_zero i hi)
    · rw [hγ k hki]
      exact hW.arc_collar_zero k (Finset.mem_of_mem_erase hk)
  · intro k hk
    by_cases hki : k = i
    · rw [hki, hγi]
      exact G.collar_one (hW.arc_collar_one j hj)
    · rw [hγ k hki]
      exact hW.arc_collar_one k (Finset.mem_of_mem_erase hk)
  · intro k hk
    by_cases hki : k = i
    · rw [hki, hγi, G.deriv_glue_zero, G.deriv_glue_one]
      calc ‖τ⁻¹ • deriv (γ i) 0‖ = ‖τ⁻¹ • deriv (γ i) 1‖ := by
            rw [norm_smul, norm_smul, hW.arc_speed i hi]
        _ = ‖(1 - τ)⁻¹ • deriv (γ j) 0‖ := by rw [G.velocity]
        _ = ‖(1 - τ)⁻¹ • deriv (γ j) 1‖ := by rw [norm_smul, norm_smul, hW.arc_speed j hj]
    · rw [hγ k hki]
      exact hW.arc_speed k (Finset.mem_of_mem_erase hk)
  · intro k₁ hk₁ k₂ hk₂ t₁ ht₁ t₂ ht₂ e
    obtain ⟨k₁', hk₁', s₁, hs₁, e₁, -, hp₁⟩ := src k₁ hk₁ t₁ ht₁
    obtain ⟨k₂', hk₂', s₂, hs₂, e₂, -, hp₂⟩ := src k₂ hk₂ t₂ ht₂
    rw [e₁, e₂] at e
    rcases hW.arc_injective k₁' hk₁' k₂' hk₂' s₁ hs₁ s₂ hs₂ e with
      ⟨ek, es⟩ | ⟨es₁, es₂⟩ | ⟨es₁, es₂⟩
    · rw [← ek, ← es] at hp₂
      exact Or.inl (hp₁.unique hp₂ hij)
    · rw [es₁, es₂] at e
      by_cases h1 : k₁' = i
      · have h2 : k₂' = j := hW.eq_of_zero_eq_zero hk₂' hj (by rw [← e, h1, hjoin])
        obtain ⟨a₁, b₁⟩ := hp₁.of_left_one h1 es₁ hij
        obtain ⟨a₂, b₂⟩ := hp₂.of_right_zero h2 es₂ hij
        exact Or.inl ⟨a₁.trans a₂.symm, b₁.trans b₂.symm⟩
      · by_cases h2 : k₂' = j
        · exact absurd (hW.eq_of_one_eq_one hk₁' hi (by rw [e, h2, hjoin])) h1
        · exact Or.inr (Or.inl ⟨hp₁.eq_one es₁ h1, hp₂.eq_zero es₂ h2⟩)
    · rw [es₁, es₂] at e
      by_cases h2 : k₂' = i
      · have h1 : k₁' = j := hW.eq_of_zero_eq_zero hk₁' hj (by rw [e, h2, hjoin])
        obtain ⟨a₁, b₁⟩ := hp₁.of_right_zero h1 es₁ hij
        obtain ⟨a₂, b₂⟩ := hp₂.of_left_one h2 es₂ hij
        exact Or.inl ⟨a₁.trans a₂.symm, b₁.trans b₂.symm⟩
      · by_cases h1 : k₁' = j
        · exact absurd (hW.eq_of_one_eq_one hk₂' hi (by rw [← e, h1, hjoin])) h2
        · exact Or.inr (Or.inr ⟨hp₁.eq_zero es₁ h1, hp₂.eq_one es₂ h2⟩)
  · intro k₁ hk₁ k₂ hk₂ e
    obtain ⟨k₁', hk₁', e₁, ⟨m₁, hm₁, d₁⟩, -⟩ := fin k₁ hk₁
    obtain ⟨e₂, m₂, hm₂, d₂⟩ := start k₂ hk₂
    rw [e₁, e₂] at e
    obtain ⟨hb, c, hc, hd⟩ := hW.junction k₁' hk₁' k₂ (Finset.mem_of_mem_erase hk₂) e
    refine ⟨by rw [e₁]; exact hb, m₁ * c / m₂, by positivity, ?_⟩
    rw [d₁, d₂, hd, smul_smul, smul_smul]
    congr 1
    field_simp
  · intro k hk k₀ t ht t'
    obtain ⟨k', hk', s, hs, e, -, -⟩ := src k hk t ht
    rw [e]
    exact hW.arc_ne_circle k' hk' k₀ s hs t'
  · intro k hk t ht
    obtain ⟨k', hk', s, hs, e, -, hp⟩ := src k hk t ⟨ht.1.le, ht.2.le⟩
    rw [e]
    rcases hp with ⟨-, -, -, e'⟩ | ⟨ek, -, e'⟩ | ⟨ek, -, e'⟩
    · rw [← e']
      exact hW.arc_mem_openBox k' hk' t ht
    · rcases hs.2.eq_or_lt with h1 | h1
      · rw [ek, h1]
        exact hbox
      · refine hW.arc_mem_openBox k' hk' s ⟨?_, h1⟩
        by_contra h0
        have hs0 : s = 0 := le_antisymm (not_lt.1 h0) hs.1
        rw [hs0, mul_zero] at e'
        exact absurd e' ht.1.ne'
    · rcases hs.1.eq_or_lt with h0 | h0
      · rw [ek, ← h0, ← hjoin]
        exact hbox
      · refine hW.arc_mem_openBox k' hk' s ⟨h0, ?_⟩
        by_contra h1
        have hs1 : s = 1 := le_antisymm hs.2 (not_lt.1 h1)
        rw [hs1] at e'
        have ht1 : t = 1 := by
          rw [e']
          ring
        exact absurd ht1 ht.2.ne
  · intro k hk
    obtain ⟨e₀, -⟩ := start k hk
    rw [e₀]
    rcases hW.arc_zero_mem k (Finset.mem_of_mem_erase hk) with hE | ⟨k', hk', e⟩
    · exact Or.inl hE
    · right
      by_cases h1 : k' = i
      · exact absurd (hW.eq_of_zero_eq_zero (Finset.mem_of_mem_erase hk) hj
          (by rw [← e, h1, hjoin])) (Finset.ne_of_mem_erase hk)
      · by_cases h2 : k' = j
        · exact ⟨i, Finset.mem_erase.2 ⟨hij, hi⟩, by rw [hγi, G.glue_one, ← h2, e]⟩
        · exact ⟨k', Finset.mem_erase.2 ⟨h2, hk'⟩, by rw [hγ k' h1, e]⟩
  · intro k hk
    obtain ⟨k', hk', e₁, -, hne⟩ := fin k hk
    rw [e₁]
    rcases hW.arc_one_mem k' hk' with hE | ⟨k'', hk'', e⟩
    · exact Or.inl hE
    · right
      by_cases h2 : k'' = j
      · exact absurd (hW.eq_of_one_eq_one hk' hi (by rw [e, h2, hjoin])) hne
      · exact ⟨k'', Finset.mem_erase.2 ⟨h2, hk''⟩, by
          rw [(start k'' (Finset.mem_erase.2 ⟨h2, hk''⟩)).1, e]⟩

/-- Appending an arc of a family to another keeps the oriented image. -/
theorem weaveRays_merge {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) {τ : ℝ}
    (G : Curve.IsGluable τ (γ i) (γ j)) {γ' : ι → ℝ → ℝ × ℝ × ℝ}
    (hγi : γ' i = Curve.glue τ (γ i) (γ j)) (hγ : ∀ k, k ≠ i → γ' k = γ k) :
    weaveRays (S.erase j) γ' δ = weaveRays S γ δ := by
  unfold weaveRays
  congr 1
  ext q
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, hq⟩
    by_cases hki : k = i
    · rw [hki, hγi, G.curveRays_glue] at hq
      rcases hq with hq | hq
      · exact ⟨i, hi, hq⟩
      · exact ⟨j, hj, hq⟩
    · rw [hγ k hki] at hq
      exact ⟨k, Finset.mem_of_mem_erase hk, hq⟩
  · rintro ⟨k, hk, hq⟩
    by_cases hki : k = i
    · refine ⟨i, Finset.mem_erase.2 ⟨hij, hi⟩, ?_⟩
      rw [hγi, G.curveRays_glue]
      rw [hki] at hq
      exact Or.inl hq
    · by_cases hkj : k = j
      · refine ⟨i, Finset.mem_erase.2 ⟨hij, hi⟩, ?_⟩
        rw [hγi, G.curveRays_glue]
        rw [hkj] at hq
        exact Or.inr hq
      · refine ⟨k, Finset.mem_erase.2 ⟨hkj, hk⟩, ?_⟩
        rw [hγ k hki]
        exact hq

/-- A weave with a junction of two different arcs has the oriented image of a weave with one
arc less. -/
theorem IsWeave.merge (hW : IsWeave w h S γ δ) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (hjoin : γ i 1 = γ j 0) :
    ∃ γ' : ι → ℝ → ℝ × ℝ × ℝ, IsWeave w h (S.erase j) γ' δ ∧
      weaveRays (S.erase j) γ' δ = weaveRays S γ δ := by
  obtain ⟨τ, G⟩ := hW.isGluable hi hj hjoin
  exact ⟨Function.update γ i (Curve.glue τ (γ i) (γ j)),
    hW.merge_aux hi hj hij hjoin G (Function.update_self _ _ _)
      (fun k hk => Function.update_of_ne hk _ _),
    weaveRays_merge hi hj hij G (Function.update_self _ _ _)
      (fun k hk => Function.update_of_ne hk _ _)⟩

/-- The family of closed curves `δ` together with the arc `α` closed up. -/
noncomputable def Curve.consLoop (α : ℝ → ℝ × ℝ × ℝ) (δ : κ → ℝ → ℝ × ℝ × ℝ) :
    Option κ → ℝ → ℝ × ℝ × ℝ
  | none => Curve.loop α
  | some k => δ k

omit [DecidableEq ι] in
/-- An arc of a weave that ends where it starts can be closed up. -/
theorem IsWeave.isClosable (hW : IsWeave w h S γ δ) {i : ι} (hi : i ∈ S)
    (hjoin : γ i 1 = γ i 0) : Curve.IsClosable (γ i) := by
  obtain ⟨-, c, hc, hv⟩ := hW.junction i hi i hi hjoin
  refine ⟨hW.arc_contDiff i hi, hjoin, hW.arc_collar_zero i hi, hW.arc_collar_one i hi, ?_⟩
  have hn : ‖deriv (γ i) 0‖ ≠ 0 :=
    norm_ne_zero_iff.2 (hW.arc_deriv_ne_zero i hi 0 ⟨le_rfl, zero_le_one⟩)
  have h1 : c * ‖deriv (γ i) 0‖ = 1 * ‖deriv (γ i) 0‖ := by
    rw [one_mul]
    conv_rhs => rw [hW.arc_speed i hi, hv, norm_smul, Real.norm_of_nonneg hc.le]
  rw [hv, mul_right_cancel₀ hn h1, one_smul]

/-- Closing up an arc of a weave that ends where it starts gives a weave with one arc less and
one closed curve more. -/
theorem IsWeave.close (hW : IsWeave w h S γ δ) {i : ι} (hi : i ∈ S) (hjoin : γ i 1 = γ i 0) :
    IsWeave w h (S.erase i) γ (Curve.consLoop (γ i) δ) := by
  have C := hW.isClosable hi hjoin
  have hbox : γ i 0 ∈ openBox w h := hjoin ▸ (hW.junction i hi i hi hjoin).1
  have hS : ∀ k ∈ S.erase i, k ∈ S := fun k hk => Finset.mem_of_mem_erase hk
  have hloop : ∀ t : ℝ, ∃ s ∈ Ico (0 : ℝ) 1, Curve.loop (γ i) t = γ i s := fun t =>
    ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, rfl⟩
  refine
    { arc_contDiff := fun k hk => hW.arc_contDiff k (hS k hk)
      circle_contDiff := ?_
      circle_periodic := ?_
      arc_deriv_ne_zero := fun k hk => hW.arc_deriv_ne_zero k (hS k hk)
      circle_deriv_ne_zero := ?_
      arc_collar_zero := fun k hk => hW.arc_collar_zero k (hS k hk)
      arc_collar_one := fun k hk => hW.arc_collar_one k (hS k hk)
      arc_speed := fun k hk => hW.arc_speed k (hS k hk)
      arc_injective := fun k hk k' hk' => hW.arc_injective k (hS k hk) k' (hS k' hk')
      junction := fun k hk k' hk' => hW.junction k (hS k hk) k' (hS k' hk')
      circle_injective := ?_
      arc_ne_circle := ?_
      arc_mem_openBox := fun k hk => hW.arc_mem_openBox k (hS k hk)
      circle_mem_openBox := ?_
      arc_zero_mem := ?_
      arc_one_mem := ?_ }
  · rintro (_ | k)
    · exact C.contDiff_loop
    · exact hW.circle_contDiff k
  · rintro (_ | k)
    · exact Curve.loop_periodic _
    · exact hW.circle_periodic k
  · rintro (_ | k) t
    · change deriv (Curve.loop (γ i)) t ≠ 0
      rw [C.deriv_loop]
      exact hW.arc_deriv_ne_zero i hi _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    · exact hW.circle_deriv_ne_zero k t
  · rintro (_ | k) (_ | k') t ht t' ht' e
    · refine ⟨rfl, ?_⟩
      change Curve.loop (γ i) t = Curve.loop (γ i) t' at e
      rw [Curve.loop_of_mem_Ico _ ht, Curve.loop_of_mem_Ico _ ht'] at e
      rcases hW.arc_injective i hi i hi t ⟨ht.1, ht.2.le⟩ t' ⟨ht'.1, ht'.2.le⟩ e with
        ⟨-, e'⟩ | ⟨e', -⟩ | ⟨-, e'⟩
      · exact e'
      · exact absurd e' ht.2.ne
      · exact absurd e' ht'.2.ne
    · change Curve.loop (γ i) t = δ k' t' at e
      rw [Curve.loop_of_mem_Ico _ ht] at e
      exact absurd e (hW.arc_ne_circle i hi k' t ⟨ht.1, ht.2.le⟩ t')
    · change δ k t = Curve.loop (γ i) t' at e
      rw [Curve.loop_of_mem_Ico _ ht'] at e
      exact absurd e.symm (hW.arc_ne_circle i hi k t' ⟨ht'.1, ht'.2.le⟩ t)
    · obtain ⟨e₁, e₂⟩ := hW.circle_injective k k' t ht t' ht' e
      exact ⟨congrArg some e₁, e₂⟩
  · rintro k hk (_ | k₀) t ht t'
    · intro e
      obtain ⟨s, hs, e'⟩ := hloop t'
      change γ k t = Curve.loop (γ i) t' at e
      rw [e'] at e
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      rcases hW.arc_injective k (hS k hk) i hi t ht s ⟨hs.1, hs.2.le⟩ e with
        ⟨e₁, -⟩ | ⟨e₁, e₂⟩ | ⟨-, e₂⟩
      · exact hki e₁
      · rw [e₁, e₂, ← hjoin] at e
        exact hki (hW.eq_of_one_eq_one (hS k hk) hi e)
      · exact absurd e₂ hs.2.ne
    · exact hW.arc_ne_circle k (hS k hk) k₀ t ht t'
  · rintro (_ | k) t
    · obtain ⟨s, hs, e'⟩ := hloop t
      change Curve.loop (γ i) t ∈ openBox w h
      rw [e']
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0]
        exact hbox
      · exact hW.arc_mem_openBox i hi s ⟨h0, hs.2⟩
    · exact hW.circle_mem_openBox k t
  · intro k hk
    rcases hW.arc_zero_mem k (hS k hk) with hE | ⟨k', hk', e⟩
    · exact Or.inl hE
    · right
      by_cases h1 : k' = i
      · rw [h1, hjoin] at e
        exact absurd (hW.eq_of_zero_eq_zero hi (hS k hk) e).symm (Finset.ne_of_mem_erase hk)
      · exact ⟨k', Finset.mem_erase.2 ⟨h1, hk'⟩, e⟩
  · intro k hk
    rcases hW.arc_one_mem k (hS k hk) with hE | ⟨k', hk', e⟩
    · exact Or.inl hE
    · right
      by_cases h1 : k' = i
      · rw [h1, ← hjoin] at e
        exact absurd (hW.eq_of_one_eq_one (hS k hk) hi e) (Finset.ne_of_mem_erase hk)
      · exact ⟨k', Finset.mem_erase.2 ⟨h1, hk'⟩, e⟩

/-- Closing up an arc of a family keeps the oriented image. -/
theorem weaveRays_close {i : ι} (C : Curve.IsClosable (γ i)) (hi : i ∈ S) :
    weaveRays (S.erase i) γ (Curve.consLoop (γ i) δ) = weaveRays S γ δ := by
  ext q
  simp only [weaveRays, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro (⟨k, hk, hq⟩ | ⟨_ | k, hq⟩)
    · exact Or.inl ⟨k, Finset.mem_of_mem_erase hk, hq⟩
    · refine Or.inl ⟨i, hi, ?_⟩
      rw [← C.curveRays_loop]
      exact hq
    · exact Or.inr ⟨k, hq⟩
  · rintro (⟨k, hk, hq⟩ | ⟨k, hq⟩)
    · by_cases hki : k = i
      · rw [hki, ← C.curveRays_loop] at hq
        exact Or.inr ⟨none, hq⟩
      · exact Or.inl ⟨k, Finset.mem_erase.2 ⟨hki, hk⟩, hq⟩
    · exact Or.inr ⟨some k, hq⟩

end Weave

/-! ### From weaves to tangles -/

/-- A tangle has straight ends when each of its arcs is, near each of its two end points, a
straight segment run at constant velocity, with the same speed at both end points. -/
def HasStraightEnds {a c : ℕ} (T : TangleB a c) : Prop :=
  ∀ i, (∃ ε > 0, ∀ t : ℝ, |t| < ε → T.arc i t = T.arc i 0 + t • deriv (T.arc i) 0 ∧
      T.arc i (1 + t) = T.arc i 1 + t • deriv (T.arc i) 1) ∧
    ‖deriv (T.arc i) 0‖ = ‖deriv (T.arc i) 1‖

section Weave

variable {ι : Type} {w h : ℝ}

/-- A weave without junctions is a tangle with straight ends. -/
theorem IsWeave.exists_tangle_of_forall_ne {κ : Type} [Finite κ] {S : Finset ι}
    {γ : ι → ℝ → ℝ × ℝ × ℝ} {δ : κ → ℝ → ℝ × ℝ × ℝ} (hW : IsWeave w h S γ δ) (hw : 0 < w)
    (hh : 0 < h) (hno : ∀ i ∈ S, ∀ i' ∈ S, γ i 1 ≠ γ i' 0) :
    ∃ T : TangleB S.card (Nat.card κ), T.width = w ∧ T.height = h ∧
      T.orientedCarrier = weaveRays S γ δ ∧ T.HasStraightEnds := by
  let e := S.equivFin
  let f := Finite.equivFin κ
  have hmem : ∀ n, (e.symm n : ι) ∈ S := fun n => (e.symm n).2
  let T : TangleB S.card (Nat.card κ) :=
    { width := w
      height := h
      width_pos := hw
      height_pos := hh
      arc := fun n => γ (e.symm n)
      circle := fun n => δ (f.symm n)
      arc_contDiff := fun n => hW.arc_contDiff _ (hmem n)
      circle_contDiff := fun n => hW.circle_contDiff _
      circle_periodic := fun n => hW.circle_periodic _
      arc_deriv_ne_zero := fun n => hW.arc_deriv_ne_zero _ (hmem n)
      circle_deriv_ne_zero := fun n => hW.circle_deriv_ne_zero _
      arc_injective := by
        intro n n' t ht t' ht' e'
        rcases hW.arc_injective _ (hmem n) _ (hmem n') t ht t' ht' e' with
          ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · exact ⟨e.symm.injective (Subtype.ext e₁), e₂⟩
        · rw [e₁, e₂] at e'
          exact absurd e' (hno _ (hmem n) _ (hmem n'))
        · rw [e₁, e₂] at e'
          exact absurd e'.symm (hno _ (hmem n') _ (hmem n))
      circle_injective := by
        intro n n' t ht t' ht' e'
        obtain ⟨e₁, e₂⟩ := hW.circle_injective _ _ t ht t' ht' e'
        exact ⟨f.symm.injective e₁, e₂⟩
      arc_ne_circle := fun n n' => hW.arc_ne_circle _ (hmem n) _
      arc_mem_openBox := fun n => hW.arc_mem_openBox _ (hmem n)
      circle_mem_openBox := fun n => hW.circle_mem_openBox _
      arc_zero_mem := by
        intro n
        rcases hW.arc_zero_mem _ (hmem n) with hE | ⟨k', hk', e'⟩
        · exact hE
        · exact absurd e' (hno k' hk' _ (hmem n))
      arc_one_mem := by
        intro n
        rcases hW.arc_one_mem _ (hmem n) with hE | ⟨k', hk', e'⟩
        · exact hE
        · exact absurd e' (hno _ (hmem n) k' hk') }
  refine ⟨T, rfl, rfl, ?_, ?_⟩
  · rw [orientedCarrier_eq_iUnion]
    unfold weaveRays
    congr 1
    · ext q
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨n, hq⟩
        exact ⟨_, hmem n, hq⟩
      · rintro ⟨i, hi, hq⟩
        refine ⟨e ⟨i, hi⟩, ?_⟩
        change q ∈ curveRays (γ (e.symm (e ⟨i, hi⟩))) (Icc 0 1)
        rw [Equiv.symm_apply_apply]
        exact hq
    · ext q
      simp only [mem_iUnion]
      constructor
      · rintro ⟨n, hq⟩
        exact ⟨_, hq⟩
      · rintro ⟨k, hq⟩
        refine ⟨f k, ?_⟩
        change q ∈ curveRays (δ (f.symm (f k))) univ
        rw [Equiv.symm_apply_apply]
        exact hq
  · intro n
    obtain ⟨ε₀, hε₀, h₀⟩ := hW.arc_collar_zero _ (hmem n)
    obtain ⟨ε₁, hε₁, h₁⟩ := hW.arc_collar_one _ (hmem n)
    exact ⟨⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun t ht =>
      ⟨h₀ t (lt_of_lt_of_le ht (min_le_left _ _)), h₁ t (lt_of_lt_of_le ht (min_le_right _ _))⟩⟩,
      hW.arc_speed _ (hmem n)⟩

variable [DecidableEq ι]

/-- Every weave has the oriented image of a tangle with straight ends: its junctions are removed
one at a time. -/
theorem IsWeave.exists_tangle (hw : 0 < w) (hh : 0 < h) :
    ∀ (n : ℕ) (κ : Type) [Finite κ] (S : Finset ι) (γ : ι → ℝ → ℝ × ℝ × ℝ)
      (δ : κ → ℝ → ℝ × ℝ × ℝ), S.card = n → IsWeave w h S γ δ →
      ∃ (m c : ℕ) (T : TangleB m c), T.width = w ∧ T.height = h ∧
        T.orientedCarrier = weaveRays S γ δ ∧ T.HasStraightEnds := by
  intro n
  induction n with
  | zero =>
    intro κ _ S γ δ hn hW
    have hS : S = ∅ := Finset.card_eq_zero.1 hn
    exact ⟨_, _, hW.exists_tangle_of_forall_ne hw hh fun i hi => by
      rw [hS] at hi
      exact absurd hi (Finset.notMem_empty i)⟩
  | succ n ih =>
    intro κ _ S γ δ hn hW
    by_cases hno : ∀ i ∈ S, ∀ i' ∈ S, γ i 1 ≠ γ i' 0
    · exact ⟨_, _, hW.exists_tangle_of_forall_ne hw hh hno⟩
    · push Not at hno
      obtain ⟨i, hi, j, hj, hjoin⟩ := hno
      by_cases hij : i = j
      · rw [← hij] at hjoin
        have hcard : (S.erase i).card = n := by
          rw [Finset.card_erase_of_mem hi, hn]
          rfl
        obtain ⟨m, c, T, h₁, h₂, h₃, h₄⟩ :=
          ih (Option κ) (S.erase i) γ _ hcard (hW.close hi hjoin)
        exact ⟨m, c, T, h₁, h₂, by rw [h₃, weaveRays_close (hW.isClosable hi hjoin) hi], h₄⟩
      · obtain ⟨γ', hW', hr⟩ := hW.merge hi hj hij hjoin
        have hcard : (S.erase j).card = n := by
          rw [Finset.card_erase_of_mem hj, hn]
          rfl
        obtain ⟨m, c, T, h₁, h₂, h₃, h₄⟩ := ih κ (S.erase j) γ' δ hcard hW'
        exact ⟨m, c, T, h₁, h₂, by rw [h₃, hr], h₄⟩

end Weave

/-! ### The product of two tangles with straight ends -/

section Product

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- A point of the open box of height `h₁`, moved up by `h₂`, lies in the open box of height
`h₁ + h₂`. -/
theorem add_mem_openBox {w h₁ h₂ : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ openBox w h₁) (h₂pos : 0 < h₂) :
    p + (0, 0, h₂) ∈ openBox w (h₁ + h₂) := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-- A point of the open box of height `h₂` lies in the open box of height `h₁ + h₂`. -/
theorem mem_openBox_add {w h₁ h₂ : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ openBox w h₂) (h₁pos : 0 < h₁) :
    p ∈ openBox w (h₁ + h₂) := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hp
  exact ⟨q1, q2, q3, q4, q5, by linarith⟩

/-- In a tangle with straight ends an arc that starts or ends on a face of the box crosses it:
the vertical component of its velocity there has the sign that leads into the box at the
initial point and out of the box at the final point. -/
theorem HasStraightEnds.deriv_snd_snd {T : TangleB a c} (hT : T.HasStraightEnds) (i : Fin a) :
    ((T.arc i 0).2.2 = 0 → 0 < (deriv (T.arc i) 0).2.2) ∧
      ((T.arc i 0).2.2 = T.height → (deriv (T.arc i) 0).2.2 < 0) ∧
      ((T.arc i 1).2.2 = 0 → (deriv (T.arc i) 1).2.2 < 0) ∧
      ((T.arc i 1).2.2 = T.height → 0 < (deriv (T.arc i) 1).2.2) := by
  obtain ⟨⟨ε, hε, hc⟩, -⟩ := hT i
  have ht0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have ht1 : min (ε / 2) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htε : min (ε / 2) (1 / 2) < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  generalize min (ε / 2) (1 / 2) = t at ht0 ht1 htε
  have e₀ : (T.arc i t).2.2 = (T.arc i 0).2.2 + t * (deriv (T.arc i) 0).2.2 := by
    rw [(hc t (by rw [abs_of_pos ht0]; exact htε)).1]
    simp
  have e₁ : (T.arc i (1 + -t)).2.2 = (T.arc i 1).2.2 + -t * (deriv (T.arc i) 1).2.2 := by
    rw [(hc (-t) (by rw [abs_neg, abs_of_pos ht0]; exact htε)).2]
    simp
  have b₀ := T.arc_mem_openBox i t ⟨ht0, ht1⟩
  have b₁ := T.arc_mem_openBox i (1 + -t) ⟨by linarith, by linarith⟩
  have p₀ := b₀.2.2.2.2.1
  have q₀ := b₀.2.2.2.2.2
  have p₁ := b₁.2.2.2.2.1
  have q₁ := b₁.2.2.2.2.2
  rw [e₀] at p₀ q₀
  rw [e₁] at p₁ q₁
  refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
  · rw [hz] at p₀
    by_contra hv
    nlinarith [not_lt.1 hv]
  · rw [hz] at q₀
    by_contra hv
    nlinarith [not_lt.1 hv]
  · rw [hz] at p₁
    by_contra hv
    nlinarith [not_lt.1 hv]
  · rw [hz] at q₁
    by_contra hv
    nlinarith [not_lt.1 hv]

/-- In a tangle with straight ends, a point of the oriented image on a face of the box is the
initial point of an arc if the ray there leads into the box, and the final point of an arc if it
leads out of the box. -/
theorem HasStraightEnds.exists_arc_of_mem_face {T : TangleB a c} (hT : T.HasStraightEnds)
    {p v : ℝ × ℝ × ℝ} (hm : (p, v) ∈ T.orientedCarrier) :
    (p.2.2 = 0 → (0 < v.2.2 → ∃ i, T.arc i 0 = p) ∧ (v.2.2 < 0 → ∃ i, T.arc i 1 = p)) ∧
      (p.2.2 = T.height →
        (v.2.2 < 0 → ∃ i, T.arc i 0 = p) ∧ (0 < v.2.2 → ∃ i, T.arc i 1 = p)) := by
  have key : ∀ hz : p.2.2 = 0 ∨ p.2.2 = T.height, ∃ i, ∃ t, (t = 0 ∨ t = 1) ∧ T.arc i t = p ∧
      ∃ k : ℝ, 0 < k ∧ v.2.2 = k * (deriv (T.arc i) t).2.2 := by
    intro hz
    obtain ⟨i, t, ht, hp, k, hk, hv⟩ := (T.mem_orientedCarrier_face_iff hz).1 hm
    exact ⟨i, t, ht, hp, k, hk, by rw [hv]; simp⟩
  constructor
  · intro hz
    obtain ⟨i, t, ht, hp, k, hk, hv⟩ := key (Or.inl hz)
    have hd := hT.deriv_snd_snd i
    rcases ht with rfl | rfl
    · have h1 := hd.1 (by rw [hp]; exact hz)
      exact ⟨fun _ => ⟨i, hp⟩, fun hneg => absurd hneg (not_lt.2 (by rw [hv]; positivity))⟩
    · have h1 := hd.2.2.1 (by rw [hp]; exact hz)
      exact ⟨fun hpos => absurd hpos (not_lt.2 (by rw [hv]; nlinarith)), fun _ => ⟨i, hp⟩⟩
  · intro hz
    obtain ⟨i, t, ht, hp, k, hk, hv⟩ := key (Or.inr hz)
    have hd := hT.deriv_snd_snd i
    rcases ht with rfl | rfl
    · have h1 := hd.2.1 (by rw [hp]; exact hz)
      exact ⟨fun _ => ⟨i, hp⟩, fun hpos => absurd hpos (not_lt.2 (by rw [hv]; nlinarith))⟩
    · have h1 := hd.2.2.2 (by rw [hp]; exact hz)
      exact ⟨fun hneg => absurd hneg (not_lt.2 (by rw [hv]; positivity)), fun _ => ⟨i, hp⟩⟩

variable {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}

/-- Where an arc of the upper tangle, moved up, meets an arc of the lower tangle, both are at
end points on the common face, and the velocities point the same way. -/
theorem exists_pos_smul_of_add_eq
    (hends : ∀ x v, ((x, 0, 0), v) ∈ T₁.orientedCarrier ↔
      ((x, 0, T₂.height), v) ∈ T₂.orientedCarrier)
    {i : Fin a₁} {i' : Fin a₂} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (e : T₁.arc i t + (0, 0, T₂.height) = T₂.arc i' t') :
    (T₁.arc i t).2.2 = 0 ∧ (T₂.arc i' t').2.2 = T₂.height ∧
      ∃ k : ℝ, 0 < k ∧ deriv (T₁.arc i) t = k • deriv (T₂.arc i') t' := by
  have ez : (T₁.arc i t).2.2 + T₂.height = (T₂.arc i' t').2.2 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  have hz₁ := (T₁.arc_snd_snd_mem_Icc i ht).1
  have hz₂ := (T₂.arc_snd_snd_mem_Icc i' ht').2
  have hz : (T₁.arc i t).2.2 = 0 := by linarith
  have hz' : (T₂.arc i' t').2.2 = T₂.height := by linarith
  have hy : (T₁.arc i t).2.1 = 0 := by
    rcases T₁.eq_zero_or_eq_one_of_arc_snd_snd_eq_zero i ht hz with rfl | rfl
    · exact (T₁.arc_zero_mem i).2.2.1
    · exact (T₁.arc_one_mem i).2.2.1
  have hp : T₁.arc i t = ((T₁.arc i t).1, 0, 0) := Prod.ext rfl (Prod.ext hy hz)
  have hp' : T₂.arc i' t' = ((T₁.arc i t).1, 0, T₂.height) := by
    rw [← e]
    nth_rewrite 1 [hp]
    simp
  have m₁ : (((T₁.arc i t).1, 0, 0), deriv (T₁.arc i) t) ∈ T₁.orientedCarrier := by
    have h := T₁.mem_orientedCarrier_arc i ht one_pos
    rw [one_smul] at h
    rw [← hp]
    exact h
  have m₂ : (((T₁.arc i t).1, 0, T₂.height), deriv (T₂.arc i') t') ∈ T₂.orientedCarrier := by
    have h := T₂.mem_orientedCarrier_arc i' ht' one_pos
    rw [one_smul] at h
    rw [← hp']
    exact h
  exact ⟨hz, hz', T₂.exists_pos_smul_eq_of_mem_orientedCarrier m₂ ((hends _ _).1 m₁)⟩

/-- An arc of the upper tangle, moved up, meets an arc of the lower tangle only where one of
them ends and the other one starts. -/
theorem eq_one_and_eq_zero_or_of_add_eq
    (hends : ∀ x v, ((x, 0, 0), v) ∈ T₁.orientedCarrier ↔
      ((x, 0, T₂.height), v) ∈ T₂.orientedCarrier)
    (h₁ : T₁.HasStraightEnds) (h₂ : T₂.HasStraightEnds)
    {i : Fin a₁} {i' : Fin a₂} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (e : T₁.arc i t + (0, 0, T₂.height) = T₂.arc i' t') :
    (t = 1 ∧ t' = 0) ∨ (t = 0 ∧ t' = 1) := by
  obtain ⟨hz, hz', k, hk, hd⟩ := exists_pos_smul_of_add_eq hends ht ht' e
  have hd' : (deriv (T₁.arc i) t).2.2 = k * (deriv (T₂.arc i') t').2.2 := by
    rw [hd]
    simp
  rcases T₁.eq_zero_or_eq_one_of_arc_snd_snd_eq_zero i ht hz with rfl | rfl <;>
    rcases T₂.eq_zero_or_eq_one_of_arc_snd_snd_eq_height i' ht' hz' with rfl | rfl
  · have s₁ := (h₁.deriv_snd_snd i).1 hz
    have s₂ := (h₂.deriv_snd_snd i').2.1 hz'
    nlinarith
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have s₁ := (h₁.deriv_snd_snd i).2.2.1 hz
    have s₂ := (h₂.deriv_snd_snd i').2.2.2 hz'
    nlinarith

/-- Two tangles with straight ends whose ends match, the upper one moved up by the height of the
lower one, form a weave in the box of the total height. -/
theorem isWeave_of_hasStraightEnds (hw : T₁.width = T₂.width)
    (hends : ∀ x v, ((x, 0, 0), v) ∈ T₁.orientedCarrier ↔
      ((x, 0, T₂.height), v) ∈ T₂.orientedCarrier)
    (h₁ : T₁.HasStraightEnds) (h₂ : T₂.HasStraightEnds) :
    IsWeave T₂.width (T₁.height + T₂.height) (Finset.univ : Finset (Fin a₁ ⊕ Fin a₂))
      (Sum.elim (fun i t => T₁.arc i t + (0, 0, T₂.height)) T₂.arc)
      (Sum.elim (fun j t => T₁.circle j t + (0, 0, T₂.height)) T₂.circle) := by
  have hd : ∀ i t, deriv (fun t => T₁.arc i t + (0, 0, T₂.height)) t = deriv (T₁.arc i) t :=
    fun i t => deriv_add_const _
  have hd' : ∀ j t, deriv (fun t => T₁.circle j t + (0, 0, T₂.height)) t =
      deriv (T₁.circle j) t := fun j t => deriv_add_const _
  have hpos₁ := T₁.height_pos
  have hpos₂ := T₂.height_pos
  have hcz : ∀ j t, (T₁.circle j t + (0, 0, T₂.height)).2.2 = (T₁.circle j t).2.2 + T₂.height :=
    fun j t => rfl
  have haz : ∀ i t, (T₁.arc i t + (0, 0, T₂.height)).2.2 = (T₁.arc i t).2.2 + T₂.height :=
    fun i t => rfl
  refine
    { arc_contDiff := ?_
      circle_contDiff := ?_
      circle_periodic := ?_
      arc_deriv_ne_zero := ?_
      circle_deriv_ne_zero := ?_
      arc_collar_zero := ?_
      arc_collar_one := ?_
      arc_speed := ?_
      arc_injective := ?_
      junction := ?_
      circle_injective := ?_
      arc_ne_circle := ?_
      arc_mem_openBox := ?_
      circle_mem_openBox := ?_
      arc_zero_mem := ?_
      arc_one_mem := ?_ }
  · rintro (i | i) -
    · exact (T₁.arc_contDiff i).add contDiff_const
    · exact T₂.arc_contDiff i
  · rintro (j | j)
    · exact (T₁.circle_contDiff j).add contDiff_const
    · exact T₂.circle_contDiff j
  · rintro (j | j) t
    · change T₁.circle j (t + 1) + (0, 0, T₂.height) = T₁.circle j t + (0, 0, T₂.height)
      rw [T₁.circle_periodic j t]
    · exact T₂.circle_periodic j t
  · rintro (i | i) - t ht
    · change deriv (fun t => T₁.arc i t + (0, 0, T₂.height)) t ≠ 0
      rw [hd]
      exact T₁.arc_deriv_ne_zero i t ht
    · exact T₂.arc_deriv_ne_zero i t ht
  · rintro (j | j) t
    · change deriv (fun t => T₁.circle j t + (0, 0, T₂.height)) t ≠ 0
      rw [hd']
      exact T₁.circle_deriv_ne_zero j t
    · exact T₂.circle_deriv_ne_zero j t
  · rintro (i | i) -
    · obtain ⟨⟨ε, hε, hc⟩, -⟩ := h₁ i
      refine ⟨ε, hε, fun t ht => ?_⟩
      change T₁.arc i t + (0, 0, T₂.height) = T₁.arc i 0 + (0, 0, T₂.height) +
        t • deriv (fun t => T₁.arc i t + (0, 0, T₂.height)) 0
      rw [hd, (hc t ht).1, add_right_comm]
    · obtain ⟨⟨ε, hε, hc⟩, -⟩ := h₂ i
      exact ⟨ε, hε, fun t ht => (hc t ht).1⟩
  · rintro (i | i) -
    · obtain ⟨⟨ε, hε, hc⟩, -⟩ := h₁ i
      refine ⟨ε, hε, fun t ht => ?_⟩
      change T₁.arc i (1 + t) + (0, 0, T₂.height) = T₁.arc i 1 + (0, 0, T₂.height) +
        t • deriv (fun t => T₁.arc i t + (0, 0, T₂.height)) 1
      rw [hd, (hc t ht).2, add_right_comm]
    · obtain ⟨⟨ε, hε, hc⟩, -⟩ := h₂ i
      exact ⟨ε, hε, fun t ht => (hc t ht).2⟩
  · rintro (i | i) -
    · change ‖deriv (fun t => T₁.arc i t + (0, 0, T₂.height)) 0‖ =
        ‖deriv (fun t => T₁.arc i t + (0, 0, T₂.height)) 1‖
      rw [hd, hd]
      exact (h₁ i).2
    · exact (h₂ i).2
  · rintro (i | i) - (i' | i') - t ht t' ht' e
    · obtain ⟨e₁, e₂⟩ := T₁.arc_injective i i' t ht t' ht' (add_right_cancel e)
      exact Or.inl ⟨congrArg Sum.inl e₁, e₂⟩
    · exact Or.inr (eq_one_and_eq_zero_or_of_add_eq hends h₁ h₂ ht ht' e)
    · rcases eq_one_and_eq_zero_or_of_add_eq hends h₁ h₂ ht' ht e.symm with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact Or.inr (Or.inr ⟨e₂, e₁⟩)
      · exact Or.inr (Or.inl ⟨e₂, e₁⟩)
    · obtain ⟨e₁, e₂⟩ := T₂.arc_injective i i' t ht t' ht' e
      exact Or.inl ⟨congrArg Sum.inr e₁, e₂⟩
  · rintro (i | i) - (i' | i') - e
    · exact absurd (T₁.arc_injective i i' 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
        (add_right_cancel e)).2 one_ne_zero
    · obtain ⟨-, hz', k, hk, hk'⟩ := exists_pos_smul_of_add_eq hends
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ e
      have hE := T₂.arc_zero_mem i'
      have e' : T₁.arc i 1 + (0, 0, T₂.height) = T₂.arc i' 0 := e
      refine ⟨?_, k, hk, ?_⟩
      · change T₁.arc i 1 + (0, 0, T₂.height) ∈ openBox _ _
        rw [e']
        exact ⟨hE.1, hE.2.1, by rw [hE.2.2.1]; norm_num, by rw [hE.2.2.1]; norm_num,
          by rw [hz']; exact hpos₂, by rw [hz']; linarith⟩
      · change deriv (fun t => T₁.arc i t + (0, 0, T₂.height)) 1 = k • deriv (T₂.arc i') 0
        rw [hd, hk']
    · obtain ⟨-, hz', k, hk, hk'⟩ := exists_pos_smul_of_add_eq hends
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ e.symm
      have hE := T₂.arc_one_mem i
      refine ⟨?_, k⁻¹, inv_pos.2 hk, ?_⟩
      · change T₂.arc i 1 ∈ openBox _ _
        exact ⟨hE.1, hE.2.1, by rw [hE.2.2.1]; norm_num, by rw [hE.2.2.1]; norm_num,
          by rw [hz']; exact hpos₂, by rw [hz']; linarith⟩
      · change deriv (T₂.arc i) 1 = k⁻¹ • deriv (fun t => T₁.arc i' t + (0, 0, T₂.height)) 0
        rw [hd, hk', smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    · exact absurd (T₂.arc_injective i i' 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩ e).2
        one_ne_zero
  · rintro (j | j) (j' | j') t ht t' ht' e
    · obtain ⟨e₁, e₂⟩ := T₁.circle_injective j j' t ht t' ht' (add_right_cancel e)
      exact ⟨congrArg Sum.inl e₁, e₂⟩
    · have ez : (T₁.circle j t).2.2 + T₂.height = (T₂.circle j' t').2.2 :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      linarith [(T₁.circle_snd_snd_mem_Ioo j t).1, (T₂.circle_snd_snd_mem_Ioo j' t').2]
    · have ez : (T₂.circle j t).2.2 = (T₁.circle j' t').2.2 + T₂.height :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      linarith [(T₁.circle_snd_snd_mem_Ioo j' t').1, (T₂.circle_snd_snd_mem_Ioo j t).2]
    · obtain ⟨e₁, e₂⟩ := T₂.circle_injective j j' t ht t' ht' e
      exact ⟨congrArg Sum.inr e₁, e₂⟩
  · rintro (i | i) - (j | j) t ht t' e
    · exact T₁.arc_ne_circle i j t ht t' (add_right_cancel e)
    · have ez : (T₁.arc i t).2.2 + T₂.height = (T₂.circle j t').2.2 :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      linarith [(T₁.arc_snd_snd_mem_Icc i ht).1, (T₂.circle_snd_snd_mem_Ioo j t').2]
    · have ez : (T₂.arc i t).2.2 = (T₁.circle j t').2.2 + T₂.height :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      linarith [(T₂.arc_snd_snd_mem_Icc i ht).2, (T₁.circle_snd_snd_mem_Ioo j t').1]
    · exact T₂.arc_ne_circle i j t ht t' e
  · rintro (i | i) - t ht
    · exact add_mem_openBox (hw ▸ T₁.arc_mem_openBox i t ht) hpos₂
    · exact mem_openBox_add (T₂.arc_mem_openBox i t ht) hpos₁
  · rintro (j | j) t
    · exact add_mem_openBox (hw ▸ T₁.circle_mem_openBox j t) hpos₂
    · exact mem_openBox_add (T₂.circle_mem_openBox j t) hpos₁
  · rintro (i | i) -
    · have hE := T₁.arc_zero_mem i
      rcases hE.2.2.2 with hz | hz
      · right
        have hp : T₁.arc i 0 = ((T₁.arc i 0).1, 0, 0) := Prod.ext rfl (Prod.ext hE.2.2.1 hz)
        have m₁ : (((T₁.arc i 0).1, 0, 0), deriv (T₁.arc i) 0) ∈ T₁.orientedCarrier := by
          have hm := T₁.mem_orientedCarrier_arc i ⟨le_rfl, zero_le_one⟩ one_pos
          rw [one_smul] at hm
          rw [← hp]
          exact hm
        obtain ⟨i', hi'⟩ := ((h₂.exists_arc_of_mem_face ((hends _ _).1 m₁)).2 rfl).2
          ((h₁.deriv_snd_snd i).1 hz)
        refine ⟨Sum.inr i', Finset.mem_univ _, ?_⟩
        change T₂.arc i' 1 = T₁.arc i 0 + (0, 0, T₂.height)
        rw [hi']
        nth_rewrite 2 [hp]
        simp
      · left
        change T₁.arc i 0 + (0, 0, T₂.height) ∈ endLines _ _
        exact ⟨by simpa using hE.1, by rw [← hw]; simpa using hE.2.1, by simpa using hE.2.2.1,
          Or.inr (by rw [haz, hz])⟩
    · have hE := T₂.arc_zero_mem i
      rcases hE.2.2.2 with hz | hz
      · left
        exact ⟨hE.1, hE.2.1, hE.2.2.1, Or.inl hz⟩
      · right
        have hp : T₂.arc i 0 = ((T₂.arc i 0).1, 0, T₂.height) :=
          Prod.ext rfl (Prod.ext hE.2.2.1 hz)
        have m₂ : (((T₂.arc i 0).1, 0, T₂.height), deriv (T₂.arc i) 0) ∈ T₂.orientedCarrier := by
          have hm := T₂.mem_orientedCarrier_arc i ⟨le_rfl, zero_le_one⟩ one_pos
          rw [one_smul] at hm
          rw [← hp]
          exact hm
        obtain ⟨i', hi'⟩ := ((h₁.exists_arc_of_mem_face ((hends _ _).2 m₂)).1 rfl).2
          ((h₂.deriv_snd_snd i).2.1 hz)
        refine ⟨Sum.inl i', Finset.mem_univ _, ?_⟩
        change T₁.arc i' 1 + (0, 0, T₂.height) = T₂.arc i 0
        rw [hi']
        nth_rewrite 2 [hp]
        simp
  · rintro (i | i) -
    · have hE := T₁.arc_one_mem i
      rcases hE.2.2.2 with hz | hz
      · right
        have hp : T₁.arc i 1 = ((T₁.arc i 1).1, 0, 0) := Prod.ext rfl (Prod.ext hE.2.2.1 hz)
        have m₁ : (((T₁.arc i 1).1, 0, 0), deriv (T₁.arc i) 1) ∈ T₁.orientedCarrier := by
          have hm := T₁.mem_orientedCarrier_arc i ⟨zero_le_one, le_rfl⟩ one_pos
          rw [one_smul] at hm
          rw [← hp]
          exact hm
        obtain ⟨i', hi'⟩ := ((h₂.exists_arc_of_mem_face ((hends _ _).1 m₁)).2 rfl).1
          ((h₁.deriv_snd_snd i).2.2.1 hz)
        refine ⟨Sum.inr i', Finset.mem_univ _, ?_⟩
        change T₁.arc i 1 + (0, 0, T₂.height) = T₂.arc i' 0
        rw [hi']
        nth_rewrite 1 [hp]
        simp
      · left
        change T₁.arc i 1 + (0, 0, T₂.height) ∈ endLines _ _
        exact ⟨by simpa using hE.1, by rw [← hw]; simpa using hE.2.1, by simpa using hE.2.2.1,
          Or.inr (by rw [haz, hz])⟩
    · have hE := T₂.arc_one_mem i
      rcases hE.2.2.2 with hz | hz
      · left
        exact ⟨hE.1, hE.2.1, hE.2.2.1, Or.inl hz⟩
      · right
        have hp : T₂.arc i 1 = ((T₂.arc i 1).1, 0, T₂.height) :=
          Prod.ext rfl (Prod.ext hE.2.2.1 hz)
        have m₂ : (((T₂.arc i 1).1, 0, T₂.height), deriv (T₂.arc i) 1) ∈ T₂.orientedCarrier := by
          have hm := T₂.mem_orientedCarrier_arc i ⟨zero_le_one, le_rfl⟩ one_pos
          rw [one_smul] at hm
          rw [← hp]
          exact hm
        obtain ⟨i', hi'⟩ := ((h₁.exists_arc_of_mem_face ((hends _ _).2 m₂)).1 rfl).1
          ((h₂.deriv_snd_snd i).2.2.2 hz)
        refine ⟨Sum.inl i', Finset.mem_univ _, ?_⟩
        change T₂.arc i 1 = T₁.arc i' 0 + (0, 0, T₂.height)
        rw [hi']
        nth_rewrite 1 [hp]
        simp

/-- The oriented image of the weave of two tangles. -/
theorem weaveRays_of_tangles (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂) :
    weaveRays (Finset.univ : Finset (Fin a₁ ⊕ Fin a₂))
        (Sum.elim (fun i t => T₁.arc i t + (0, 0, T₂.height)) T₂.arc)
        (Sum.elim (fun j t => T₁.circle j t + (0, 0, T₂.height)) T₂.circle) =
      T₂.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, T₂.height), q.2)) ''
          T₁.orientedCarrier := by
  rw [orientedCarrier_eq_iUnion T₁, orientedCarrier_eq_iUnion T₂, image_union, image_iUnion,
    image_iUnion]
  simp only [image_add_curveRays]
  ext q
  simp only [weaveRays, mem_union, mem_iUnion, exists_prop, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i | i, hq⟩ | ⟨j | j, hq⟩)
    · exact Or.inr (Or.inl ⟨i, hq⟩)
    · exact Or.inl (Or.inl ⟨i, hq⟩)
    · exact Or.inr (Or.inr ⟨j, hq⟩)
    · exact Or.inl (Or.inr ⟨j, hq⟩)
  · rintro ((⟨i, hq⟩ | ⟨j, hq⟩) | (⟨i, hq⟩ | ⟨j, hq⟩))
    · exact Or.inl ⟨Sum.inr i, hq⟩
    · exact Or.inr ⟨Sum.inr j, hq⟩
    · exact Or.inl ⟨Sum.inl i, hq⟩
    · exact Or.inr ⟨Sum.inl j, hq⟩

/-- **Gluing.**  Two tangles with straight ends, of the same width, such that the end points of
the first on its bottom line are the end points of the second on its top line, with the same
directions, have a product, and the product can be taken with straight ends. -/
theorem exists_isProduct_of_hasStraightEnds (hw : T₁.width = T₂.width)
    (hends : ∀ x v, ((x, 0, 0), v) ∈ T₁.orientedCarrier ↔
      ((x, 0, T₂.height), v) ∈ T₂.orientedCarrier)
    (h₁ : T₁.HasStraightEnds) (h₂ : T₂.HasStraightEnds) :
    ∃ (m n : ℕ) (T : TangleB m n), T.HasStraightEnds ∧ IsProduct T₁ T₂ T := by
  obtain ⟨m, n, T, e₁, e₂, e₃, e₄⟩ :=
    IsWeave.exists_tangle T₂.width_pos (add_pos T₁.height_pos T₂.height_pos) _ _ _ _ _ rfl
      (isWeave_of_hasStraightEnds hw hends h₁ h₂)
  exact ⟨m, n, T, e₄, hw, e₁, e₂, hends, by rw [e₃, weaveRays_of_tangles]⟩

end Product

end TangleB
