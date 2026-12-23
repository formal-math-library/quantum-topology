/-
Replacing the strands of a tangle over a rectangle by strands layered in the same way, for the
proof that Reidemeister moves of tangle diagrams do not change the isotopy class (Khovanov, A
functor-valued invariant of tangles, Proposition 10, easy direction).
-/
import Canon.Lemmas.Tangle.LayeredIsotopy
import Canon.Lemmas.Tangle.StrandWindows
import Canon.Lemmas.Tangle.WindowGluing
import Canon.Lemmas.Tangle.WindowSurgery
import Canon.Lemmas.Tangle.CircleShift

/-!
# Replacing the strands of a tangle over a rectangle

`TangleB.exists_fixedEndIsotopic_of_strands`: two tangles in generic position agree outside a
rectangle of the plane, over which each consists of `k` pairwise disjoint strands with the same
end points, layered in the same way (the strands carry ranks, the strand of smaller rank passes
in front, and a strand that crosses itself does so in a prescribed direction).  Then the first
tangle is fixed-end isotopic to a tangle with the image of the second.  The three Reidemeister
moves are the cases of one strand with a curl, two strands, and three strands.

The proof: the base points of the closed components are moved off the rectangle
(`TangleB.exists_shift_generic`); the strands are parameter windows of the components
(`TangleB.exists_isWindowing`); the windows of the two tangles are matched by monotone changes of
parameter that extend the identification of the two tangles outside the rectangle
(`TangleB.exists_gluing_pos`, `TangleB.exists_gluing_neg`); the windows of the second tangle are
glued into the first (`TangleB.exists_windowSurgery`); and the result is isotopic to the first
tangle because both are layered in the same way (`TangleB.fixedEndIsotopic_of_layers`).
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

variable {a c k : ℕ}

/-- The order of two parameters, read with a sign, is transported by a monotone change of
parameter: the sign is kept by an increasing one and reversed by a decreasing one. -/
theorem mul_lt_mul_iff_of_deriv {φ : ℝ → ℝ} {e e' : ℝ} (he' : e' = 1 ∨ e' = -1)
    (h : ((∀ t, 0 < deriv φ t) ∧ e = e') ∨ ((∀ t, deriv φ t < 0) ∧ e = -e')) (t t' : ℝ) :
    e' * φ t < e' * φ t' ↔ e * t < e * t' := by
  rcases h with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
  · have hm : StrictMono φ := strictMono_of_deriv_pos hd
    rcases he' with rfl | rfl
    · simp [hm.lt_iff_lt]
    · simp [hm.lt_iff_lt]
  · have hm : StrictAnti φ := strictAnti_of_deriv_neg hd
    rcases he' with rfl | rfl
    · simp [hm.lt_iff_gt]
    · simp [hm.lt_iff_gt]

/-- The closed coordinate rectangles are convex. -/
theorem convex_rect (p q : ℝ × ℝ) : Convex ℝ (rect p q) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

/-- **Replacing strands**, when the base points of the closed components are away from the
rectangle. -/
theorem exists_fixedEndIsotopic_of_strands_aux {T T' : TangleB a c} {p q : ℝ × ℝ}
    (hA : AgreeOutside p q T T') {α α' : Fin k → ℝ → ℝ × ℝ × ℝ}
    (hα : ∀ j, IsStrandIn p q (α j)) (hα' : ∀ j, IsStrandIn p q (α' j))
    (h0 : ∀ j, α j 0 = α' j 0) (h1 : ∀ j, α j 1 = α' j 1)
    (hT : T.carrier ∩ proj ⁻¹' rect p q = ⋃ j, α j '' Icc 0 1)
    (hT' : T'.carrier ∩ proj ⁻¹' rect p q = ⋃ j, α' j '' Icc 0 1)
    (hdisj : ∀ j l, j ≠ l → Disjoint (α j '' Icc 0 1) (α l '' Icc 0 1))
    (hdisj' : ∀ j l, j ≠ l → Disjoint (α' j '' Icc 0 1) (α' l '' Icc 0 1))
    (hb : ∀ i, proj (T.circle i 0) ∉ rect p q) (hb' : ∀ i, proj (T'.circle i 0) ∉ rect p q)
    (r ε : Fin k → ℝ) (hr : ∀ j, |r j| ≤ 1 / 2) (hsep : ∀ j l, j ≠ l → 1 / 4 ≤ |r j - r l|)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hord : ∀ j l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, proj (α j s) = proj (α l s') →
      α j s ≠ α l s' →
      ((α j s).2.1 < (α l s').2.1 ↔ (r j < r l ∨ (j = l ∧ ε j * s < ε j * s'))))
    (hord' : ∀ j l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, proj (α' j s) = proj (α' l s') →
      α' j s ≠ α' l s' →
      ((α' j s).2.1 < (α' l s').2.1 ↔ (r j < r l ∨ (j = l ∧ ε j * s < ε j * s')))) :
    ∃ T'' : TangleB a c, T''.carrier = T'.carrier ∧ T.FixedEndIsotopic T'' := by
  obtain ⟨hw, hh, hG, hG', hrect, -, hout⟩ := hA
  have hrect' : rect p q ⊆ Ioo 0 T'.width ×ˢ Ioo 0 T'.height := hw ▸ hh ▸ hrect
  obtain ⟨κ, t₀, t₁, e, hW, hends, hordT⟩ := exists_isWindowing hrect (fun j => (hα j).1)
    (fun j => (hα j).2.1) hT hdisj hb r ε hε hord
  obtain ⟨κ', s₀, s₁, e', hW', hends', hordT'⟩ := exists_isWindowing hrect' (fun j => (hα' j).1)
    (fun j => (hα' j).2.1) hT' hdisj' hb' r ε hε hord'
  have he' : ∀ j, e' j = 1 ∨ e' j = -1 := by
    intro j
    rcases hends' j with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rcases hε j with h' | h' <;> simp [h, h']
  have he : ∀ j, e j = 1 ∨ e j = -1 := by
    intro j
    rcases hends j with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rcases hε j with h' | h' <;> simp [h, h']
  have hout' : T.carrier \ proj ⁻¹' rect p q = T'.carrier \ proj ⁻¹' rect p q := by
    have hsub : proj ⁻¹' openRect p q ⊆ proj ⁻¹' rect p q :=
      preimage_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      have : x ∈ T.carrier \ proj ⁻¹' openRect p q := ⟨hx, fun h => hx' (hsub h)⟩
      rw [hout] at this
      exact ⟨this.1, hx'⟩
    · rintro ⟨hx, hx'⟩
      have : x ∈ T'.carrier \ proj ⁻¹' openRect p q := ⟨hx, fun h => hx' (hsub h)⟩
      rw [← hout] at this
      exact ⟨this.1, hx'⟩
  -- the changes of parameter between the windows
  have hφ : ∀ j, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (((∀ t, 0 < deriv φ t) ∧ φ (t₀ j) = s₀ j ∧ φ (t₁ j) = s₁ j ∧ e j = e' j) ∨
        ((∀ t, deriv φ t < 0) ∧ φ (t₀ j) = s₁ j ∧ φ (t₁ j) = s₀ j ∧ e j = -e' j)) ∧
      (∀ᶠ t in 𝓝[≤] t₀ j, T'.comp (κ' j) (φ t) = T.comp (κ j) t) ∧
      ∀ᶠ t in 𝓝[≥] t₁ j, T'.comp (κ' j) (φ t) = T.comp (κ j) t := by
    intro j
    have key : ∀ t, t ∈ Ioo (0 : ℝ) 1 → (∀ l, κ j = κ l → t ∉ Icc (t₀ l) (t₁ l)) →
        T.comp (κ j) t ∈ T'.carrier ∧ T.comp (κ j) t ∉ T'.comp (κ' j) '' Icc (s₀ j) (s₁ j) := by
      intro t ht htl
      have h1 : proj (T.comp (κ j) t) ∉ rect p q := fun h => by
        obtain ⟨l, hl, hl'⟩ := (hW.mem_iff (κ j) t (Ioo_subset_Icc_self ht)).1 h
        exact htl l hl hl'
      have h2 : T.comp (κ j) t ∈ T'.carrier \ proj ⁻¹' rect p q := by
        rw [← hout']
        exact ⟨T.mem_carrier_iff_comp.2 ⟨κ j, t, Ioo_subset_Icc_self ht, rfl⟩, h1⟩
      refine ⟨h2.1, ?_⟩
      rintro ⟨s, hs, hs'⟩
      exact h1 (hs' ▸ hW'.proj_mem j hs)
    have hl : ∀ᶠ t in 𝓝[<] t₀ j, T.comp (κ j) t ∈ T'.carrier ∧
        T.comp (κ j) t ∉ T'.comp (κ' j) '' Icc (s₀ j) (s₁ j) := by
      filter_upwards [hW.eventually_left j] with t ht using key t ht.1 ht.2
    have hr : ∀ᶠ t in 𝓝[>] t₁ j, T.comp (κ j) t ∈ T'.carrier ∧
        T.comp (κ j) t ∉ T'.comp (κ' j) '' Icc (s₀ j) (s₁ j) := by
      filter_upwards [hW.eventually_right j] with t ht using key t ht.1 ht.2
    rcases hends j with ⟨a0, a1, ae⟩ | ⟨a0, a1, ae⟩ <;>
      rcases hends' j with ⟨b0, b1, be⟩ | ⟨b0, b1, be⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5, c6⟩ := exists_gluing_pos (hW.pos j) (hW.lt j)
        (hW.lt_one j) (hW'.pos j) (hW'.lt j) (hW'.lt_one j) hl hr (by rw [a0, b0, h0])
        (by rw [a1, b1, h1])
      exact ⟨φ, c1, Or.inl ⟨c2, c3, c4, by rw [ae, be]⟩, c5, c6⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5, c6⟩ := exists_gluing_neg (hW.pos j) (hW.lt j)
        (hW.lt_one j) (hW'.pos j) (hW'.lt j) (hW'.lt_one j) hl hr (by rw [a0, b1, h0])
        (by rw [a1, b0, h1])
      exact ⟨φ, c1, Or.inr ⟨c2, c3, c4, by rw [ae, be, neg_neg]⟩, c5, c6⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5, c6⟩ := exists_gluing_neg (hW.pos j) (hW.lt j)
        (hW.lt_one j) (hW'.pos j) (hW'.lt j) (hW'.lt_one j) hl hr (by rw [a0, b1, h1])
        (by rw [a1, b0, h0])
      exact ⟨φ, c1, Or.inr ⟨c2, c3, c4, by rw [ae, be]⟩, c5, c6⟩
    · obtain ⟨φ, c1, c2, c3, c4, c5, c6⟩ := exists_gluing_pos (hW.pos j) (hW.lt j)
        (hW.lt_one j) (hW'.pos j) (hW'.lt j) (hW'.lt_one j) hl hr (by rw [a0, b0, h1])
        (by rw [a1, b1, h0])
      exact ⟨φ, c1, Or.inl ⟨c2, c3, c4, by rw [ae, be]⟩, c5, c6⟩
  choose φ hφ1 hφ2 hφ3 hφ4 using hφ
  have hφ2' : ∀ j, ((∀ t, 0 < deriv (φ j) t) ∧ φ j (t₀ j) = s₀ j ∧ φ j (t₁ j) = s₁ j) ∨
      ((∀ t, deriv (φ j) t < 0) ∧ φ j (t₀ j) = s₁ j ∧ φ j (t₁ j) = s₀ j) := fun j =>
    (hφ2 j).imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun h => ⟨h.1, h.2.1, h.2.2.1⟩)
  have hmaps : ∀ j, MapsTo (φ j) (Icc (t₀ j) (t₁ j)) (Icc (s₀ j) (s₁ j)) := fun j =>
    (injective_and_surjOn_of_deriv (hφ1 j) (hW.lt j).le (hφ2' j)).2.1
  obtain ⟨T'', hw'', hh'', hcar, hon, hoff⟩ :=
    exists_windowSurgery hw hh hW hW' hout' hφ1 hφ2' hφ3 hφ4
  have hon' : ∀ j, ∀ t ∈ Icc (t₀ j) (t₁ j), T''.comp (κ j) t = T'.comp (κ' j) (φ j t) :=
    fun j t ht => (hon j t ht).self_of_nhds
  refine ⟨T'', hcar, fixedEndIsotopic_of_layers hw'' hh'' hG (convex_rect p q) hW ?_ hoff ?_ r e
    hr hsep he hordT ?_⟩
  · intro j t ht
    rw [hon' j t ht]
    exact hW'.proj_mem j (hmaps j ht)
  · intro j t ht
    have hd : deriv (T''.comp (κ j)) t = deriv (φ j) t • deriv (T'.comp (κ' j)) (φ j t) := by
      rw [(hon j t ht).deriv_eq]
      exact deriv.scomp t ((T'.comp_contDiff (κ' j)).differentiable (by simp)).differentiableAt
        ((hφ1 j).differentiable (by simp)).differentiableAt
    rw [hd]
    change deriv (φ j) t • proj (deriv (T'.comp (κ' j)) (φ j t)) ≠ 0
    have h1 : deriv (φ j) t ≠ 0 := by
      rcases hφ2 j with h | h
      · exact (h.1 t).ne'
      · exact (h.1 t).ne
    have h2 : proj (deriv (T'.comp (κ' j)) (φ j t)) ≠ 0 :=
      hG'.1 _ (T'.mem_jets_iff_comp.2 ⟨κ' j, φ j t,
        Ioo_subset_Icc_self (hW'.Icc_subset j (hmaps j ht)), rfl⟩)
    exact smul_ne_zero h1 h2
  · intro j l t ht t' ht' hp hne
    rw [hon' j t ht, hon' l t' ht'] at hp hne ⊢
    rw [hordT' j l _ (hmaps j ht) _ (hmaps l ht') hp hne]
    refine or_congr Iff.rfl (and_congr_right ?_)
    rintro rfl
    exact mul_lt_mul_iff_of_deriv (he' j)
      ((hφ2 j).imp (fun h => ⟨h.1, h.2.2.2⟩) (fun h => ⟨h.1, h.2.2.2⟩)) t t'

/-- **Replacing strands.**  `T` and `T'` agree outside a rectangle, over which each consists of
`k` pairwise disjoint strands with the same end points; the strands are layered: where two points
of the strands of one tangle lie over one point of the plane, the one on the strand of smaller
rank `r` is in front, and on one strand the order is that of the parameter (`ε j = 1`) or the
reverse (`ε j = -1`), with the same `r`, `ε` for both tangles.  Then `T` is fixed-end isotopic to
a tangle with the image of `T'`. -/
theorem exists_fixedEndIsotopic_of_strands {T T' : TangleB a c} {p q : ℝ × ℝ}
    (hA : AgreeOutside p q T T') {α α' : Fin k → ℝ → ℝ × ℝ × ℝ}
    (hα : ∀ j, IsStrandIn p q (α j)) (hα' : ∀ j, IsStrandIn p q (α' j))
    (h0 : ∀ j, α j 0 = α' j 0) (h1 : ∀ j, α j 1 = α' j 1)
    (hT : T.carrier ∩ proj ⁻¹' rect p q = ⋃ j, α j '' Icc 0 1)
    (hT' : T'.carrier ∩ proj ⁻¹' rect p q = ⋃ j, α' j '' Icc 0 1)
    (hdisj : ∀ j l, j ≠ l → Disjoint (α j '' Icc 0 1) (α l '' Icc 0 1))
    (hdisj' : ∀ j l, j ≠ l → Disjoint (α' j '' Icc 0 1) (α' l '' Icc 0 1))
    (r ε : Fin k → ℝ) (hr : ∀ j, |r j| ≤ 1 / 2) (hsep : ∀ j l, j ≠ l → 1 / 4 ≤ |r j - r l|)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hord : ∀ j l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, proj (α j s) = proj (α l s') →
      α j s ≠ α l s' →
      ((α j s).2.1 < (α l s').2.1 ↔ (r j < r l ∨ (j = l ∧ ε j * s < ε j * s'))))
    (hord' : ∀ j l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, proj (α' j s) = proj (α' l s') →
      α' j s ≠ α' l s' →
      ((α' j s).2.1 < (α' l s').2.1 ↔ (r j < r l ∨ (j = l ∧ ε j * s < ε j * s')))) :
    ∃ T'' : TangleB a c, T''.carrier = T'.carrier ∧ T.FixedEndIsotopic T'' := by
  obtain ⟨hw, hh, hG, hG', hrect, hne, hout⟩ := hA
  have hτ : ∀ i : Fin c, ∃ τ, ∀ j, T.circle i τ ∉ α j '' Icc 0 1 := fun i =>
    exists_notMem_iUnion_image (T.circle_contDiff i).continuous (T.circle_periodic i)
      (fun t ht t' ht' h => (T.circle_injective i i t ht t' ht' h).2) (fun j => (hα j).1)
      (fun j => (hα j).2.1) hdisj
  have hτ' : ∀ i : Fin c, ∃ τ, ∀ j, T'.circle i τ ∉ α' j '' Icc 0 1 := fun i =>
    exists_notMem_iUnion_image (T'.circle_contDiff i).continuous (T'.circle_periodic i)
      (fun t ht t' ht' h => (T'.circle_injective i i t ht t' ht' h).2) (fun j => (hα' j).1)
      (fun j => (hα' j).2.1) hdisj'
  choose τ hτ using hτ
  choose τ' hτ' using hτ'
  obtain ⟨T₀, hrep, hw₀, hh₀, hc₀, hcar₀, hG₀⟩ := exists_shift_generic T hG τ
  obtain ⟨T₀', hrep', hw₀', hh₀', hc₀', hcar₀', hG₀'⟩ := exists_shift_generic T' hG' τ'
  have hA₀ : AgreeOutside p q T₀ T₀' :=
    ⟨by rw [hw₀, hw₀', hw], by rw [hh₀, hh₀', hh], hG₀, hG₀', by rw [hw₀, hh₀]; exact hrect, hne,
      by rw [hcar₀, hcar₀']; exact hout⟩
  have hb : ∀ i, proj (T₀.circle i 0) ∉ rect p q := by
    intro i h
    have hmem : T.circle i (τ i) ∈ T.carrier ∩ proj ⁻¹' rect p q :=
      ⟨Or.inr (mem_iUnion.2 ⟨i, mem_range_self _⟩), by rw [← hc₀ i]; exact h⟩
    rw [hT] at hmem
    obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    exact hτ i j hj
  have hb' : ∀ i, proj (T₀'.circle i 0) ∉ rect p q := by
    intro i h
    have hmem : T'.circle i (τ' i) ∈ T'.carrier ∩ proj ⁻¹' rect p q :=
      ⟨Or.inr (mem_iUnion.2 ⟨i, mem_range_self _⟩), by rw [← hc₀' i]; exact h⟩
    rw [hT'] at hmem
    obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    exact hτ' i j hj
  obtain ⟨T'', hcar, hiso⟩ := exists_fixedEndIsotopic_of_strands_aux hA₀ hα hα' h0 h1
    (hcar₀ ▸ hT) (hcar₀' ▸ hT') hdisj hdisj' hb hb' r ε hr hsep hε hord hord'
  exact ⟨T'', hcar.trans hcar₀', hrep.fixedEndIsotopic.trans hiso⟩

end TangleB
