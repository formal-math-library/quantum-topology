/-
The action of the twist on the fundamental group of the quarters, as words.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Quarters
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.SwapRelabel
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group

/-!
# The words of the twist

The coefficients of the quarters are words in four letters with one relation. The twist is an
absorption, a swap of the ends, a pair of cancelling turns, a swap and an absorption; their
substitutions compose, up to one conjugation, to a substitution that turns the word of a curve
with two neighbouring levels in one part into the word with these levels exchanged.

## Main definitions

* `Manifold3.SeifertIsotopy.Quarters.Letters`, `Manifold3.SeifertIsotopy.Quarters.letters`

## Main results

* `Manifold3.SeifertIsotopy.Quarters.mapHom_swap_one`, `…mapHom_swap_two`
* `Manifold3.SeifertIsotopy.Quarters.Letters.mapsTo_twist_one`, `…mapsTo_twist_two`
* `Manifold3.SeifertIsotopy.Quarters.prod_twist_even`, `…prod_twist_odd`: the telescopes.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function

noncomputable section

namespace Manifold3.SeifertIsotopy.Quarters

/-- Four letters with the relation of the quarters. -/
structure Letters (G : Type*) [Group G] where
  /-- The coefficient of the first sign at the sixth corner. -/
  U : G
  /-- The coefficient of the first sign at the third corner. -/
  V : G
  /-- The coefficient of the second sign at the second corner. -/
  S : G
  /-- The coefficient of the second sign at the fifth corner. -/
  N : G
  rel : S * V * S⁻¹ * N * V⁻¹ * U * N⁻¹ * U⁻¹ = 1

/-- The images of the four letters under a homomorphism. -/
def Letters.MapsTo {G H : Type*} [Group G] [Group H] (L : Letters G) (φ : G →* H)
    (u v s n : H) : Prop :=
  φ L.U = u ∧ φ L.V = v ∧ φ L.S = s ∧ φ L.N = n

section Table

variable {X : Type*} [TopologicalSpace X] (Q : Quarters X)

/-- **The coefficients in the letters**, with the relation. -/
theorem coef_table :
    (Q.coef false true 1 = 1 ∧ Q.coef false true 3 = Q.coef false true 2 ∧
      Q.coef false true 4 = Q.coef false true 5) ∧
    (Q.coef true false 2 = Q.coef true false 1 ∧ Q.coef true false 3 = Q.coef true false 4 ∧
      Q.coef true false 5 = 1) ∧
    (Q.coef false false 1 = Q.coef true false 1 ∧
      Q.coef false false 2 = Q.coef true false 1 * Q.coef false true 2 ∧
      Q.coef false false 3 = Q.coef true false 1 * Q.coef false true 2 *
        (Q.coef true false 1)⁻¹ * Q.coef true false 4 ∧
      Q.coef false false 4 = Q.coef true false 1 * Q.coef false true 2 *
        (Q.coef true false 1)⁻¹ * Q.coef true false 4 * (Q.coef false true 2)⁻¹ *
          Q.coef false true 5 ∧
      Q.coef false false 5 = Q.coef false true 5) ∧
    Q.coef true false 1 * Q.coef false true 2 * (Q.coef true false 1)⁻¹ * Q.coef true false 4 *
      (Q.coef false true 2)⁻¹ * Q.coef false true 5 * (Q.coef true false 4)⁻¹ *
        (Q.coef false true 5)⁻¹ = 1 := by
  have hb := Q.coef_base
  have h0 := Q.coef_corner_zero
  have w0 := Q.coef_wall true 0
  have w1 := Q.coef_wall true 1
  have w2 := Q.coef_wall true 2
  have s0 := Q.coef_seam true 0
  have s1 := Q.coef_seam true 1
  have s2 := Q.coef_seam true 2
  have x0 := Q.coef_wall false 0
  have x1 := Q.coef_wall false 1
  have x2 := Q.coef_wall false 2
  have y0 := Q.coef_seam false 0
  have y1 := Q.coef_seam false 1
  have y2 := Q.coef_seam false 2
  simp only [show wallStart 0 = 0 from rfl, show wallEnd 0 = 1 from rfl,
    show wallStart 1 = 2 from rfl, show wallEnd 1 = 3 from rfl,
    show wallStart 2 = 4 from rfl, show wallEnd 2 = 5 from rfl,
    show seamStart 0 = 1 from rfl, show seamEnd 0 = 2 from rfl,
    show seamStart 1 = 3 from rfl, show seamEnd 1 = 4 from rfl,
    show seamStart 2 = 5 from rfl, show seamEnd 2 = 0 from rfl,
    hb, h0, inv_one, one_mul, mul_one] at w0 w1 w2 s0 s1 s2 x0 x1 x2 y0 y1 y2
  have t1 : Q.coef false true 1 = 1 := w0.symm
  have t3 : Q.coef false true 3 = Q.coef false true 2 := (inv_mul_eq_one.1 w1.symm).symm
  have t4 : Q.coef false true 4 = Q.coef false true 5 := inv_mul_eq_one.1 w2.symm
  have r2 : Q.coef true false 2 = Q.coef true false 1 := (inv_mul_eq_one.1 s0.symm).symm
  have r3 : Q.coef true false 3 = Q.coef true false 4 := inv_mul_eq_one.1 s1.symm
  have r5 : Q.coef true false 5 = 1 := inv_eq_one.1 s2.symm
  rw [t1, inv_one, one_mul] at y0
  rw [t3, t4] at y1
  rw [r2, r3] at x1
  rw [r5, mul_one] at x2
  have f1 : Q.coef false false 1 = Q.coef true false 1 := x0.symm
  have f2 : Q.coef false false 2 = Q.coef true false 1 * Q.coef false true 2 := by
    rw [y0, f1, mul_inv_cancel_left]
  have f3 : Q.coef false false 3 = Q.coef true false 1 * Q.coef false true 2 *
      (Q.coef true false 1)⁻¹ * Q.coef true false 4 := by
    rw [mul_assoc _ _ (Q.coef true false 4), x1, f2, mul_inv_cancel_left]
  have f4 : Q.coef false false 4 = Q.coef true false 1 * Q.coef false true 2 *
      (Q.coef true false 1)⁻¹ * Q.coef true false 4 * (Q.coef false true 2)⁻¹ *
        Q.coef false true 5 := by
    rw [mul_assoc _ _ (Q.coef false true 5), y1, f3, mul_inv_cancel_left]
  have f5 : Q.coef false false 5 = Q.coef false true 5 := (inv_inj.1 y2).symm
  refine ⟨⟨t1, t3, t4⟩, ⟨r2, r3, r5⟩, ⟨f1, f2, f3, f4, f5⟩, ?_⟩
  rw [f4, f5] at x2
  rw [x2]
  group

/-- The letters of the quarters. -/
def letters : Letters (FundamentalGroup X (Q.corner 0)) :=
  ⟨Q.coef false true 5, Q.coef false true 2, Q.coef true false 1, Q.coef true false 4,
    Q.coef_table.2.2.2⟩

variable {Y : Type*} [TopologicalSpace Y] (T : Quarters Y) (f : C(X, Y))
  (h0 : f (Q.corner 0) ∈ T.base)

/-- **The swap of the ends `0` and `1`** on the letters. -/
theorem mapHom_swap_one
    (hq : ∀ s t, Set.MapsTo f (Q.quarter s t) (T.quarter (!s) (!t)))
    (hc : ∀ c, f (Q.corner c) = T.corner (SeifertBlocks.swapCorner 1 c)) :
    Q.letters.MapsTo (Q.mapHom T f h0) T.letters.U
      (T.letters.S * T.letters.V⁻¹ * T.letters.S⁻¹ * T.letters.U)
      (T.letters.U⁻¹ * T.letters.V * T.letters.N⁻¹ * T.letters.S * T.letters.V⁻¹ *
        T.letters.S⁻¹ * T.letters.U)
      (T.letters.U⁻¹ * T.letters.S⁻¹ * T.letters.U) := by
  obtain ⟨⟨t1, -, t4⟩, ⟨-, r3, r5⟩, ⟨f1, -, f3, f4, f5⟩, -⟩ := T.coef_table
  have h := Q.mapHom_coef_of_mapsTo T f h0 (π := fun s t => (!s, !t)) hq hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (h _ _ _).trans ?_ <;>
    simp only [SeifertBlocks.swapCorner, if_pos, Bool.not_false, Bool.not_true, Matrix.cons_val,
      letters, t1, t4, r3, r5, f1, f3, f4, f5, T.coef_corner_zero] <;>
    group

/-- **The swap of the ends `0` and `2`** on the letters. -/
theorem mapHom_swap_two
    (hq : ∀ s t, Set.MapsTo f (Q.quarter s t) (T.quarter (!s) (!t)))
    (hc : ∀ c, f (Q.corner c) = T.corner (SeifertBlocks.swapCorner 2 c)) :
    Q.letters.MapsTo (Q.mapHom T f h0) (T.letters.U⁻¹ * T.letters.V)
      (T.letters.N⁻¹ * T.letters.S * T.letters.V * T.letters.S⁻¹ * T.letters.N)
      (T.letters.S⁻¹ * T.letters.N)
      (T.letters.V⁻¹ * T.letters.S * T.letters.V * T.letters.S⁻¹ * T.letters.N) := by
  obtain ⟨⟨-, t3, -⟩, ⟨-, r3, -⟩, ⟨f1, f2, f3, f4, f5⟩, -⟩ := T.coef_table
  have h := Q.mapHom_coef_of_mapsTo T f h0 (π := fun s t => (!s, !t)) hq hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (h _ _ _).trans ?_ <;>
    simp only [SeifertBlocks.swapCorner, show (2 : Fin 3) ≠ 1 by decide, if_false, Bool.not_false,
      Bool.not_true, Matrix.cons_val, letters, t3, r3, f1, f2, f3, f4, f5] <;>
    group

end Table

namespace Letters

variable {G₀ G₁ G₂ G₃ G₄ G₅ : Type*} [Group G₀] [Group G₁] [Group G₂] [Group G₃] [Group G₄]
  [Group G₅] (L₀ : Letters G₀) (L₁ : Letters G₁) (L₂ : Letters G₂) (L₃ : Letters G₃)
  (L₄ : Letters G₄) (L₅ : Letters G₅) {φ₁ : G₀ →* G₁} {φ₂ : G₁ →* G₂} {φ₃ : G₂ →* G₃}
  {φ₄ : G₃ →* G₄} {φ₅ : G₄ →* G₅}

/-- **The twist for the first part**: absorb, swap, turn, swap and absorb. -/
theorem mapsTo_twist_one
    (h₁ : L₀.MapsTo φ₁ (L₁.U * L₁.N⁻¹ * L₁.N⁻¹) L₁.V L₁.S L₁.N)
    (h₂ : L₁.MapsTo φ₂ (L₂.U⁻¹ * L₂.V) (L₂.N⁻¹ * L₂.S * L₂.V * L₂.S⁻¹ * L₂.N) (L₂.S⁻¹ * L₂.N)
      (L₂.V⁻¹ * L₂.S * L₂.V * L₂.S⁻¹ * L₂.N))
    (h₃ : L₂.MapsTo φ₃ L₃.U L₃.V (L₃.U⁻¹ * L₃.S * L₃.V) (L₃.U⁻¹ * L₃.N))
    (h₄ : L₃.MapsTo φ₄ (L₄.U⁻¹ * L₄.V) (L₄.N⁻¹ * L₄.S * L₄.V * L₄.S⁻¹ * L₄.N) (L₄.S⁻¹ * L₄.N)
      (L₄.V⁻¹ * L₄.S * L₄.V * L₄.S⁻¹ * L₄.N))
    (h₅ : L₄.MapsTo φ₅ (L₅.U * L₅.N⁻¹ * L₅.N⁻¹) L₅.V L₅.S L₅.N) :
    let φ := φ₅.comp (φ₄.comp (φ₃.comp (φ₂.comp φ₁)))
    let K := L₅.N⁻¹ * L₅.S * L₅.V⁻¹ * L₅.S⁻¹
    φ L₀.U = K * (L₅.V * L₅.U⁻¹ * L₅.S * L₅.V * L₅.S⁻¹) * K⁻¹ ∧ φ L₀.V = K * L₅.V * K⁻¹ ∧
      φ L₀.S = K * (L₅.S * L₅.V⁻¹) * K⁻¹ := by
  intro φ K
  obtain ⟨a₁, b₁, c₁, d₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := h₂
  obtain ⟨a₃, b₃, c₃, d₃⟩ := h₃
  obtain ⟨a₄, b₄, c₄, d₄⟩ := h₄
  obtain ⟨a₅, b₅, c₅, d₅⟩ := h₅
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [φ, K, MonoidHom.comp_apply, map_mul, map_inv, a₁, b₁, c₁, a₂, b₂, c₂, d₂, a₃,
      b₃, c₃, d₃, a₄, b₄, c₄, d₄, a₅, b₅, c₅, d₅]
  · -- two conjugates of the relation are left over
    set U := L₅.U
    set V := L₅.V
    set S := L₅.S
    set N := L₅.N
    set R := S * V * S⁻¹ * N * V⁻¹ * U * N⁻¹ * U⁻¹ with hR
    have hR1 : R = 1 := L₅.rel
    set A := V⁻¹ * U * N⁻¹ * U⁻¹
    set C := N⁻¹ * S * V⁻¹ * S⁻¹ * V * U⁻¹
    refine Eq.trans ?_ (one_mul _)
    rw [← mul_inv_eq_iff_eq_mul]
    calc _ = A * R * A⁻¹ * (C * R⁻¹ * C⁻¹) := by simp only [A, C, hR]; group
      _ = 1 := by rw [hR1]; group
  · group
  · group

/-- **The twist for the second part.** -/
theorem mapsTo_twist_two
    (h₁ : L₀.MapsTo φ₁ L₁.U (L₁.V * L₁.S⁻¹ * L₁.N * L₁.S⁻¹ * L₁.N) L₁.S L₁.N)
    (h₂ : L₁.MapsTo φ₂ L₂.U (L₂.S * L₂.V⁻¹ * L₂.S⁻¹ * L₂.U)
      (L₂.U⁻¹ * L₂.V * L₂.N⁻¹ * L₂.S * L₂.V⁻¹ * L₂.S⁻¹ * L₂.U) (L₂.U⁻¹ * L₂.S⁻¹ * L₂.U))
    (h₃ : L₂.MapsTo φ₃ L₃.U (L₃.U⁻¹ * L₃.V * L₃.U) (L₃.S * L₃.V⁻¹ * L₃.U) (L₃.N * L₃.U))
    (h₄ : L₃.MapsTo φ₄ L₄.U (L₄.S * L₄.V⁻¹ * L₄.S⁻¹ * L₄.U)
      (L₄.U⁻¹ * L₄.V * L₄.N⁻¹ * L₄.S * L₄.V⁻¹ * L₄.S⁻¹ * L₄.U) (L₄.U⁻¹ * L₄.S⁻¹ * L₄.U))
    (h₅ : L₄.MapsTo φ₅ L₅.U (L₅.V * L₅.S⁻¹ * L₅.N * L₅.S⁻¹ * L₅.N) L₅.S L₅.N) :
    let φ := φ₅.comp (φ₄.comp (φ₃.comp (φ₂.comp φ₁)))
    let K := L₅.U⁻¹
    φ L₀.U = K * L₅.U * K⁻¹ ∧ φ L₀.V = K * (L₅.S⁻¹ * L₅.U * L₅.S * L₅.V⁻¹ * L₅.U) * K⁻¹ ∧
      φ L₀.S = K * (L₅.U⁻¹ * L₅.S) * K⁻¹ := by
  intro φ K
  obtain ⟨a₁, b₁, c₁, d₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := h₂
  obtain ⟨a₃, b₃, c₃, d₃⟩ := h₃
  obtain ⟨a₄, b₄, c₄, d₄⟩ := h₄
  obtain ⟨a₅, b₅, c₅, d₅⟩ := h₅
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [φ, K, MonoidHom.comp_apply, map_mul, map_inv, a₁, b₁, c₁, a₂, b₂, c₂, d₂, a₃,
      b₃, c₃, d₃, a₄, b₄, c₄, d₄, a₅, b₅, c₅, d₅]
  · group
  · group
  · -- a conjugate of the relation is left over
    set U := L₅.U
    set V := L₅.V
    set S := L₅.S
    set N := L₅.N
    set R := S * V * S⁻¹ * N * V⁻¹ * U * N⁻¹ * U⁻¹ with hR
    have hR1 : R = 1 := L₅.rel
    set A := U⁻¹ * U⁻¹ * S * N⁻¹ * U⁻¹
    refine Eq.trans ?_ (one_mul _)
    rw [← mul_inv_eq_iff_eq_mul]
    calc _ = A * R * A⁻¹ := by simp only [A, hR]; group
      _ = 1 := by rw [hR1]; group

end Letters

section Telescope

variable {G H : Type*} [Group G] [Group H] (φ : G →* H) {u v x : G} {u' v' x' : H}

/-- A product over twice as many places, two at a time. -/
theorem prod_range_two_mul (w : ℕ → G) (n : ℕ) :
    ((List.range (2 * n)).map w).prod =
      ((List.range n).map fun l => w (2 * l) * w (2 * l + 1)).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ, List.range_succ]
    simp [ih]

/-- **The levels exchanged in the first part.** Steps `u ^ (ε - 1) x v ^ b` go to steps
`u' ^ (1 - ε) x' v' ^ b'` with the levels exchanged, up to the ends. -/
theorem prod_twist_even (hv : φ v = v') (hx : φ x = x' * v')
    (hu : φ u = x' * v' * x'⁻¹ * u'⁻¹ * v') {ε b : ℕ → ℤ} (hε : ∀ l, ε l = 0 ∨ ε l = 1) (n : ℕ) :
    φ ((List.range n).map fun l => u ^ (ε l - 1) * x * v ^ b l).prod = v' ^ (ε 0 - 1) *
      ((List.range n).map fun l => u' ^ (1 - ε l) * x' * v' ^ (b l + ε l + ε (l + 1) - 1)).prod *
        v' ^ (1 - ε n) := by
  induction n with
  | zero => rw [List.range_zero, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, map_one,
      mul_one, ← zpow_add, show ε 0 - 1 + (1 - ε 0) = 0 by ring, zpow_zero]
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, map_mul, ih, map_zpow, hv, hx, hu]
    rcases hε n with h | h <;> rw [h] <;> group

/-- **The levels exchanged in the second part.** -/
theorem prod_twist_odd (hu : φ u = u') (hx : φ x = u' * x')
    (hv : φ v = u' * v'⁻¹ * x'⁻¹ * u' * x') {ε b : ℕ → ℤ} (hε : ∀ l, ε l = 0 ∨ ε l = 1) (n : ℕ) :
    φ ((List.range n).map fun l => u ^ b l * x * v ^ (ε (l + 1) - 1)).prod = u' ^ (1 - ε 0) *
      ((List.range n).map fun l =>
        u' ^ (b l + ε (l + 1) + ε l - 1) * x' * v' ^ (1 - ε (l + 1))).prod *
          u' ^ (ε n - 1) := by
  induction n with
  | zero => rw [List.range_zero, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, map_one,
      mul_one, ← zpow_add, show 1 - ε 0 + (ε 0 - 1) = 0 by ring, zpow_zero]
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, map_mul, ih, map_zpow, hu, hx, hv]
    rcases hε (n + 1) with h | h <;> rw [h] <;> group

end Telescope

end Manifold3.SeifertIsotopy.Quarters

end
