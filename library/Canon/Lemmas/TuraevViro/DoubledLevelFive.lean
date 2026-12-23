/-
The even colourings of the doubled tetrahedron at the level `5` and its `SO(3)` state sum.
-/
import Canon.Lemmas.TuraevViro.StateSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The doubled tetrahedron at the level `5`

The doubled tetrahedron has the six edges of a tetrahedron.  At the level `5` its admissible
colourings with even colours take the values `0` and `2`, and there are fifteen of them: the set
of the edges of colour `2` is empty, the three edges at a vertex, the four edges of a cycle, five
edges, or all six.  This file lists them and evaluates the `SO(3)` state sum of the doubled
tetrahedron with any set of ideal vertices, where `[5] = 0`, `[4] = -1` and `[3] = -[2]`.

## Main results

* `TuraevViro.doubledTetrahedron.sum_filter_even_admissibleColourings_five`: a sum over the
  admissible colourings with even colours at the level `5` is a sum over fifteen colourings.
* `TuraevViro.doubledTetrahedron.turaevViroSO3_level_five`: the `SO(3)` state sum at the level
  `5` is `η'₅^(2|V|) (1 + 8 [2]² - 6 [2]³)`, with `|V|` the number of the vertices that are not
  ideal.
-/

namespace TuraevViro

open QuantumGroup GluedTetrahedra

namespace doubledTetrahedron

/-- The colouring of the six edges of a tetrahedron with the colours `a`, `b`, `c`, `d`, `e`, `f`
on the edges `e₀₁`, `e₀₂`, `e₁₂`, `e₂₃`, `e₁₃`, `e₀₃`. -/
def sixColours (a b c d e f : ℕ) : TetEdge → ℕ := fun s =>
  if s = TetEdge.mk' 0 1 (by decide) then a
  else if s = TetEdge.mk' 0 2 (by decide) then b
  else if s = TetEdge.mk' 1 2 (by decide) then c
  else if s = TetEdge.mk' 2 3 (by decide) then d
  else if s = TetEdge.mk' 1 3 (by decide) then e
  else f

variable (a b c d e f : ℕ)

@[simp]
theorem sixColours_zero_one : sixColours a b c d e f (TetEdge.mk' 0 1 (by decide)) = a := by
  unfold sixColours
  rw [if_pos rfl]

@[simp]
theorem sixColours_zero_two : sixColours a b c d e f (TetEdge.mk' 0 2 (by decide)) = b := by
  unfold sixColours
  rw [if_neg (by decide), if_pos rfl]

@[simp]
theorem sixColours_one_two : sixColours a b c d e f (TetEdge.mk' 1 2 (by decide)) = c := by
  unfold sixColours
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl]

@[simp]
theorem sixColours_two_three : sixColours a b c d e f (TetEdge.mk' 2 3 (by decide)) = d := by
  unfold sixColours
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

@[simp]
theorem sixColours_one_three : sixColours a b c d e f (TetEdge.mk' 1 3 (by decide)) = e := by
  unfold sixColours
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

@[simp]
theorem sixColours_zero_three : sixColours a b c d e f (TetEdge.mk' 0 3 (by decide)) = f := by
  unfold sixColours
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide)]

/-- The colouring of the six edges with twice the six numbers of `p`. -/
def doubleColours (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : TetEdge → ℕ :=
  sixColours (2 * p.1) (2 * p.2.1) (2 * p.2.2.1) (2 * p.2.2.2.1) (2 * p.2.2.2.2.1)
    (2 * p.2.2.2.2.2)

/-- The six-tuples of numbers `0` or `1` whose doubles, as colours of the edges `e₀₁`, `e₀₂`,
`e₁₂`, `e₂₃`, `e₁₃`, `e₀₃` of a tetrahedron, are admissible at the level `5` on its four sides. -/
def evenSix : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2 ×ˢ
    Finset.range 2).filter fun p =>
      Admissible 5 (2 * p.2.2.1) (2 * p.2.2.2.2.1) (2 * p.2.2.2.1) ∧
        Admissible 5 (2 * p.2.1) (2 * p.2.2.2.2.2) (2 * p.2.2.2.1) ∧
        Admissible 5 (2 * p.1) (2 * p.2.2.2.2.2) (2 * p.2.2.2.2.1) ∧
        Admissible 5 (2 * p.1) (2 * p.2.1) (2 * p.2.2.1)

/-- There are fifteen such six-tuples: zero, the four stars of a vertex, the three cycles of four
edges, the six complements of an edge, and the tuple of all six edges. -/
theorem evenSix_eq : evenSix =
    {(0, 0, 0, 0, 0, 0),
      (1, 1, 0, 0, 0, 1), (1, 0, 1, 0, 1, 0), (0, 1, 1, 1, 0, 0), (0, 0, 0, 1, 1, 1),
      (0, 1, 1, 0, 1, 1), (1, 0, 1, 1, 0, 1), (1, 1, 0, 1, 1, 0),
      (0, 1, 1, 1, 1, 1), (1, 0, 1, 1, 1, 1), (1, 1, 0, 1, 1, 1), (1, 1, 1, 0, 1, 1),
      (1, 1, 1, 1, 0, 1), (1, 1, 1, 1, 1, 0),
      (1, 1, 1, 1, 1, 1)} := by
  decide

variable (I : Fin 4 → Prop)

/-- At the level `5` a sum over the admissible colourings of the doubled tetrahedron with even
colours is a sum over the six-tuples of `evenSix`: the colours are `0` or `2`. -/
theorem sum_filter_even_admissibleColourings_five {N : Type*} [AddCommMonoid N]
    (F : ((doubledTetrahedron I).Edge → ℕ) → N) :
    ∑ c ∈ ((doubledTetrahedron I).admissibleColourings 5).filter fun c => ∀ e, Even (c e), F c =
      ∑ p ∈ evenSix, F (colouring I (doubleColours p)) := by
  classical
  have key : ∀ g : TetEdge → ℕ, (∀ s, Even (g s)) →
      doubleColours (g (TetEdge.mk' 0 1 (by decide)) / 2, g (TetEdge.mk' 0 2 (by decide)) / 2,
        g (TetEdge.mk' 1 2 (by decide)) / 2, g (TetEdge.mk' 2 3 (by decide)) / 2,
        g (TetEdge.mk' 1 3 (by decide)) / 2, g (TetEdge.mk' 0 3 (by decide)) / 2) = g := by
    intro g hg
    funext s
    have hs := Finset.mem_univ s
    rw [univ_tetEdge] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [doubleColours, Nat.two_mul_div_two_of_even (hg _)]
  have heven : ∀ p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ, ∀ s, Even (doubleColours p s) := by
    intro p s
    have hs := Finset.mem_univ s
    rw [univ_tetEdge] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [doubleColours]
  have hL : ∀ c ∈ ((doubledTetrahedron I).admissibleColourings 5).filter
      fun c => ∀ e, Even (c e),
      colouring I (doubleColours
        (c ((doubledTetrahedron I).edge false (TetEdge.mk' 0 1 (by decide))) / 2,
        c ((doubledTetrahedron I).edge false (TetEdge.mk' 0 2 (by decide))) / 2,
        c ((doubledTetrahedron I).edge false (TetEdge.mk' 1 2 (by decide))) / 2,
        c ((doubledTetrahedron I).edge false (TetEdge.mk' 2 3 (by decide))) / 2,
        c ((doubledTetrahedron I).edge false (TetEdge.mk' 1 3 (by decide))) / 2,
        c ((doubledTetrahedron I).edge false (TetEdge.mk' 0 3 (by decide))) / 2)) = c := by
    intro c hc
    obtain ⟨g, rfl⟩ : ∃ g, c = colouring I g := ⟨_, eq_colouring I c⟩
    simp only [colouring_edge]
    rw [key g fun s => by
      have := (Finset.mem_filter.1 hc).2 ((doubledTetrahedron I).edge false s)
      rwa [colouring_edge] at this]
  refine Finset.sum_nbij'
    (fun c => (c ((doubledTetrahedron I).edge false (TetEdge.mk' 0 1 (by decide))) / 2,
      c ((doubledTetrahedron I).edge false (TetEdge.mk' 0 2 (by decide))) / 2,
      c ((doubledTetrahedron I).edge false (TetEdge.mk' 1 2 (by decide))) / 2,
      c ((doubledTetrahedron I).edge false (TetEdge.mk' 2 3 (by decide))) / 2,
      c ((doubledTetrahedron I).edge false (TetEdge.mk' 1 3 (by decide))) / 2,
      c ((doubledTetrahedron I).edge false (TetEdge.mk' 0 3 (by decide))) / 2))
    (fun p => colouring I (doubleColours p)) ?_ ?_ hL ?_ ?_
  · intro c hc
    obtain ⟨g, rfl⟩ : ∃ g, c = colouring I g := ⟨_, eq_colouring I c⟩
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    obtain ⟨h1, k0, k1, k2, k3⟩ := (colouring_mem_admissibleColourings I 5 g).1 hc1
    have hg : ∀ s, Even (g s) := fun s => by
      have := hc2 ((doubledTetrahedron I).edge false s)
      rwa [colouring_edge] at this
    have hlt : ∀ s, g s / 2 < 2 := fun s => by
      have := h1 s
      omega
    simp only [evenSix, Finset.mem_filter, Finset.mem_product, Finset.mem_range, colouring_edge,
      Nat.two_mul_div_two_of_even (hg _)]
    exact ⟨⟨hlt _, hlt _, hlt _, hlt _, hlt _, hlt _⟩, k0, k1, k2, k3⟩
  · intro p hp
    simp only [evenSix, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨ha, hb, hc, hd, he, hf⟩, k0, k1, k2, k3⟩ := hp
    refine Finset.mem_filter.2 ⟨(colouring_mem_admissibleColourings I 5 _).2 ⟨fun s => ?_, ?_⟩,
      fun e => heven p _⟩
    · have hs := Finset.mem_univ s
      rw [univ_tetEdge] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [doubleColours] <;> omega
    · simpa [doubleColours] using ⟨k0, k1, k2, k3⟩
  · rintro ⟨a, b, c, d, e, f⟩ -
    simp [colouring_edge, doubleColours]
  · intro c hc
    exact congrArg F (hL c hc).symm

variable {K : Type*} [Field K]

/-- The weights of the fifteen admissible colourings with even colours of the doubled tetrahedron
at the level `5`, at a unit `A` with `[5] = 0`, `[4] = -1`, `[3] = -[2]` and `[2] ≠ 0`: zero has
the weight `1`, the stars, the cycles and the colouring of all six edges have the weight `[2]²`,
and the complements of an edge have the weight `-[2]³`. -/
theorem kauffmanLinsWeight_level_five {A : Kˣ} (q3 : qInt (A ^ 2) 3 = -qInt (A ^ 2) 2)
    (q4 : qInt (A ^ 2) 4 = (-1 : K)) (q5 : qInt (A ^ 2) 5 = (0 : K))
    (h2 : qInt (A ^ 2) 2 ≠ (0 : K)) :
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (0, 0, 0, 0, 0, 0))) =
      1 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (1, 1, 0, 0, 0, 1))) =
      qInt (A ^ 2) 2 ^ 2 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (1, 0, 1, 0, 1, 0))) =
      qInt (A ^ 2) 2 ^ 2 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (0, 1, 1, 1, 0, 0))) =
      qInt (A ^ 2) 2 ^ 2 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (0, 0, 0, 1, 1, 1))) =
      qInt (A ^ 2) 2 ^ 2 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (0, 1, 1, 0, 1, 1))) =
      qInt (A ^ 2) 2 ^ 2 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (1, 0, 1, 1, 0, 1))) =
      qInt (A ^ 2) 2 ^ 2 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (1, 1, 0, 1, 1, 0))) =
      qInt (A ^ 2) 2 ^ 2 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (0, 1, 1, 1, 1, 1))) =
      -qInt (A ^ 2) 2 ^ 3 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (1, 0, 1, 1, 1, 1))) =
      -qInt (A ^ 2) 2 ^ 3 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (1, 1, 0, 1, 1, 1))) =
      -qInt (A ^ 2) 2 ^ 3 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (1, 1, 1, 0, 1, 1))) =
      -qInt (A ^ 2) 2 ^ 3 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (1, 1, 1, 1, 0, 1))) =
      -qInt (A ^ 2) 2 ^ 3 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (1, 1, 1, 1, 1, 0))) =
      -qInt (A ^ 2) 2 ^ 3 ∧
    (doubledTetrahedron I).kauffmanLinsWeight A (colouring I (doubleColours (1, 1, 1, 1, 1, 1))) =
      qInt (A ^ 2) 2 ^ 2 := by
  have hI : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [kauffmanLinsWeight_colouring, prod_tetEdge] <;>
    simp only [doubleColours, sixColours_zero_one, sixColours_zero_two, sixColours_one_two,
      sixColours_two_three, sixColours_one_three, sixColours_zero_three] <;>
    simp [theta, tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ, hI, q3, q4, q5] <;>
    field_simp

/-- The `SO(3)` state sum at the level `5` of the doubled tetrahedron with the vertices `I` ideal,
at a unit `A` with `[5] = 0`, `[4] = -1`, `[3] = -[2]` and `[2] ≠ 0`, as at a primitive tenth root
of unity: `η'₅^(2|V|) (1 + 8 [2]² - 6 [2]³)`, with `|V|` the number of the vertices that are not
ideal and `η'₅² = (A² - A⁻²)² / (-5)`. -/
theorem turaevViroSO3_level_five {A : Kˣ} (q3 : qInt (A ^ 2) 3 = -qInt (A ^ 2) 2)
    (q4 : qInt (A ^ 2) 4 = (-1 : K)) (q5 : qInt (A ^ 2) 5 = (0 : K))
    (h2 : qInt (A ^ 2) 2 ≠ (0 : K)) :
    (doubledTetrahedron I).turaevViroSO3 5 A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-5)) ^ Nat.card {a : Fin 4 // ¬ I a} *
        (1 + 8 * qInt (A ^ 2) 2 ^ 2 - 6 * qInt (A ^ 2) 2 ^ 3) := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ :=
    kauffmanLinsWeight_level_five I q3 q4 q5 h2
  rw [turaevViroSO3, Nat.card_congr (vertexEquiv I), sum_filter_even_admissibleColourings_five,
    evenSix_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14]
  rw [Nat.cast_ofNat]
  ring

end doubledTetrahedron

end TuraevViro
