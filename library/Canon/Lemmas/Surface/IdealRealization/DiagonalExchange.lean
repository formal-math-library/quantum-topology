/-
The diagonal exchange of an ideal triangulation, with a straight new diagonal.
-/
import Canon.Surface.IdealTriangulation.Moves
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.FlipSide

/-!
# Existence of diagonal exchanges

Let two different triangles `f₁`, `f₂` of a family of ideal triangles be glued along a common
edge, the side `k₁` of `f₁` and the side `k₂` of `f₂`.  They form a square, and the glued space
of the labelling `Surface.flipSide side f₁ k₁ f₂ k₂` is homeomorphic to the glued space of
`side`: outside the square nothing moves, and the two new triangles are laid affinely on the
square, each of them cut by the old diagonal into two halves which lie in the two old triangles.
The other sides of the square may be glued to each other or to other triangles.

This gives, for every ideal triangulation and every edge between two different faces, a diagonal
exchange, whose new diagonal is the union of the two medians from the midpoint of the old
diagonal.  Made twice, it gives back the triangulation with its two faces interchanged.

## Main definitions

* `Surface.DiagonalExchange.homeomorph`: the homeomorphism from the glued space of the exchanged
  labelling onto the glued space of the labelling.
* `Surface.IdealTriangulation.diagonalExchange`: the straight diagonal exchange of an ideal
  triangulation.

## Main statements

* `Surface.IdealTriangulation.isDiagonalExchange_diagonalExchange`: it is a diagonal exchange.
* `Surface.IdealTriangulation.diagonalExchange_edgeSet`: its new diagonal is the union of two
  medians of the old faces.
* `Surface.IdealTriangulation.diagonalExchange_diagonalExchange_edgeSet`: made twice, it has the
  edges of the triangulation.
-/

open Topology

namespace Surface

namespace DiagonalExchange

/-! ### Points of the triangle given by three coordinates -/

/-- The triple of barycentric coordinates with the values `a, b, c` at the vertices
`l, l + 1, l + 2`. -/
def tri (l : Fin 3) (a b c : ℝ) : Fin 3 → ℝ :=
  fun j => if j = l then a else if j = l + 1 then b else c

/-- The coordinate at `l`. -/
@[simp]
theorem tri_self (l : Fin 3) (a b c : ℝ) : tri l a b c l = a := by
  simp [tri]

/-- The coordinate at `l + 1`. -/
@[simp]
theorem tri_add_one (l : Fin 3) (a b c : ℝ) : tri l a b c (l + 1) = b := by
  simp [tri]

/-- The coordinate at `l + 2`. -/
@[simp]
theorem tri_add_two (l : Fin 3) (a b c : ℝ) : tri l a b c (l + 2) = c := by
  simp [tri]

/-- Three non-negative numbers of sum `1`, each less than `1`, are the coordinates of a point of
the ideal triangle. -/
theorem tri_mem (l : Fin 3) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) (ha1 : a < 1) (hb1 : b < 1) (hc1 : c < 1) :
    tri l a b c ∈ idealTriangle := by
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · unfold tri
    split_ifs <;> assumption
  · fin_cases l <;> simp [tri] <;> linarith
  · unfold tri
    split_ifs <;> exact ne_of_lt ‹_›

/-- Two points of the ideal triangle with the same coordinates at `l, l + 1, l + 2` are
equal. -/
theorem ext_at (l : Fin 3) {x y : idealTriangle} (h0 : (x : Fin 3 → ℝ) l = (y : Fin 3 → ℝ) l)
    (h1 : (x : Fin 3 → ℝ) (l + 1) = (y : Fin 3 → ℝ) (l + 1))
    (h2 : (x : Fin 3 → ℝ) (l + 2) = (y : Fin 3 → ℝ) (l + 2)) : x = y :=
  Subtype.ext (fin3_ext_cyclic l h0 h1 h2)

/-- A triple of coordinates depends continuously on its three values. -/
theorem continuous_tri {X : Type*} [TopologicalSpace X] (l : Fin 3) {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun x => tri l (a x) (b x) (c x) := by
  refine continuous_pi fun j => ?_
  unfold tri
  split_ifs <;> assumption

/-- The coordinates of a point of the ideal triangle, as continuous functions of the point. -/
theorem continuous_coord (j : Fin 3) :
    Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) j :=
  (continuous_apply j).comp continuous_subtype_val

/-! ### The two halves of a triangle of the square

A point of a triangle has the coordinates `a, b, c` at the vertices `k, k + 1, k + 2`, the side
`k` being a diagonal of a square.  The other diagonal cuts the triangle along the median `a = b`
into the half `a ≤ b` and the half `b ≤ a`.  Each half lies in one of the two triangles which
the other diagonal cuts out of the square; there the point has the coordinates `a + c, a, b - a`
(first half) or `b, b + c, a - b` (second half), at the vertices `l, l + 1, l + 2` of that
triangle.  Both formulas are extended to the whole triangle, through the retraction onto the
half which keeps `c`. -/

/-- The first half: the point with coordinates `a + c, a, b - a` at `l, l + 1, l + 2`, for a
point with coordinates `a ≤ b` and `c` at `k, k + 1, k + 2`. -/
noncomputable def pieceA (k l : Fin 3) (x : idealTriangle) : idealTriangle :=
  ⟨tri l (min ((x : Fin 3 → ℝ) k) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) + (x : Fin 3 → ℝ) (k + 2))
      (min ((x : Fin 3 → ℝ) k) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2))
      (1 - (x : Fin 3 → ℝ) (k + 2) -
        2 * min ((x : Fin 3 → ℝ) k) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2)), by
    have hs := idealTriangle_sum x.2 k
    have a0 := idealTriangle_nonneg x.2 k
    have b0 := idealTriangle_nonneg x.2 (k + 1)
    have c0 := idealTriangle_nonneg x.2 (k + 2)
    have b1 := idealTriangle_lt_one x.2 (k + 1)
    have c1 := idealTriangle_lt_one x.2 (k + 2)
    have hm0 : 0 ≤ min ((x : Fin 3 → ℝ) k) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) :=
      le_min a0 (by linarith)
    have hm1 : min ((x : Fin 3 → ℝ) k) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) ≤
        (1 - (x : Fin 3 → ℝ) (k + 2)) / 2 := min_le_right _ _
    have hpos : 0 < (x : Fin 3 → ℝ) (k + 2) +
        2 * min ((x : Fin 3 → ℝ) k) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) := by
      rcases c0.lt_or_eq with hc | hc
      · linarith
      · have ha : 0 < (x : Fin 3 → ℝ) k := by
          rcases a0.lt_or_eq with ha | ha
          · exact ha
          · linarith
        have : 0 < min ((x : Fin 3 → ℝ) k) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) :=
          lt_min ha (by linarith)
        linarith
    exact tri_mem l (by linarith) hm0 (by linarith) (by ring) (by linarith) (by linarith)
      (by linarith)⟩

/-- The second half: the point with coordinates `b, b + c, a - b` at `l, l + 1, l + 2`, for a
point with coordinates `a ≥ b` and `c` at `k, k + 1, k + 2`. -/
noncomputable def pieceB (k l : Fin 3) (x : idealTriangle) : idealTriangle :=
  ⟨tri l (min ((x : Fin 3 → ℝ) (k + 1)) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2))
      (min ((x : Fin 3 → ℝ) (k + 1)) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) +
        (x : Fin 3 → ℝ) (k + 2))
      (1 - (x : Fin 3 → ℝ) (k + 2) -
        2 * min ((x : Fin 3 → ℝ) (k + 1)) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2)), by
    have hs := idealTriangle_sum x.2 k
    have a0 := idealTriangle_nonneg x.2 k
    have b0 := idealTriangle_nonneg x.2 (k + 1)
    have c0 := idealTriangle_nonneg x.2 (k + 2)
    have a1 := idealTriangle_lt_one x.2 k
    have c1 := idealTriangle_lt_one x.2 (k + 2)
    have hm0 : 0 ≤ min ((x : Fin 3 → ℝ) (k + 1)) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) :=
      le_min b0 (by linarith)
    have hm1 : min ((x : Fin 3 → ℝ) (k + 1)) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) ≤
        (1 - (x : Fin 3 → ℝ) (k + 2)) / 2 := min_le_right _ _
    have hpos : 0 < (x : Fin 3 → ℝ) (k + 2) +
        2 * min ((x : Fin 3 → ℝ) (k + 1)) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) := by
      rcases c0.lt_or_eq with hc | hc
      · linarith
      · have hb : 0 < (x : Fin 3 → ℝ) (k + 1) := by
          rcases b0.lt_or_eq with hb | hb
          · exact hb
          · linarith
        have : 0 < min ((x : Fin 3 → ℝ) (k + 1)) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) :=
          lt_min hb (by linarith)
        linarith
    exact tri_mem l hm0 (by linarith) (by linarith) (by ring) (by linarith) (by linarith)
      (by linarith)⟩

/-- The first half depends continuously on the point. -/
theorem continuous_pieceA (k l : Fin 3) : Continuous (pieceA k l) := by
  refine Continuous.subtype_mk (continuous_tri l ?_ ?_ ?_) _
  · exact ((continuous_coord k).min ((continuous_const.sub (continuous_coord (k + 2))).div_const
      2)).add (continuous_coord (k + 2))
  · exact (continuous_coord k).min ((continuous_const.sub (continuous_coord (k + 2))).div_const 2)
  · exact (continuous_const.sub (continuous_coord (k + 2))).sub (continuous_const.mul
      ((continuous_coord k).min ((continuous_const.sub (continuous_coord (k + 2))).div_const 2)))

/-- The second half depends continuously on the point. -/
theorem continuous_pieceB (k l : Fin 3) : Continuous (pieceB k l) := by
  refine Continuous.subtype_mk (continuous_tri l ?_ ?_ ?_) _
  · exact (continuous_coord (k + 1)).min
      ((continuous_const.sub (continuous_coord (k + 2))).div_const 2)
  · exact ((continuous_coord (k + 1)).min ((continuous_const.sub
      (continuous_coord (k + 2))).div_const 2)).add (continuous_coord (k + 2))
  · exact (continuous_const.sub (continuous_coord (k + 2))).sub (continuous_const.mul
      ((continuous_coord (k + 1)).min
        ((continuous_const.sub (continuous_coord (k + 2))).div_const 2)))

/-- The coordinates of the first half of a point with `a ≤ b`. -/
theorem pieceA_coords (k l : Fin 3) {x : idealTriangle}
    (h : (x : Fin 3 → ℝ) k ≤ (x : Fin 3 → ℝ) (k + 1)) :
    (pieceA k l x : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) k + (x : Fin 3 → ℝ) (k + 2) ∧
      (pieceA k l x : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k ∧
      (pieceA k l x : Fin 3 → ℝ) (l + 2) = (x : Fin 3 → ℝ) (k + 1) - (x : Fin 3 → ℝ) k := by
  have hs := idealTriangle_sum x.2 k
  have hm : min ((x : Fin 3 → ℝ) k) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) = (x : Fin 3 → ℝ) k :=
    min_eq_left (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · change tri l _ _ _ l = _
    rw [tri_self, hm]
  · change tri l _ _ _ (l + 1) = _
    rw [tri_add_one, hm]
  · change tri l _ _ _ (l + 2) = _
    rw [tri_add_two, hm]
    linarith

/-- The coordinates of the second half of a point with `b ≤ a`. -/
theorem pieceB_coords (k l : Fin 3) {x : idealTriangle}
    (h : (x : Fin 3 → ℝ) (k + 1) ≤ (x : Fin 3 → ℝ) k) :
    (pieceB k l x : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1) ∧
      (pieceB k l x : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) (k + 1) + (x : Fin 3 → ℝ) (k + 2) ∧
      (pieceB k l x : Fin 3 → ℝ) (l + 2) = (x : Fin 3 → ℝ) k - (x : Fin 3 → ℝ) (k + 1) := by
  have hs := idealTriangle_sum x.2 k
  have hm : min ((x : Fin 3 → ℝ) (k + 1)) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) =
      (x : Fin 3 → ℝ) (k + 1) := min_eq_left (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · change tri l _ _ _ l = _
    rw [tri_self, hm]
  · change tri l _ _ _ (l + 1) = _
    rw [tri_add_one, hm]
  · change tri l _ _ _ (l + 2) = _
    rw [tri_add_two, hm]
    linarith

/-! ### The sides of the square -/

section Perm

variable {F E : Type*} [DecidableEq F]

/-- The permutation of the sides of the triangles which follows a diagonal exchange: the side
`p` of the exchanged triangles lies on the edge of the old side `perm p`.  The two diagonal sides
and the sides of the other triangles are fixed; the four sides of the square go to their places
in the old triangles. -/
def perm (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) : Equiv.Perm (F × Fin 3) :=
  Equiv.swap (f₁, k₁ + 1) (f₁, k₁ + 2) * Equiv.swap (f₁, k₁ + 2) (f₂, k₂ + 1) *
    Equiv.swap (f₂, k₂ + 1) (f₂, k₂ + 2)

variable {f₁ f₂ : F} (k₁ k₂ : Fin 3)

/-- The side `b` of the new first triangle is the side `k₁ + 2` of the old first triangle. -/
theorem perm_fst_add_one (hf : f₁ ≠ f₂) : perm f₁ k₁ f₂ k₂ (f₁, k₁ + 1) = (f₁, k₁ + 2) := by
  have hff : ∀ k l : Fin 3, ((f₁, k) : F × Fin 3) ≠ (f₂, l) := fun k l h =>
    hf (congrArg Prod.fst h)
  have h12 : ((f₁, k₁ + 1) : F × Fin 3) ≠ (f₁, k₁ + 2) := fun h =>
    fin_three_add_two_ne_add_one k₁ (congrArg Prod.snd h).symm
  change Equiv.swap (f₁, k₁ + 1) (f₁, k₁ + 2) (Equiv.swap (f₁, k₁ + 2) (f₂, k₂ + 1)
    (Equiv.swap (f₂, k₂ + 1) (f₂, k₂ + 2) (f₁, k₁ + 1))) = _
  rw [Equiv.swap_apply_of_ne_of_ne (hff _ _) (hff _ _),
    Equiv.swap_apply_of_ne_of_ne h12 (hff _ _), Equiv.swap_apply_left]

/-- The side `c` of the new first triangle is the side `k₂ + 1` of the old second triangle. -/
theorem perm_fst_add_two (hf : f₁ ≠ f₂) : perm f₁ k₁ f₂ k₂ (f₁, k₁ + 2) = (f₂, k₂ + 1) := by
  have hff : ∀ k l : Fin 3, ((f₁, k) : F × Fin 3) ≠ (f₂, l) := fun k l h =>
    hf (congrArg Prod.fst h)
  change Equiv.swap (f₁, k₁ + 1) (f₁, k₁ + 2) (Equiv.swap (f₁, k₁ + 2) (f₂, k₂ + 1)
    (Equiv.swap (f₂, k₂ + 1) (f₂, k₂ + 2) (f₁, k₁ + 2))) = _
  rw [Equiv.swap_apply_of_ne_of_ne (hff _ _) (hff _ _), Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (hff _ _).symm (hff _ _).symm]

/-- The side `d` of the new second triangle is the side `k₂ + 2` of the old second triangle. -/
theorem perm_snd_add_one (hf : f₁ ≠ f₂) : perm f₁ k₁ f₂ k₂ (f₂, k₂ + 1) = (f₂, k₂ + 2) := by
  have hff : ∀ k l : Fin 3, ((f₁, k) : F × Fin 3) ≠ (f₂, l) := fun k l h =>
    hf (congrArg Prod.fst h)
  have h34 : ((f₂, k₂ + 1) : F × Fin 3) ≠ (f₂, k₂ + 2) := fun h =>
    fin_three_add_two_ne_add_one k₂ (congrArg Prod.snd h).symm
  change Equiv.swap (f₁, k₁ + 1) (f₁, k₁ + 2) (Equiv.swap (f₁, k₁ + 2) (f₂, k₂ + 1)
    (Equiv.swap (f₂, k₂ + 1) (f₂, k₂ + 2) (f₂, k₂ + 1))) = _
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hff _ _).symm h34.symm,
    Equiv.swap_apply_of_ne_of_ne (hff _ _).symm (hff _ _).symm]

/-- The side `a` of the new second triangle is the side `k₁ + 1` of the old first triangle. -/
theorem perm_snd_add_two : perm f₁ k₁ f₂ k₂ (f₂, k₂ + 2) = (f₁, k₁ + 1) := by
  change Equiv.swap (f₁, k₁ + 1) (f₁, k₁ + 2) (Equiv.swap (f₁, k₁ + 2) (f₂, k₂ + 1)
    (Equiv.swap (f₂, k₂ + 1) (f₂, k₂ + 2) (f₂, k₂ + 2))) = _
  rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]

/-- The sides which are not sides of the square are fixed. -/
theorem perm_of_ne {p : F × Fin 3} (h1 : p ≠ (f₁, k₁ + 1)) (h2 : p ≠ (f₁, k₁ + 2))
    (h3 : p ≠ (f₂, k₂ + 1)) (h4 : p ≠ (f₂, k₂ + 2)) : perm f₁ k₁ f₂ k₂ p = p := by
  change Equiv.swap (f₁, k₁ + 1) (f₁, k₁ + 2) (Equiv.swap (f₁, k₁ + 2) (f₂, k₂ + 1)
    (Equiv.swap (f₂, k₂ + 1) (f₂, k₂ + 2) p)) = _
  rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h2 h3,
    Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The labelling after the exchange is the old labelling read through the permutation of the
sides. -/
theorem flipSide_eq (side : F → Fin 3 → E) (hf : f₁ ≠ f₂) (p : F × Fin 3) :
    flipSide side f₁ k₁ f₂ k₂ p.1 p.2 =
      side (perm f₁ k₁ f₂ k₂ p).1 (perm f₁ k₁ f₂ k₂ p).2 := by
  by_cases h1 : p = (f₁, k₁ + 1)
  · rw [h1, perm_fst_add_one k₁ k₂ hf]
    exact flipSide_fst_add_one _ _ _ _ _ hf
  by_cases h2 : p = (f₁, k₁ + 2)
  · rw [h2, perm_fst_add_two k₁ k₂ hf]
    exact flipSide_fst_add_two _ _ _ _ _ hf
  by_cases h3 : p = (f₂, k₂ + 1)
  · rw [h3, perm_snd_add_one k₁ k₂ hf]
    exact flipSide_snd_add_one _ _ _ _ _ hf
  by_cases h4 : p = (f₂, k₂ + 2)
  · rw [h4, perm_snd_add_two k₁ k₂]
    exact flipSide_snd_add_two _ _ _ _ _ hf
  · rw [perm_of_ne k₁ k₂ h1 h2 h3 h4]
    obtain ⟨f, k⟩ := p
    have e1 : ¬ (f = f₁ ∧ k = k₁ + 1) := fun h => h1 (Prod.ext h.1 h.2)
    have e2 : ¬ (f = f₁ ∧ k = k₁ + 2) := fun h => h2 (Prod.ext h.1 h.2)
    have e3 : ¬ (f = f₂ ∧ k = k₂ + 1) := fun h => h3 (Prod.ext h.1 h.2)
    have e4 : ¬ (f = f₂ ∧ k = k₂ + 2) := fun h => h4 (Prod.ext h.1 h.2)
    simp only [flipSide, if_neg hf, if_neg e1, if_neg e2, if_neg e3, if_neg e4]

/-- After the exchange, still no edge is a side three times. -/
theorem sideLeTwo_flipSide {side : F → Fin 3 → E} (hf : f₁ ≠ f₂) (hle : SideLeTwo side) :
    SideLeTwo (flipSide side f₁ k₁ f₂ k₂) := by
  intro p q r hpq hqr
  rw [flipSide_eq k₁ k₂ side hf p, flipSide_eq k₁ k₂ side hf q] at hpq
  rw [flipSide_eq k₁ k₂ side hf q, flipSide_eq k₁ k₂ side hf r] at hqr
  exact (hle _ _ _ hpq hqr).imp (fun h => (perm f₁ k₁ f₂ k₂).injective h)
    (Or.imp (fun h => (perm f₁ k₁ f₂ k₂).injective h) fun h => (perm f₁ k₁ f₂ k₂).injective h)

/-- After the exchange, every edge is still a side. -/
theorem flipSide_surjective {side : F → Fin 3 → E} (hf : f₁ ≠ f₂)
    (hsurj : ∀ e : E, ∃ f k, side f k = e) (e : E) :
    ∃ f k, flipSide side f₁ k₁ f₂ k₂ f k = e := by
  obtain ⟨g, m, h⟩ := hsurj e
  refine ⟨((perm f₁ k₁ f₂ k₂).symm (g, m)).1, ((perm f₁ k₁ f₂ k₂).symm (g, m)).2, ?_⟩
  rw [flipSide_eq k₁ k₂ side hf, Equiv.apply_symm_apply]
  exact h

end Perm

/-! ### The exchanged triangles in the glued space -/

section Face

variable {F E : Type*} [DecidableEq F] (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F)
  (k₂ : Fin 3)

/-- The position in the glued space of `side` of the point `x` of the triangle `f` of the
exchanged labelling.  The triangles outside the square are the old ones.  The new first triangle
has its vertices `k₁, k₁ + 1, k₁ + 2` at the corner of the square opposite to the old diagonal
in the second triangle, at the corner opposite to it in the first triangle, and at the start of
the old diagonal; its half `a ≤ b` lies in the old first triangle and its half `b ≤ a` in the
old second triangle.  The new second triangle is placed in the same way from the other side. -/
noncomputable def face (f : F) (x : idealTriangle) : IdealRealization side :=
  if f = f₁ then
    if (x : Fin 3 → ℝ) k₁ ≤ (x : Fin 3 → ℝ) (k₁ + 1) then
      IdealRealization.mk side f₁ (pieceA k₁ k₁ x)
    else IdealRealization.mk side f₂ (pieceB k₁ k₂ x)
  else if f = f₂ then
    if (x : Fin 3 → ℝ) (k₂ + 1) ≤ (x : Fin 3 → ℝ) k₂ then
      IdealRealization.mk side f₁ (pieceB k₂ k₁ x)
    else IdealRealization.mk side f₂ (pieceA k₂ k₂ x)
  else IdealRealization.mk side f x

variable {side f₁ k₁ f₂ k₂}

omit [DecidableEq F] in
/-- Two points of the two triangles which correspond on the old diagonal are the same point of
the glued space. -/
theorem mk_diag_eq (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) {x y : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k₁ + 2) = 0) (hy : (y : Fin 3 → ℝ) (k₂ + 2) = 0)
    (h1 : (y : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₁ + 1))
    (h2 : (y : Fin 3 → ℝ) (k₂ + 1) = (x : Fin 3 → ℝ) k₁) :
    IdealRealization.mk side f₁ x = IdealRealization.mk side f₂ y :=
  Quot.sound ⟨k₁, k₂, fun h => hf (congrArg Prod.fst h), hd, hx, hy, h1, h2⟩

/-- The position of a point of the new first triangle. -/
theorem face_fst (x : idealTriangle) :
    face side f₁ k₁ f₂ k₂ f₁ x =
      if (x : Fin 3 → ℝ) k₁ ≤ (x : Fin 3 → ℝ) (k₁ + 1) then
        IdealRealization.mk side f₁ (pieceA k₁ k₁ x)
      else IdealRealization.mk side f₂ (pieceB k₁ k₂ x) := by
  rw [face, if_pos rfl]

/-- The position of a point of the new second triangle. -/
theorem face_snd (hf : f₁ ≠ f₂) (x : idealTriangle) :
    face side f₁ k₁ f₂ k₂ f₂ x =
      if (x : Fin 3 → ℝ) (k₂ + 1) ≤ (x : Fin 3 → ℝ) k₂ then
        IdealRealization.mk side f₁ (pieceB k₂ k₁ x)
      else IdealRealization.mk side f₂ (pieceA k₂ k₂ x) := by
  rw [face, if_neg hf.symm, if_pos rfl]

/-- The triangles outside the square are not moved. -/
theorem face_of_ne {f : F} (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) (x : idealTriangle) :
    face side f₁ k₁ f₂ k₂ f x = IdealRealization.mk side f x := by
  rw [face, if_neg h₁, if_neg h₂]

/-- The exchanged triangles are mapped continuously to the glued space. -/
theorem continuous_face (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (f : F) :
    Continuous (face side f₁ k₁ f₂ k₂ f) := by
  by_cases h₁ : f = f₁
  · subst h₁
    have h : face side f k₁ f₂ k₂ f = fun x : idealTriangle =>
        if (x : Fin 3 → ℝ) k₁ ≤ (x : Fin 3 → ℝ) (k₁ + 1) then
          IdealRealization.mk side f (pieceA k₁ k₁ x)
        else IdealRealization.mk side f₂ (pieceB k₁ k₂ x) := funext face_fst
    rw [h]
    refine Continuous.if_le ((IdealRealization.continuous_mk side f).comp (continuous_pieceA _ _))
      ((IdealRealization.continuous_mk side f₂).comp (continuous_pieceB _ _))
      (continuous_coord _) (continuous_coord _) fun x hx => ?_
    obtain ⟨a1, a2, a3⟩ := pieceA_coords k₁ k₁ (le_of_eq hx)
    obtain ⟨b1, b2, b3⟩ := pieceB_coords k₁ k₂ (le_of_eq hx.symm)
    exact mk_diag_eq hf hd (by rw [a3, hx, sub_self]) (by rw [b3, hx, sub_self])
      (by rw [b1, a2, hx]) (by rw [b2, a1, hx])
  · by_cases h₂ : f = f₂
    · subst h₂
      have h : face side f₁ k₁ f k₂ f = fun x : idealTriangle =>
          if (x : Fin 3 → ℝ) (k₂ + 1) ≤ (x : Fin 3 → ℝ) k₂ then
            IdealRealization.mk side f₁ (pieceB k₂ k₁ x)
          else IdealRealization.mk side f (pieceA k₂ k₂ x) := funext (face_snd hf)
      rw [h]
      refine Continuous.if_le
        ((IdealRealization.continuous_mk side f₁).comp (continuous_pieceB _ _))
        ((IdealRealization.continuous_mk side f).comp (continuous_pieceA _ _))
        (continuous_coord _) (continuous_coord _) fun x hx => ?_
      obtain ⟨a1, a2, a3⟩ := pieceA_coords k₂ k₂ (le_of_eq hx.symm)
      obtain ⟨b1, b2, b3⟩ := pieceB_coords k₂ k₁ (le_of_eq hx)
      exact mk_diag_eq hf hd (by rw [b3, hx, sub_self]) (by rw [a3, hx, sub_self])
        (by rw [a1, b2, hx]) (by rw [a2, b1, hx])
    · have h : face side f₁ k₁ f₂ k₂ f = IdealRealization.mk side f := funext (face_of_ne h₁ h₂)
      rw [h]
      exact IdealRealization.continuous_mk side f

/-- A point of a side of an exchanged triangle which is not the new diagonal goes to the point
with the same position on the corresponding side of the old triangles. -/
theorem face_of_side (hf : f₁ ≠ f₂) {f : F} {k : Fin 3} (h₁ : (f, k) ≠ (f₁, k₁))
    (h₂ : (f, k) ≠ (f₂, k₂)) {x : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    ∃ y : idealTriangle, face side f₁ k₁ f₂ k₂ f x =
        IdealRealization.mk side (perm f₁ k₁ f₂ k₂ (f, k)).1 y ∧
      (y : Fin 3 → ℝ) (perm f₁ k₁ f₂ k₂ (f, k)).2 = (x : Fin 3 → ℝ) k ∧
      (y : Fin 3 → ℝ) ((perm f₁ k₁ f₂ k₂ (f, k)).2 + 1) = (x : Fin 3 → ℝ) (k + 1) ∧
      (y : Fin 3 → ℝ) ((perm f₁ k₁ f₂ k₂ (f, k)).2 + 2) = 0 := by
  obtain ⟨hk0, hk1⟩ := idealTriangle_pos_of_side x.2 hx
  have e21 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have e22 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  have e12 : ∀ j : Fin 3, j + 1 + 2 = j := by decide
  have e11 : ∀ j : Fin 3, j + 1 + 1 = j + 2 := by decide
  by_cases hf₁ : f = f₁
  · subst hf₁
    have hk : k ≠ k₁ := fun h => h₁ (by rw [h])
    rcases fin_three_cases k₁ k with rfl | rfl | rfl
    · exact absurd rfl hk
    · -- the side `b`: it lies in the first half
      rw [e12] at hx
      rw [e11] at hk1
      have hle : (x : Fin 3 → ℝ) k₁ ≤ (x : Fin 3 → ℝ) (k₁ + 1) := by rw [hx]; exact hk0.le
      obtain ⟨a1, a2, a3⟩ := pieceA_coords k₁ k₁ hle
      refine ⟨pieceA k₁ k₁ x, ?_, ?_, ?_, ?_⟩
      · rw [face_fst, if_pos hle, perm_fst_add_one k₁ k₂ hf]
      · rw [perm_fst_add_one k₁ k₂ hf, a3, hx, sub_zero]
      · rw [perm_fst_add_one k₁ k₂ hf]
        change (pieceA k₁ k₁ x : Fin 3 → ℝ) (k₁ + 2 + 1) = (x : Fin 3 → ℝ) (k₁ + 1 + 1)
        rw [e21, e11, a1, hx, zero_add]
      · rw [perm_fst_add_one k₁ k₂ hf]
        change (pieceA k₁ k₁ x : Fin 3 → ℝ) (k₁ + 2 + 2) = 0
        rw [e22, a2, hx]
    · -- the side `c`: it lies in the second half
      rw [e22] at hx
      rw [e21] at hk1
      have hlt : ¬ (x : Fin 3 → ℝ) k₁ ≤ (x : Fin 3 → ℝ) (k₁ + 1) := by rw [hx]; exact not_le.2 hk1
      have hle : (x : Fin 3 → ℝ) (k₁ + 1) ≤ (x : Fin 3 → ℝ) k₁ := by rw [hx]; exact hk1.le
      obtain ⟨b1, b2, b3⟩ := pieceB_coords k₁ k₂ hle
      refine ⟨pieceB k₁ k₂ x, ?_, ?_, ?_, ?_⟩
      · rw [face_fst, if_neg hlt, perm_fst_add_two k₁ k₂ hf]
      · rw [perm_fst_add_two k₁ k₂ hf, b2, hx, zero_add]
      · rw [perm_fst_add_two k₁ k₂ hf]
        change (pieceB k₁ k₂ x : Fin 3 → ℝ) (k₂ + 1 + 1) = (x : Fin 3 → ℝ) (k₁ + 2 + 1)
        rw [e11, e21, b3, hx, sub_zero]
      · rw [perm_fst_add_two k₁ k₂ hf]
        change (pieceB k₁ k₂ x : Fin 3 → ℝ) (k₂ + 1 + 2) = 0
        rw [e12, b1, hx]
  · by_cases hf₂ : f = f₂
    · subst hf₂
      have hk : k ≠ k₂ := fun h => h₂ (by rw [h])
      rcases fin_three_cases k₂ k with rfl | rfl | rfl
      · exact absurd rfl hk
      · -- the side `d`: it lies in the first half
        rw [e12] at hx
        rw [e11] at hk1
        have hlt : ¬ (x : Fin 3 → ℝ) (k₂ + 1) ≤ (x : Fin 3 → ℝ) k₂ := by
          rw [hx]; exact not_le.2 hk0
        have hle : (x : Fin 3 → ℝ) k₂ ≤ (x : Fin 3 → ℝ) (k₂ + 1) := by rw [hx]; exact hk0.le
        obtain ⟨a1, a2, a3⟩ := pieceA_coords k₂ k₂ hle
        refine ⟨pieceA k₂ k₂ x, ?_, ?_, ?_, ?_⟩
        · rw [face_snd hf, if_neg hlt, perm_snd_add_one k₁ k₂ hf]
        · rw [perm_snd_add_one k₁ k₂ hf, a3, hx, sub_zero]
        · rw [perm_snd_add_one k₁ k₂ hf]
          change (pieceA k₂ k₂ x : Fin 3 → ℝ) (k₂ + 2 + 1) = (x : Fin 3 → ℝ) (k₂ + 1 + 1)
          rw [e21, e11, a1, hx, zero_add]
        · rw [perm_snd_add_one k₁ k₂ hf]
          change (pieceA k₂ k₂ x : Fin 3 → ℝ) (k₂ + 2 + 2) = 0
          rw [e22, a2, hx]
      · -- the side `a`: it lies in the second half
        rw [e22] at hx
        rw [e21] at hk1
        have hle : (x : Fin 3 → ℝ) (k₂ + 1) ≤ (x : Fin 3 → ℝ) k₂ := by rw [hx]; exact hk1.le
        obtain ⟨b1, b2, b3⟩ := pieceB_coords k₂ k₁ hle
        refine ⟨pieceB k₂ k₁ x, ?_, ?_, ?_, ?_⟩
        · rw [face_snd hf, if_pos hle, perm_snd_add_two k₁ k₂]
        · rw [perm_snd_add_two k₁ k₂, b2, hx, zero_add]
        · rw [perm_snd_add_two k₁ k₂]
          change (pieceB k₂ k₁ x : Fin 3 → ℝ) (k₁ + 1 + 1) = (x : Fin 3 → ℝ) (k₂ + 2 + 1)
          rw [e11, e21, b3, hx, sub_zero]
        · rw [perm_snd_add_two k₁ k₂]
          change (pieceB k₂ k₁ x : Fin 3 → ℝ) (k₁ + 1 + 2) = 0
          rw [e12, b1, hx]
    · have hp : perm f₁ k₁ f₂ k₂ (f, k) = (f, k) :=
        perm_of_ne k₁ k₂ (fun h => hf₁ (congrArg Prod.fst h)) (fun h => hf₁ (congrArg Prod.fst h))
          (fun h => hf₂ (congrArg Prod.fst h)) (fun h => hf₂ (congrArg Prod.fst h))
      rw [hp]
      exact ⟨x, face_of_ne hf₁ hf₂ x, rfl, rfl, hx⟩

/-- Two points which correspond on the new diagonal have the same position in the glued
space. -/
theorem face_diag (hf : f₁ ≠ f₂) {x y : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k₁ + 2) = 0) (hy : (y : Fin 3 → ℝ) (k₂ + 2) = 0)
    (h1 : (y : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₁ + 1))
    (h2 : (y : Fin 3 → ℝ) (k₂ + 1) = (x : Fin 3 → ℝ) k₁) :
    face side f₁ k₁ f₂ k₂ f₁ x = face side f₁ k₁ f₂ k₂ f₂ y := by
  rw [face_fst, face_snd hf]
  by_cases hle : (x : Fin 3 → ℝ) k₁ ≤ (x : Fin 3 → ℝ) (k₁ + 1)
  · have hle' : (y : Fin 3 → ℝ) (k₂ + 1) ≤ (y : Fin 3 → ℝ) k₂ := by rw [h1, h2]; exact hle
    rw [if_pos hle, if_pos hle']
    obtain ⟨a1, a2, a3⟩ := pieceA_coords k₁ k₁ hle
    obtain ⟨b1, b2, b3⟩ := pieceB_coords k₂ k₁ hle'
    congr 1
    refine ext_at k₁ ?_ ?_ ?_
    · rw [a1, b1, hx, h2, add_zero]
    · rw [a2, b2, hy, h2, add_zero]
    · rw [a3, b3, h1, h2]
  · have hle' : ¬ (y : Fin 3 → ℝ) (k₂ + 1) ≤ (y : Fin 3 → ℝ) k₂ := by rw [h1, h2]; exact hle
    rw [if_neg hle, if_neg hle']
    obtain ⟨a1, a2, a3⟩ := pieceA_coords k₂ k₂ (le_of_not_ge hle')
    obtain ⟨b1, b2, b3⟩ := pieceB_coords k₁ k₂ (le_of_not_ge hle)
    congr 1
    refine ext_at k₂ ?_ ?_ ?_
    · rw [a1, b1, hy, h1, add_zero]
    · rw [a2, b2, hx, h1, add_zero]
    · rw [a3, b3, h1, h2]

/-- The positions of the exchanged triangles agree on the sides glued by the exchanged
labelling. -/
theorem face_glued (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (hle : SideLeTwo side)
    (p q : (_ : F) × idealTriangle) (h : SideGlued (flipSide side f₁ k₁ f₂ k₂) p q) :
    face side f₁ k₁ f₂ k₂ p.1 p.2 = face side f₁ k₁ f₂ k₂ q.1 q.2 := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  obtain ⟨k, l, hne, hs, hx, hy, h1, h2⟩ := h
  simp only at hne hs hx hy h1 h2 ⊢
  have hle' := sideLeTwo_flipSide k₁ k₂ hf hle
  have hdd : flipSide side f₁ k₁ f₂ k₂ f₁ k₁ = flipSide side f₁ k₁ f₂ k₂ f₂ k₂ := by
    rw [flipSide_fst _ _ _ _ _ hf, flipSide_snd _ _ _ _ _ hf, hd]
  have hff : ((f₁, k₁) : F × Fin 3) ≠ (f₂, k₂) := fun h => hf (congrArg Prod.fst h)
  by_cases hp₁ : (f, k) = (f₁, k₁)
  · -- then the other side is the second diagonal side
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
    have hq : (g, l) = (f₂, k₂) := by
      rcases hle' (g, l) (f, k) (f₂, k₂) hs.symm hdd with h | h | h
      · exact absurd h.symm hne
      · exact absurd h hff
      · exact h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    exact face_diag hf hx hy h1 h2
  by_cases hp₂ : (f, k) = (f₂, k₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
    have hq : (g, l) = (f₁, k₁) := by
      rcases hle' (g, l) (f, k) (f₁, k₁) hs.symm hdd.symm with h | h | h
      · exact absurd h.symm hne
      · exact absurd h hff.symm
      · exact h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    exact (face_diag hf hy hx h2.symm h1.symm).symm
  by_cases hq₁ : (g, l) = (f₁, k₁)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq₁
    exfalso
    rcases hle' (f, k) (g, l) (f₂, k₂) hs hdd with h | h | h
    · exact hne h
    · exact hff h
    · exact hp₂ h
  by_cases hq₂ : (g, l) = (f₂, k₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq₂
    exfalso
    rcases hle' (f, k) (g, l) (f₁, k₁) hs hdd.symm with h | h | h
    · exact hne h
    · exact hff.symm h
    · exact hp₁ h
  -- two sides which are not the new diagonal: their images are glued for the old labelling
  obtain ⟨x', hx', a1, a2, a3⟩ := face_of_side (side := side) hf hp₁ hp₂ hx
  obtain ⟨y', hy', b1, b2, b3⟩ := face_of_side (side := side) hf hq₁ hq₂ hy
  rw [hx', hy']
  refine Quot.sound ⟨_, _, fun h => hne ((perm f₁ k₁ f₂ k₂).injective (Prod.ext ?_ ?_)), ?_,
    a3, b3, ?_, ?_⟩
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · rw [← flipSide_eq k₁ k₂ side hf (f, k), ← flipSide_eq k₁ k₂ side hf (g, l)]
    exact hs
  · rw [b1, a2, h1]
  · rw [b2, a1, h2]

end Face

/-! ### The map between the glued spaces -/

section Map

variable {F E : Type*} [DecidableEq F] {side : F → Fin 3 → E} {f₁ : F} {k₁ : Fin 3} {f₂ : F}
  {k₂ : Fin 3}

/-- The new diagonal sides carry the same label. -/
theorem flipSide_diag (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) :
    flipSide side f₁ k₁ f₂ k₂ f₁ k₁ = flipSide side f₁ k₁ f₂ k₂ f₂ k₂ := by
  rw [flipSide_fst _ _ _ _ _ hf, flipSide_snd _ _ _ _ _ hf, hd]

/-- The map from the glued space of the exchanged labelling to the glued space of the labelling:
the identity outside the square, and inside it the map which carries the two new triangles onto
the square cut by the other diagonal. -/
noncomputable def map (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (hle : SideLeTwo side) :
    IdealRealization (flipSide side f₁ k₁ f₂ k₂) → IdealRealization side :=
  IdealRealization.lift (face side f₁ k₁ f₂ k₂) (face_glued hf hd hle)

/-- The map between the glued spaces, on a point of a triangle. -/
@[simp]
theorem map_mk (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (hle : SideLeTwo side) (f : F)
    (x : idealTriangle) :
    map hf hd hle (IdealRealization.mk (flipSide side f₁ k₁ f₂ k₂) f x) =
      face side f₁ k₁ f₂ k₂ f x :=
  rfl

/-- The map between the glued spaces is continuous. -/
theorem continuous_map (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (hle : SideLeTwo side) :
    Continuous (map hf hd hle) :=
  IdealRealization.continuous_lift _ (continuous_face hf hd)

end Map

/-! ### Turning a triangle -/

/-- The point of the ideal triangle whose coordinates at `l, l + 1, l + 2` are the coordinates
of `x` at `k, k + 1, k + 2`. -/
def turn (k l : Fin 3) (x : idealTriangle) : idealTriangle :=
  ⟨fun j => (x : Fin 3 → ℝ) (j - l + k), by
    have e0 : ∀ k l : Fin 3, l - l + k = k := by decide
    have e1 : ∀ k l : Fin 3, l + 1 - l + k = k + 1 := by decide
    have e2 : ∀ k l : Fin 3, l + 2 - l + k = k + 2 := by decide
    have h : (fun j => (x : Fin 3 → ℝ) (j - l + k)) =
        tri l ((x : Fin 3 → ℝ) k) ((x : Fin 3 → ℝ) (k + 1)) ((x : Fin 3 → ℝ) (k + 2)) := by
      refine fin3_ext_cyclic l ?_ ?_ ?_
      · rw [tri_self, e0]
      · rw [tri_add_one, e1]
      · rw [tri_add_two, e2]
    rw [h]
    exact tri_mem l (idealTriangle_nonneg x.2 _) (idealTriangle_nonneg x.2 _)
      (idealTriangle_nonneg x.2 _) (idealTriangle_sum x.2 k) (idealTriangle_lt_one x.2 _)
      (idealTriangle_lt_one x.2 _) (idealTriangle_lt_one x.2 _)⟩

/-- The coordinates of a turned point. -/
theorem turn_apply (k l : Fin 3) (x : idealTriangle) (j : Fin 3) :
    (turn k l x : Fin 3 → ℝ) j = (x : Fin 3 → ℝ) (j - l + k) :=
  rfl

/-- The coordinates of a turned point at `l, l + 1, l + 2`. -/
theorem turn_coords (k l : Fin 3) (x : idealTriangle) :
    (turn k l x : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) k ∧
      (turn k l x : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) (k + 1) ∧
      (turn k l x : Fin 3 → ℝ) (l + 2) = (x : Fin 3 → ℝ) (k + 2) := by
  have e0 : ∀ k l : Fin 3, l - l + k = k := by decide
  have e1 : ∀ k l : Fin 3, l + 1 - l + k = k + 1 := by decide
  have e2 : ∀ k l : Fin 3, l + 2 - l + k = k + 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [turn_apply, e0]
  · rw [turn_apply, e1]
  · rw [turn_apply, e2]

/-- Turning back gives the point. -/
theorem turn_turn (k l : Fin 3) (x : idealTriangle) : turn l k (turn k l x) = x := by
  have e : ∀ j k l : Fin 3, j - k + l - l + k = j := by decide
  refine Subtype.ext (funext fun j => ?_)
  rw [turn_apply, turn_apply, e]

/-- Turning is continuous. -/
theorem continuous_turn (k l : Fin 3) : Continuous (turn k l) :=
  Continuous.subtype_mk (continuous_pi fun _ => continuous_coord _) _

/-! ### Two exchanges in a row -/

section Twice

variable {F E : Type*} [DecidableEq F] {side : F → Fin 3 → E} {f₁ : F} {k₁ : Fin 3} {f₂ : F}
  {k₂ : Fin 3}

/-- The face which takes the place of the face `f` after two exchanges: the two faces of the
square are interchanged. -/
def swapFace (f₁ f₂ f : F) : F :=
  if f = f₁ then f₂ else if f = f₂ then f₁ else f

/-- The side of `swapFace f₁ f₂ f` which takes the place of the side `k` of `f`. -/
def swapIdx (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) (f : F) (k : Fin 3) : Fin 3 :=
  if f = f₁ then k - k₁ + k₂ else if f = f₂ then k - k₂ + k₁ else k

/-- The point of `swapFace f₁ f₂ f` which takes the place of the point `x` of `f`. -/
def swapTurn (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) (f : F) (x : idealTriangle) :
    idealTriangle :=
  if f = f₁ then turn k₁ k₂ x else if f = f₂ then turn k₂ k₁ x else x

/-- The interchange of the two faces is an involution. -/
theorem swapFace_swapFace (hf : f₁ ≠ f₂) (f : F) : swapFace f₁ f₂ (swapFace f₁ f₂ f) = f := by
  unfold swapFace
  by_cases h₁ : f = f₁
  · rw [if_pos h₁, if_neg hf.symm, if_pos rfl, h₁]
  · by_cases h₂ : f = f₂
    · rw [if_neg h₁, if_pos h₂, if_pos rfl, h₂]
    · rw [if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂]

/-- The interchange of the sides of the two faces is an involution. -/
theorem swapIdx_swapIdx (hf : f₁ ≠ f₂) (f : F) (k : Fin 3) :
    swapIdx f₁ k₁ f₂ k₂ (swapFace f₁ f₂ f) (swapIdx f₁ k₁ f₂ k₂ f k) = k := by
  have e : ∀ j k l : Fin 3, j - k + l - l + k = j := by decide
  unfold swapIdx swapFace
  by_cases h₁ : f = f₁
  · rw [if_pos h₁, if_pos h₁, if_neg hf.symm, if_pos rfl, e]
  · by_cases h₂ : f = f₂
    · rw [if_neg h₁, if_pos h₂, if_neg h₁, if_pos h₂, if_pos rfl, e]
    · rw [if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂]

/-- The interchange of the points of the two faces is an involution. -/
theorem swapTurn_swapTurn (hf : f₁ ≠ f₂) (f : F) (x : idealTriangle) :
    swapTurn f₁ k₁ f₂ k₂ (swapFace f₁ f₂ f) (swapTurn f₁ k₁ f₂ k₂ f x) = x := by
  unfold swapTurn swapFace
  by_cases h₁ : f = f₁
  · rw [if_pos h₁, if_pos h₁, if_neg hf.symm, if_pos rfl, turn_turn]
  · by_cases h₂ : f = f₂
    · rw [if_neg h₁, if_pos h₂, if_neg h₁, if_pos h₂, if_pos rfl, turn_turn]
    · rw [if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂]

/-- The coordinates of the point which takes the place of `x`, read from the side which takes
the place of the side `k`. -/
theorem swapTurn_apply (f : F) (k : Fin 3) (x : idealTriangle) (j : Fin 3) :
    (swapTurn f₁ k₁ f₂ k₂ f x : Fin 3 → ℝ) (swapIdx f₁ k₁ f₂ k₂ f k + j) =
      (x : Fin 3 → ℝ) (k + j) := by
  have e : ∀ j k l m : Fin 3, k - l + m + j - m + l = k + j := by decide
  unfold swapTurn swapIdx
  by_cases h₁ : f = f₁
  · rw [if_pos h₁, if_pos h₁, turn_apply, e]
  · by_cases h₂ : f = f₂
    · rw [if_neg h₁, if_pos h₂, if_neg h₁, if_pos h₂, turn_apply, e]
    · rw [if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂]

/-- The labelling after two exchanges is the labelling with the two faces of the square
interchanged. -/
theorem flipSide_flipSide_swap (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (f : F)
    (k : Fin 3) :
    flipSide (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ (swapFace f₁ f₂ f)
      (swapIdx f₁ k₁ f₂ k₂ f k) = side f k := by
  have e0 : ∀ k l : Fin 3, k - k + l = l := by decide
  have e1 : ∀ k l : Fin 3, k + 1 - k + l = l + 1 := by decide
  have e2 : ∀ k l : Fin 3, k + 2 - k + l = l + 2 := by decide
  unfold swapFace swapIdx
  by_cases h₁ : f = f₁
  · subst h₁
    rw [if_pos rfl, if_pos rfl]
    rcases fin_three_cases k₁ k with rfl | rfl | rfl
    · rw [e0, flipSide_snd _ _ _ _ _ hf, flipSide_snd _ _ _ _ _ hf, hd]
    · rw [e1, flipSide_snd_add_one _ _ _ _ _ hf, flipSide_snd_add_two _ _ _ _ _ hf]
    · rw [e2, flipSide_snd_add_two _ _ _ _ _ hf, flipSide_fst_add_one _ _ _ _ _ hf]
  · by_cases h₂ : f = f₂
    · subst h₂
      rw [if_neg h₁, if_pos rfl, if_neg h₁, if_pos rfl]
      rcases fin_three_cases k₂ k with rfl | rfl | rfl
      · rw [e0, flipSide_fst _ _ _ _ _ hf, flipSide_fst _ _ _ _ _ hf, hd]
      · rw [e1, flipSide_fst_add_one _ _ _ _ _ hf, flipSide_fst_add_two _ _ _ _ _ hf]
      · rw [e2, flipSide_fst_add_two _ _ _ _ _ hf, flipSide_snd_add_one _ _ _ _ _ hf]
    · rw [if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂, flipSide_of_ne _ _ _ _ _ h₁ h₂,
        flipSide_of_ne _ _ _ _ _ h₁ h₂]

/-- The map from the glued space of a labelling to the glued space of the labelling exchanged
twice which interchanges the two triangles of the square. -/
noncomputable def unswap (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) :
    IdealRealization side →
      IdealRealization (flipSide (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂) :=
  IdealRealization.lift
    (fun f x => IdealRealization.mk (flipSide (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂)
      (swapFace f₁ f₂ f) (swapTurn f₁ k₁ f₂ k₂ f x))
    (by
      rintro ⟨f, x⟩ ⟨g, y⟩ ⟨k, l, hne, hs, hx, hy, h1, h2⟩
      simp only at hne hs hx hy h1 h2 ⊢
      have e1 : ∀ j : Fin 3, j + 0 = j := by decide
      refine Quot.sound ⟨swapIdx f₁ k₁ f₂ k₂ f k, swapIdx f₁ k₁ f₂ k₂ g l, fun h => hne ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · have hf' := congrArg (swapFace f₁ f₂) (congrArg Prod.fst h)
        simp only [swapFace_swapFace hf] at hf'
        subst hf'
        have hk' := congrArg (swapIdx f₁ k₁ f₂ k₂ (swapFace f₁ f₂ f)) (congrArg Prod.snd h)
        simp only [swapIdx_swapIdx hf] at hk'
        rw [hk']
      · simp only
        rw [flipSide_flipSide_swap hf hd, flipSide_flipSide_swap hf hd, hs]
      · simp only
        rw [swapTurn_apply, hx]
      · simp only
        rw [swapTurn_apply, hy]
      · simp only
        have a := swapTurn_apply (f₁ := f₁) (k₁ := k₁) (f₂ := f₂) (k₂ := k₂) g l y 0
        rw [e1, e1] at a
        rw [a, swapTurn_apply, h1]
      · simp only
        have a := swapTurn_apply (f₁ := f₁) (k₁ := k₁) (f₂ := f₂) (k₂ := k₂) f k x 0
        rw [e1, e1] at a
        rw [a, swapTurn_apply, h2])

/-- The interchange of the two triangles, on a point of a triangle. -/
@[simp]
theorem unswap_mk (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (f : F) (x : idealTriangle) :
    unswap hf hd (IdealRealization.mk side f x) =
      IdealRealization.mk (flipSide (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂)
        (swapFace f₁ f₂ f) (swapTurn f₁ k₁ f₂ k₂ f x) :=
  rfl

/-- The interchange of the two triangles is continuous. -/
theorem continuous_unswap (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) :
    Continuous (unswap (side := side) hf hd) := by
  refine IdealRealization.continuous_lift _ fun f => ?_
  refine (IdealRealization.continuous_mk _ _).comp ?_
  unfold swapTurn
  split_ifs
  · exact continuous_turn _ _
  · exact continuous_turn _ _
  · exact continuous_id

/-- Two exchanges in a row interchange the two triangles of the square: the point `x` of the
triangle `f` of the labelling exchanged twice is the point which takes its place in the old
triangles. -/
theorem map_map_mk (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (hle : SideLeTwo side) (f : F)
    (x : idealTriangle) :
    map hf hd hle (map hf (flipSide_diag hf hd) (sideLeTwo_flipSide k₁ k₂ hf hle)
        (IdealRealization.mk (flipSide (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂) f x)) =
      IdealRealization.mk side (swapFace f₁ f₂ f) (swapTurn f₁ k₁ f₂ k₂ f x) := by
  have c0 := idealTriangle_nonneg x.2
  rw [map_mk]
  unfold swapFace swapTurn
  by_cases h₁ : f = f₁
  · subst h₁
    rw [if_pos rfl, if_pos rfl, face_fst]
    obtain ⟨t1, t2, t3⟩ := turn_coords k₁ k₂ x
    by_cases hab : (x : Fin 3 → ℝ) k₁ ≤ (x : Fin 3 → ℝ) (k₁ + 1)
    · rw [if_pos hab, map_mk, face_fst]
      obtain ⟨a1, a2, a3⟩ := pieceA_coords k₁ k₁ hab
      by_cases hc : (pieceA k₁ k₁ x : Fin 3 → ℝ) k₁ ≤ (pieceA k₁ k₁ x : Fin 3 → ℝ) (k₁ + 1)
      · -- the point lies on the new diagonal
        rw [if_pos hc]
        have hc0 : (x : Fin 3 → ℝ) (k₁ + 2) = 0 := by
          rw [a1, a2] at hc
          linarith [c0 (k₁ + 2)]
        obtain ⟨c1, c2, c3⟩ := pieceA_coords k₁ k₁ hc
        refine mk_diag_eq hf hd ?_ ?_ ?_ ?_
        · rw [c3, a2, a1, hc0]; ring
        · rw [t3, hc0]
        · rw [t1, c2, a1, hc0, add_zero]
        · rw [t2, c1, a1, a3, hc0]; ring
      · rw [if_neg hc]
        obtain ⟨b1, b2, b3⟩ := pieceB_coords k₁ k₂ (le_of_not_ge hc)
        congr 1
        refine ext_at k₂ ?_ ?_ ?_
        · rw [b1, a2, t1]
        · rw [b2, a2, a3, t2]; ring
        · rw [b3, a1, a2, t3]; ring
    · rw [if_neg hab, map_mk, face_snd hf]
      obtain ⟨b1, b2, b3⟩ := pieceB_coords k₁ k₂ (le_of_not_ge hab)
      by_cases hc : (pieceB k₁ k₂ x : Fin 3 → ℝ) (k₂ + 1) ≤ (pieceB k₁ k₂ x : Fin 3 → ℝ) k₂
      · -- the point lies on the new diagonal
        rw [if_pos hc]
        have hc0 : (x : Fin 3 → ℝ) (k₁ + 2) = 0 := by
          rw [b1, b2] at hc
          linarith [c0 (k₁ + 2)]
        obtain ⟨d1, d2, d3⟩ := pieceB_coords k₂ k₁ hc
        refine mk_diag_eq hf hd ?_ ?_ ?_ ?_
        · rw [d3, b1, b2, hc0]; ring
        · rw [t3, hc0]
        · rw [t1, d2, b2, b3, hc0]; ring
        · rw [t2, d1, b2, hc0, add_zero]
      · rw [if_neg hc]
        obtain ⟨a1, a2, a3⟩ := pieceA_coords k₂ k₂ (le_of_not_ge hc)
        congr 1
        refine ext_at k₂ ?_ ?_ ?_
        · rw [a1, b1, b3, t1]; ring
        · rw [a2, b1, t2]
        · rw [a3, b2, b1, t3]; ring
  · by_cases h₂ : f = f₂
    · subst h₂
      rw [if_neg h₁, if_pos rfl, if_neg h₁, if_pos rfl, face_snd hf]
      obtain ⟨t1, t2, t3⟩ := turn_coords k₂ k₁ x
      by_cases hba : (x : Fin 3 → ℝ) (k₂ + 1) ≤ (x : Fin 3 → ℝ) k₂
      · rw [if_pos hba, map_mk, face_fst]
        obtain ⟨b1, b2, b3⟩ := pieceB_coords k₂ k₁ hba
        have hc : (pieceB k₂ k₁ x : Fin 3 → ℝ) k₁ ≤ (pieceB k₂ k₁ x : Fin 3 → ℝ) (k₁ + 1) := by
          rw [b1, b2]
          linarith [c0 (k₂ + 2)]
        rw [if_pos hc]
        obtain ⟨a1, a2, a3⟩ := pieceA_coords k₁ k₁ hc
        congr 1
        refine ext_at k₁ ?_ ?_ ?_
        · rw [a1, b1, b3, t1]; ring
        · rw [a2, b1, t2]
        · rw [a3, b2, b1, t3]; ring
      · rw [if_neg hba, map_mk, face_snd hf]
        obtain ⟨a1, a2, a3⟩ := pieceA_coords k₂ k₂ (le_of_not_ge hba)
        have hc : (pieceA k₂ k₂ x : Fin 3 → ℝ) (k₂ + 1) ≤ (pieceA k₂ k₂ x : Fin 3 → ℝ) k₂ := by
          rw [a1, a2]
          linarith [c0 (k₂ + 2)]
        rw [if_pos hc]
        obtain ⟨b1, b2, b3⟩ := pieceB_coords k₂ k₁ hc
        congr 1
        refine ext_at k₁ ?_ ?_ ?_
        · rw [b1, a2, t1]
        · rw [b2, a2, a3, t2]; ring
        · rw [b3, a1, a2, t3]; ring
    · rw [if_neg h₁, if_neg h₂, if_neg h₁, if_neg h₂, face_of_ne h₁ h₂, map_mk, face_of_ne h₁ h₂]

/-- Two exchanges, after the interchange of the two triangles, give back every point. -/
theorem map_map_unswap (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (hle : SideLeTwo side)
    (z : IdealRealization side) :
    map hf hd hle (map hf (flipSide_diag hf hd) (sideLeTwo_flipSide k₁ k₂ hf hle)
      (unswap hf hd z)) = z := by
  obtain ⟨f, x, rfl⟩ := IdealRealization.exists_rep z
  rw [unswap_mk, map_map_mk, swapFace_swapFace hf, swapTurn_swapTurn hf]

/-- The interchange of the two triangles, after two exchanges, gives back every point. -/
theorem unswap_map_map (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (hle : SideLeTwo side)
    (w : IdealRealization (flipSide (flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂)) :
    unswap hf hd (map hf hd hle (map hf (flipSide_diag hf hd) (sideLeTwo_flipSide k₁ k₂ hf hle)
      w)) = w := by
  obtain ⟨f, x, rfl⟩ := IdealRealization.exists_rep w
  rw [map_map_mk, unswap_mk, swapFace_swapFace hf, swapTurn_swapTurn hf]

/-- The glued space of the exchanged labelling is homeomorphic to the glued space of the
labelling, by the map which is the identity outside the square and carries the two new triangles
onto the square cut by the other diagonal. -/
noncomputable def homeomorph (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (hle : SideLeTwo side) :
    IdealRealization (flipSide side f₁ k₁ f₂ k₂) ≃ₜ IdealRealization side where
  toFun := map hf hd hle
  invFun z := map hf (flipSide_diag hf hd) (sideLeTwo_flipSide k₁ k₂ hf hle) (unswap hf hd z)
  left_inv w := by
    -- `w` is the image of a point of the labelling exchanged twice
    obtain ⟨v, rfl⟩ : ∃ v, map hf (flipSide_diag hf hd) (sideLeTwo_flipSide k₁ k₂ hf hle) v = w :=
      ⟨_, map_map_unswap hf (flipSide_diag hf hd) (sideLeTwo_flipSide k₁ k₂ hf hle) w⟩
    change map hf (flipSide_diag hf hd) (sideLeTwo_flipSide k₁ k₂ hf hle)
      (unswap hf hd (map hf hd hle (map hf (flipSide_diag hf hd)
        (sideLeTwo_flipSide k₁ k₂ hf hle) v))) = _
    rw [unswap_map_map hf hd hle]
  right_inv z := map_map_unswap hf hd hle z
  continuous_toFun := continuous_map hf hd hle
  continuous_invFun := (continuous_map hf _ _).comp (continuous_unswap hf hd)

end Twice

end DiagonalExchange

namespace IdealTriangulation

open DiagonalExchange

variable {F E : Type*} [DecidableEq F] {S : Type*} [TopologicalSpace S]
  (T : IdealTriangulation S F E) {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- The diagonal exchange of an ideal triangulation at an edge which is the side `k₁` of a face
`f₁` and the side `k₂` of another face `f₂`, with the new diagonal taken straight in the two old
faces: it is the union of the two medians which join the midpoint of the old diagonal to the
opposite vertices of the two faces.  The faces outside the square are unchanged. -/
noncomputable def diagonalExchange (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    IdealTriangulation S F E where
  side := flipSide T.side f₁ k₁ f₂ k₂
  finite_faces := T.finite_faces
  side_surjective := flipSide_surjective k₁ k₂ hf T.side_surjective
  side_le_two := sideLeTwo_flipSide k₁ k₂ hf T.side_le_two
  toHomeomorph := (homeomorph hf hd T.side_le_two).trans T.toHomeomorph

/-- The faces of the straight diagonal exchange. -/
theorem diagonalExchange_faceMap (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) (f : F)
    (x : idealTriangle) :
    (T.diagonalExchange hf hd).faceMap f x = T.toHomeomorph (face T.side f₁ k₁ f₂ k₂ f x) :=
  rfl

/-- The straight diagonal exchange is a diagonal exchange. -/
theorem isDiagonalExchange_diagonalExchange (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    T.IsDiagonalExchange (T.diagonalExchange hf hd) f₁ k₁ f₂ k₂ := by
  have hle : SideLeTwo T.side := T.side_le_two
  have hle' := sideLeTwo_flipSide k₁ k₂ hf hle
  have h11 := flipSide_fst T.side f₁ k₁ f₂ k₂ hf
  have h22 := flipSide_snd T.side f₁ k₁ f₂ k₂ hf
  -- a point of the new diagonal near its two ends
  have hpt : ∀ (k : Fin 3) (ε : ℝ), 0 < ε → ∃ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 ∧
      (x : Fin 3 → ℝ) k < (x : Fin 3 → ℝ) (k + 1) ∧
      1 - ε < (x : Fin 3 → ℝ) (k + 1) - (x : Fin 3 → ℝ) k := by
    intro k ε hε
    have ht0 : 0 < min (ε / 3) (1 / 3) := lt_min (by positivity) (by norm_num)
    have ht1 : min (ε / 3) (1 / 3) ≤ 1 / 3 := min_le_right _ _
    have ht2 : min (ε / 3) (1 / 3) ≤ ε / 3 := min_le_left _ _
    refine ⟨⟨tri k (min (ε / 3) (1 / 3)) (1 - min (ε / 3) (1 / 3)) 0,
      tri_mem k ht0.le (by linarith) le_rfl (by ring) (by linarith) (by linarith) (by norm_num)⟩,
      ?_, ?_, ?_⟩
    · exact tri_add_two _ _ _ _
    · change tri k _ _ _ k < tri k _ _ _ (k + 1)
      rw [tri_self, tri_add_one]
      linarith
    · change 1 - ε < tri k _ _ _ (k + 1) - tri k _ _ _ k
      rw [tri_self, tri_add_one]
      linarith
  refine ⟨fun h => hf (congrArg Prod.fst h), hd, rfl, fun e he => ?_, fun h => absurd h hf,
    fun _ => ⟨?_, fun ε hε => ?_, fun ε hε => ?_⟩⟩
  · -- the other edges
    ext s
    constructor
    · rintro ⟨f, k, x, hk, hx, rfl⟩
      have hk' : flipSide T.side f₁ k₁ f₂ k₂ f k = e := hk
      have hp₁ : (f, k) ≠ (f₁, k₁) := by
        rintro h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact he (hk'.symm.trans h11)
      have hp₂ : (f, k) ≠ (f₂, k₂) := by
        rintro h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact he (hk'.symm.trans (h22.trans hd.symm))
      obtain ⟨y, hy, -, -, a3⟩ := face_of_side (side := T.side) hf hp₁ hp₂ hx
      refine ⟨(perm f₁ k₁ f₂ k₂ (f, k)).1, (perm f₁ k₁ f₂ k₂ (f, k)).2, y, ?_, a3, ?_⟩
      · rw [← flipSide_eq k₁ k₂ T.side hf (f, k)]
        exact hk'
      · rw [diagonalExchange_faceMap, hy]
        rfl
    · rintro ⟨g, m, y, hm, hy, rfl⟩
      obtain ⟨hy0, hy1⟩ := idealTriangle_pos_of_side y.2 hy
      have hys := idealTriangle_sum y.2 m
      rw [hy, add_zero] at hys
      obtain ⟨p, hp⟩ : ∃ p : F × Fin 3, perm f₁ k₁ f₂ k₂ p = (g, m) :=
        ⟨_, Equiv.apply_symm_apply _ _⟩
      have hk' : flipSide T.side f₁ k₁ f₂ k₂ p.1 p.2 = e := by
        rw [flipSide_eq k₁ k₂ T.side hf p, hp]
        exact hm
      have hp₁ : (p.1, p.2) ≠ (f₁, k₁) := by
        rintro h
        rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] at hk'
        exact he (hk'.symm.trans h11)
      have hp₂ : (p.1, p.2) ≠ (f₂, k₂) := by
        rintro h
        rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] at hk'
        exact he (hk'.symm.trans (h22.trans hd.symm))
      let x : idealTriangle := ⟨tri p.2 ((y : Fin 3 → ℝ) m) ((y : Fin 3 → ℝ) (m + 1)) 0,
        tri_mem p.2 hy0.le hy1.le le_rfl (by linarith) (by linarith) (by linarith) (by norm_num)⟩
      have hx : (x : Fin 3 → ℝ) (p.2 + 2) = 0 := tri_add_two _ _ _ _
      obtain ⟨y', hy', a1, a2, a3⟩ := face_of_side (side := T.side) hf hp₁ hp₂ hx
      have hp' : perm f₁ k₁ f₂ k₂ (p.1, p.2) = (g, m) := hp
      rw [hp'] at hy' a1 a2 a3
      have hyy : y' = y := by
        refine ext_at m ?_ ?_ ?_
        · rw [a1]
          exact tri_self _ _ _ _
        · rw [a2]
          exact tri_add_one _ _ _ _
        · rw [a3, hy]
      refine ⟨p.1, p.2, x, hk', hx, ?_⟩
      rw [diagonalExchange_faceMap, hy', hyy]
      rfl
  · -- the new diagonal lies in the two old faces
    rintro s ⟨f, k, x, hk, hx, rfl⟩
    have hk' : flipSide T.side f₁ k₁ f₂ k₂ f k = T.side f₁ k₁ := hk
    have hff : f = f₁ ∨ f = f₂ := by
      rcases hle' (f, k) (f₁, k₁) (f₂, k₂) (hk'.trans h11.symm) (flipSide_diag hf hd) with
        h | h | h
      · exact Or.inl (congrArg Prod.fst h)
      · exact absurd (congrArg Prod.fst h) hf
      · exact Or.inr (congrArg Prod.fst h)
    rw [diagonalExchange_faceMap]
    rcases hff with rfl | rfl
    · rw [face_fst]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · rw [face_snd hf]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
  · -- it runs into the corner of the first face
    obtain ⟨x, hx, hlt, hε'⟩ := hpt k₁ ε hε
    obtain ⟨a1, a2, a3⟩ := pieceA_coords k₁ k₁ hlt.le
    refine ⟨pieceA k₁ k₁ x, by rw [a3]; exact hε', f₁, k₁, x, h11, hx, ?_⟩
    rw [diagonalExchange_faceMap, face_fst, if_pos hlt.le]
    rfl
  · -- and into the corner of the second face
    obtain ⟨x, hx, hlt, hε'⟩ := hpt k₂ ε hε
    obtain ⟨a1, a2, a3⟩ := pieceA_coords k₂ k₂ hlt.le
    refine ⟨pieceA k₂ k₂ x, by rw [a3]; exact hε', f₂, k₂, x, h22.trans hd.symm, hx, ?_⟩
    rw [diagonalExchange_faceMap, face_snd hf, if_neg (not_le.2 hlt)]
    rfl

/-- The new diagonal of the straight diagonal exchange is the union of the two medians which join
the midpoint of the old diagonal to the opposite vertices of the two old faces. -/
theorem diagonalExchange_edgeSet (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    (T.diagonalExchange hf hd).edgeSet (T.side f₁ k₁) =
      {s | ∃ x : idealTriangle,
        ((x : Fin 3 → ℝ) k₁ = (x : Fin 3 → ℝ) (k₁ + 1) ∧ T.faceMap f₁ x = s) ∨
        ((x : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₂ + 1) ∧ T.faceMap f₂ x = s)} := by
  have hle' := sideLeTwo_flipSide k₁ k₂ hf T.side_le_two
  have h11 := flipSide_fst T.side f₁ k₁ f₂ k₂ hf
  have h22 := flipSide_snd T.side f₁ k₁ f₂ k₂ hf
  -- the point of a median with the two equal coordinates `t`, seen on the new diagonal
  have hpt : ∀ (k : Fin 3) (y : idealTriangle),
      (y : Fin 3 → ℝ) k = (y : Fin 3 → ℝ) (k + 1) → ∃ x : idealTriangle,
        (x : Fin 3 → ℝ) (k + 2) = 0 ∧ (x : Fin 3 → ℝ) k = (y : Fin 3 → ℝ) k ∧
        (x : Fin 3 → ℝ) (k + 1) = 1 - (y : Fin 3 → ℝ) k := by
    intro k y hy
    have hs := idealTriangle_sum y.2 k
    have h0 := idealTriangle_nonneg y.2 k
    have h2 := idealTriangle_lt_one y.2 (k + 2)
    have hpos : 0 < (y : Fin 3 → ℝ) k := by
      rcases h0.lt_or_eq with h | h
      · exact h
      · rw [← hy, ← h] at hs
        linarith
    exact ⟨⟨tri k ((y : Fin 3 → ℝ) k) (1 - (y : Fin 3 → ℝ) k) 0,
      tri_mem k h0 (by linarith [idealTriangle_nonneg y.2 (k + 2)]) le_rfl (by ring)
        (idealTriangle_lt_one y.2 k) (by linarith) (by norm_num)⟩,
      tri_add_two _ _ _ _, tri_self _ _ _ _, tri_add_one _ _ _ _⟩
  ext s
  constructor
  · rintro ⟨f, k, x, hk, hx, rfl⟩
    have hk' : flipSide T.side f₁ k₁ f₂ k₂ f k = T.side f₁ k₁ := hk
    rw [diagonalExchange_faceMap]
    rcases hle' (f, k) (f₁, k₁) (f₂, k₂) (hk'.trans h11.symm) (flipSide_diag hf hd) with
      h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [face_fst]
      by_cases hab : (x : Fin 3 → ℝ) k ≤ (x : Fin 3 → ℝ) (k + 1)
      · obtain ⟨a1, a2, -⟩ := pieceA_coords k k hab
        rw [if_pos hab]
        exact ⟨pieceA k k x, Or.inl ⟨by rw [a1, a2, hx, add_zero], rfl⟩⟩
      · obtain ⟨b1, b2, -⟩ := pieceB_coords k k₂ (le_of_not_ge hab)
        rw [if_neg hab]
        exact ⟨pieceB k k₂ x, Or.inr ⟨by rw [b1, b2, hx, add_zero], rfl⟩⟩
    · exact absurd (congrArg Prod.fst h) hf
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [face_snd hf]
      by_cases hba : (x : Fin 3 → ℝ) (k + 1) ≤ (x : Fin 3 → ℝ) k
      · obtain ⟨b1, b2, -⟩ := pieceB_coords k k₁ hba
        rw [if_pos hba]
        exact ⟨pieceB k k₁ x, Or.inl ⟨by rw [b1, b2, hx, add_zero], rfl⟩⟩
      · obtain ⟨a1, a2, -⟩ := pieceA_coords k k (le_of_not_ge hba)
        rw [if_neg hba]
        exact ⟨pieceA k k x, Or.inr ⟨by rw [a1, a2, hx, add_zero], rfl⟩⟩
  · rintro ⟨y, ⟨hy, rfl⟩ | ⟨hy, rfl⟩⟩
    · -- a point of the median of the first face
      obtain ⟨x, hx, hx0, hx1⟩ := hpt k₁ y hy
      have hs := idealTriangle_sum y.2 k₁
      have h2 := idealTriangle_nonneg y.2 (k₁ + 2)
      have hab : (x : Fin 3 → ℝ) k₁ ≤ (x : Fin 3 → ℝ) (k₁ + 1) := by
        rw [hx0, hx1]
        linarith
      obtain ⟨a1, a2, a3⟩ := pieceA_coords k₁ k₁ hab
      have hxy : pieceA k₁ k₁ x = y := by
        refine ext_at k₁ ?_ ?_ ?_
        · rw [a1, hx, hx0, add_zero]
        · rw [a2, hx0, hy]
        · rw [a3, hx0, hx1]
          linarith
      refine ⟨f₁, k₁, x, h11, hx, ?_⟩
      rw [diagonalExchange_faceMap, face_fst, if_pos hab, hxy]
      rfl
    · -- a point of the median of the second face
      obtain ⟨x, hx, hx0, hx1⟩ := hpt k₂ y hy
      have hs := idealTriangle_sum y.2 k₂
      have h2 := idealTriangle_nonneg y.2 (k₂ + 2)
      refine ⟨f₂, k₂, x, h22.trans hd.symm, hx, ?_⟩
      rw [diagonalExchange_faceMap, face_snd hf]
      by_cases hba : (x : Fin 3 → ℝ) (k₂ + 1) ≤ (x : Fin 3 → ℝ) k₂
      · -- the midpoint of the old diagonal
        obtain ⟨b1, b2, b3⟩ := pieceB_coords k₂ k₁ hba
        rw [if_pos hba]
        rw [hx0, hx1] at hba
        have hxy : IdealRealization.mk T.side f₁ (pieceB k₂ k₁ x) =
            IdealRealization.mk T.side f₂ y := by
          refine mk_diag_eq hf hd ?_ ?_ ?_ ?_
          · rw [b3, hx0, hx1]
            linarith
          · linarith
          · rw [b2, hx, hx1]
            linarith
          · rw [b1, hx1]
            linarith
        rw [hxy]
        rfl
      · obtain ⟨a1, a2, a3⟩ := pieceA_coords k₂ k₂ (le_of_not_ge hba)
        rw [if_neg hba]
        have hxy : pieceA k₂ k₂ x = y := by
          refine ext_at k₂ ?_ ?_ ?_
          · rw [a1, hx, hx0, add_zero]
          · rw [a2, hx0, hy]
          · rw [a3, hx0, hx1]
            linarith
        rw [hxy]
        rfl

/-- The faces of the straight diagonal exchange made twice are the faces of the triangulation,
the two faces of the square being interchanged. -/
theorem diagonalExchange_diagonalExchange_faceMap (hf : f₁ ≠ f₂)
    (hd : T.side f₁ k₁ = T.side f₂ k₂) (f : F) (x : idealTriangle) :
    ((T.diagonalExchange hf hd).diagonalExchange hf (flipSide_diag hf hd)).faceMap f x =
      T.faceMap (swapFace f₁ f₂ f) (swapTurn f₁ k₁ f₂ k₂ f x) :=
  congrArg T.toHomeomorph (map_map_mk hf hd T.side_le_two f x)

/-- The straight diagonal exchange made twice has the edges of the triangulation. -/
theorem diagonalExchange_diagonalExchange_edgeSet (hf : f₁ ≠ f₂)
    (hd : T.side f₁ k₁ = T.side f₂ k₂) (e : E) :
    ((T.diagonalExchange hf hd).diagonalExchange hf (flipSide_diag hf hd)).edgeSet e =
      T.edgeSet e := by
  ext s
  constructor
  · rintro ⟨f, k, x, hk, hx, rfl⟩
    have hk' : flipSide (flipSide T.side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ f k = e := hk
    refine ⟨swapFace f₁ f₂ f, swapIdx f₁ k₁ f₂ k₂ f k, swapTurn f₁ k₁ f₂ k₂ f x, ?_, ?_,
      (T.diagonalExchange_diagonalExchange_faceMap hf hd f x).symm⟩
    · have h := flipSide_flipSide_swap (side := T.side) hf hd (swapFace f₁ f₂ f)
        (swapIdx f₁ k₁ f₂ k₂ f k)
      rw [swapFace_swapFace hf, swapIdx_swapIdx hf] at h
      rw [← h]
      exact hk'
    · rw [swapTurn_apply, hx]
  · rintro ⟨g, m, y, hm, hy, rfl⟩
    refine ⟨swapFace f₁ f₂ g, swapIdx f₁ k₁ f₂ k₂ g m, swapTurn f₁ k₁ f₂ k₂ g y, ?_, ?_, ?_⟩
    · exact (flipSide_flipSide_swap (side := T.side) hf hd g m).trans hm
    · rw [swapTurn_apply, hy]
    · rw [diagonalExchange_diagonalExchange_faceMap, swapFace_swapFace hf, swapTurn_swapTurn hf]

end IdealTriangulation

end Surface
