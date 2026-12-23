import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.RouteSteps
import Canon.Other.Proofs.Lemmas.Manifold.PL.PointPush

/-!
# Flattening the creases of a layout next to its crossings

On each side of the first step of an edge the surface over the layout bends twice: along the line
from the point over or under the crossing to the centre of the square and along that from the foot
of the step. Two small cells per side hold short pieces of these creases, and pushing one point
in each turns the creases towards the step, to slope `l` over a piece of the length that `h`
gives the slot.

## Main definitions

* `Canon.UnorientedDiagram.Layout.flankPoint`: points by coordinates on one side of a first step.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.exists_sourcePush`
-/

noncomputable section

open Set

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram} (P : D.Layout)

/-- A slot and a side of its first step. -/
abbrev Flank (D : UnorientedDiagram) : Type := (Fin D.numCrossings × Fin 4) × Bool

/-- Whether the first step of a slot starts above or below, as a sign. -/
def upperSign (x : Fin D.numCrossings × Fin 4) : ℝ := if (x.2 : ℕ) % 2 = 1 then 1 else -1

/-- The direction to one side of a first step: anticlockwise from it for `true`. -/
def flankAxis (y : Flank D) : Fin 4 :=
  if y.2 then P.armDirection y.1 + 1 else P.armDirection y.1 - 1

/-- The quadrant on one side of a first step. -/
def flankQuadrant (y : Flank D) : Fin 4 :=
  if y.2 then P.armDirection y.1 else P.armDirection y.1 - 1

/-- The square on one side of a first step. -/
def flankSquare (y : Flank D) : ℤ × ℤ := squareAt (P.crossingPoint y.1.1) (P.flankQuadrant y)

/-- The point with given coordinates along a first step, to its side and in height, the last
counted towards the side from which the step starts. -/
def flankPoint (y : Flank D) (A B Z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint
    ((P.crossingPoint y.1.1).1 + A * (axisVector (P.armDirection y.1)).1 +
        B * (axisVector (P.flankAxis y)).1,
      (P.crossingPoint y.1.1).2 + A * (axisVector (P.armDirection y.1)).2 +
        B * (axisVector (P.flankAxis y)).2)
    (upperSign y.1 * Z)

/-- A coordinate in a given direction of the plane, counted from a crossing. -/
def axisCoord (c : Fin D.numCrossings) (d : Fin 4) : EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ :=
  (((axisVector d).1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
      ((axisVector d).2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _
      (-(((axisVector d).1 * (P.crossingPoint c).1 + (axisVector d).2 * (P.crossingPoint c).2 : ℤ) :
        ℝ))

/-- The height, counted towards the side from which a step starts. -/
def heightCoord (x : Fin D.numCrossings × Fin 4) : EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ :=
  (upperSign x • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toContinuousAffineMap

/-- The four functions that cut out a cell: that at the foot for `true`. -/
def cellFun (h : Fin D.numCrossings × Fin 4 → ℝ) (k : Flank D × Bool) :
    Fin 4 → EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ :=
  let a := P.axisCoord k.1.1.1 (P.armDirection k.1.1)
  let b := P.axisCoord k.1.1.1 (P.flankAxis k.1)
  let z := heightCoord k.1.1
  let c := ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 3))
  if k.2 then ![-a - z + c 1, -a + z + c 1, a + (2 : ℝ) • b + z + c (-1),
    a - b + c (4 * h k.1.1 - 1)]
  else ![b, a - (1 / 2 : ℝ) • b, -a - (1 / 2 : ℝ) • b - z + c 1, z + c (4 * h k.1.1 - 1)]

/-- The point of a crease that is pushed. -/
def creasePoint (h : Fin D.numCrossings × Fin 4 → ℝ) (k : Flank D × Bool) :
    EuclideanSpace ℝ (Fin 3) :=
  if k.2 then P.flankPoint k.1 (1 - h k.1.1) (h k.1.1) 0
  else P.flankPoint k.1 (h k.1.1) (h k.1.1) (1 - 2 * h k.1.1)

/-- The point to which it is pushed. -/
def creaseTarget (l : ℝ) (h : Fin D.numCrossings × Fin 4 → ℝ) (k : Flank D × Bool) :
    EuclideanSpace ℝ (Fin 3) :=
  if k.2 then P.flankPoint k.1 (1 - h k.1.1) (l * h k.1.1) ((1 - l) * h k.1.1)
  else P.flankPoint k.1 (h k.1.1) (l * h k.1.1) (1 - (1 + l) * h k.1.1)

variable {P}

/-- The sign of a height is a unit. -/
theorem upperSign_mul_self (x : Fin D.numCrossings × Fin 4) :
    upperSign x * upperSign x = 1 := by
  unfold upperSign; split_ifs <;> norm_num

/-- The coordinates of a point on a flank. -/
theorem coord_flankPoint (y : Flank D) (A B Z : ℝ) :
    P.axisCoord y.1.1 (P.armDirection y.1) (P.flankPoint y A B Z) = A ∧
      P.axisCoord y.1.1 (P.flankAxis y) (P.flankPoint y A B Z) = B ∧
      heightCoord y.1 (P.flankPoint y A B Z) = Z := by
  obtain ⟨x, σ⟩ := y
  refine ⟨?_, ?_, by simp [heightCoord, flankPoint, spacePoint, ← mul_assoc, upperSign_mul_self]⟩
  all_goals
    simp only [axisCoord, flankPoint, flankAxis, spacePoint]
    generalize P.armDirection x = d
    cases σ <;> fin_cases d <;> simp [axisVector]

/-- Every point has coordinates on each flank. -/
theorem eq_flankPoint (y : Flank D) (p : EuclideanSpace ℝ (Fin 3)) :
    p = P.flankPoint y (P.axisCoord y.1.1 (P.armDirection y.1) p)
      (P.axisCoord y.1.1 (P.flankAxis y) p) (heightCoord y.1 p) := by
  obtain ⟨x, σ⟩ := y
  simp only [axisCoord, flankPoint, flankAxis, heightCoord, spacePoint]
  generalize P.armDirection x = d
  ext i
  cases σ <;> fin_cases d <;> fin_cases i <;>
    simp [axisVector, ← mul_assoc, upperSign_mul_self]

/-- The plane coordinates of a flank measure its square. -/
theorem flankPoint_square (y : Flank D) (A B Z : ℝ) :
    (P.flankPoint y A B Z 0 - (P.flankSquare y).1 ∈ ({A, 1 - A, B, 1 - B} : Set ℝ)) ∧
      (P.flankPoint y A B Z 1 - (P.flankSquare y).2 ∈ ({A, 1 - A, B, 1 - B} : Set ℝ)) := by
  obtain ⟨x, σ⟩ := y
  simp only [flankPoint, flankSquare, flankQuadrant, flankAxis, spacePoint]
  generalize P.armDirection x = d
  cases σ <;> fin_cases d <;> simp [axisVector, squareAt] <;> ring_nf <;> simp

/-- The values of the functions of a cell. -/
theorem cellFun_flankPoint (h : Fin D.numCrossings × Fin 4 → ℝ) (y : Flank D) (e : Bool)
    (A B Z : ℝ) (i : Fin 4) :
    P.cellFun h (y, e) i (P.flankPoint y A B Z) =
      (if e then ![1 - A - Z, 1 - A + Z, A + 2 * B + Z - 1, A - B + 4 * h y.1 - 1]
        else ![B, A - B / 2, 1 - A - B / 2 - Z, Z + 4 * h y.1 - 1]) i := by
  obtain ⟨c1, c2, c3⟩ := coord_flankPoint (P := P) y A B Z
  cases e <;> fin_cases i <;> simp [cellFun, c1, c2, c3] <;> ring

/-- Cells are small. -/
theorem bounds_of_mem_cell {h : Fin D.numCrossings × Fin 4 → ℝ} (hh : ∀ x, h x ≤ 1 / 8)
    {y : Flank D} {e : Bool} {A B Z : ℝ}
    (hk : ∀ i, 0 < P.cellFun h (y, e) i (P.flankPoint y A B Z)) :
    0 < A ∧ A < 1 ∧ 0 < B ∧ B < 1 / 2 ∧
      if e then 1 / 2 < A ∧ -(1 / 2) < Z ∧ Z < 1 / 2 else A < 1 / 2 ∧ 1 / 2 < Z ∧ Z < 1 := by
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3
  cases e <;> simp [cellFun_flankPoint] at h0 h1 h2 h3 ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hh y.1]

/-- The points pushed lie in their cells. -/
theorem creasePoint_pos {h : Fin D.numCrossings × Fin 4 → ℝ} (hh : ∀ x, 0 < h x) :
    ∀ (k : Flank D × Bool) i, 0 < P.cellFun h k i (P.creasePoint h k) := by
  rintro ⟨y, e⟩ i
  cases e <;> simp only [creasePoint, if_true, Bool.false_eq_true, if_false,
    cellFun_flankPoint] <;> fin_cases i <;> simp <;> linarith [hh y.1]

/-- The points pushed to lie in their cells. -/
theorem creaseTarget_pos {l : ℝ} {h : Fin D.numCrossings × Fin 4 → ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 2) (hh : ∀ x, 0 < h x) :
    ∀ (k : Flank D × Bool) i, 0 < P.cellFun h k i (P.creaseTarget l h k) := by
  rintro ⟨y, e⟩ i
  cases e <;> simp only [creaseTarget, if_true, Bool.false_eq_true, if_false,
    cellFun_flankPoint] <;> fin_cases i <;> simp <;> nlinarith [hh y.1]

/-- Pushing back goes straight to the side and down. -/
theorem creasePoint_sub (l : ℝ) (h : Fin D.numCrossings × Fin 4 → ℝ) (y : Flank D) (e : Bool)
    (A B Z t : ℝ) :
    P.flankPoint y A B Z + t • (P.creasePoint h (y, e) - P.creaseTarget l h (y, e)) =
      P.flankPoint y A (B + t * ((1 - l) * h y.1)) (Z - t * ((1 - l) * h y.1)) := by
  ext i
  cases e <;> fin_cases i <;> simp [creasePoint, creaseTarget, flankPoint, spacePoint] <;> ring

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- Crossings lie four apart, so squares at different crossings differ. -/
theorem eq_of_squareAt_eq {c c' : Fin D.numCrossings} {q q' : Fin 4}
    (e : squareAt (P.crossingPoint c) q = squareAt (P.crossingPoint c') q') : c = c' ∧ q = q' := by
  have hc : c = c' := by
    refine hP.crossingPoint_injective ?_
    simp only [squareAt, Prod.ext_iff, crossingPoint, abscissa, Prod.fst_add, Prod.snd_add] at e ⊢
    fin_cases q <;> fin_cases q' <;> simp at e <;> omega
  subst hc
  simp only [squareAt, add_right_inj] at e
  fin_cases q <;> fin_cases q' <;> simp at e ⊢

/-- Two flanks on one square are one flank, or one read from the other arm. -/
theorem flankPoint_swap {y y' : Flank D} (e : P.flankSquare y' = P.flankSquare y) :
    y' = y ∨ ∀ A B Z, P.flankPoint y A B Z = P.flankPoint y' B A (-Z) := by
  obtain ⟨⟨c, s⟩, σ⟩ := y
  obtain ⟨⟨c', s'⟩, σ'⟩ := y'
  obtain ⟨rfl, hq⟩ := hP.eq_of_squareAt_eq e
  simp only [flankQuadrant, armDirection] at hq
  cases σ <;> cases σ' <;> simp at hq
  · exact .inl (by rw [show s' = s by omega])
  · refine .inr fun A B Z => ?_
    obtain rfl : s' = s - 1 := by omega
    simp only [flankPoint, flankAxis, armDirection, upperSign]
    generalize P.first c' = f
    fin_cases s <;> fin_cases f <;>
      simp [axisVector, spacePoint, show (-1 : Fin 4) = 3 from rfl,
        show (-2 : Fin 4) = 2 from rfl, show (-3 : Fin 4) = 1 from rfl]
  · refine .inr fun A B Z => ?_
    obtain rfl : s' = s + 1 := by omega
    simp only [flankPoint, flankAxis, armDirection, upperSign]
    generalize P.first c' = f
    fin_cases s <;> fin_cases f <;>
      simp [axisVector, spacePoint, show (-1 : Fin 4) = 3 from rfl,
        show (-2 : Fin 4) = 2 from rfl, show (-3 : Fin 4) = 1 from rfl]
  · exact .inl (by rw [show s' = s by omega])

/-- A cell that holds a point over the closed square of a flank is on that square. -/
theorem eq_or_swap_of_mem_cell {h : Fin D.numCrossings × Fin 4 → ℝ} (hh : ∀ x, h x ≤ 1 / 8)
    {y y' : Flank D} {e : Bool} {A B Z : ℝ}
    (hA : A ∈ Icc (0 : ℝ) 1) (hB : B ∈ Icc (0 : ℝ) 1)
    (hk : ∀ i, 0 < P.cellFun h (y', e) i (P.flankPoint y A B Z)) :
    (∀ i, 0 < P.cellFun h (y, e) i (P.flankPoint y A B Z)) ∧ y' = y ∨
      ∀ i, 0 < P.cellFun h (y', e) i (P.flankPoint y' B A (-Z)) := by
  set p := P.flankPoint y A B Z with hp
  have hp' := eq_flankPoint (P := P) y' p
  set A' := P.axisCoord y'.1.1 (P.armDirection y'.1) p
  set B' := P.axisCoord y'.1.1 (P.flankAxis y') p
  set Z' := heightCoord y'.1 p
  obtain ⟨a1, a2, b1, b2, -⟩ := bounds_of_mem_cell hh (hp' ▸ hk)
  obtain ⟨m0, m1⟩ := flankPoint_square (P := P) y A B Z
  obtain ⟨n0, n1⟩ := flankPoint_square (P := P) y' A' B' Z'
  rw [← hp] at m0 m1
  rw [← hp'] at n0 n1
  have fit : ∀ (r : ℝ) (s s' : ℤ), r - s ∈ ({A, 1 - A, B, 1 - B} : Set ℝ) →
      r - s' ∈ ({A', 1 - A', B', 1 - B'} : Set ℝ) → s' = s := fun r s s' hr hr' => by
    simp only [mem_insert_iff, mem_singleton_iff] at hr hr'
    have l1 : 0 ≤ r - s ∧ r - s ≤ 1 := by
      rcases hr with e | e | e | e <;> rw [e] <;> constructor <;>
        linarith [hA.1, hA.2, hB.1, hB.2]
    have l2 : 0 < r - s' ∧ r - s' < 1 := by
      rcases hr' with e | e | e | e <;> rw [e] <;> constructor <;> linarith
    have u1 : ((s' : ℤ) : ℝ) < ((s + 1 : ℤ) : ℝ) := by push_cast; linarith
    have u2 : ((s : ℤ) : ℝ) < ((s' + 1 : ℤ) : ℝ) := by push_cast; linarith
    have v1 : s' < s + 1 := by exact_mod_cast u1
    have v2 : s < s' + 1 := by exact_mod_cast u2
    omega
  have hs : P.flankSquare y' = P.flankSquare y := Prod.ext (fit _ _ _ m0 n0) (fit _ _ _ m1 n1)
  rcases hP.flankPoint_swap hs with rfl | hsw
  · exact .inl ⟨hk, rfl⟩
  · exact .inr fun i => hsw A B Z ▸ hk i

/-- The steps lie off the cells. -/
theorem notMem_cell_flankPoint_zero {h : Fin D.numCrossings × Fin 4 → ℝ} (hh : ∀ x, h x ≤ 1 / 8)
    (y : Flank D) {A Z : ℝ}
    (hA : A ∈ Icc (0 : ℝ) 1) (k : Flank D × Bool) :
    ∃ i, P.cellFun h k i (P.flankPoint y A 0 Z) ≤ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨y', e⟩ := k
  rcases hP.eq_or_swap_of_mem_cell hh hA ⟨le_rfl, zero_le_one⟩ hne with ⟨hk, -⟩ | hk
  · exact lt_irrefl _ (bounds_of_mem_cell hh hk).2.2.1
  · exact lt_irrefl _ (bounds_of_mem_cell hh hk).1

/-- The cells are disjoint. -/
theorem cell_disjoint {h : Fin D.numCrossings × Fin 4 → ℝ} (hh : ∀ x, h x ≤ 1 / 8)
    (p : EuclideanSpace ℝ (Fin 3))
    (j k : Flank D × Bool) (hj : ∀ i, 0 < P.cellFun h j i p)
    (hk : ∀ i, 0 < P.cellFun h k i p) : j = k := by
  obtain ⟨y, e⟩ := k
  obtain ⟨y', e'⟩ := j
  rw [eq_flankPoint (P := P) y p] at hj hk
  obtain ⟨a1, a2, b1, b2, hz⟩ := bounds_of_mem_cell hh hk
  rcases hP.eq_or_swap_of_mem_cell hh ⟨a1.le, a2.le⟩ ⟨b1.le, by linarith⟩ hj with ⟨h', rfl⟩ | h'
  · obtain ⟨-, -, -, -, hz'⟩ := bounds_of_mem_cell hh h'
    cases e <;> cases e' <;> simp at hz hz' <;> first | rfl | (exfalso; linarith)
  · obtain ⟨-, -, -, c2, hz'⟩ := bounds_of_mem_cell hh h'
    exfalso
    cases e <;> cases e' <;> simp at hz hz' <;> linarith

/-- Backwards the pushes move the points of a slanted face within slope `l` of the step towards
its crease and keep them on it. -/
theorem pushes_slanted {l : ℝ} {h : Fin D.numCrossings × Fin 4 → ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2)
    (hh : ∀ x, 0 < h x) (hh' : ∀ x, h x ≤ 1 / 8)
    (y : Flank D) {A B Z : ℝ} (hsum : A + B + Z = 1) (hB : 0 ≤ B) (hBA : B ≤ l * A)
    (hBA' : B ≤ l * (1 - A)) :
    ∃ δ : ℝ, 0 ≤ δ ∧ B + δ ≤ A ∧ B + δ ≤ 1 - A ∧
      pushes (P.cellFun h) (P.creaseTarget l h) (P.creasePoint h) (P.flankPoint y A B Z) =
        P.flankPoint y A (B + δ) (Z - δ) := by
  by_cases hin : ∀ k, ∃ i, P.cellFun h k i (P.flankPoint y A B Z) ≤ 0
  · exact ⟨0, le_rfl, by nlinarith, by nlinarith, by
      rw [pushes_eq_self (creaseTarget_pos hl hl' hh) hin, add_zero, sub_zero]⟩
  push Not at hin
  obtain ⟨⟨y', e⟩, hk⟩ := hin
  have hA : A ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  rcases hP.eq_or_swap_of_mem_cell hh' hA ⟨hB, by nlinarith⟩ hk with ⟨hk', rfl⟩ | hk'
  · have hcl : ∀ i, 0 ≤ P.cellFun h (y', e) i (P.flankPoint y' A B Z) := fun i => (hk' i).le
    set ψ := pushWeight (P.cellFun h (y', e)) (P.creaseTarget l h (y', e))
      (P.flankPoint y' A B Z) with hψ
    have h0 : 0 ≤ ψ := pushWeight_nonneg _ _ _
    have hb : ψ * (l * h y'.1) ≤ B := by
      have := pushWeight_mul_le ((creaseTarget_pos hl hl' hh) (y', e)) (hcl 0)
      rw [← hψ] at this
      cases e <;> simp [creaseTarget, cellFun_flankPoint] at this <;> linarith
    refine ⟨ψ * ((1 - l) * h y'.1),
      mul_nonneg h0 (mul_nonneg (by linarith) (hh y'.1).le), ?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 1 - l by linarith)]
    · nlinarith [mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 1 - l by linarith)]
    · rw [pushes_eq_push (creaseTarget_pos hl hl' hh) (hP.cell_disjoint hh') hcl,
        ← hψ, creasePoint_sub]
  · obtain ⟨c1, c2, c3, c4, hz⟩ := bounds_of_mem_cell hh' hk'
    exfalso
    cases e <;> simp at hz <;> nlinarith

/-- Backwards the pushes take the triangle at the upper end of a step onto the vertical one. -/
theorem pushes_visit {l t u κ : ℝ} {h : Fin D.numCrossings × Fin 4 → ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 2) (hh : ∀ x, 0 < h x) (hh' : ∀ x, h x ≤ 1 / 8) (y : Flank D) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (htu : t + u ≤ 1) (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) :
    pushes (P.cellFun h) (P.creaseTarget l h) (P.creasePoint h)
        (P.flankPoint y (t * h y.1) (t * l * h y.1) (1 - (t * (1 + l) + u * κ) * h y.1)) =
      P.flankPoint y (t * h y.1) (t * h y.1) (1 - (2 * t + u * κ) * h y.1) := by
  have hψ : pushWeight (P.cellFun h (y, false)) (P.creaseTarget l h (y, false))
      (P.flankPoint y (t * h y.1) (t * l * h y.1) (1 - (t * (1 + l) + u * κ) * h y.1)) = t := by
    refine pushWeight_eq ((creaseTarget_pos hl hl' hh) _) ht (fun i => ?_) ⟨0, ?_⟩
    · fin_cases i <;> simp [creaseTarget, cellFun_flankPoint] <;>
        nlinarith [mul_nonneg hu hκ, mul_nonneg (mul_nonneg hu hκ) (hh y.1).le,
          mul_nonneg ht (hh y.1).le, mul_nonneg (mul_nonneg ht hl.le) (hh y.1).le,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ' hu) (hh y.1).le,
          mul_le_mul_of_nonneg_right (show u ≤ 1 - t by linarith) (hh y.1).le,
          mul_le_mul_of_nonneg_right hl' (mul_nonneg ht (hh y.1).le)]
    · simp [creaseTarget, cellFun_flankPoint]; ring
  rw [pushes_eq_push (creaseTarget_pos hl hl' hh) (hP.cell_disjoint hh') (k := (y, false))
    fun i => ?_, hψ, creasePoint_sub]
  · congr 1 <;> ring
  · fin_cases i <;> simp [cellFun_flankPoint] <;>
      nlinarith [mul_nonneg hu hκ, mul_nonneg (mul_nonneg hu hκ) (hh y.1).le,
        mul_nonneg ht (hh y.1).le, mul_nonneg (mul_nonneg ht hl.le) (hh y.1).le,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ' hu) (hh y.1).le,
        mul_le_mul_of_nonneg_right (show u ≤ 1 - t by linarith) (hh y.1).le,
        mul_le_mul_of_nonneg_right hl' (mul_nonneg ht (hh y.1).le)]

/-- Backwards the pushes take the triangle at the foot of a step into the plane. -/
theorem pushes_foot {l t u κ : ℝ} {h : Fin D.numCrossings × Fin 4 → ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 2) (hh : ∀ x, 0 < h x) (hh' : ∀ x, h x ≤ 1 / 8) (y : Flank D) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (htu : t + u ≤ 1) (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) :
    pushes (P.cellFun h) (P.creaseTarget l h) (P.creasePoint h)
        (P.flankPoint y (1 - t * h y.1) ((t * l + u * κ) * h y.1) (t * (1 - l) * h y.1)) =
      P.flankPoint y (1 - t * h y.1) ((t + u * κ) * h y.1) 0 := by
  have hψ : pushWeight (P.cellFun h (y, true)) (P.creaseTarget l h (y, true))
      (P.flankPoint y (1 - t * h y.1) ((t * l + u * κ) * h y.1) (t * (1 - l) * h y.1)) = t := by
    refine pushWeight_eq ((creaseTarget_pos hl hl' hh) _) ht (fun i => ?_) ⟨0, ?_⟩
    · fin_cases i <;> simp [creaseTarget, cellFun_flankPoint] <;>
        nlinarith [mul_nonneg hu hκ, mul_nonneg (mul_nonneg hu hκ) (hh y.1).le,
          mul_nonneg ht (hh y.1).le, mul_nonneg (mul_nonneg ht hl.le) (hh y.1).le,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ' hu) (hh y.1).le,
          mul_le_mul_of_nonneg_right (show u ≤ 1 - t by linarith) (hh y.1).le,
          mul_le_mul_of_nonneg_right hl' (mul_nonneg ht (hh y.1).le)]
    · simp [creaseTarget, cellFun_flankPoint]; ring
  rw [pushes_eq_push (creaseTarget_pos hl hl' hh) (hP.cell_disjoint hh') (k := (y, true))
    fun i => ?_, hψ, creasePoint_sub]
  · congr 1 <;> ring
  · fin_cases i <;> simp [cellFun_flankPoint] <;>
      nlinarith [mul_nonneg hu hκ, mul_nonneg (mul_nonneg hu hκ) (hh y.1).le,
        mul_nonneg ht (hh y.1).le, mul_nonneg (mul_nonneg ht hl.le) (hh y.1).le,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ' hu) (hh y.1).le,
        mul_le_mul_of_nonneg_right (show u ≤ 1 - t by linarith) (hh y.1).le,
        mul_le_mul_of_nonneg_right hl' (mul_nonneg ht (hh y.1).le)]

/-- **Pushes that turn the creases** make a piecewise affine homeomorphism of bounded support that
moves nothing off the cells. -/
theorem exists_sourcePush {l : ℝ} {h : Fin D.numCrossings × Fin 4 → ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 2) (hh : ∀ x, 0 < h x) (hh' : ∀ x, h x ≤ 1 / 8) :
    ∃ G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      ⇑G.symm = pushes (P.cellFun h) (P.creaseTarget l h) (P.creasePoint h) ∧
      IsPiecewiseAffineOn G univ ∧ IsPiecewiseAffineOn G.symm univ ∧
      (∃ R : ℝ, ∀ p, R < ‖p‖ → G p = p) ∧
      ∀ p, (∀ k, ∃ i, P.cellFun h k i p ≤ 0) → G p = p ∧ G.symm p = p := by
  have hdisj := hP.cell_disjoint hh'
  have hbdd : ∀ k : Flank D × Bool,
      Bornology.IsBounded {p | ∀ i, 0 < P.cellFun h k i p} := by
    rintro ⟨y, e⟩
    refine ((isCompact_Icc (a := (0 : ℝ × ℝ × ℝ)) (b := (1, 1, 1))).union
      (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ), (-1 : ℝ))) (b := (1, 1, 1)))).image
      (f := fun z : ℝ × ℝ × ℝ => P.flankPoint y z.1 z.2.1 z.2.2) ?_ |>.isBounded.subset ?_
    · unfold flankPoint spacePoint
      fun_prop
    · intro p hp
      rw [eq_flankPoint (P := P) y p] at hp ⊢
      obtain ⟨a1, a2, b1, b2, hz⟩ := bounds_of_mem_cell hh' hp
      refine mem_image_of_mem _ (show (_, _, _) ∈ _ from Or.inr
        ⟨⟨a1.le, b1.le, ?_⟩, ⟨a2.le, by linarith, ?_⟩⟩) <;>
        cases e <;> simp at hz ⊢ <;> linarith
  obtain ⟨G, hG, hGs, hPA, hPA', hfix, hR⟩ :=
    exists_pointPushes (creasePoint_pos hh) (creaseTarget_pos hl hl' hh) hdisj hbdd
  exact ⟨G, hGs, hPA, hPA', hR,
    fun p hp => ⟨hfix p hp, by rw [hGs, pushes_eq_self (creaseTarget_pos hl hl' hh) hp]⟩⟩

end IsValid

end Canon.UnorientedDiagram.Layout
