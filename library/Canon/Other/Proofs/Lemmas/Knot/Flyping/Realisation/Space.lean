import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Cut
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Weights

/-!
# The surfaces of a layout are embedded in space

Seen from above, the triangles in the box are the triangles of the squares, and the hat functions
of the lattice points and centres read off the weights of a point; at a crossing its height tells
the point above from the point below. The triangles at the point below lie on the pyramid over the
border of the box and stay clear of the parts that dip under a crossing.

## Main definitions

* `Canon.UnorientedDiagram.Layout.triangles`: all triangles of the surfaces.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.isEmbedded_triangles`.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset PLDisc

variable {D : UnorientedDiagram} (P : D.Layout)

/-- All triangles over a layout. -/
def triangles : Finset (Finset (Spot D)) :=
  (cells D).image P.sideTriangle ∪ univ.image P.wallTriangle

/-- The hat function of a lattice point. -/
def pointHat (v : ℤ × ℤ) (a b : ℝ) : ℝ := max 0 (1 - |a - v.1| - |b - v.2|)

/-- The hat function of the centre of a square. -/
def centreHat (s : ℤ × ℤ) (a b : ℝ) : ℝ :=
  max 0 (1 - 2 * max |a - (s.1 + 1 / 2)| |b - (s.2 + 1 / 2)|)

open Classical in
/-- The weights at a point of the triangles in the box. -/
def boxWeight (X : EuclideanSpace ℝ (Fin 3)) : Spot D → ℝ
  | .point v => if ∃ c, v = P.crossingPoint c then 0 else pointHat v (X 0) (X 1)
  | .centre s => centreHat s (X 0) (X 1)
  | .apex => 0
  | .over c => (pointHat (P.crossingPoint c) (X 0) (X 1) +
      if pointHat (P.crossingPoint c) (X 0) (X 1) = 0 then 0 else X 2) / 2
  | .under c => (pointHat (P.crossingPoint c) (X 0) (X 1) -
      if pointHat (P.crossingPoint c) (X 0) (X 1) = 0 then 0 else X 2) / 2

/-- The middle of the box. -/
def boxMiddle (D : UnorientedDiagram) : ℝ := (boxEnd D - 4 : ℝ) / 2

/-- Half the width of the box. -/
def boxRadius (D : UnorientedDiagram) : ℝ := (boxEnd D + 4 : ℝ) / 2

/-- A weighted mean lies between bounds of its terms. -/
theorem abs_mean_sub_le {a0 a1 a2 p0 p1 p2 m r : ℝ} (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (hsum : a0 + a1 + a2 = 1) (e0 : -r ≤ p0 - m ∧ p0 - m ≤ r) (e1 : -r ≤ p1 - m ∧ p1 - m ≤ r)
    (e2 : -r ≤ p2 - m ∧ p2 - m ≤ r) : |a0 * p0 + a1 * p1 + a2 * p2 - m| ≤ r := by
  obtain rfl : a0 = 1 - a1 - a2 := by linarith
  have := mul_le_mul_of_nonneg_left e0.1 h0
  have := mul_le_mul_of_nonneg_left e0.2 h0
  have := mul_le_mul_of_nonneg_left e1.1 h1
  have := mul_le_mul_of_nonneg_left e1.2 h1
  have := mul_le_mul_of_nonneg_left e2.1 h2
  have := mul_le_mul_of_nonneg_left e2.2 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A corner of a square is one unit or less from its lower left one. -/
theorem cornerPoint_bounds (s : ℤ × ℤ) (q : Fin 4) :
    ((s.1 : ℝ) ≤ (cornerPoint s q).1 ∧ ((cornerPoint s q).1 : ℝ) ≤ s.1 + 1) ∧
      (s.2 : ℝ) ≤ (cornerPoint s q).2 ∧ ((cornerPoint s q).2 : ℝ) ≤ s.2 + 1 := by
  fin_cases q <;> simp [cornerPoint]

/-- **The hat functions read off the weights on a triangle of a square.** -/
theorem hat_eq (s : ℤ × ℤ) (j : Fin 4) {a0 a1 a2 : ℝ} (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (hsum : a0 + a1 + a2 = 1) {x y : ℝ}
    (hx : x = a0 * (s.1 + 1 / 2) + a1 * (cornerPoint s j).1 + a2 * (cornerPoint s (j + 1)).1)
    (hy : y = a0 * (s.2 + 1 / 2) + a1 * (cornerPoint s j).2 + a2 * (cornerPoint s (j + 1)).2) :
    (∀ v, pointHat v x y =
      if v = cornerPoint s j then a1 else if v = cornerPoint s (j + 1) then a2 else 0) ∧
    ∀ t, centreHat t x y = if t = s then a0 else 0 := by
  obtain rfl : a0 = 1 - a1 - a2 := by linarith
  obtain ⟨m, n⟩ := s
  have hb : ((m : ℝ) ≤ x ∧ x ≤ m + 1) ∧ ((n : ℝ) ≤ y ∧ y ≤ n + 1) := by
    fin_cases j <;> simp [cornerPoint] at hx hy <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨⟨x1, x2⟩, y1, y2⟩ := hb
  constructor
  · intro v
    by_cases hv : ∃ i, v = cornerPoint (m, n) i
    · obtain ⟨i, rfl⟩ := hv
      have e1 : |x - m| = x - m := abs_of_nonneg (by linarith)
      have e2 : |x - (m + 1)| = m + 1 - x := by rw [abs_of_nonpos (by linarith)]; ring
      have e3 : |y - n| = y - n := abs_of_nonneg (by linarith)
      have e4 : |y - (n + 1)| = n + 1 - y := by rw [abs_of_nonpos (by linarith)]; ring
      fin_cases i <;> fin_cases j <;>
        simp [pointHat, cornerPoint, Prod.ext_iff, e1, e2, e3, e4] at hx hy ⊢ <;>
        first
        | linarith
        | (rw [max_def]; split_ifs <;> linarith)
    · have hv' : ∀ i, v ≠ cornerPoint (m, n) i := fun i h => hv ⟨i, h⟩
      rw [if_neg (hv' j), if_neg (hv' (j + 1)), pointHat, max_eq_left]
      obtain ⟨p, q⟩ := v
      have hfar : (p ≤ m - 1 ∨ m + 2 ≤ p) ∨ (q ≤ n - 1 ∨ n + 2 ≤ q) := by
        have g0 := hv' 0; have g1 := hv' 1; have g2 := hv' 2; have g3 := hv' 3
        simp [cornerPoint] at g0 g1 g2 g3
        omega
      have hxa := abs_nonneg (x - p)
      have hyb := abs_nonneg (y - q)
      rcases hfar with (h | h) | (h | h) <;>
        (rify at h
         dsimp only
         rcases abs_cases (x - p) with g | g <;> rcases abs_cases (y - q) with g' | g' <;>
           linarith)
  · rintro ⟨p, q⟩
    unfold centreHat
    split_ifs with h
    · cases h
      suffices e : max |x - ((m : ℝ) + 1 / 2)| |y - ((n : ℝ) + 1 / 2)| = (a1 + a2) / 2 by
        dsimp only
        rw [e, max_eq_right (by linarith)]
        ring
      have g1 := le_max_left |x - ((m : ℝ) + 1 / 2)| |y - ((n : ℝ) + 1 / 2)|
      have g2 := le_max_right |x - ((m : ℝ) + 1 / 2)| |y - ((n : ℝ) + 1 / 2)|
      have g3 := neg_le_abs (x - ((m : ℝ) + 1 / 2))
      have g4 := le_abs_self (x - ((m : ℝ) + 1 / 2))
      have g5 := neg_le_abs (y - ((n : ℝ) + 1 / 2))
      have g6 := le_abs_self (y - ((n : ℝ) + 1 / 2))
      fin_cases j <;> simp [cornerPoint] at hx hy <;>
        exact le_antisymm (max_le (abs_le.2 ⟨by linarith, by linarith⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩)) (by linarith)
    · rw [max_eq_left]
      have hne : p ≤ m - 1 ∨ m + 1 ≤ p ∨ q ≤ n - 1 ∨ n + 1 ≤ q := by
        simp [Prod.ext_iff] at h
        omega
      have g1 := le_max_left |x - ((p : ℝ) + 1 / 2)| |y - ((q : ℝ) + 1 / 2)|
      have g2 := le_max_right |x - ((p : ℝ) + 1 / 2)| |y - ((q : ℝ) + 1 / 2)|
      have g3 := neg_le_abs (x - ((p : ℝ) + 1 / 2))
      have g4 := le_abs_self (x - ((p : ℝ) + 1 / 2))
      have g5 := neg_le_abs (y - ((q : ℝ) + 1 / 2))
      have g6 := le_abs_self (y - ((q : ℝ) + 1 / 2))
      dsimp only
      rcases hne with h | h | h | h <;> (rify at h; linarith)

/-- The height of a vertex. -/
def spotHeight : Spot D → ℝ
  | .point _ => 0
  | .centre _ => 0
  | .apex => -boxEnd D - 4
  | .over _ => 1
  | .under _ => -1

variable {P}

/-- The coordinates of a vertex at a lattice point. -/
theorem spotPoint_of_not_isHub {y : Spot D} (hy : ¬y.IsHub) :
    P.spotPoint y 0 = (P.spotFoot y).1 ∧ P.spotPoint y 1 = (P.spotFoot y).2 ∧
      P.spotPoint y 2 = spotHeight y := by
  cases y <;> simp_all [Spot.IsHub, spotPoint, spotFoot, spotHeight, spacePoint, toPlane]

/-- The coordinates of a centre. -/
theorem spotPoint_centre (s : ℤ × ℤ) :
    P.spotPoint (.centre s) 0 = (s.1 : ℝ) + 1 / 2 ∧ P.spotPoint (.centre s) 1 = (s.2 : ℝ) + 1 / 2 ∧
      P.spotPoint (.centre s) 2 = 0 := by
  simp [spotPoint, spacePoint]

/-- A middle vertex in the box is a centre. -/
theorem hub_of_mem {s : ℤ × ℤ} (hs : s ∈ box D) : hub D s = .centre s := if_pos hs

/-- A middle vertex outside is the point below. -/
theorem hub_of_notMem {s : ℤ × ℤ} (hs : s ∉ box D) : hub D s = .apex := if_neg hs

/-- A point of a triangle of three vertices. -/
theorem sum_three {h A B : Spot D} (h1 : h ≠ A) (h2 : h ≠ B) (h3 : A ≠ B) (w : Spot D → ℝ) :
    (∑ y ∈ ({h, A, B} : Finset (Spot D)), w y = w h + w A + w B) ∧
      ∀ i, (∑ y ∈ ({h, A, B} : Finset (Spot D)), w y • P.spotPoint y) i =
        w h * P.spotPoint h i + w A * P.spotPoint A i + w B * P.spotPoint B i := by
  have e : ∀ {M : Type} [AddCommMonoid M] (g : Spot D → M),
      ∑ y ∈ ({h, A, B} : Finset (Spot D)), g y = g h + g A + g B := fun g => by
    rw [sum_insert (by simp [h1, h2]), sum_pair h3, add_assoc]
  exact ⟨e w, fun i => by rw [e]; simp⟩

/-- The corners of a side triangle differ. -/
theorem sideTriangle_ne (a : (ℤ × ℤ) × Fin 4) :
    hub D a.1 ≠ P.spotAt (cornerPoint a.1 a.2) a.2 ∧
      hub D a.1 ≠ P.spotAt (cornerPoint a.1 (a.2 + 1)) (a.2 + 2) ∧
      P.spotAt (cornerPoint a.1 a.2) a.2 ≠ P.spotAt (cornerPoint a.1 (a.2 + 1)) (a.2 + 2) := by
  refine ⟨fun h => not_isHub_spotAt _ _ (Eq.mp (congrArg Spot.IsHub h) (isHub_hub _)),
    fun h => not_isHub_spotAt _ _ (Eq.mp (congrArg Spot.IsHub h) (isHub_hub _)), fun h => ?_⟩
  have := congrArg P.spotFoot h
  simp only [spotFoot_spotAt] at this
  exact absurd (cornerPoint_injective _ this) (by omega)

/-- The corners of a vertical triangle differ. -/
theorem wallTriangle_ne (k : Fin D.numCrossings × Fin 4) :
    hub D (squareAt (P.crossingPoint k.1) k.2) ≠ .over k.1 ∧
      hub D (squareAt (P.crossingPoint k.1) k.2) ≠ .under k.1 ∧
      (Spot.over k.1 : Spot D) ≠ .under k.1 :=
  ⟨fun h => Eq.mp (congrArg Spot.IsHub h) (isHub_hub _),
    fun h => Eq.mp (congrArg Spot.IsHub h) (isHub_hub _), by simp⟩

/-- Every triangle has three corners. -/
theorem card_triangles {t : Finset (Spot D)} (ht : t ∈ P.triangles) : t.card = 3 := by
  rcases mem_union.1 ht with ht | ht
  · obtain ⟨a, -, rfl⟩ := mem_image.1 ht
    obtain ⟨h1, h2, h3⟩ := sideTriangle_ne (P := P) a
    exact card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩
  · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
    obtain ⟨h1, h2, h3⟩ := wallTriangle_ne (P := P) k
    exact card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩

namespace IsValid

variable (hP : P.IsValid)
include hP

omit hP in
/-- Neighbouring lattice points are no two crossings. -/
theorem crossingPoint_ne_add (c c' : Fin D.numCrossings) (d : Fin 4) :
    P.crossingPoint c' ≠ P.crossingPoint c + axisVector d := by
  intro e
  fin_cases d <;> simp [crossingPoint, abscissa, axisVector, Prod.ext_iff] at e <;> omega

/-- The vertex at an ordinary lattice point. -/
theorem spotAt_ne_point (c : Fin D.numCrossings) (d : Fin 4) :
    P.spotAt (P.crossingPoint c) d ≠ .point (P.crossingPoint c) := by
  rw [hP.spotAt_crossingPoint]
  split_ifs <;> simp

/-- **The hat functions give back the weights on a triangle in the box.** -/
theorem boxWeight_sideTriangle {a : (ℤ × ℤ) × Fin 4} (ha : a.1 ∈ box D) {w : Spot D → ℝ}
    (hw : IsWeight (P.sideTriangle a) w) :
    P.boxWeight (∑ y ∈ P.sideTriangle a, w y • P.spotPoint y) = w := by
  obtain ⟨s, j⟩ := a
  obtain ⟨n1, n2, n3⟩ := sideTriangle_ne (P := P) (s, j)
  have hf1 := spotFoot_spotAt (P := P) (cornerPoint s j) j
  have hf2 := spotFoot_spotAt (P := P) (cornerPoint s (j + 1)) (j + 2)
  have hne : cornerPoint s j ≠ cornerPoint s (j + 1) := fun e =>
    absurd (cornerPoint_injective s e) (by omega)
  unfold sideTriangle at hw ⊢
  dsimp only at n1 n2 n3 hw ⊢
  set h := hub D s with hh
  set A := P.spotAt (cornerPoint s j) j with hA
  set B := P.spotAt (cornerPoint s (j + 1)) (j + 2) with hB
  obtain ⟨hsum, hco⟩ := sum_three (P := P) n1 n2 n3 w
  obtain ⟨A0, A1, A2⟩ := spotPoint_of_not_isHub (P := P) (y := A) (not_isHub_spotAt _ _)
  obtain ⟨B0, B1, B2⟩ := spotPoint_of_not_isHub (P := P) (y := B) (not_isHub_spotAt _ _)
  obtain ⟨h0, h1, h2⟩ := spotPoint_centre (P := P) s
  rw [hub_of_mem ha] at hh
  rw [hh] at hsum hco n1 n2 hw ⊢
  set X := ∑ y ∈ ({.centre s, A, B} : Finset (Spot D)), w y • P.spotPoint y
  obtain ⟨hpt, hce⟩ := hat_eq s j (hw.nonneg _) (hw.nonneg _) (hw.nonneg _)
    (hsum.symm.trans hw.sum_eq) (x := X 0) (y := X 1)
    (by rw [hco, h0, A0, B0, hf1, hf2]) (by rw [hco, h1, A1, B1, hf1, hf2])
  have hz : X 2 = w A * spotHeight A + w B * spotHeight B := by
    rw [hco, h2, A2, B2]; ring
  have hzero : ∀ y, y ≠ .centre s → y ≠ A → y ≠ B → w y = 0 := fun y g g' g'' =>
    hw.eq_zero y (by simp [g, g', g''])
  funext y
  rcases y with v | t | _ | c | c
  · simp only [boxWeight]
    by_cases hv : ∃ c, v = P.crossingPoint c
    · rw [if_pos hv]
      obtain ⟨c, rfl⟩ := hv
      refine (hzero _ (by simp) (fun e => ?_) fun e => ?_).symm
      · have hc := congrArg P.spotFoot e
        rw [hf1] at hc
        simp only [spotFoot] at hc
        rw [hA, ← hc] at e
        exact hP.spotAt_ne_point c _ e.symm
      · have hc := congrArg P.spotFoot e
        rw [hf2] at hc
        simp only [spotFoot] at hc
        rw [hB, ← hc] at e
        exact hP.spotAt_ne_point c _ e.symm
    · rw [if_neg hv, hpt]
      have hoff : ∀ c, v ≠ P.crossingPoint c := fun c g => hv ⟨c, g⟩
      split_ifs with g g'
      · rw [hA, ← g, spotAt_of_forall_ne hoff]
      · rw [hB, ← g', spotAt_of_forall_ne hoff]
      · exact (hzero _ (by simp) (fun e => g (by rw [← hf1, ← e]; rfl))
          (fun e => g' (by rw [← hf2, ← e]; rfl))).symm
  · rw [boxWeight, hce]
    split_ifs with g
    · rw [g]
    · refine (hzero _ (by simp [g]) (fun e => ?_) fun e => ?_).symm
      · exact not_isHub_spotAt _ _ (Eq.mp (congrArg Spot.IsHub (e.trans hA)) trivial)
      · exact not_isHub_spotAt _ _ (Eq.mp (congrArg Spot.IsHub (e.trans hB)) trivial)
  · refine (hzero _ (by simp) (fun e => ?_) fun e => ?_).symm
    · exact not_isHub_spotAt _ _ (Eq.mp (congrArg Spot.IsHub (e.trans hA)) trivial)
    · exact not_isHub_spotAt _ _ (Eq.mp (congrArg Spot.IsHub (e.trans hB)) trivial)
  · by_cases g : P.crossingPoint c = cornerPoint s j
    · have hBp : B = .point (cornerPoint s (j + 1)) := spotAt_of_forall_ne (fun c' e =>
        crossingPoint_ne_add c c' j (by rw [← e, g, cornerPoint_add_one])) _
      have hAc : A = .over c ∨ A = .under c := by
        rw [hA, ← g, hP.spotAt_crossingPoint]; split_ifs <;> simp
      simp only [boxWeight, hpt, g, if_true, hz, hBp, spotHeight]
      rcases hAc with e | e <;> rw [e]
      · split_ifs with g0 <;> linarith
      · rw [hzero (.over c) (by simp) (by rw [e]; simp) (by rw [hBp]; simp)]
        split_ifs with g0 <;> linarith
    by_cases g' : P.crossingPoint c = cornerPoint s (j + 1)
    · have hAp : A = .point (cornerPoint s j) := spotAt_of_forall_ne (fun c' e =>
        crossingPoint_ne_add c' c j (by rw [← e, g', cornerPoint_add_one])) _
      have hBc : B = .over c ∨ B = .under c := by
        rw [hB, ← g', hP.spotAt_crossingPoint]; split_ifs <;> simp
      simp only [boxWeight, hpt, g', if_false, if_true, hz, hAp, spotHeight, hne.symm]
      rcases hBc with e | e <;> rw [e]
      · split_ifs with g0 <;> linarith
      · rw [hzero (.over c) (by simp) (by rw [hAp]; simp) (by rw [e]; simp)]
        split_ifs with g0 <;> linarith
    simp only [boxWeight, hpt, g, g', if_false, if_true, zero_div, add_zero]
    exact (hzero _ (by simp) (fun e => g (by rw [← hf1, ← e]; rfl))
      (fun e => g' (by rw [← hf2, ← e]; rfl))).symm
  · by_cases g : P.crossingPoint c = cornerPoint s j
    · have hBp : B = .point (cornerPoint s (j + 1)) := spotAt_of_forall_ne (fun c' e =>
        crossingPoint_ne_add c c' j (by rw [← e, g, cornerPoint_add_one])) _
      have hAc : A = .over c ∨ A = .under c := by
        rw [hA, ← g, hP.spotAt_crossingPoint]; split_ifs <;> simp
      simp only [boxWeight, hpt, g, if_true, hz, hBp, spotHeight]
      rcases hAc with e | e <;> rw [e]
      · rw [hzero (.under c) (by simp) (by rw [e]; simp) (by rw [hBp]; simp)]
        split_ifs with g0 <;> linarith
      · split_ifs with g0 <;> linarith
    by_cases g' : P.crossingPoint c = cornerPoint s (j + 1)
    · have hAp : A = .point (cornerPoint s j) := spotAt_of_forall_ne (fun c' e =>
        crossingPoint_ne_add c' c j (by rw [← e, g', cornerPoint_add_one])) _
      have hBc : B = .over c ∨ B = .under c := by
        rw [hB, ← g', hP.spotAt_crossingPoint]; split_ifs <;> simp
      simp only [boxWeight, hpt, g', if_false, if_true, hz, hAp, spotHeight, hne.symm]
      rcases hBc with e | e <;> rw [e]
      · rw [hzero (.under c) (by simp) (by rw [hAp]; simp) (by rw [e]; simp)]
        split_ifs with g0 <;> linarith
      · split_ifs with g0 <;> linarith
    simp only [boxWeight, hpt, g, g', if_false, if_true, sub_zero, zero_div]
    exact (hzero _ (by simp) (fun e => g (by rw [← hf1, ← e]; rfl))
      (fun e => g' (by rw [← hf2, ← e]; rfl))).symm

/-- **The hat functions give back the weights on a vertical triangle.** -/
theorem boxWeight_wallTriangle (k : Fin D.numCrossings × Fin 4) {w : Spot D → ℝ}
    (hw : IsWeight (P.wallTriangle k) w) :
    P.boxWeight (∑ y ∈ P.wallTriangle k, w y • P.spotPoint y) = w := by
  obtain ⟨c, q⟩ := k
  obtain ⟨n1, n2, n3⟩ := wallTriangle_ne (P := P) (c, q)
  unfold wallTriangle at hw ⊢
  dsimp only at n1 n2 n3 hw ⊢
  set s := squareAt (P.crossingPoint c) q
  rw [hub_of_mem (hP.squareAt_crossingPoint_mem c q)] at n1 n2 hw ⊢
  have hc : cornerPoint s q = P.crossingPoint c := cornerPoint_squareAt _ _
  obtain ⟨hsum, hco⟩ := sum_three (P := P) n1 n2 n3 w
  obtain ⟨O0, O1, O2⟩ := spotPoint_of_not_isHub (P := P) (y := .over c) id
  obtain ⟨U0, U1, U2⟩ := spotPoint_of_not_isHub (P := P) (y := .under c) id
  obtain ⟨h0, h1, h2⟩ := spotPoint_centre (P := P) s
  set X := ∑ y ∈ ({.centre s, .over c, .under c} : Finset (Spot D)), w y • P.spotPoint y
  have hOU : (0 : ℝ) ≤ w (.over c) + w (.under c) := add_nonneg (hw.nonneg _) (hw.nonneg _)
  obtain ⟨hpt, hce⟩ := hat_eq s q (hw.nonneg (.centre s)) hOU le_rfl
    (by have := hsum.symm.trans hw.sum_eq; linarith) (x := X 0) (y := X 1)
    (by rw [hco, h0, O0, U0, hc]; simp only [spotFoot]; ring)
    (by rw [hco, h1, O1, U1, hc]; simp only [spotFoot]; ring)
  have hz : X 2 = w (.over c) - w (.under c) := by
    rw [hco, h2, O2, U2]; simp only [spotHeight]; ring
  have hzero : ∀ y, y ≠ .centre s → y ≠ .over c → y ≠ .under c → w y = 0 := fun y g g' g'' =>
    hw.eq_zero y (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨g, g', g''⟩)
  have hnn := hw.nonneg (.over c)
  have hnu := hw.nonneg (.under c)
  funext y
  rcases y with v | t | _ | c' | c'
  · rw [hzero _ (by simp) (by simp) (by simp)]
    simp only [boxWeight]
    by_cases hv : ∃ c', v = P.crossingPoint c'
    · rw [if_pos hv]
    · rw [if_neg hv, hpt, hc, if_neg fun e => hv ⟨c, e⟩]
      split_ifs <;> rfl
  · rw [boxWeight, hce]
    split_ifs with g
    · rw [g]
    · exact (hzero _ (by simp [g]) (by simp) (by simp)).symm
  · exact (hzero _ (by simp) (by simp) (by simp)).symm
  · by_cases g : c' = c
    · subst g
      simp only [boxWeight, hpt, hc, if_true, hz]
      split_ifs with g0 <;> linarith
    · have e : P.crossingPoint c' ≠ P.crossingPoint c := fun e => g (hP.crossingPoint_injective e)
      rw [hzero _ (by simp) (by simp [g]) (by simp)]
      simp [boxWeight, hpt, hc, e]
  · by_cases g : c' = c
    · subst g
      simp only [boxWeight, hpt, hc, if_true, hz]
      split_ifs with g0 <;> linarith
    · have e : P.crossingPoint c' ≠ P.crossingPoint c := fun e => g (hP.crossingPoint_injective e)
      rw [hzero _ (by simp) (by simp) (by simp [g])]
      simp [boxWeight, hpt, hc, e]

/-- A weight of the surfaces lives in the box or has a share at the point below. -/
theorem weight_cases {t : Finset (Spot D)} (ht : t ∈ P.triangles) {w : Spot D → ℝ}
    (hw : IsWeight t w) :
    (P.boxWeight (∑ y ∈ t, w y • P.spotPoint y) = w ∧ w .apex = 0 ∧
        ((∑ y ∈ t, w y • P.spotPoint y) 2 < 0 → -1 ≤ (∑ y ∈ t, w y • P.spotPoint y) 2 ∧
          |(∑ y ∈ t, w y • P.spotPoint y) 0 - boxMiddle D| ≤ boxRadius D - 1 ∧
          |(∑ y ∈ t, w y • P.spotPoint y) 1 - boxMiddle D| ≤ boxRadius D - 1)) ∨
      (∃ a ∈ cells D, a.1 ∉ box D ∧ t = P.sideTriangle a ∧ 0 < w .apex) := by
  have low : ∀ (s : ℤ × ℤ) (c : Fin D.numCrossings) (q : Fin 4),
      squareAt (P.crossingPoint c) q = s →
      -(boxRadius D - 1) ≤ (s.1 : ℝ) - boxMiddle D ∧
        (s.1 : ℝ) + 1 - boxMiddle D ≤ boxRadius D - 1 ∧
      -(boxRadius D - 1) ≤ (s.2 : ℝ) - boxMiddle D ∧
        (s.2 : ℝ) + 1 - boxMiddle D ≤ boxRadius D - 1 := by
    intro s c q hs
    have hb := hP.crossingPoint_bounds c
    have h' : -3 ≤ s.1 ∧ s.1 + 1 ≤ boxEnd D - 3 ∧ -3 ≤ s.2 ∧ s.2 + 1 ≤ boxEnd D - 3 := by
      subst hs
      fin_cases q <;> simp [squareAt, boxEnd] <;> omega
    rify at h'
    obtain ⟨a1, a2, a3, a4⟩ := h'
    simp only [boxRadius, boxMiddle]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rcases mem_union.1 ht with ht | ht
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    by_cases hb : a.1 ∈ box D
    · have hne := sideTriangle_ne (P := P) a
      have hap : w .apex = 0 := hw.eq_zero _ fun hm => by
        simp only [sideTriangle, hub_of_mem hb, mem_insert, mem_singleton, reduceCtorEq,
          false_or] at hm
        rcases hm with e | e <;>
          exact not_isHub_spotAt _ _ (Eq.mp (congrArg Spot.IsHub e) trivial)
      refine .inl ⟨hP.boxWeight_sideTriangle hb hw, hap, fun hz => ?_⟩
      obtain ⟨hsum, hco⟩ := sum_three (P := P) hne.1 hne.2.1 hne.2.2 w
      unfold sideTriangle at hz hw ⊢
      obtain ⟨A0, A1, A2⟩ := spotPoint_of_not_isHub (P := P)
        (y := P.spotAt (cornerPoint a.1 a.2) a.2) (not_isHub_spotAt _ _)
      obtain ⟨B0, B1, B2⟩ := spotPoint_of_not_isHub (P := P)
        (y := P.spotAt (cornerPoint a.1 (a.2 + 1)) (a.2 + 2)) (not_isHub_spotAt _ _)
      obtain ⟨h0, h1, h2⟩ := spotPoint_centre (P := P) a.1
      rw [spotFoot_spotAt] at A0 A1 B0 B1
      have hsum' := hsum.symm.trans hw.sum_eq
      rw [hco, hub_of_mem hb, h2, A2, B2] at hz
      rw [hco 0, hco 1, hco 2, hub_of_mem hb, h0, h1, h2, A0, A1, A2, B0, B1, B2]
      rw [hub_of_mem hb] at hsum'
      set a0 := w (.centre a.1)
      set a1 := w (P.spotAt (cornerPoint a.1 a.2) a.2)
      set a2 := w (P.spotAt (cornerPoint a.1 (a.2 + 1)) (a.2 + 2))
      have n0 : 0 ≤ a0 := hw.nonneg _
      have n1 : 0 ≤ a1 := hw.nonneg _
      have n2 : 0 ≤ a2 := hw.nonneg _
      have hh : ∀ v d, -1 ≤ spotHeight (P.spotAt v d) ∧
          (spotHeight (P.spotAt v d) < 0 → ∃ c, v = P.crossingPoint c) := fun v d => by
        unfold spotAt
        split_ifs with e <;> simp [spotHeight, e]
      obtain ⟨lA, cA⟩ := hh (cornerPoint a.1 a.2) a.2
      obtain ⟨lB, cB⟩ := hh (cornerPoint a.1 (a.2 + 1)) (a.2 + 2)
      have hcr : ∃ c q, squareAt (P.crossingPoint c) q = a.1 := by
        by_contra hno
        have zA := not_lt.1 fun g => hno (let ⟨c, e⟩ := cA g
          ⟨c, a.2, by rw [← e, squareAt_cornerPoint]⟩)
        have zB := not_lt.1 fun g => hno (let ⟨c, e⟩ := cB g
          ⟨c, a.2 + 1, by rw [← e, squareAt_cornerPoint]⟩)
        nlinarith [mul_nonneg n1 zA, mul_nonneg n2 zB]
      obtain ⟨c, q, hq⟩ := hcr
      obtain ⟨s1, s2, s3, s4⟩ := low a.1 c q hq
      obtain ⟨⟨u1, u2⟩, u3, u4⟩ := cornerPoint_bounds a.1 a.2
      obtain ⟨⟨v1, v2⟩, v3, v4⟩ := cornerPoint_bounds a.1 (a.2 + 1)
      refine ⟨?_, abs_mean_sub_le n0 n1 n2 hsum' ?_ ?_ ?_, abs_mean_sub_le n0 n1 n2 hsum' ?_ ?_ ?_⟩
      · have := mul_le_mul_of_nonneg_left lA n1
        have := mul_le_mul_of_nonneg_left lB n2
        linarith
      all_goals constructor <;> linarith
    · rcases (hw.nonneg Spot.apex).lt_or_eq with hpos | hzero
      · exact .inr ⟨a, ha, hb, rfl, hpos⟩
      · refine .inl ?_
        have hnb := (mem_cells.1 ha).resolve_left hb
        set v := cornerPoint a.1 a.2 with hv
        set a' := (squareAt v (a.2 - 1), a.2 + 2) with ha'
        obtain ⟨-, hc1⟩ := hP.border_point hb ha (v := v) (.inl rfl)
        obtain ⟨-, hc2⟩ := hP.border_point hb ha (v := cornerPoint a.1 (a.2 + 1)) (.inr rfl)
        have e2 : cornerPoint a'.1 a'.2 = cornerPoint a.1 (a.2 + 1) := by
          rw [cornerPoint_add_one, ha', ← hv, ← (squareAt_add v a.2).2, cornerPoint_squareAt]
        have e1 : cornerPoint a'.1 (a'.2 + 1) = v := by
          rw [cornerPoint_add_one, e2, cornerPoint_add_one, ← hv, show a'.2 = a.2 + 2 from rfl,
            axisVector_add_two, add_neg_cancel_right]
        set E : Finset (Spot D) := {.point v, .point (cornerPoint a.1 (a.2 + 1))} with hE
        have hsub : E ⊆ P.sideTriangle a := by
          simp [hE, sideTriangle, ← hv, spotAt_of_forall_ne hc1,
            spotAt_of_forall_ne hc2]
        have hsub' : E ⊆ P.sideTriangle a' := by
          simp [hE, sideTriangle, insert_subset_iff, e1, e2, spotAt_of_forall_ne hc1,
            spotAt_of_forall_ne hc2]
        obtain ⟨hE1, hE2⟩ := hw.restrict (x := P.spotPoint) hsub fun y hy hyE => by
          simp only [sideTriangle, hub_of_notMem hb, ← hv, spotAt_of_forall_ne hc1,
            spotAt_of_forall_ne hc2, mem_insert, mem_singleton] at hy
          simp only [hE, mem_insert, mem_singleton, not_or] at hyE
          rcases hy with rfl | hy | hy
          exacts [hzero.symm, absurd hy hyE.1, absurd hy hyE.2]
        obtain ⟨hw', hX⟩ := hE1.mono (x := P.spotPoint) hsub'
        rw [← hE2, ← hX]
        refine ⟨hP.boxWeight_sideTriangle hnb hw', hzero.symm, fun hz => absurd hz ?_⟩
        rw [hX, hE, sum_pair (by
          simp only [ne_eq, Spot.point.injEq]
          exact fun e => absurd (cornerPoint_injective _ (hv ▸ e)) (by omega))]
        simp [spotPoint, spacePoint]
  · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
    have hmem := hP.squareAt_crossingPoint_mem k.1 k.2
    have hne := wallTriangle_ne (P := P) k
    refine .inl ⟨hP.boxWeight_wallTriangle k hw,
      hw.eq_zero _ (by simp [wallTriangle, hub_of_mem hmem]), fun _ => ?_⟩
    obtain ⟨hsum, hco⟩ := sum_three (P := P) hne.1 hne.2.1 hne.2.2 w
    unfold wallTriangle at hw ⊢
    have hsum' := hsum.symm.trans hw.sum_eq
    obtain ⟨O0, O1, O2⟩ := spotPoint_of_not_isHub (P := P) (y := .over k.1) id
    obtain ⟨U0, U1, U2⟩ := spotPoint_of_not_isHub (P := P) (y := .under k.1) id
    obtain ⟨h0, h1, h2⟩ := spotPoint_centre (P := P) (squareAt (P.crossingPoint k.1) k.2)
    rw [hub_of_mem hmem] at hsum'
    rw [hco 0, hco 1, hco 2, hub_of_mem hmem, h0, h1, h2, O0, O1, O2, U0, U1, U2]
    simp only [spotFoot, spotHeight]
    have n1 := hw.nonneg (.over k.1)
    have n2 := hw.nonneg (.under k.1)
    set b1 := w (.over k.1)
    set b2 := w (.under k.1)
    obtain ⟨s1, s2, s3, s4⟩ := low _ k.1 k.2 rfl
    have n0 := hw.nonneg (.centre (squareAt (P.crossingPoint k.1) k.2))
    set b0 := w (.centre (squareAt (P.crossingPoint k.1) k.2))
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ :=
      cornerPoint_bounds (squareAt (P.crossingPoint k.1) k.2) k.2
    rw [cornerPoint_squareAt] at u1 u2 u3 u4
    refine ⟨by linarith, abs_mean_sub_le n0 n1 n2 hsum' ?_ ?_ ?_,
      abs_mean_sub_le n0 n1 n2 hsum' ?_ ?_ ?_⟩ <;> constructor <;> linarith

/-- A weight with a share at the point below lies on the pyramid. -/
theorem pyramid_point {a : (ℤ × ℤ) × Fin 4} (ha : a ∈ cells D) (hb : a.1 ∉ box D) {w : Spot D → ℝ}
    (hw : IsWeight (P.sideTriangle a) w) :
    (∑ y ∈ P.sideTriangle a, w y • P.spotPoint y) 2 = -(2 * boxRadius D) * w .apex ∧
      ((1 - w .apex) * boxRadius D ≤
          |(∑ y ∈ P.sideTriangle a, w y • P.spotPoint y) 0 - boxMiddle D| ∨
        (1 - w .apex) * boxRadius D ≤
          |(∑ y ∈ P.sideTriangle a, w y • P.spotPoint y) 1 - boxMiddle D|) := by
  obtain ⟨-, hc1⟩ := hP.border_point hb ha (v := cornerPoint a.1 a.2) (.inl rfl)
  obtain ⟨-, hc2⟩ := hP.border_point hb ha (v := cornerPoint a.1 (a.2 + 1)) (.inr rfl)
  obtain ⟨n1, n2, n3⟩ := sideTriangle_ne (P := P) a
  obtain ⟨hsum, hco⟩ := sum_three (P := P) n1 n2 n3 w
  unfold sideTriangle at hw ⊢
  rw [spotAt_of_forall_ne hc1, spotAt_of_forall_ne hc2, hub_of_notMem hb] at hw hsum hco ⊢
  have hs := hsum.symm.trans hw.sum_eq
  set w0 := w .apex
  set a1 := w (.point (cornerPoint a.1 a.2))
  set a2 := w (.point (cornerPoint a.1 (a.2 + 1)))
  clear_value w0 a1 a2
  obtain rfl : a1 = 1 - w0 - a2 := by linarith
  have hnb := (mem_cells.1 ha).resolve_left hb
  obtain ⟨⟨m, n⟩, j⟩ := a
  rw [hco, hco, hco]
  simp only [spotPoint, spacePoint, toPlane, boxMiddle, boxRadius] at *
  refine ⟨by simp; ring, ?_⟩
  fin_cases j <;> simp [box, squareAt, cornerPoint] at hb hnb ⊢
  · obtain rfl : n = boxEnd D := by omega
    exact .inr (le_trans (le_of_eq (by ring)) (le_abs_self _))
  · have e : (m : ℝ) = -5 := by exact_mod_cast (show m = -5 by omega)
    exact .inl (le_trans (le_of_eq (by rw [e]; ring)) (neg_le_abs _))
  · have e : (n : ℝ) = -5 := by exact_mod_cast (show n = -5 by omega)
    exact .inr (le_trans (le_of_eq (by rw [e]; ring)) (neg_le_abs _))
  · obtain rfl : m = boxEnd D := by omega
    exact .inl (le_trans (le_of_eq (by ring)) (le_abs_self _))

omit hP in
/-- A point in the box is no point with a share at the point below. -/
theorem false_of_box_pyramid {X : EuclideanSpace ℝ (Fin 3)} {u : ℝ} (hu : 0 < u)
    (hz : X 2 = -(2 * boxRadius D) * u)
    (hout : (1 - u) * boxRadius D ≤ |X 0 - boxMiddle D| ∨
      (1 - u) * boxRadius D ≤ |X 1 - boxMiddle D|)
    (hlow : X 2 < 0 → -1 ≤ X 2 ∧ |X 0 - boxMiddle D| ≤ boxRadius D - 1 ∧
      |X 1 - boxMiddle D| ≤ boxRadius D - 1) : False := by
  have hR : 0 < boxRadius D := by
    have : (0 : ℤ) ≤ boxEnd D := by unfold boxEnd; positivity
    rify at this
    unfold boxRadius
    linarith
  have := mul_pos hR hu
  obtain ⟨h1, h2, h3⟩ := hlow (by rw [hz]; linarith)
  rw [hz] at h1
  rcases hout with g | g <;> linarith

/-- **The surfaces of a layout are embedded.** -/
theorem isEmbedded_triangles : PLDisc.IsEmbedded P.triangles P.spotPoint := by
  refine .of_weight_eq (fun t ht => card_triangles ht) fun s hs t ht w w' hw hw' e => ?_
  rcases hP.weight_cases hs hw with ⟨h1, h2, h3⟩ | ⟨a, ha, hab, rfl, hu⟩ <;>
    rcases hP.weight_cases ht hw' with ⟨g1, g2, g3⟩ | ⟨b, hb, hbb, rfl, hu'⟩
  · rw [← h1, ← g1, e]
  · obtain ⟨p1, p2⟩ := hP.pyramid_point hb hbb hw'
    rw [e] at h3
    exact (false_of_box_pyramid hu' p1 p2 h3).elim
  · obtain ⟨p1, p2⟩ := hP.pyramid_point ha hab hw
    rw [← e] at g3
    exact (false_of_box_pyramid hu p1 p2 g3).elim
  obtain ⟨p1, -⟩ := hP.pyramid_point ha hab hw
  obtain ⟨q1, -⟩ := hP.pyramid_point hb hbb hw'
  rw [e, q1] at p1
  have hR : boxRadius D ≠ 0 := by
    have : (0 : ℤ) ≤ boxEnd D := by unfold boxEnd; positivity
    rify at this
    unfold boxRadius
    linarith
  have huu : w' .apex = w .apex := mul_left_cancel₀ (neg_ne_zero.2 (mul_ne_zero two_ne_zero hR)) p1
  have hmem : ∀ c : (ℤ × ℤ) × Fin 4, c.1 ∉ box D → Spot.apex ∈ P.sideTriangle c := fun c hc => by
    simp [sideTriangle, hub_of_notMem hc]
  have hle : w .apex ≤ 1 := by
    have := single_le_sum (fun y _ => hw.nonneg y) (hmem a hab)
    rwa [hw.sum_eq] at this
  rcases hle.eq_or_lt with h1 | h1
  · have key : ∀ {r : Finset (Spot D)} {v : Spot D → ℝ}, IsWeight r v → Spot.apex ∈ r →
        v .apex = 1 → ∀ y, y ≠ .apex → v y = 0 := by
      intro r v hv hr h y hy
      by_cases hyr : y ∈ r
      · have := add_sum_erase r v hr
        rw [hv.sum_eq, h, add_eq_left] at this
        exact (sum_eq_zero_iff_of_nonneg fun z _ => hv.nonneg z).1 this y
          (mem_erase.2 ⟨hy, hyr⟩)
      · exact hv.eq_zero y hyr
    funext y
    by_cases hy : y = .apex
    · rw [hy, huu]
    · rw [key hw (hmem a hab) h1 y hy, key hw' (hmem b hbb) (huu.trans h1) y hy]
  -- without the share at the point below both weights lie on the border of the box
  have hpos : 0 < 1 - w .apex := by linarith
  have scale : ∀ (c : (ℤ × ℤ) × Fin 4) (v : Spot D → ℝ), c ∈ cells D → c.1 ∉ box D →
      IsWeight (P.sideTriangle c) v → v .apex = w .apex →
      ∃ v', IsWeight (P.sideTriangle c) v' ∧ v' .apex = 0 ∧
        (∀ y, y ≠ Spot.apex → v y = (1 - w .apex) * v' y) ∧
        ∑ y ∈ P.sideTriangle c, v' y • P.spotPoint y = (1 - w .apex)⁻¹ •
          (∑ y ∈ P.sideTriangle c, v y • P.spotPoint y - w .apex • P.spotPoint .apex) := by
    intro c v hc hcb hv hva
    have hm := hmem c hcb
    refine ⟨fun y => if y = .apex then 0 else (1 - w .apex)⁻¹ * v y,
      ⟨fun y => ?_, fun y hy => ?_, ?_⟩, if_pos rfl, fun y hy => ?_, ?_⟩
    · split_ifs
      exacts [le_rfl, mul_nonneg (inv_nonneg.2 hpos.le) (hv.nonneg y)]
    · simp [hv.eq_zero y hy]
    · rw [← add_sum_erase _ _ hm, if_pos rfl, zero_add,
        sum_congr rfl fun y hy => if_neg (mem_erase.1 hy).1, ← mul_sum, sum_erase_eq_sub hm,
        hv.sum_eq, hva, inv_mul_cancel₀ hpos.ne']
    · dsimp only
      rw [if_neg hy, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    · dsimp only
      rw [← add_sum_erase _ _ hm, if_pos rfl, zero_smul, zero_add,
        sum_congr rfl fun y hy => by rw [if_neg (mem_erase.1 hy).1, mul_smul], ← smul_sum,
        sum_erase_eq_sub hm, hva]
  obtain ⟨v, hv, hv0, hvs, hvp⟩ := scale a w ha hab hw rfl
  obtain ⟨v', hv', hv0', hvs', hvp'⟩ := scale b w' hb hbb hw' huu
  have hvv : v = v' := by
    rcases hP.weight_cases hs hv with ⟨k1, -, -⟩ | ⟨c, -, -, -, hc⟩
    · rcases hP.weight_cases ht hv' with ⟨k2, -, -⟩ | ⟨c, -, -, -, hc⟩
      · rw [← k1, ← k2, hvp, hvp', e]
      · rw [hv0'] at hc; exact absurd hc (lt_irrefl 0)
    · rw [hv0] at hc; exact absurd hc (lt_irrefl 0)
  funext y
  by_cases hy : y = .apex
  · rw [hy, huu]
  · rw [hvs y hy, hvs' y hy, hvv]

end IsValid

end Canon.UnorientedDiagram.Layout
