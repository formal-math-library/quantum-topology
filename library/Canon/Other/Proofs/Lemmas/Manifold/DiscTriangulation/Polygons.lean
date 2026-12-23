import Canon.Other.Proofs.Lemmas.Manifold.DiscTriangulation.Face

/-!
# Triangulated discs

The disc with marked points at west, east and north is an ideal triangle; with south added it is a
square, which either diameter cuts into two triangles.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set

namespace Canon

open SmoothDisc

namespace SmoothDisc

@[simp] lemma coord_zero_x (z : SmoothDisc) : coord 0 z 0 = z.val 0 := by
  simp [coord, unturn, planeTurn_apply, turnCos, turnSin]

@[simp] lemma coord_zero_y (z : SmoothDisc) : coord 0 z 1 = z.val 1 := by
  simp [coord, unturn, planeTurn_apply, turnCos, turnSin]

@[simp] lemma coord_one_x (z : SmoothDisc) : coord 1 z 0 = -z.val 1 := by
  simp [coord, unturn, planeTurn_apply, turnCos, turnSin]

@[simp] lemma coord_one_y (z : SmoothDisc) : coord 1 z 1 = z.val 0 := by
  simp [coord, unturn, planeTurn_apply, turnCos, turnSin]

@[simp] lemma coord_two_x (z : SmoothDisc) : coord 2 z 0 = -z.val 0 := by
  simp [coord, unturn, planeTurn_apply, turnCos, turnSin]

@[simp] lemma coord_two_y (z : SmoothDisc) : coord 2 z 1 = -z.val 1 := by
  simp [coord, unturn, planeTurn_apply, turnCos, turnSin]

@[simp] lemma coord_three_x (z : SmoothDisc) : coord 3 z 0 = z.val 1 := by
  simp [coord, unturn, planeTurn_apply, turnCos, turnSin]

@[simp] lemma coord_three_y (z : SmoothDisc) : coord 3 z 1 = -z.val 0 := by
  simp [coord, unturn, planeTurn_apply, turnCos, turnSin]

lemma turnCos_zero : turnCos 0 = 1 := rfl

lemma turnSin_zero : turnSin 0 = 0 := rfl

lemma turnCos_one : turnCos 1 = 0 := rfl

lemma turnSin_one : turnSin 1 = -1 := rfl

lemma turnCos_two : turnCos 2 = -1 := rfl

lemma turnSin_two : turnSin 2 = 0 := rfl

lemma graphSet_bottom (k : Fin 4) :
    graphSet k (-1) 2 (-1) =
      {z | z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ coord k z 1 < 0} := by
  ext z
  rw [mem_ofPred_eq, ← norm_sq_plane z.val, ← norm_unturn k z.val, norm_sq_plane, ← coord.eq_1]
  norm_num [graphSet]
  have h' : 0 ≤ 1 - coord k z 0 ^ 2 := by
    nlinarith [coord_sq_add_sq_le k z, sq_nonneg (coord k z 1)]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, e⟩
    rw [e, neg_sq, Real.sq_sqrt h']
    exact ⟨by ring, neg_neg_of_pos (Real.sqrt_pos.2 (by nlinarith))⟩
  · rintro ⟨e, hy⟩
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [show 1 - coord k z 0 ^ 2 = coord k z 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs,
      abs_of_neg hy, neg_neg]

lemma graphSet_right (k : Fin 4) :
    graphSet k 1 (-1) 1 =
      {z | z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ 0 < coord k z 0 ∧ 0 < coord k z 1} := by
  ext z
  rw [mem_ofPred_eq, ← norm_sq_plane z.val, ← norm_unturn k z.val, norm_sq_plane, ← coord.eq_1]
  norm_num [graphSet]
  have h' : 0 ≤ 1 - coord k z 0 ^ 2 := by
    nlinarith [coord_sq_add_sq_le k z, sq_nonneg (coord k z 1)]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, e⟩
    rw [e, Real.sq_sqrt h']
    exact ⟨by ring, h₁, Real.sqrt_pos.2 (by nlinarith)⟩
  · rintro ⟨e, hx, hy⟩
    refine ⟨⟨hx, by nlinarith⟩, ?_⟩
    rw [show 1 - coord k z 0 ^ 2 = coord k z 1 ^ 2 by linarith, Real.sqrt_sq hy.le]

lemma graphSet_left (k : Fin 4) :
    graphSet k 0 (-1) 1 =
      {z | z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ coord k z 0 < 0 ∧ 0 < coord k z 1} := by
  ext z
  rw [mem_ofPred_eq, ← norm_sq_plane z.val, ← norm_unturn k z.val, norm_sq_plane, ← coord.eq_1]
  norm_num [graphSet]
  have h' : 0 ≤ 1 - coord k z 0 ^ 2 := by
    nlinarith [coord_sq_add_sq_le k z, sq_nonneg (coord k z 1)]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, e⟩
    rw [e, Real.sq_sqrt h']
    exact ⟨by ring, h₂, Real.sqrt_pos.2 (by nlinarith)⟩
  · rintro ⟨e, hx, hy⟩
    refine ⟨⟨by nlinarith, hx⟩, ?_⟩
    rw [show 1 - coord k z 0 ^ 2 = coord k z 1 ^ 2 by linarith, Real.sqrt_sq hy.le]

lemma graphSet_diameter (k : Fin 4) :
    graphSet k (-1) 2 0 = {z | coord k z 1 = 0 ∧ -1 < coord k z 0 ∧ coord k z 0 < 1} := by
  ext z; norm_num [graphSet, and_comm]

lemma graphSet_radius_right (k : Fin 4) :
    graphSet k 1 (-1) 0 = {z | coord k z 1 = 0 ∧ 0 < coord k z 0 ∧ coord k z 0 < 1} := by
  ext z; norm_num [graphSet, and_comm]

lemma graphSet_radius_left (k : Fin 4) :
    graphSet k 0 (-1) 0 = {z | coord k z 1 = 0 ∧ -1 < coord k z 0 ∧ coord k z 0 < 0} := by
  ext z; norm_num [graphSet, and_comm]

/-- The open disc is the region of a face with `α = 2` and `β = -1`. -/
lemma mem_faceSet_full {k : Fin 4} {z : SmoothDisc} :
    z ∈ faceSet k 2 (-1) ↔ z.val 0 ^ 2 + z.val 1 ^ 2 < 1 := by
  rw [← norm_sq_plane, ← norm_unturn k z.val, norm_sq_plane]
  simp only [faceSet, mem_ofPred_eq, ← coord.eq_1]
  norm_num
  constructor
  · rintro ⟨hx, h₁, h₂⟩
    nlinarith [Real.sq_sqrt (by linarith [(sq_lt_one_iff_abs_lt_one _).2 hx] :
      0 ≤ 1 - coord k z 0 ^ 2)]
  · intro h
    have hx : coord k z 0 ^ 2 < 1 := by nlinarith [sq_nonneg (coord k z 1)]
    have hs := abs_lt.1 (Real.lt_sqrt_of_sq_lt (x := |coord k z 1|)
      (y := 1 - coord k z 0 ^ 2) (by rw [sq_abs]; linarith))
    exact ⟨(sq_lt_one_iff_abs_lt_one _).1 hx, hs.1, hs.2⟩

lemma mem_faceSet_upper {k : Fin 4} {z : SmoothDisc} :
    z ∈ faceSet k 1 0 ↔ z.val 0 ^ 2 + z.val 1 ^ 2 < 1 ∧ 0 < coord k z 1 := by
  rw [← norm_sq_plane, ← norm_unturn k z.val, norm_sq_plane]
  simp only [faceSet, mem_ofPred_eq, ← coord.eq_1, add_zero, zero_mul, one_mul]
  constructor
  · rintro ⟨hx, h₁, h₂⟩
    exact ⟨by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - coord k z 0 ^ 2)], h₁⟩
  · rintro ⟨h, hy⟩
    exact ⟨by nlinarith [sq_nonneg (coord k z 1)], hy, Real.lt_sqrt_of_sq_lt (by linarith)⟩

lemma mem_faceSet_lower {k : Fin 4} {z : SmoothDisc} :
    z ∈ faceSet k 1 (-1) ↔ z.val 0 ^ 2 + z.val 1 ^ 2 < 1 ∧ coord k z 1 < 0 := by
  rw [← norm_sq_plane, ← norm_unturn k z.val, norm_sq_plane]
  simp only [faceSet, mem_ofPred_eq, ← coord.eq_1, add_neg_cancel, zero_mul, neg_mul, one_mul]
  constructor
  · rintro ⟨hx, h₁, h₂⟩
    exact ⟨by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - coord k z 0 ^ 2)], h₂⟩
  · rintro ⟨h, hy⟩
    refine ⟨by nlinarith [sq_nonneg (coord k z 1)], ?_, hy⟩
    rw [neg_lt]
    exact Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith)

lemma clamp_graphPath_eq {k : Fin 4} {a b s t : ℝ} {p : SmoothDisc}
    (h : turn k (planePoint (a + b * t) (s * √(1 - (a + b * t) ^ 2))) = p.val) :
    clamp (graphPath k a b s t) = p := by
  rw [graphPath, h, clamp_val]

/-- The marked points of the example triangle. -/
def trianglePoints : Finset SmoothDisc :=
  haveI := Classical.decEq SmoothDisc
  {point (-1) 0, point 1 0, point 0 1}

/-- The marked points of the example square. -/
def squarePoints : Finset SmoothDisc :=
  haveI := Classical.decEq SmoothDisc
  {point (-1) 0, point 1 0, point 0 1, point 0 (-1)}

lemma mem_trianglePoints {z : SmoothDisc} : z ∈ trianglePoints ↔
    z.val = planePoint (-1) 0 ∨ z.val = planePoint 1 0 ∨ z.val = planePoint 0 1 := by
  simp [trianglePoints, ← val_injective.eq_iff]

lemma mem_squarePoints {z : SmoothDisc} : z ∈ squarePoints ↔
    z.val = planePoint (-1) 0 ∨ z.val = planePoint 1 0 ∨ z.val = planePoint 0 1 ∨
      z.val = planePoint 0 (-1) := by
  simp [squarePoints, ← val_injective.eq_iff]

end SmoothDisc

/-- The disc with three marked boundary points. -/
def triangleSurface : MarkedSurface := discSurface trianglePoints

/-- The open sides of the example triangle: below, north east and north west. -/
def triangleSide : Fin 3 → Set SmoothDisc :=
  ![{z | z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ z.val 1 < 0},
    {z | z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ 0 < z.val 0 ∧ 0 < z.val 1},
    {z | z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ z.val 0 < 0 ∧ 0 < z.val 1}]

/-- The lower side of the example triangle, as an arc. -/
def triangleBottom : IdealArc (discSurface trianglePoints) :=
  discArc trianglePoints 0 (-1) 2 (-1) (by norm_num) (by norm_num) (by norm_num) (.inr (.inr rfl))
    (by rw [clamp_graphPath_eq (p := point (-1) 0)] <;>
          simp [mem_trianglePoints, turn, planeTurn_apply, turnCos, turnSin])
    (by rw [clamp_graphPath_eq (p := point 1 0)] <;>
          norm_num [mem_trianglePoints, turn, planeTurn_apply, turnCos, turnSin])
    (fun z hz => by
      rcases mem_trianglePoints.1 hz with h | h | h <;> norm_num [graphSet_bottom, h])

/-- The north-east side of the example triangle, as an arc. -/
def triangleRight : IdealArc (discSurface trianglePoints) :=
  discArc trianglePoints 0 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (.inr (.inl rfl))
    (by rw [clamp_graphPath_eq (p := point 1 0)] <;>
          simp [mem_trianglePoints, turn, planeTurn_apply, turnCos, turnSin])
    (by rw [clamp_graphPath_eq (p := point 0 1)] <;>
          norm_num [mem_trianglePoints, turn, planeTurn_apply, turnCos, turnSin])
    (fun z hz => by
      rcases mem_trianglePoints.1 hz with h | h | h <;> norm_num [graphSet_right, h])

/-- The north-west side of the example triangle, as an arc. -/
def triangleLeft : IdealArc (discSurface trianglePoints) :=
  discArc trianglePoints 0 0 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (.inr (.inl rfl))
    (by rw [clamp_graphPath_eq (p := point 0 1)] <;>
          simp [mem_trianglePoints, turn, planeTurn_apply, turnCos, turnSin])
    (by rw [clamp_graphPath_eq (p := point (-1) 0)] <;>
          norm_num [mem_trianglePoints, turn, planeTurn_apply, turnCos, turnSin])
    (fun z hz => by
      rcases mem_trianglePoints.1 hz with h | h | h <;> norm_num [graphSet_left, h])

/-- The edges of the example triangle. -/
def triangleEdge : Fin 3 → IdealArc (discSurface trianglePoints) :=
  ![triangleBottom, triangleRight, triangleLeft]

lemma inner_triangleEdge (i : Fin 3) : (triangleEdge i).inner = triangleSide i := by
  fin_cases i <;>
    simp [triangleEdge, triangleBottom, triangleRight, triangleLeft, inner_discArc, triangleSide,
      graphSet_bottom, graphSet_right, graphSet_left] <;> rfl

lemma triangleEdge_isBoundary (i : Fin 3) : (triangleEdge i).IsBoundary := by
  intro z hz
  have h := (inner_triangleEdge i).subset hz
  refine discSurface.mem_boundary_iff.2 ((norm_eq_one_iff z).2 ?_)
  fin_cases i <;> exact h.1

/-- The one-face triangulation of the example triangle. -/
def triangleTriangulation : IdealTriangulation (discSurface trianglePoints) :=
  discTriangulation trianglePoints triangleEdge triangleSide inner_triangleEdge
    (fun (_ : Fin 1) s => s) ![0] ![2] ![-1] (by simp) (by simp) (by norm_num)
    (fun f s => by
      fin_cases f; fin_cases s <;>
        norm_num [triangleSide, sideStart, sideStep, sideLevel, graphSet_bottom, graphSet_right,
          graphSet_left])
    (fun f z hz => by
      fin_cases f
      rcases mem_trianglePoints.1 hz with h | h | h <;> simp [mem_faceSet_full, h])
    (fun i j hij z hz hz' => by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (simp [triangleSide] at hz hz'; linarith))
    (fun f g hfg => absurd (Subsingleton.elim f g) hfg)
    (fun i f z hz hz' => by
      fin_cases f
      simp [mem_faceSet_full] at hz'
      fin_cases i <;> simp [triangleSide] at hz <;> linarith [hz.1])
    (fun z => by
      rcases lt_or_eq_of_le z.sq_add_sq_le with h | h
      · exact .inr (.inr ⟨0, by simpa [mem_faceSet_full] using h⟩)
      rcases lt_trichotomy (z.val 1) 0 with hy | hy | hy
      · exact .inr (.inl ⟨0, by simpa [triangleSide] using ⟨h, hy⟩⟩)
      · have : z.val 0 = 1 ∨ z.val 0 = -1 := by
          rw [← sq_eq_one_iff]; simpa [hy] using h
        exact .inl (mem_trianglePoints.2 (this.elim (fun e => .inr (.inl (plane_ext e hy)))
          fun e => .inl (plane_ext e hy)))
      · rcases lt_trichotomy (z.val 0) 0 with hx | hx | hx
        · exact .inr (.inl ⟨2, by simpa [triangleSide] using ⟨h, hx, hy⟩⟩)
        · have : z.val 1 = 1 := by
            nlinarith [sq_nonneg (z.val 1 - 1)]
          exact .inl (mem_trianglePoints.2 (.inr (.inr (plane_ext hx this))))
        · exact .inr (.inl ⟨1, by simpa [triangleSide] using ⟨h, hx, hy⟩⟩))
    (fun i _ => by
      rw [Set.ncard_eq_toFinset_card']
      fin_cases i <;> decide)
    (fun i hi => absurd ⟨hi, triangleEdge_isBoundary i⟩
      (triangleEdge i).not_isInterior_and_isBoundary)

/-- The open edges of the example square: the horizontal diameter and the quarters of the circle in
the north east, north west, south west and south east. -/
def squareSide : Fin 5 → Set SmoothDisc :=
  ![{z | z.val 1 = 0 ∧ -1 < z.val 0 ∧ z.val 0 < 1},
    {z | z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ 0 < z.val 0 ∧ 0 < z.val 1},
    {z | z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ z.val 0 < 0 ∧ 0 < z.val 1},
    {z | z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ z.val 0 < 0 ∧ z.val 1 < 0},
    {z | z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ 0 < z.val 0 ∧ z.val 1 < 0}]

/-- The open edges of the square cut by its vertical diameter, boundary edges as before. -/
def squareSideFlipped : Fin 5 → Set SmoothDisc :=
  Function.update squareSide 0 {z | z.val 0 = 0 ∧ -1 < z.val 1 ∧ z.val 1 < 1}

/-- The horizontal diameter of the square, as an arc. -/
def squareDiagonal : IdealArc (discSurface squarePoints) :=
  discArc squarePoints 0 (-1) 2 0 (by norm_num) (by norm_num) (by norm_num) (.inl rfl)
    (by rw [clamp_graphPath_eq (p := point (-1) 0)] <;>
          simp [mem_squarePoints, turn, planeTurn_apply, turnCos, turnSin])
    (by rw [clamp_graphPath_eq (p := point 1 0)] <;>
          norm_num [mem_squarePoints, turn, planeTurn_apply, turnCos_two, turnSin_two, turnCos_one,
            turnSin_one, turnCos_zero, turnSin_zero])
    (fun z hz => by
      rcases mem_squarePoints.1 hz with h | h | h | h <;> norm_num [graphSet_diameter, h])

/-- The vertical diameter of the square, as an arc. -/
def squareOtherDiagonal : IdealArc (discSurface squarePoints) :=
  discArc squarePoints 1 (-1) 2 0 (by norm_num) (by norm_num) (by norm_num) (.inl rfl)
    (by rw [clamp_graphPath_eq (p := point 0 1)] <;>
          simp [mem_squarePoints, turn, planeTurn_apply, turnCos, turnSin])
    (by rw [clamp_graphPath_eq (p := point 0 (-1))] <;>
          norm_num [mem_squarePoints, turn, planeTurn_apply, turnCos_two, turnSin_two, turnCos_one,
            turnSin_one, turnCos_zero, turnSin_zero])
    (fun z hz => by
      rcases mem_squarePoints.1 hz with h | h | h | h <;> norm_num [graphSet_diameter, h])

/-- The quarter of the circle in the north east, as an arc. -/
def squareNorthEast : IdealArc (discSurface squarePoints) :=
  discArc squarePoints 0 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (.inr (.inl rfl))
    (by rw [clamp_graphPath_eq (p := point 1 0)] <;>
          simp [mem_squarePoints, turn, planeTurn_apply, turnCos, turnSin])
    (by rw [clamp_graphPath_eq (p := point 0 1)] <;>
          norm_num [mem_squarePoints, turn, planeTurn_apply, turnCos_two, turnSin_two, turnCos_one,
            turnSin_one, turnCos_zero, turnSin_zero])
    (fun z hz => by
      rcases mem_squarePoints.1 hz with h | h | h | h <;> norm_num [graphSet_right, h])

/-- The quarter of the circle in the north west, as an arc. -/
def squareNorthWest : IdealArc (discSurface squarePoints) :=
  discArc squarePoints 0 0 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (.inr (.inl rfl))
    (by rw [clamp_graphPath_eq (p := point 0 1)] <;>
          simp [mem_squarePoints, turn, planeTurn_apply, turnCos, turnSin])
    (by rw [clamp_graphPath_eq (p := point (-1) 0)] <;>
          norm_num [mem_squarePoints, turn, planeTurn_apply, turnCos_two, turnSin_two, turnCos_one,
            turnSin_one, turnCos_zero, turnSin_zero])
    (fun z hz => by
      rcases mem_squarePoints.1 hz with h | h | h | h <;> norm_num [graphSet_left, h])

/-- The quarter of the circle in the south west, as an arc. -/
def squareSouthWest : IdealArc (discSurface squarePoints) :=
  discArc squarePoints 2 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (.inr (.inl rfl))
    (by rw [clamp_graphPath_eq (p := point (-1) 0)] <;>
          simp [mem_squarePoints, turn, planeTurn_apply, turnCos, turnSin])
    (by rw [clamp_graphPath_eq (p := point 0 (-1))] <;>
          norm_num [mem_squarePoints, turn, planeTurn_apply, turnCos_two, turnSin_two, turnCos_one,
            turnSin_one, turnCos_zero, turnSin_zero])
    (fun z hz => by
      rcases mem_squarePoints.1 hz with h | h | h | h <;> norm_num [graphSet_right, h])

/-- The quarter of the circle in the south east, as an arc. -/
def squareSouthEast : IdealArc (discSurface squarePoints) :=
  discArc squarePoints 2 0 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (.inr (.inl rfl))
    (by rw [clamp_graphPath_eq (p := point 0 (-1))] <;>
          simp [mem_squarePoints, turn, planeTurn_apply, turnCos, turnSin])
    (by rw [clamp_graphPath_eq (p := point 1 0)] <;>
          norm_num [mem_squarePoints, turn, planeTurn_apply, turnCos_two, turnSin_two, turnCos_one,
            turnSin_one, turnCos_zero, turnSin_zero])
    (fun z hz => by
      rcases mem_squarePoints.1 hz with h | h | h | h <;> norm_num [graphSet_left, h])

/-- The edges of the square cut by its horizontal diameter. -/
def squareEdge : Fin 5 → IdealArc (discSurface squarePoints) :=
  ![squareDiagonal, squareNorthEast, squareNorthWest, squareSouthWest, squareSouthEast]

/-- The edges of the square cut by its vertical diameter. -/
def squareEdgeFlipped : Fin 5 → IdealArc (discSurface squarePoints) :=
  Function.update squareEdge 0 squareOtherDiagonal

lemma inner_squareEdge (i : Fin 5) : (squareEdge i).inner = squareSide i := by
  fin_cases i <;>
    simp [squareEdge, squareDiagonal, squareNorthEast, squareNorthWest, squareSouthWest,
      squareSouthEast, inner_discArc, squareSide, graphSet_diameter, graphSet_right,
      graphSet_left] <;> rfl

lemma inner_squareEdgeFlipped (i : Fin 5) :
    (squareEdgeFlipped i).inner = squareSideFlipped i := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [squareEdgeFlipped, squareSideFlipped, Function.update_self, squareOtherDiagonal,
      inner_discArc, graphSet_diameter]
    refine Set.ext fun z => ?_
    show coord 1 z 1 = 0 ∧ -1 < coord 1 z 0 ∧ coord 1 z 0 < 1 ↔ _
    simp
    intro
    constructor <;> rintro ⟨h₂, h₃⟩ <;> exact ⟨by linarith, by linarith⟩
  · simp only [squareEdgeFlipped, squareSideFlipped, Function.update_of_ne hi]
    exact inner_squareEdge i

lemma squareEdge_isBoundary {i : Fin 5} (hi : i ≠ 0) : (squareEdge i).IsBoundary := by
  intro z hz
  have h := (inner_squareEdge i).subset hz
  refine discSurface.mem_boundary_iff.2 ((norm_eq_one_iff z).2 ?_)
  fin_cases i <;> first | exact absurd rfl hi | exact h.1

lemma squareDiagonal_isInterior : squareDiagonal.IsInterior := by
  intro z hz
  have h := (inner_squareEdge 0).subset hz
  refine discSurface.mem_interior_iff.2 ((norm_lt_one_iff z).2 ?_)
  simp [squareSide] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [h₁]; nlinarith

lemma squareOtherDiagonal_isInterior : squareOtherDiagonal.IsInterior := by
  intro z hz
  have h := (inner_squareEdgeFlipped 0).subset (by simpa [squareEdgeFlipped] using hz)
  refine discSurface.mem_interior_iff.2 ((norm_lt_one_iff z).2 ?_)
  simp [squareSideFlipped] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [h₁]; nlinarith

lemma mem_squareSide_boundary (z : SmoothDisc) (h : z.val 0 ^ 2 + z.val 1 ^ 2 = 1) :
    z ∈ squarePoints ∨ ∃ i : Fin 5, i ≠ 0 ∧ z ∈ squareSide i := by
  rcases lt_trichotomy (z.val 1) 0 with hy | hy | hy
  · rcases lt_trichotomy (z.val 0) 0 with hx | hx | hx
    · exact .inr ⟨3, by decide, by simpa [squareSide] using ⟨h, hx, hy⟩⟩
    · have : z.val 1 = -1 := by nlinarith [sq_nonneg (z.val 1 + 1)]
      exact .inl (mem_squarePoints.2 (.inr (.inr (.inr (plane_ext hx this)))))
    · exact .inr ⟨4, by decide, by simpa [squareSide] using ⟨h, hx, hy⟩⟩
  · have : z.val 0 = 1 ∨ z.val 0 = -1 := by
      rw [← sq_eq_one_iff]; simpa [hy] using h
    exact .inl (mem_squarePoints.2 (this.elim (fun e => .inr (.inl (plane_ext e hy)))
      fun e => .inl (plane_ext e hy)))
  · rcases lt_trichotomy (z.val 0) 0 with hx | hx | hx
    · exact .inr ⟨2, by decide, by simpa [squareSide] using ⟨h, hx, hy⟩⟩
    · have : z.val 1 = 1 := by nlinarith [sq_nonneg (z.val 1 - 1)]
      exact .inl (mem_squarePoints.2 (.inr (.inr (.inl (plane_ext hx this)))))
    · exact .inr ⟨1, by decide, by simpa [squareSide] using ⟨h, hx, hy⟩⟩

/-- The square cut by its horizontal diameter: the upper and lower half are the faces. -/
def squareTriangulation : IdealTriangulation (discSurface squarePoints) :=
  discTriangulation squarePoints squareEdge squareSide inner_squareEdge
    ![![0, 1, 2], ![0, 3, 4]] ![0, 2] ![1, 1] ![0, 0] (by simp [Fin.forall_fin_two])
    (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two])
    (fun f s => by
      fin_cases f <;> fin_cases s <;>
        simp [squareSide, sideStart, sideStep, sideLevel, graphSet_diameter, graphSet_right,
          graphSet_left] <;>
        (ext z; simp; intros; constructor <;> intros <;> constructor <;> linarith))
    (fun f z hz => by
      fin_cases f <;> rcases mem_squarePoints.1 hz with h | h | h | h <;>
        simp [mem_faceSet_upper, h])
    (fun i j hij z hz hz' => by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (simp [squareSide] at hz hz'; nlinarith))
    (fun f g hfg => by
      refine disjoint_left.2 fun z hz hz' => ?_
      fin_cases f <;> fin_cases g <;>
        first
        | exact absurd rfl hfg
        | (simp [mem_faceSet_upper] at hz hz'; linarith))
    (fun i f z hz hz' => by
      fin_cases f <;> fin_cases i <;> simp [squareSide, mem_faceSet_upper] at hz hz' <;>
        linarith)
    (fun z => by
      rcases lt_or_eq_of_le z.sq_add_sq_le with h | h
      · rcases lt_trichotomy (z.val 1) 0 with hy | hy | hy
        · exact .inr (.inr ⟨1, by simpa [mem_faceSet_upper] using ⟨h, hy⟩⟩)
        · refine .inr (.inl ⟨0, ?_⟩)
          have := (sq_lt_one_iff_abs_lt_one (z.val 0)).1 (by rw [hy] at h; linarith)
          simpa [squareSide, hy] using abs_lt.1 this
        · exact .inr (.inr ⟨0, by simpa [mem_faceSet_upper] using ⟨h, hy⟩⟩)
      · exact (mem_squareSide_boundary z h).imp id fun ⟨i, _, hi⟩ => .inl ⟨i, hi⟩)
    (fun i hi => by
      rw [Set.ncard_eq_toFinset_card']
      fin_cases i
      · exact absurd ⟨squareDiagonal_isInterior, hi⟩
          squareDiagonal.not_isInterior_and_isBoundary
      all_goals decide)
    (fun i hi => by
      rw [Set.ncard_eq_toFinset_card']
      fin_cases i
      · decide
      all_goals
        exact absurd ⟨hi, squareEdge_isBoundary (by decide)⟩
          (squareEdge _).not_isInterior_and_isBoundary)

/-- The square cut by its vertical diameter: the left and right half are the faces. -/
def squareTriangulationFlipped : IdealTriangulation (discSurface squarePoints) :=
  discTriangulation squarePoints squareEdgeFlipped squareSideFlipped inner_squareEdgeFlipped
    ![![0, 4, 1], ![0, 2, 3]] ![1, 3] ![1, 1] ![0, 0] (by simp [Fin.forall_fin_two])
    (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two])
    (fun f s => by
      fin_cases f <;> fin_cases s <;>
        simp [squareSide, squareSideFlipped, sideStart, sideStep, sideLevel, graphSet_diameter,
          graphSet_right, graphSet_left] <;>
        (ext z; simp; intros; constructor <;> intros <;> constructor <;> linarith))
    (fun f z hz => by
      fin_cases f <;> rcases mem_squarePoints.1 hz with h | h | h | h <;>
        simp [mem_faceSet_upper, h])
    (fun i j hij z hz hz' => by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (simp [squareSide, squareSideFlipped] at hz hz'; nlinarith))
    (fun f g hfg => by
      refine disjoint_left.2 fun z hz hz' => ?_
      fin_cases f <;> fin_cases g <;>
        first
        | exact absurd rfl hfg
        | (simp [mem_faceSet_upper] at hz hz'; linarith))
    (fun i f z hz hz' => by
      fin_cases f <;> fin_cases i <;>
        simp [squareSide, squareSideFlipped, mem_faceSet_upper] at hz hz' <;> linarith)
    (fun z => by
      rcases lt_or_eq_of_le z.sq_add_sq_le with h | h
      · rcases lt_trichotomy (z.val 0) 0 with hx | hx | hx
        · exact .inr (.inr ⟨1, by simpa [mem_faceSet_upper] using ⟨h, hx⟩⟩)
        · refine .inr (.inl ⟨0, ?_⟩)
          have := (sq_lt_one_iff_abs_lt_one (z.val 1)).1 (by rw [hx] at h; linarith)
          simpa [squareSideFlipped, hx] using abs_lt.1 this
        · exact .inr (.inr ⟨0, by simpa [mem_faceSet_upper] using ⟨h, hx⟩⟩)
      · exact (mem_squareSide_boundary z h).imp id fun ⟨i, h0, hi⟩ =>
          .inl ⟨i, by rwa [squareSideFlipped, Function.update_of_ne h0]⟩)
    (fun i hi => by
      rw [Set.ncard_eq_toFinset_card']
      fin_cases i
      · exact absurd ⟨squareOtherDiagonal_isInterior, hi⟩
          squareOtherDiagonal.not_isInterior_and_isBoundary
      all_goals decide)
    (fun i hi => by
      have h0 : i = 0 := by_contra fun h => by
        rw [squareEdgeFlipped, Function.update_of_ne h] at hi
        exact (squareEdge i).not_isInterior_and_isBoundary ⟨hi, squareEdge_isBoundary h⟩
      subst h0
      rw [Set.ncard_eq_toFinset_card']
      decide)

end Canon
