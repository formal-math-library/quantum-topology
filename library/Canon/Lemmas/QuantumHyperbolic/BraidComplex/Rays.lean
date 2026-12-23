/-
When two triangles of the glued complex of a closed braid meet in the walls.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Sphere
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.GluedPoints

/-!
# Rays through the triangles in the walls

Two points of triangles with one place in the column of a face are glued, and so are the rays to
them from the middle of the edge of the poles.  Inside a half wall the triangles meet in their
sides along the faces through both poles, over a crossing in the three segments from pole to pole.

## Main definitions

* `QuantumHyperbolic.BraidComplex.wallLane`, `wallCoord`: the half wall and place of a triangle.
* `QuantumHyperbolic.BraidComplex.cornerHeight`: the heights over a crossing.

## Main results

* `QuantumHyperbolic.BraidComplex.ray_eq`: **one place means one ray**.
* `QuantumHyperbolic.BraidComplex.exists_other_side`: the same place from the other face.
* `QuantumHyperbolic.BraidComplex.ray_crossing`: the corners of a crossing share the segments
  over it.
-/

noncomputable section

open Real Set TuraevViro

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The half wall of a triangle. -/
def wallLane : Tet w → Bool → Edge w × Bool
  | .inl k, z => cornerLane w k !z
  | .inr l, _ => l

/-- The place in its half wall of a point of a triangle. -/
def wallCoord : Tet w → Bool → (Fin 3 → ℝ) → ℝ × ℝ
  | .inl k, z => fun x =>
      let q := cornerWall (otherHeight w k.1) (bif z then x else x ∘ Equiv.swap 1 2)
      (inward w (cornerEnd w k !z) q.1, q.2)
  | .inr l, z => fun x => middleWall (hasCorner w z (source w l.1))
      (hasCorner w z (target w l.1)) (sourceFirst w l.1 x)

/-- The height over a crossing of the point `A` of the way from a point of it to a pole. -/
def cornerHeight (c : Fin w.length) (z : Bool) (A : ℝ) : ℝ :=
  wallHeight (poleValue z) (poleValue (!z) * crossingHeight w c) A

variable {w}

/-- A triangle is in its half wall. -/
theorem tetTriangle_eq (t : Tet w) (z : Bool) (x : Fin 3 → ℝ) :
    tetTriangle w t z x = halfWall w (wallLane w t z) z (wallCoord w t z x) := by
  rcases t with k | l <;> rfl

/-- A corner at an end is the corner on a side seen from this end. -/
theorem cornerOf_cornerSide (k : Fin w.length × Bool × Bool) (o : Bool) :
    cornerOf w (cornerEnd w k o)
      (cornerSide w k (cornerEnd w k o) == (cornerEnd w k o).2.2) = k := by
  conv_rhs => rw [← cornerOf_cornerEnd w k o]
  obtain ⟨c, b, v⟩ := k
  cases b <;> simp [cornerSide, cornerOf]

/-- The side of the corner at an end seen from this end. -/
theorem cornerLane_cornerOf (h : End w) (i : Bool) :
    cornerLane w (cornerOf w h (i == h.2.2)) (isOver w h) = (edgeAt w h, i) := by
  have hend : cornerEnd w (cornerOf w h (i == h.2.2)) (isOver w h) = h := cornerEnd_self w h _
  rw [cornerLane, hend]
  obtain ⟨c, l, j⟩ := h
  cases i <;> cases j <;> simp [cornerSide, cornerOf]

/-- Exchanging the last two coordinates stays in the triangle. -/
theorem bif_swap_mem {b : Bool} {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    (bif b then x else x ∘ Equiv.swap 1 2) ∈ stdSimplex ℝ (Fin 3) := by
  cases b
  · exact ⟨fun i => hx.1 _, (Equiv.sum_comp (Equiv.swap 1 2) x).trans hx.2⟩
  · exact hx

/-- The coordinates in the order of the ends are in the triangle. -/
theorem sourceFirst_mem (e : Edge w) {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    sourceFirst w e x ∈ stdSimplex ℝ (Fin 3) := by
  unfold sourceFirst
  cases reversed w e
  · exact hx
  · exact ⟨fun i => hx.1 _, (Equiv.sum_comp (Equiv.swap 1 2) x).trans hx.2⟩

/-- The order of the ends taken twice is the given order. -/
theorem sourceFirst_sourceFirst (e : Edge w) (x : Fin 3 → ℝ) :
    sourceFirst w e (sourceFirst w e x) = x := by
  unfold sourceFirst
  cases reversed w e <;> funext i <;> simp

/-- The weight of the pole is kept. -/
theorem sourceFirst_zero (e : Edge w) (x : Fin 3 → ℝ) : sourceFirst w e x 0 = x 0 := by
  unfold sourceFirst
  cases reversed w e <;> simp [Equiv.swap_apply_of_ne_of_ne]

/-- The places of a triangle in its half wall. -/
theorem wallCoord_mem (t : Tet w) (z : Bool) {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    (wallCoord w t z x).1 ∈ Icc (0 : ℝ) 1 ∧ (wallCoord w t z x).2 ∈ Icc (0 : ℝ) 1 := by
  rcases t with k | l
  · obtain ⟨hE, hE1⟩ := otherHeight_mem (w := w) k.1
    obtain ⟨hA, hD0, hD1⟩ := cornerWall_mem hE hE1 (bif_swap_mem (b := z) hx)
    have := (margin_mem true hA.1 hA.2).2
    refine ⟨?_, hA⟩
    simp only [wallCoord, inward]
    split_ifs <;> constructor <;> linarith
  · obtain ⟨hA, hD0, hD1⟩ := middleWall_mem (k₀ := hasCorner w z (source w l.1))
      (k₁ := hasCorner w z (target w l.1)) (sourceFirst_mem l.1 hx)
    have h0 := (margin_mem (hasCorner w z (source w l.1)) hA.1 hA.2).1
    have h1 := (margin_mem (hasCorner w z (target w l.1)) hA.1 hA.2).1
    exact ⟨⟨h0.trans hD0, hD1.trans (by linarith)⟩, hA⟩

/-- The weight of the pole is at most the height in the half wall. -/
theorem le_wallCoord (t : Tet w) (z : Bool) {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    x 0 ≤ (wallCoord w t z x).2 := by
  rcases t with k | l
  · have hE := (otherHeight_mem (w := w) k.1).1
    have h2 := (stdSimplex_three (bif_swap_mem (b := z) hx)).2.2.1
    cases z <;>
      simp [wallCoord, cornerWall, Equiv.swap_apply_of_ne_of_ne] at h2 ⊢ <;> positivity
  · simp [wallCoord, middleWall, sourceFirst_zero]

/-- Only the pole is at the top of its half wall. -/
theorem eq_pole_of_wallCoord (t : Tet w) (z : Bool) {x : Fin 3 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 3)) (h : (wallCoord w t z x).2 = 1) : x = ![1, 0, 0] := by
  obtain ⟨a, p, q, hs⟩ := stdSimplex_three hx
  have h0 : x 0 = 1 := by
    rcases t with k | l
    · obtain ⟨hE, hE1⟩ := otherHeight_mem (w := w) k.1
      cases z <;> simp [wallCoord, cornerWall, Equiv.swap_apply_of_ne_of_ne] at h <;> nlinarith
    · simpa [wallCoord, middleWall, sourceFirst_zero] using h
  funext i
  fin_cases i <;> simp <;> linarith

/-- A place of a half wall is read off below the pole. -/
theorem halfWall_place (l : Edge w × Bool) (z : Bool) {q : ℝ × ℝ} (h0 : 0 ≤ q.2) (h1 : q.2 < 1) :
    |(halfWall w l z q).1| < 1 ∧
      (1 - |(halfWall w l z q).1|)⁻¹ • (halfWall w l z q).2 = lanePlace w l q.1 := by
  have hη := abs_edgeElevation_lt_one (w := w) l.1 (edgeTime w l.1 q.1)
  have h : |(halfWall w l z q).1| < 1 := by
    obtain ⟨e1, e2⟩ := abs_lt.1 hη
    simp only [halfWall, wallPoint, wallHeight, abs_lt]
    cases z <;> simp [poleValue] <;> constructor <;> nlinarith
  refine ⟨h, ?_⟩
  simp only [halfWall, wallPoint] at h ⊢
  rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

/-- The height and place of a point of a half wall fix it. -/
theorem halfWall_fst (l : Edge w × Bool) (z : Bool) (q : ℝ × ℝ) :
    (halfWall w l z q).1 =
      wallHeight (poleValue z) (edgeElevation w l.1 (edgeTime w l.1 q.1)) q.2 := rfl

/-- At the top of a half wall is the pole. -/
theorem halfWall_top (l : Edge w × Bool) (z : Bool) {q : ℝ × ℝ} (h : q.2 = 1) :
    halfWall w l z q = (poleValue z, 0) := by
  simp [halfWall, wallPoint, wallHeight, h, abs_poleValue]

/-- The inner coordinates fix the point off the pole. -/
theorem wallCoord_injOn (t : Tet w) (z : Bool) {x y : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3))
    (hy : y ∈ stdSimplex ℝ (Fin 3)) (h1 : (wallCoord w t z x).2 < 1)
    (h : wallCoord w t z x = wallCoord w t z y) : x = y := by
  rcases t with k | l
  · obtain ⟨hE, hE1⟩ := otherHeight_mem (w := w) k.1
    simp only [wallCoord, Prod.mk.injEq, inward] at h
    have hq : cornerWall (otherHeight w k.1) (bif z then x else x ∘ Equiv.swap 1 2) =
        cornerWall (otherHeight w k.1) (bif z then y else y ∘ Equiv.swap 1 2) := by
      refine Prod.ext ?_ h.2
      have := h.1
      split_ifs at this <;> linarith
    have e := cornerWall_injOn hE hE1 (bif_swap_mem hx) (bif_swap_mem hy) hq
    cases z
    · funext i
      simpa using congrFun e (Equiv.swap 1 2 i)
    · exact e
  · have h2 : sourceFirst w l.1 x 0 < 1 := h1
    have h2' : sourceFirst w l.1 y 0 < 1 := by
      have := congrArg Prod.snd h
      simp only [wallCoord, middleWall] at this
      linarith
    have e := middleWall_injOn ⟨sourceFirst_mem l.1 hx, h2⟩ ⟨sourceFirst_mem l.1 hy, h2'⟩ h
    rw [← sourceFirst_sourceFirst l.1 x, e, sourceFirst_sourceFirst]

variable (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)

include hgen in
/-- A triangle is in the face of its half wall. -/
theorem tetFace_wallLane (t : Tet w) (z : Bool) :
    tetFace w (.inr (wallLane w t z)) = tetFace w t := by
  rcases t with k | l
  · exact tetFace_cornerLane hgen k _
  · rfl

include hgen in
/-- At its end a triangle of a corner is over the crossing. -/
theorem tetTriangle_corner (k : Fin w.length × Bool × Bool) (z : Bool) {x : Fin 3 → ℝ}
    (h : (cornerWall (otherHeight w k.1) (bif z then x else x ∘ Equiv.swap 1 2)).1 = 0) :
    tetTriangle w (.inl k) z x =
      (cornerHeight w k.1 z (wallCoord w (.inl k) z x).2,
        (1 - |cornerHeight w k.1 z (wallCoord w (.inl k) z x).2|) • cornerPlace w k) := by
  have he := edgeElevation_endParam (w := w) (cornerEnd w k !z)
  rw [isOver_cornerEnd, cornerEnd_fst] at he
  have hi : inward w (cornerEnd w k !z) 0 = endParam w (cornerEnd w k !z) := by
    simp [inward, endParam]
  have hl : edgeElevation w (cornerLane w k !z).1 (edgeTime w (cornerLane w k !z).1
      (endParam w (cornerEnd w k !z))) = poleValue (!z) * crossingHeight w k.1 := he
  simp only [tetTriangle_eq, wallLane, halfWall, wallPoint, wallCoord, cornerHeight, h, hi, hl,
    lanePlace_cornerLane hgen]

variable {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)

include hgen in
/-- With no weight at the pole a point is in both half walls of a tetrahedron. -/
theorem switch_pole (t : Tet w) (z z' : Bool) {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3))
    (h0 : x 0 = 0) : tetTriangle w t z x = tetTriangle w t z' x ∧
      pointAt w t (coneVec μ z x) = pointAt w t (coneVec μ z' x) := by
  refine ⟨?_, by rw [coneVec_bool μ z z' h0]⟩
  have := tetTriangle_agree hgen t hx h0
  cases z <;> cases z' <;> simp [this]

include hgen hμ0 hμ1 in
/-- Across a face of the two poles a point keeps its ray, place and face. -/
theorem ray_atPoles (h : End w) (i z : Bool) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hs : a + r = 1) (y y' : Fin 3 → ℝ)
    (hy : y = ![a, bif isOver w h then 0 else r, bif isOver w h then r else 0])
    (hy' : y' = ![a, bif h.2.1 == reversed w (edgeAt w h) then 0 else r,
      bif h.2.1 == reversed w (edgeAt w h) then r else 0]) :
    (y ∈ stdSimplex ℝ (Fin 3) ∧ y' ∈ stdSimplex ℝ (Fin 3)) ∧
      tetFace w (.inl (cornerOf w h (i == h.2.2))) = tetFace w (.inr (edgeAt w h, i)) ∧
      tetTriangle w (.inl (cornerOf w h (i == h.2.2))) z y =
        tetTriangle w (.inr (edgeAt w h, i)) z y' ∧
      pointAt w (.inl (cornerOf w h (i == h.2.2))) (coneVec μ z y) =
        pointAt w (.inr (edgeAt w h, i)) (coneVec μ z y') := by
  subst hy hy'
  refine ⟨⟨⟨fun j => ?_, ?_⟩, fun j => ?_, ?_⟩, tetFace_atPoles hgen h i,
    tetTriangle_atPoles hgen h i z ha hr hs, pointAt_atPoles h i z hμ0 hμ1 ha hr hs⟩
  · fin_cases j <;> cases isOver w h <;> simp [ha, hr]
  · cases isOver w h <;> simp [Fin.sum_univ_three, hs]
  · fin_cases j <;> cases (h.2.1 == reversed w (edgeAt w h)) <;> simp [ha, hr]
  · cases (h.2.1 == reversed w (edgeAt w h)) <;> simp [Fin.sum_univ_three, hs]

include hgen hμ0 hμ1 in
/-- A point over a crossing is in a corner there. -/
theorem exists_corner (t : Tet w) (z : Bool) {y : Fin 3 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 3))
    (hA : (wallCoord w t z y).2 < 1)
    (hs : ¬((wallCoord w t z y).1 ∈ Ioo (0 : ℝ) 1)) :
    ∃ k x, x ∈ stdSimplex ℝ (Fin 3) ∧
      (cornerWall (otherHeight w k.1) (bif z then x else x ∘ Equiv.swap 1 2)).1 = 0 ∧
      tetFace w (.inl k) = tetFace w t ∧ tetTriangle w (.inl k) z x = tetTriangle w t z y ∧
      pointAt w (.inl k) (coneVec μ z x) = pointAt w t (coneVec μ z y) := by
  obtain ⟨⟨hs0, hs1⟩, -⟩ := wallCoord_mem t z hy
  have hs' : (wallCoord w t z y).1 = 0 ∨ (wallCoord w t z y).1 = 1 := by
    by_contra hne
    simp only [not_or] at hne
    exact hs ⟨lt_of_le_of_ne hs0 (Ne.symm hne.1), lt_of_le_of_ne hs1 hne.2⟩
  rcases t with k | ⟨e, i⟩
  · refine ⟨k, y, hy, ?_, rfl, rfl, rfl⟩
    obtain ⟨hE, hE1⟩ := otherHeight_mem (w := w) k.1
    obtain ⟨hA', hD0, hD1⟩ := cornerWall_mem hE hE1 (bif_swap_mem (b := z) hy)
    have := (margin_mem true hA'.1 hA'.2).2
    simp only [wallCoord, inward] at hs'
    split_ifs at hs' <;> rcases hs' with h | h <;> linarith
  · set x := sourceFirst w e y with hxdef
    have hyx : y = sourceFirst w e x := (sourceFirst_sourceFirst e y).symm
    obtain ⟨a, p, q, hsum⟩ := stdSimplex_three (sourceFirst_mem e hy)
    change x 0 < 1 at hA
    obtain ⟨m0, m0'⟩ := margin_mem (hasCorner w z (source w e)) a hA.le
    obtain ⟨m1, m1'⟩ := margin_mem (hasCorner w z (target w e)) a hA.le
    have hσ0 : 0 ≤ x 2 / (1 - x 0) := div_nonneg q (by linarith)
    have hσ1 : x 2 / (1 - x 0) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    obtain ⟨h, he, hfar, hmar⟩ : ∃ h, edgeAt w h = e ∧ x (bif h.2.1 then 2 else 1) = 0 ∧
        margin (hasCorner w z h) (x 0) = 0 := by
      rcases hs' with h | h <;> simp only [wallCoord, middleWall, ← hxdef] at h
      · refine ⟨source w e, edgeAt_source w e, ?_, by nlinarith⟩
        have h2 : x 2 / (1 - x 0) = 0 := by nlinarith
        simpa [source, sub_ne_zero.2 hA.ne'] using h2
      · refine ⟨target w e, edgeAt_target w e, ?_, by nlinarith⟩
        have h2 : x 2 / (1 - x 0) = 1 := by nlinarith
        rw [div_eq_one_iff_eq (by linarith)] at h2
        simp [target_snd_fst]
        linarith
    subst he
    set r := 1 - x 0 with hr
    have hy2 : y = ![x 0, bif h.2.1 == reversed w (edgeAt w h) then 0 else r,
        bif h.2.1 == reversed w (edgeAt w h) then r else 0] := by
      rw [hyx]
      unfold sourceFirst
      cases hl : h.2.1 <;> cases reversed w (edgeAt w h) <;> rw [hl] at hfar <;>
        simp at hfar <;> funext j <;> fin_cases j <;>
        simp [hfar, hr, Equiv.swap_apply_of_ne_of_ne] <;> linarith
    obtain ⟨⟨hm, -⟩, hF, hT, hP⟩ := ray_atPoles hgen hμ0 hμ1 h i z a (sub_nonneg.2 hA.le)
      (by ring) _ y rfl hy2
    refine ⟨_, _, hm, ?_, hF, hT, hP⟩
    simp only [hasCorner] at hmar
    cases ho : isOver w h <;> cases z <;>
      simp [ho, margin, sub_ne_zero.2 hA.ne', cornerWall, Equiv.swap_apply_of_ne_of_ne]
        at hmar ⊢ <;> exact hmar

include hgen hμ0 hμ1 in
/-- On the margin a point of a corner is in the triangle of the edge. -/
theorem exists_middle (k : Fin w.length × Bool × Bool) (z : Bool) {y : Fin 3 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 3)) (h : (bif z then y else y ∘ Equiv.swap 1 2) 2 = 0) :
    ∃ x, x ∈ stdSimplex ℝ (Fin 3) ∧
      tetTriangle w (.inr (cornerLane w k !z)) z x = tetTriangle w (.inl k) z y ∧
      pointAt w (.inr (cornerLane w k !z)) (coneVec μ z x) =
        pointAt w (.inl k) (coneVec μ z y) := by
  obtain ⟨a, p, q, hsum⟩ := stdSimplex_three hy
  set g := cornerEnd w k !z
  set r : ℝ := bif z then y 1 else y 2 with hr
  have hy2 : y = ![y 0, bif isOver w g then 0 else r, bif isOver w g then r else 0] := by
    funext j
    cases z <;> simp at h <;> fin_cases j <;>
      simp [g, hr, isOver_cornerEnd, h]
  obtain ⟨⟨-, hm⟩, -, hT, hP⟩ := ray_atPoles hgen hμ0 hμ1 g (cornerSide w k g) z (a := y 0) (r := r)
    a (by cases z <;> simp [hr, p, q])
    (by cases z <;> simp at h <;> simp [hr] <;> linarith)
    y _ hy2 rfl
  rw [cornerOf_cornerSide] at hT hP
  exact ⟨_, hm, hT.symm, hP.symm⟩

include hgen in
/-- Below the pole one place in a face means one place in the walls, away from the crossings. -/
theorem wallCoord_eq_of_eq {t t' : Tet w} {z z' : Bool} {y y' : Fin 3 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 3)) (hy' : y' ∈ stdSimplex ℝ (Fin 3))
    (hF : tetFace w t = tetFace w t') (hA : (wallCoord w t z y).2 < 1)
    (hA' : (wallCoord w t' z' y').2 < 1)
    (h : tetTriangle w t z y = tetTriangle w t' z' y') :
    ((wallCoord w t z y).1 ∈ Ioo (0 : ℝ) 1 →
      wallLane w t z = wallLane w t' z' ∧ (wallCoord w t z y).1 = (wallCoord w t' z' y').1) ∧
    ((wallCoord w t' z' y').1 ∈ Ioo (0 : ℝ) 1 →
      wallLane w t z = wallLane w t' z' ∧ (wallCoord w t z y).1 = (wallCoord w t' z' y').1) := by
  obtain ⟨hs, hA0, -⟩ := wallCoord_mem t z hy
  obtain ⟨hs', hA0', -⟩ := wallCoord_mem t' z' hy'
  rw [tetTriangle_eq, tetTriangle_eq] at h
  have hv := (halfWall_place (wallLane w t z) z hA0 hA).2
  rw [h, (halfWall_place (wallLane w t' z') z' hA0' hA').2] at hv
  have hFl : tetFace w (.inr (wallLane w t z)) = tetFace w (.inr (wallLane w t' z')) := by
    rw [tetFace_wallLane hgen, tetFace_wallLane hgen, hF]
  refine ⟨fun hi => lanePlace_inj hgen hi.1 hi.2 hs'.1 hs'.2 hFl hv.symm, fun hi => ?_⟩
  obtain ⟨e1, e2⟩ := lanePlace_inj hgen hi.1 hi.2 hs.1 hs.2 hFl.symm hv
  exact ⟨e1.symm, e2.symm⟩

/-- One side has at most one corner at each end with a given end over or under. -/
theorem cornerLane_inj {k k' : Fin w.length × Bool × Bool} {o : Bool}
    (h : cornerLane w k o = cornerLane w k' o)
    (hl : (cornerEnd w k o).2.1 = (cornerEnd w k' o).2.1) : k = k' := by
  simp only [cornerLane, Prod.mk.injEq] at h
  have he := end_edgeAt w (cornerEnd w k o)
  rw [h.1, hl, end_edgeAt w (cornerEnd w k' o)] at he
  rw [← cornerOf_cornerSide k o, ← cornerOf_cornerSide k' o, h.2, he]

include hgen hμ0 hμ1 in
/-- One place toward one pole is one ray. -/
theorem ray_eq_of_same {t t' : Tet w} {z : Bool} {y y' : Fin 3 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 3)) (hy' : y' ∈ stdSimplex ℝ (Fin 3))
    (hF : tetFace w t = tetFace w t') (hA : (wallCoord w t z y).2 < 1)
    (hA' : (wallCoord w t' z y').2 < 1)
    (h : tetTriangle w t z y = tetTriangle w t' z y') :
    pointAt w t (coneVec μ z y) = pointAt w t' (coneVec μ z y') := by
  -- equal half walls and places along the edge give equal heights
  have hsnd : ∀ {t t' : Tet w} {y y' : Fin 3 → ℝ}, wallLane w t z = wallLane w t' z →
      (wallCoord w t z y).1 = (wallCoord w t' z y').1 →
      tetTriangle w t z y = tetTriangle w t' z y' → wallCoord w t z y = wallCoord w t' z y' := by
    intro t t' y y' hl hs h
    refine Prod.ext hs ?_
    have := congrArg Prod.fst h
    rw [tetTriangle_eq, tetTriangle_eq, halfWall_fst, halfWall_fst, hl, hs] at this
    exact wallHeight_injective (abs_poleValue z) (abs_edgeElevation_lt_one _ _) this
  by_cases hi : (wallCoord w t z y).1 ∈ Ioo (0 : ℝ) 1
  · obtain ⟨hl, hs⟩ := (wallCoord_eq_of_eq hgen hy hy' hF hA hA' h).1 hi
    have hq := hsnd hl hs h
    -- a corner and the middle of one side meet on the margin
    have mixed : ∀ {k : Fin w.length × Bool × Bool} {l : Edge w × Bool} {x x' : Fin 3 → ℝ},
        x ∈ stdSimplex ℝ (Fin 3) → x' ∈ stdSimplex ℝ (Fin 3) → cornerLane w k (!z) = l →
        (wallCoord w (.inr l) z x').2 < 1 → (wallCoord w (.inr l) z x').1 ∈ Ioo (0 : ℝ) 1 →
        wallCoord w (.inl k) z x = wallCoord w (.inr l) z x' →
        tetTriangle w (.inl k) z x = tetTriangle w (.inr l) z x' →
        pointAt w (.inl k) (coneVec μ z x) = pointAt w (.inr l) (coneVec μ z x') := by
      intro k l x x' hx hx' hkl hA2 hin hc hT
      subst hkl
      obtain ⟨hE, hE1⟩ := otherHeight_mem (w := w) k.1
      obtain ⟨hA3, hD0, hD1⟩ := cornerWall_mem hE hE1 (bif_swap_mem (b := z) hx)
      obtain ⟨-, hM0, hM1⟩ := middleWall_mem
        (k₀ := hasCorner w z (source w (cornerLane w k !z).1))
        (k₁ := hasCorner w z (target w (cornerLane w k !z).1))
        (sourceFirst_mem (cornerLane w k !z).1 hx')
      simp only [wallCoord, Prod.ext_iff] at hc
      have hg : hasCorner w z (cornerEnd w k !z) = true := by
        simp [hasCorner, isOver_cornerEnd]
      have he := end_edgeAt w (cornerEnd w k !z)
      have hsnd' : sourceFirst w (cornerLane w k !z).1 x' 0 =
          (cornerWall (otherHeight w k.1) (bif z then x else x ∘ Equiv.swap 1 2)).2 := hc.2.symm
      rw [hsnd', ← hc.1] at hM0 hM1
      have hmar : (cornerWall (otherHeight w k.1) (bif z then x else x ∘ Equiv.swap 1 2)).1 =
          margin true (cornerWall (otherHeight w k.1) (bif z then x else x ∘ Equiv.swap 1 2)).2 := by
        refine le_antisymm hD1 ?_
        simp only [cornerLane] at hM0 hM1
        cases hb : (cornerEnd w k !z).2.1 <;> simp only [hb, cond_true, cond_false] at he
        · rw [he, hg] at hM1
          simp only [inward, hb, Bool.false_eq_true, if_false] at hM1
          linarith
        · rw [he, hg] at hM0
          simpa only [inward, hb, if_true] using hM0
      obtain ⟨x'', hx'', hT', hP⟩ := exists_middle hgen hμ0 hμ1 k z hx
        ((cornerWall_fst_eq_margin_iff hE hE1 (bif_swap_mem hx)).1 hmar)
      have hl' : (wallCoord w (.inr (cornerLane w k !z)) z x'').2 < 1 := by
        by_contra hge
        have h2 := tetTriangle_eq (.inr (cornerLane w k !z)) z x''
        rw [halfWall_top _ _ (le_antisymm (wallCoord_mem _ z hx'').2.2 (not_lt.1 hge)),
          hT'.trans hT, tetTriangle_eq] at h2
        have h3 := (halfWall_place (wallLane w (.inr (cornerLane w k !z)) z) z
          (wallCoord_mem _ z hx').2.1 hA2).1
        rw [h2] at h3
        simp [abs_poleValue] at h3
      have hfst : (wallCoord w (.inr (cornerLane w k !z)) z x'').1 =
          (wallCoord w (.inr (cornerLane w k !z)) z x').1 :=
        ((wallCoord_eq_of_eq hgen hx'' hx' rfl hl' hA2 (hT'.trans hT)).2 hin).2
      rw [← hP, wallCoord_injOn _ z hx'' hx' hl' (hsnd rfl hfst (hT'.trans hT))]
    rcases t with k | l <;> rcases t' with k' | l'
    · have hkk : k = k' := by
        refine cornerLane_inj hl ?_
        have hs' := hs
        simp only [wallCoord, inward] at hs'
        obtain ⟨hE, hE1⟩ := otherHeight_mem (w := w) k.1
        obtain ⟨hE', hE1'⟩ := otherHeight_mem (w := w) k'.1
        obtain ⟨hB, hD0, hD1⟩ := cornerWall_mem hE hE1 (bif_swap_mem (b := z) hy)
        obtain ⟨hB', hD0', hD1'⟩ := cornerWall_mem hE' hE1' (bif_swap_mem (b := z) hy')
        have := (margin_mem true hB.1 hB.2).2
        have := (margin_mem true hB'.1 hB'.2).2
        cases hb : (cornerEnd w k !z).2.1 <;> cases hb' : (cornerEnd w k' !z).2.1 <;>
          simp [hb, hb'] at hs' ⊢ <;> linarith
      subst hkk
      rw [wallCoord_injOn _ z hy hy' hA hq]
    · exact mixed hy hy' hl hA' (hs ▸ hi) hq h
    · exact (mixed hy' hy hl.symm hA hi hq.symm h.symm).symm
    · change l = l' at hl
      subst hl
      rw [wallCoord_injOn _ z hy hy' hA hq]
  · have hi' : ¬((wallCoord w t' z y').1 ∈ Ioo (0 : ℝ) 1) := fun hi' =>
      hi ((((wallCoord_eq_of_eq hgen hy hy' hF hA hA' h).2 hi').2).symm ▸ hi')
    obtain ⟨k, x, hx, hD, hkF, hkT, hkP⟩ := exists_corner hgen hμ0 hμ1 t z hy hA hi
    obtain ⟨k', x', hx', hD', hkF', hkT', hkP'⟩ := exists_corner hgen hμ0 hμ1 t' z hy' hA' hi'
    have e := hkT.trans (h.trans hkT'.symm)
    have h1 : |(tetTriangle w (.inl k) z x).1| < 1 := by
      rw [hkT, tetTriangle_eq]
      exact (halfWall_place _ z (wallCoord_mem t z hy).2.1 hA).1
    rw [tetTriangle_corner hgen k z hD, tetTriangle_corner hgen k' z hD', Prod.mk.injEq] at e
    rw [tetTriangle_corner hgen k z hD] at h1
    obtain ⟨eh, ep⟩ := e
    rw [← eh] at ep
    have hkk : k = k' := cornerPlace_inj hgen (by rw [hkF, hkF', hF])
      (smul_right_injective ℂ (sub_ne_zero.2 h1.ne') ep)
    subst hkk
    have hc : wallCoord w (.inl k) z x = wallCoord w (.inl k) z x' :=
      Prod.ext (by simp only [wallCoord, hD, hD'])
        (wallHeight_injective (abs_poleValue z) (by
          obtain ⟨c0, c1⟩ := crossingHeight_mem (w := w) k.1
          rw [abs_mul, abs_poleValue, one_mul, abs_of_pos c0]
          exact c1) eh)
    have hlt : (wallCoord w (.inl k) z x).2 < 1 := by
      refine lt_of_le_of_ne (wallCoord_mem _ z hx).2.2 fun e1 => ?_
      simp [cornerHeight, wallHeight, e1, abs_poleValue] at h1
    rw [← hkP, ← hkP', wallCoord_injOn _ z hx hx' hlt hc]

include hgen hμ0 hμ1 in
/-- **One place in the column of a face is one ray.** -/
theorem ray_eq {t t' : Tet w} {z z' : Bool} {y y' : Fin 3 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 3)) (hy' : y' ∈ stdSimplex ℝ (Fin 3))
    (hF : tetFace w t = tetFace w t') (hA : (wallCoord w t z y).2 < 1)
    (hA' : (wallCoord w t' z' y').2 < 1)
    (h : tetTriangle w t z y = tetTriangle w t' z' y') :
    pointAt w t (coneVec μ z y) = pointAt w t' (coneVec μ z' y') := by
  rcases eq_or_ne z z' with rfl | hz
  · exact ray_eq_of_same hgen hμ0 hμ1 hy hy' hF hA hA' h
  obtain rfl : z' = !z := by cases z <;> cases z' <;> simp at hz ⊢
  -- a second representation without weight at the pole changes sides
  have hswitch : ∀ {t' : Tet w} {x : Fin 3 → ℝ}, x ∈ stdSimplex ℝ (Fin 3) → x 0 = 0 →
      tetFace w t = tetFace w t' → tetTriangle w t z y = tetTriangle w t' (!z) x →
      pointAt w t (coneVec μ z y) = pointAt w t' (coneVec μ (!z) x) := by
    intro t' x hx h0 hF h
    obtain ⟨hT, hP⟩ := switch_pole hgen (μ := μ) t' (!z) z hx h0
    refine (ray_eq_of_same hgen hμ0 hμ1 hy hx hF hA ?_ (h.trans hT)).trans hP.symm
    refine lt_of_le_of_ne (wallCoord_mem _ z hx).2.2 fun e => ?_
    simp [eq_pole_of_wallCoord _ _ hx e] at h0
  obtain ⟨⟨hA0, -⟩, ⟨hA0', -⟩⟩ := And.intro (wallCoord_mem t z hy).2 (wallCoord_mem t' (!z) hy').2
  by_cases hi : (wallCoord w t z y).1 ∈ Ioo (0 : ℝ) 1
  · obtain ⟨hl, hs⟩ := (wallCoord_eq_of_eq hgen hy hy' hF hA hA' h).1 hi
    refine hswitch hy' (le_antisymm ?_ (hy'.1 0)) hF h
    refine (le_wallCoord t' (!z) hy').trans ?_
    have e := congrArg Prod.fst h
    rw [tetTriangle_eq, tetTriangle_eq, halfWall_fst, halfWall_fst, ← hl, ← hs] at e
    obtain ⟨e1, e2⟩ := abs_lt.1 (abs_edgeElevation_lt_one (w := w) (wallLane w t z).1
      (edgeTime w (wallLane w t z).1 (wallCoord w t z y).1))
    cases z <;> simp [wallHeight, poleValue] at e ⊢ <;> nlinarith
  · have hi' : ¬((wallCoord w t' (!z) y').1 ∈ Ioo (0 : ℝ) 1) := fun hi' =>
      hi ((((wallCoord_eq_of_eq hgen hy hy' hF hA hA' h).2 hi').2).symm ▸ hi')
    obtain ⟨k, x, hx, hD, hkF, hkT, -⟩ := exists_corner hgen hμ0 hμ1 t z hy hA hi
    obtain ⟨k', x', hx', hD', hkF', hkT', hkP'⟩ :=
      exists_corner hgen hμ0 hμ1 t' (!z) hy' hA' hi'
    rw [← hkP']
    refine hswitch hx' ?_ (hF.trans hkF'.symm) (h.trans hkT'.symm)
    have e := hkT.trans (h.trans hkT'.symm)
    have h1 : |(tetTriangle w (.inl k) z x).1| < 1 := by
      rw [hkT, tetTriangle_eq]
      exact (halfWall_place _ z hA0 hA).1
    rw [tetTriangle_corner hgen k z hD, tetTriangle_corner hgen k' (!z) hD', Prod.mk.injEq] at e
    rw [tetTriangle_corner hgen k z hD] at h1
    obtain ⟨eh, ep⟩ := e
    rw [← eh] at ep
    have hkk : k = k' := cornerPlace_inj hgen (by rw [hkF, hkF', hF])
      (smul_right_injective ℂ (sub_ne_zero.2 h1.ne') ep)
    subst hkk
    obtain ⟨hc0, -⟩ := crossingHeight_mem (w := w) k.1
    obtain ⟨hE, hE1⟩ := otherHeight_mem (w := w) k.1
    have hEe : otherHeight w k.1 * (1 + crossingHeight w k.1) = 2 * crossingHeight w k.1 := by
      unfold otherHeight; field_simp
    -- the two heights add up to the height of the other point
    have hsum : (wallCoord w (.inl k) z x).2 + (wallCoord w (.inl k) (!z) x').2 =
        otherHeight w k.1 := by
      simp only [cornerHeight, wallHeight, Bool.not_not] at eh
      refine mul_right_cancel₀ (show (1 : ℝ) + crossingHeight w k.1 ≠ 0 by linarith) ?_
      cases z <;> simp [poleValue] at eh <;> simp only [Bool.not_false, Bool.not_true] <;>
        nlinarith [hEe]
    have hle : (wallCoord w (.inl k) (!z) x').2 ≤ otherHeight w k.1 := by
      linarith [(wallCoord_mem (.inl k) z hx).2.1]
    have hsum' := stdSimplex_three (bif_swap_mem (b := !z) hx')
    rcases cornerWall_fst_eq_zero_iff.1 hD' with h0 | h0
    · cases z <;> simpa [Equiv.swap_apply_of_ne_of_ne] using h0
    · simp only [wallCoord, cornerWall] at hle
      refine le_antisymm ?_ (hx'.1 0)
      obtain ⟨a, p, q, hs⟩ := hsum'
      rw [h0] at hs
      have : (bif !z then x' else x' ∘ Equiv.swap 1 2) 0 = x' 0 := by
        cases z <;> simp [Equiv.swap_apply_of_ne_of_ne]
      nlinarith

/-- **The other side of an edge** shows the same place on the boundary of its face. -/
theorem exists_other_side (t : Tet w) (z : Bool) {y : Fin 3 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 3)) :
    ∃ t', wallLane w t' z = ((wallLane w t z).1, !(wallLane w t z).2) ∧
      wallCoord w t' z y = wallCoord w t z y ∧
      pointAt w t (coneVec 1 z y) = pointAt w t' (coneVec 1 z y) := by
  have hm := coneVec_mem zero_le_one le_rfl z hy
  rcases t with k | ⟨e, i⟩
  · set g := cornerEnd w k !z with hg
    have hg1 : g.1 = k.1 := cornerEnd_fst w k _
    have ho : isOver w g = !z := isOver_cornerEnd w k _
    have hk : cornerOf w g k.2.1 = k := cornerOf_cornerEnd w k _
    refine ⟨.inl (cornerOf w g !k.2.1), ?_, ?_, ?_⟩
    · have e : cornerEnd w (cornerOf w g !k.2.1) (!z) = g := by
        rw [← ho]; exact cornerEnd_self w g _
      simp only [wallLane, cornerLane, e, ← hg]
      refine Prod.ext rfl ?_
      cases hb : k.2.1 <;> simp [cornerSide, cornerOf, hb]
    · have e : cornerEnd w (cornerOf w g !k.2.1) (!z) = g := by
        rw [← ho]; exact cornerEnd_self w g _
      simp only [wallCoord, e, ← hg]
      simp [cornerOf, hg1]
    · have hperm : perm w (.atCrossing g) = 1 := by simp [perm, side, toSide]; rfl
      have h0 : coneVec 1 z y (side w (.atCrossing g, false)).2 = 0 := by
        cases z <;> simp [side, toSide, ho, coneVec]
      have hstep := pointAt_step (.atCrossing g) hm h0 (y := coneVec 1 z y) (by rw [hperm]; rfl)
      conv_lhs => rw [← hk]
      cases k.2.1
      · exact hstep
      · exact hstep.symm
  · refine ⟨.inr (e, !i), rfl, rfl, ?_⟩
    have hperm : perm w (.atEdge e z) = 1 := by simp [perm, side, toSide]; rfl
    have h0 : coneVec 1 z y (side w (.atEdge e z, false)).2 = 0 := by
      cases z <;> simp [side, toSide, coneVec]
    have hstep := pointAt_step (.atEdge e z) hm h0 (y := coneVec 1 z y) (by rw [hperm]; rfl)
    cases i
    · exact hstep
    · exact hstep.symm

include hgen in
/-- **The corners of a crossing share the segments over it.** -/
theorem ray_crossing {k k' : Fin w.length × Bool × Bool} (hk : k.1 = k'.1) (z : Bool)
    {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3))
    (h : (cornerWall (otherHeight w k.1) (bif z then x else x ∘ Equiv.swap 1 2)).1 = 0) :
    pointAt w (.inl k) (coneVec 1 z x) = pointAt w (.inl k') (coneVec 1 z x) := by
  classical
  set v := coneVec 1 z x with hv
  have hc : code w (.inl k') = code w (.inl k) := by simp [code, hk]
  obtain ⟨p, hl, hsupp⟩ : ∃ p, (∀ k : Fin w.length × Bool × Bool,
      pairLabel w (.inl k) p = if p.1 = 0 then .crossing k.1 else .poleCrossing z k.1) ∧
      ∀ a, a ∉ (pairEdge p).1 → v a = 0 := by
    rcases cornerWall_fst_eq_zero_iff.1 h with h0 | h0
    · refine ⟨(0, false), fun k => by simp [pairLabel, spanLabel], fun a ha => ?_⟩
      cases z <;> simp [Equiv.swap_apply_of_ne_of_ne] at h0 <;> fin_cases a <;>
        simp [pairEdge] at ha <;> simp [hv, coneVec, h0]
    · refine ⟨polePair z z, fun k => ?_, fun a ha => ?_⟩
      · rw [pairLabel_polePair, poleLabel]
        simp [endAt, isOver_cornerEnd, cornerEnd_fst, polePair]
      · cases z <;> simp at h0 <;> fin_cases a <;>
          simp [pairEdge, polePair] at ha <;> simp [hv, coneVec, h0]
  have hlab : edgeLabel w (.inl k) (pairEdge p) = edgeLabel w (.inl k') (pairEdge p) := by
    simp only [edgeLabel, show edgePair (pairEdge p) = p from edgePair.right_inv p, hl, hk]
  have hcoord : edgeCoord (code w (.inl k)) (pairEdge p)
      (Function.extend (code w (.inl k)) v 0) = v := by
    funext a
    unfold edgeCoord
    split_ifs with ha
    · rw [(strictMono_code w _).injective.extend_apply]
    · exact (hsupp a ha).symm
  rcases pointAt_eq_of_label hgen hlab (Function.extend (code w (.inl k)) v 0) with e | e
  · rwa [hc, hcoord] at e
  · exact absurd (hcoord.symm ▸ coneVec_mem zero_le_one le_rfl z hx) e

end QuantumHyperbolic.BraidComplex

end
