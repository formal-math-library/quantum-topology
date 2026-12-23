/-
The glued complex of a closed braid mapped to the 3-sphere.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Lanes
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.WallTriangle
import Canon.TuraevViro.GluedTetrahedra

/-!
# The map of the complex to the sphere

A tetrahedron goes into the column over its face as the cone over its two triangles that avoid one
pole, and these lie in the walls over the edges of the diagram.  The edges of the diagram go to
the closed braid.

## Main definitions

* `QuantumHyperbolic.BraidComplex.tetTriangle`: a triangle in the wall.
* `QuantumHyperbolic.BraidComplex.tetPoint`: a tetrahedron in the sphere.
* `QuantumHyperbolic.BraidComplex.sphereMap`: the map of the glued complex.

## Main results

* `QuantumHyperbolic.BraidComplex.tetPoint_glueStep`: glued points go to one point.
* `QuantumHyperbolic.BraidComplex.continuous_sphereMap`: the map is continuous.
-/

noncomputable section

open Real Set Metric TuraevViro

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The height of the two strands above and below a crossing. -/
def crossingHeight (c : Fin w.length) : ℝ := slotElevation w (gen w c) (c.val + 1 / 2)

/-- The height of the other point of a crossing in the half wall at an end. -/
def otherHeight (c : Fin w.length) : ℝ := 2 * crossingHeight w c / (1 + crossingHeight w c)

/-- The pole of a half wall: `1` for the upper. -/
def poleValue (z : Bool) : ℝ := if z then 1 else -1

/-- A point of a half wall over a side of an edge in the double cone of its face. -/
def halfWall (l : Edge w × Bool) (z : Bool) (q : ℝ × ℝ) : ℝ × ℂ :=
  wallPoint (poleValue z) (fun t => edgeElevation w l.1 (edgeTime w l.1 t)) (lanePlace w l) q

/-- Whether an end has a triangle of the pole and the points of its crossing in a half wall. -/
def hasCorner (z : Bool) (h : End w) : Bool := isOver w h != z

/-- The place along the edge at a distance from an end. -/
def inward (h : End w) (D : ℝ) : ℝ := if h.2.1 then D else 1 - D

/-- The coordinates at the start and the end in the order of the start and the end. -/
def sourceFirst (e : Edge w) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  bif reversed w e then x ∘ Equiv.swap 1 2 else x

/-- The triangle of a tetrahedron which avoids the pole other than `z`, in its column. -/
def tetTriangle : Tet w → Bool → (Fin 3 → ℝ) → ℝ × ℂ
  | .inr l, z => fun x => halfWall w l z (middleWall (hasCorner w z (source w l.1))
      (hasCorner w z (target w l.1)) (sourceFirst w l.1 x))
  | .inl k, z => fun x =>
      let q := cornerWall (otherHeight w k.1) (bif z then x else x ∘ Equiv.swap 1 2)
      halfWall w (cornerLane w k !z) z (inward w (cornerEnd w k !z) q.1, q.2)

/-- A point of a tetrahedron in the sphere. -/
def tetPoint (t : Tet w) (x : Fin 4 → ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  columnPoint (chart w (tetFace w t)) (chart_apply_two _)
    (coneMap (tetTriangle w t true) (tetTriangle w t false) x)

variable {w}

/-- A point half way through a crossing is half a unit off the picture. -/
theorem slotElevation_crossing (c : Fin w.length) (j : ℤ) :
    slotElevation w (gen w c + 1) (c.val + 1 / 2 + j * w.length) = crossingHeight w c ∧
      slotElevation w (gen w c) (c.val + 1 / 2 + j * w.length) = crossingHeight w c ∧
      crossingHeight w c = elevation ((n : ℝ) - gen w c - 1 / 2) (1 / 2) := by
  have hb0 : (c.val : ℝ) ≤ c.val + 1 / 2 - ((0 : ℤ) : ℝ) * w.length := by simp
  have hb1 : (c.val : ℝ) + 1 / 2 - ((0 : ℤ) : ℝ) * w.length ≤ c.val + 1 := by simp; norm_num
  have hs : (c.val : ℝ) + 1 / 2 - ((0 : ℤ) : ℝ) * w.length - c.val = 1 / 2 := by simp
  have hg : halfGap (1 / 2) = 0 := by
    rw [halfGap, smoothTransition_half, mul_one_div, cos_pi_div_two, abs_zero, zero_div]
  have hsw : swing (1 / 2) = 1 / 2 := by
    rw [swing, smoothTransition_half, mul_one_div, sin_pi_div_two, abs_one]
  have key : ∀ m, slotElevation w m (c.val + 1 / 2) =
      elevation ((n : ℝ) - m + gapShift w c m (1 / 2)) (depthShift w c m (1 / 2)) := fun m => by
    rw [slotElevation, slotRadius_eq m c 0 hb0 hb1, slotDepth_eq m c 0 hb0 hb1, hs]
  have e0 : crossingHeight w c = elevation ((n : ℝ) - gen w c - 1 / 2) (1 / 2) := by
    rw [crossingHeight, key]
    simp only [gapShift, depthShift, hg, hsw]
    simp
    ring_nf
  refine ⟨?_, ?_, e0⟩ <;> rw [slotElevation_add_length, key, e0]
  · simp only [gapShift, depthShift, hg, hsw]
    simp
    ring_nf
  · simp only [gapShift, depthShift, hg, hsw]
    simp
    ring_nf

/-- The height of a crossing is between zero and one. -/
theorem crossingHeight_mem (c : Fin w.length) : crossingHeight w c ∈ Ioo (0 : ℝ) 1 := by
  rw [(slotElevation_crossing c 0).2.2]
  have : (gen w c : ℝ) + 2 ≤ n := by exact_mod_cast gen_succ_lt c
  refine ⟨by unfold elevation; positivity,
    (abs_lt.1 (abs_elevation_lt_one (show 0 < (n : ℝ) - gen w c - 1 / 2 by linarith) _)).2⟩

/-- The other point of a crossing is strictly inside the half wall. -/
theorem otherHeight_mem (c : Fin w.length) : otherHeight w c ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := crossingHeight_mem c
  unfold otherHeight
  exact ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩

/-- A pole is at height one. -/
theorem abs_poleValue (z : Bool) : |poleValue z| = 1 := by cases z <;> simp [poleValue]

/-- An edge at its ends is at the heights of its crossings. -/
theorem edgeElevation_endParam (h : End w) :
    edgeElevation w (edgeAt w h) (edgeTime w (edgeAt w h) (endParam w h)) =
      poleValue (isOver w h) * crossingHeight w h.1 := by
  have hh := end_edgeAt w h
  obtain ⟨j, hj⟩ := edgeTime_endParam (w := w) h
  have hel : slotElevation w (slot w h) (edgeTime w (edgeAt w h) (endParam w h)) =
      crossingHeight w h.1 := by
    rw [hj]
    unfold slot
    cases h.2.2
    · simpa using (slotElevation_crossing h.1 j).2.1
    · simpa using (slotElevation_crossing h.1 j).1
  have hsign : endSign w h = poleValue (isOver w h) := rfl
  have hd : (1 : ℝ) ≤ offset w (edgeAt w h) := by exact_mod_cast one_le_offset w (edgeAt w h)
  cases hl : h.2.1 <;> simp only [hl, cond_false, cond_true] at hh
  · rw [edgeElevation_of_ge _ (by simp [edgeTime, startTime, endParam, hl]), hh,
      slot_edgeAt, hel, hsign]
  · rw [edgeElevation, if_pos (by simp [edgeTime, startTime, endParam, hl]; norm_num), hh, hel,
      hsign]

/-- The height along an edge by its parameter is continuous. -/
theorem continuous_wallFloor (e : Edge w) :
    Continuous fun t => edgeElevation w e (edgeTime w e t) :=
  (continuous_edgeElevation e).comp (by unfold edgeTime; fun_prop)

/-- The triangle at an end of an edge, continuous in the double cone. -/
theorem continuousOn_tetTriangle (t : Tet w) (z : Bool) :
    ContinuousOn (tetTriangle w t z) (stdSimplex ℝ (Fin 3)) := by
  rcases t with k | l
  · obtain ⟨hE, hE1⟩ := otherHeight_mem (w := w) k.1
    set σ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x => bif z then x else x ∘ Equiv.swap 1 2 with hσ
    have hσc : Continuous σ := by cases z <;> simp [hσ] <;> fun_prop
    have hσm : MapsTo σ (stdSimplex ℝ (Fin 3)) (stdSimplex ℝ (Fin 3)) := by
      intro x hx
      cases z
      · exact ⟨fun i => hx.1 _, (Equiv.sum_comp (Equiv.swap 1 2) x).trans hx.2⟩
      · exact hx
    refine continuousOn_wallPoint
      (f := fun y => inward w (cornerEnd w k !z) (cornerWall (otherHeight w k.1) (σ y)).1)
      (g := fun y => (cornerWall (otherHeight w k.1) (σ y)).2)
      (η := fun t => edgeElevation w (cornerLane w k !z).1 (edgeTime w (cornerLane w k !z).1 t))
      (arg := lanePlace w (cornerLane w k !z))
      (abs_poleValue z) (fun t => abs_edgeElevation_lt_one _ _)
      (continuous_wallFloor _) (continuous_lanePlace _) (norm_lanePlace _) ?_ ?_ fun x hx _ => ?_
    · exact (show Continuous fun y => (σ y) 0 + (σ y) 2 * otherHeight w k.1 by fun_prop).continuousOn
    · exact fun x hx => (cornerWall_mem hE hE1 (hσm hx)).1
    · refine Continuous.continuousWithinAt ?_
      show Continuous fun y => inward w _ ((σ y) 0 * (σ y) 1)
      unfold inward
      split_ifs <;> fun_prop
  · have hσc : Continuous (sourceFirst w l.1) := by
      unfold sourceFirst; cases reversed w l.1 <;> simp <;> fun_prop
    have hσm : MapsTo (sourceFirst w l.1) (stdSimplex ℝ (Fin 3)) (stdSimplex ℝ (Fin 3)) := by
      intro x hx
      unfold sourceFirst
      cases reversed w l.1
      · exact hx
      · exact ⟨fun i => hx.1 _, (Equiv.sum_comp (Equiv.swap 1 2) x).trans hx.2⟩
    refine continuousOn_wallPoint
      (f := fun y => (middleWall (hasCorner w z (source w l.1)) (hasCorner w z (target w l.1))
        (sourceFirst w l.1 y)).1)
      (g := fun y => sourceFirst w l.1 y 0)
      (η := fun t => edgeElevation w l.1 (edgeTime w l.1 t)) (arg := lanePlace w l)
      (abs_poleValue z) (fun t => abs_edgeElevation_lt_one _ _)
      (continuous_wallFloor _) (continuous_lanePlace _) (norm_lanePlace _) ?_ ?_ fun x hx h1 => ?_
    · exact (show Continuous fun y => sourceFirst w l.1 y 0 by fun_prop).continuousOn
    · exact fun x hx => (middleWall_mem (k₀ := hasCorner w z (source w l.1))
        (k₁ := hasCorner w z (target w l.1)) (hσm hx)).1
    · exact ContinuousWithinAt.comp
        (g := fun y => (middleWall (hasCorner w z (source w l.1)) (hasCorner w z (target w l.1)) y).1)
        (continuousWithinAt_middleWall h1) hσc.continuousWithinAt hσm

/-- A half wall is in the double cone. -/
theorem halfWall_mem (l : Edge w × Bool) (z : Bool) {q : ℝ × ℝ} (hq : q.2 ∈ Icc (0 : ℝ) 1) :
    halfWall w l z q ∈ biconeSet :=
  wallPoint_mem (abs_poleValue z) (fun t => abs_edgeElevation_lt_one _ _) (norm_lanePlace _ _) hq

/-- The triangles are in the double cone. -/
theorem tetTriangle_mapsTo (t : Tet w) (z : Bool) :
    MapsTo (tetTriangle w t z) (stdSimplex ℝ (Fin 3)) biconeSet := by
  intro x hx
  rcases t with k | l
  · obtain ⟨hE, hE1⟩ := otherHeight_mem (w := w) k.1
    refine halfWall_mem _ _ (cornerWall_mem hE hE1 ?_).1
    cases z
    · exact ⟨fun i => hx.1 _, (Equiv.sum_comp (Equiv.swap 1 2) x).trans hx.2⟩
    · exact hx
  · refine halfWall_mem _ _ (middleWall_mem (k₀ := hasCorner w z (source w l.1))
      (k₁ := hasCorner w z (target w l.1)) ?_).1
    cases reversed w l.1
    · exact hx
    · exact ⟨fun i => hx.1 _, (Equiv.sum_comp (Equiv.swap 1 2) x).trans hx.2⟩

variable (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)

include hgen in
/-- The two triangles of a tetrahedron agree on their common side. -/
theorem tetTriangle_agree (t : Tet w) {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3))
    (h0 : x 0 = 0) : tetTriangle w t true x = tetTriangle w t false x := by
  obtain ⟨-, p, q, hs⟩ := stdSimplex_three hx
  rcases t with k | l
  · have hp : ∀ o, lanePlace w (cornerLane w k o) (inward w (cornerEnd w k o) 0) =
        cornerPlace w k := fun o => by
      rw [← lanePlace_cornerLane hgen k o]
      simp [inward, endParam]
    have he : ∀ o, edgeElevation w (cornerLane w k o).1
        (edgeTime w (cornerLane w k o).1 (inward w (cornerEnd w k o) 0)) =
        poleValue o * crossingHeight w k.1 := fun o => by
      have h := edgeElevation_endParam (w := w) (cornerEnd w k o)
      rw [isOver_cornerEnd, cornerEnd_fst] at h
      rw [← h]
      simp [cornerLane, inward, endParam]
    obtain ⟨hc0, hc1⟩ := crossingHeight_mem (w := w) k.1
    have hE : otherHeight w k.1 * (1 + crossingHeight w k.1) = 2 * crossingHeight w k.1 := by
      unfold otherHeight; field_simp
    have hsw : ∀ i, (x ∘ Equiv.swap (1 : Fin 3) 2) i = x (Equiv.swap (1 : Fin 3) 2 i) := fun _ => rfl
    simp only [tetTriangle, halfWall, wallPoint, cornerWall, Bool.not_true, Bool.not_false,
      cond_true, cond_false, hsw, h0, zero_mul, zero_add,
      show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide, show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide,
      hp, he]
    have key : wallHeight (poleValue true) (poleValue false * crossingHeight w k.1)
        (x 2 * otherHeight w k.1) = wallHeight (poleValue false)
        (poleValue true * crossingHeight w k.1) (x 1 * otherHeight w k.1) := by
      simp only [wallHeight, poleValue, Bool.false_eq_true, if_false, if_true, one_mul, neg_mul]
      linear_combination (x 1 + x 2) * hE + 2 * crossingHeight w k.1 * (by linarith : x 1 + x 2 = 1)
    rw [key]
  · have hsrc : sourceFirst w l.1 x 0 = 0 := by
      unfold sourceFirst
      cases reversed w l.1
      · simpa using h0
      · simpa [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] using h0
    simp only [tetTriangle, halfWall, wallPoint, middleWall, hsrc]
    have hm : ∀ k, margin k 0 = 0 := fun k => by cases k <;> simp [margin]
    simp [hm, wallHeight]

include hgen in
/-- A tetrahedron goes continuously to the sphere. -/
theorem continuousOn_tetPoint (t : Tet w) :
    ContinuousOn (tetPoint w t) (stdSimplex ℝ (Fin 4)) := by
  have hn : 0 < n := by
    rcases t with k | l
    · have := gen_succ_lt k.1; omega
    · have := gen_succ_lt l.1.1; omega
  have hw : 0 < w.length := by
    rcases t with k | l
    · exact k.1.pos
    · exact l.1.1.pos
  exact (continuousOn_columnPoint (continuousOn_chart hn hw _)).comp
    (continuousOn_coneMap (continuousOn_tetTriangle t true) (continuousOn_tetTriangle t false)
      (tetTriangle_mapsTo t true) (tetTriangle_mapsTo t false)
      fun y hy h => tetTriangle_agree hgen t hy h)
    fun x hx => coneMap_mem (tetTriangle_mapsTo t true) (tetTriangle_mapsTo t false) hx

include hgen in
/-- A half wall in the sphere does not see the side of its edge. -/
theorem columnPoint_halfWall (l l' : Edge w × Bool) (he : l.1 = l'.1) (z : Bool) {q : ℝ × ℝ}
    (h0 : q.1 ∈ Icc (0 : ℝ) 1) (h1 : q.2 ∈ Icc (0 : ℝ) 1) :
    columnPoint (chart w (tetFace w (.inr l))) (chart_apply_two _) (halfWall w l z q) =
      columnPoint (chart w (tetFace w (.inr l'))) (chart_apply_two _) (halfWall w l' z q) := by
  refine (columnPoint_eq_iff (halfWall_mem l z h1) (halfWall_mem l' z h1)).2
    ⟨by simp [halfWall, wallPoint, he], ?_⟩
  rw [or_iff_not_imp_left]
  intro hne
  have hsc : ∀ l : Edge w × Bool, l.1 = l'.1 → (1 - |(halfWall w l z q).1|)⁻¹ • (halfWall w l z q).2 =
      lanePlace w l q.1 := fun m hm => by
    have e : (halfWall w m z q).1 = (halfWall w l z q).1 := by simp [halfWall, wallPoint, hm, he]
    rw [show (halfWall w m z q).2 = (1 - |(halfWall w m z q).1|) • lanePlace w m q.1 from rfl,
      smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 (e ▸ Ne.symm hne)), one_smul]
  rw [hsc l he, hsc l' rfl, chart_lanePlace hgen l h0.1 h0.2, chart_lanePlace hgen l' h0.1 h0.2, he]

include hgen in
/-- A tetrahedron and the side beside it are in one face. -/
theorem tetFace_atPoles (h : End w) (i : Bool) :
    tetFace w (side w (.atPoles h i, false)).1 = tetFace w (.inr (edgeAt w h, i)) := by
  have e := edgeLabel_eq_of_edge_eq w (Homeomorph.refl _) hgen
    (edgeAtPair_poles_corner w (Homeomorph.refl _) h i)
  have e2 : ∀ t, edgeLabel w t (pairEdge ((0 : Fin 3), true)) = regionLabel w t := fun t => by
    rw [edgeLabel, show edgePair (pairEdge ((0 : Fin 3), true)) = (0, true) from
      edgePair.right_inv _]
    simp [pairLabel]
  rw [e2, e2] at e
  refine Eq.trans ?_ (congrArg (faceOfLabel w) e)
  rfl

/-- With no weight at the pole `z` off the middle the base point is read off. -/
theorem coneBase_of_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (i : Fin 2)
    (h : x (Fin.castLE (by norm_num) i) = 0) :
    coneRadius x = 1 ∧ coneBase x = ![x (Fin.castLE (by norm_num) (Fin.rev i)), x 2, x 3] := by
  obtain ⟨h0, -⟩ := hx
  have hr : coneRadius x = 1 := by
    fin_cases i <;> simp at h <;> simp [coneRadius, h, h0 0, h0 1]
  refine ⟨hr, ?_⟩
  unfold coneBase
  fin_cases i <;> simp at h <;> simp [hr, h, abs_of_nonneg (h0 0), abs_of_nonneg (h0 1)]

include hgen in
/-- Across a face of the two poles the triangles agree. -/
theorem tetTriangle_atPoles (h : End w) (i z : Bool) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hsum : a + r = 1) :
    tetTriangle w (side w (.atPoles h i, false)).1 z
        ![a, bif isOver w h then 0 else r, bif isOver w h then r else 0] =
      tetTriangle w (.inr (edgeAt w h, i)) z
        ![a, bif h.2.1 == reversed w (edgeAt w h) then 0 else r,
          bif h.2.1 == reversed w (edgeAt w h) then r else 0] := by
  set k : Fin w.length × Bool × Bool := cornerOf w h (i == h.2.2) with hk
  have hk1 : k.1 = h.1 := rfl
  have hend : cornerEnd w k (isOver w h) = h := cornerEnd_self w h _
  have hside : cornerSide w k h = i := by
    obtain ⟨c, l, j⟩ := h
    cases i <;> cases j <;> simp [hk, cornerSide, cornerOf]
  have hlane : cornerLane w k (isOver w h) = (edgeAt w h, i) := by
    rw [cornerLane, hend, hside]
  have hrl : (fun x : Fin 3 → ℝ => tetTriangle w (side w (.atPoles h i, false)).1 z x) =
      fun x => tetTriangle w (.inl k) z x := rfl
  rw [congrFun hrl]
  have hh := end_edgeAt w h
  have hsrc : sourceFirst w (edgeAt w h) ![a, bif h.2.1 == reversed w (edgeAt w h) then 0 else r,
      bif h.2.1 == reversed w (edgeAt w h) then r else 0] =
      ![a, bif h.2.1 then r else 0, bif h.2.1 then 0 else r] := by
    funext j
    unfold sourceFirst
    cases h.2.1 <;> cases reversed w (edgeAt w h) <;> fin_cases j <;>
      simp [Equiv.swap_apply_of_ne_of_ne]
  have hmid : middleWall (hasCorner w z (source w (edgeAt w h)))
      (hasCorner w z (target w (edgeAt w h)))
      ![a, bif h.2.1 then r else 0, bif h.2.1 then 0 else r] =
      (inward w h (if a = 1 then (if h.2.1 then 0 else 1) * 0 + margin (hasCorner w z h) a
        else margin (hasCorner w z h) a), a) ∨ a = 1 := by
    rcases eq_or_ne a 1 with h1 | h1
    · exact Or.inr h1
    refine Or.inl ?_
    have hr' : r = 1 - a := by linarith
    cases hl : h.2.1 <;> simp only [hl, cond_false, cond_true] at hh ⊢ <;>
      simp [middleWall, inward, hl, hh, h1, hr', div_self (sub_ne_zero.2 (Ne.symm h1))] <;> ring
  have hone : ∀ (m : Edge w × Bool) (q : ℝ), halfWall w m z (q, 1) = (poleValue z, 0) := fun m q => by
    simp [halfWall, wallPoint, wallHeight, abs_poleValue]
  simp only [tetTriangle, hsrc]
  rcases eq_or_ne a 1 with h1 | h1
  · obtain rfl : r = 0 := by linarith
    subst h1
    have e1 : (middleWall (hasCorner w z (source w (edgeAt w h)))
        (hasCorner w z (target w (edgeAt w h)))
        ![1, bif h.2.1 then (0 : ℝ) else 0, bif h.2.1 then (0 : ℝ) else 0]).2 = 1 := rfl
    rw [← Prod.mk.eta (p := middleWall _ _ _), e1, hone]
    rw [show (cornerWall (otherHeight w k.1) (bif z then ![1, bif isOver w h then (0 : ℝ) else 0,
      bif isOver w h then (0 : ℝ) else 0] else ![1, bif isOver w h then (0 : ℝ) else 0,
      bif isOver w h then (0 : ℝ) else 0] ∘ Equiv.swap 1 2)).2 = 1 by
        cases z <;> cases isOver w h <;> simp [cornerWall, Equiv.swap_apply_of_ne_of_ne], hone]
  rw [hmid.resolve_right h1, if_neg h1]
  have hr' : r = 1 - a := by linarith
  cases ho : (isOver w h != z)
  · have hz : z = isOver w h := by
      cases hi : isOver w h <;> cases z <;> simp [hi] at ho ⊢
    have hA : cornerWall (otherHeight w k.1) (bif z then ![a, bif isOver w h then 0 else r,
        bif isOver w h then r else 0] else ![a, bif isOver w h then 0 else r,
        bif isOver w h then r else 0] ∘ Equiv.swap 1 2) = (0, a + r * otherHeight w k.1) := by
      subst hz
      cases isOver w h <;> simp [cornerWall, Equiv.swap_apply_of_ne_of_ne]
    rw [hA]
    simp only [halfWall, wallPoint, hasCorner, ho, margin, cond_false]
    have hp : lanePlace w (cornerLane w k !z) (inward w (cornerEnd w k !z) 0) =
        lanePlace w (edgeAt w h, i) (inward w h 0) := by
      have e : ∀ h : End w, inward w h 0 = endParam w h := fun h => by simp [inward, endParam]
      rw [e, e, lanePlace_cornerLane hgen, ← hlane, ← lanePlace_cornerLane hgen k (isOver w h), hend]
    have hel : edgeElevation w (cornerLane w k !z).1
        (edgeTime w (cornerLane w k !z).1 (inward w (cornerEnd w k !z) 0)) =
        -(poleValue z * crossingHeight w h.1) := by
      have e := edgeElevation_endParam (w := w) (cornerEnd w k !z)
      rw [isOver_cornerEnd, cornerEnd_fst, hk1] at e
      simp only [cornerLane, inward]
      rw [show (if (cornerEnd w k !z).2.1 = true then (0 : ℝ) else 1 - 0) =
        endParam w (cornerEnd w k !z) by simp [endParam], e]
      cases z <;> simp [poleValue]
    have hel' : edgeElevation w (edgeAt w h) (edgeTime w (edgeAt w h) (inward w h 0)) =
        poleValue z * crossingHeight w h.1 := by
      rw [show inward w h 0 = endParam w h by simp [inward, endParam], edgeElevation_endParam, hz]
    rw [hp, hel, hel', hk1]
    have hE : otherHeight w h.1 * (1 + crossingHeight w h.1) = 2 * crossingHeight w h.1 := by
      obtain ⟨hc0, -⟩ := crossingHeight_mem (w := w) h.1
      unfold otherHeight; field_simp
    have key : wallHeight (poleValue z) (-(poleValue z * crossingHeight w h.1))
        (a + r * otherHeight w h.1) = wallHeight (poleValue z) (poleValue z * crossingHeight w h.1) a := by
      simp only [wallHeight]
      linear_combination poleValue z * r * hE + 2 * poleValue z * crossingHeight w h.1 * hsum
    rw [key]
  · have hz : (!z) = isOver w h := by
      cases hi : isOver w h <;> cases z <;> simp [hi] at ho ⊢
    have hA : cornerWall (otherHeight w k.1) (bif z then ![a, bif isOver w h then 0 else r,
        bif isOver w h then r else 0] else ![a, bif isOver w h then 0 else r,
        bif isOver w h then r else 0] ∘ Equiv.swap 1 2) = (margin true a, a) := by
      rw [← hz]
      cases z <;> simp [cornerWall, margin, hr', Equiv.swap_apply_of_ne_of_ne]
    rw [hA, hz, hend, hlane, hasCorner, ho]

include hgen in
/-- The cones on the two sides of a face through both poles agree. -/
theorem coneMap_atPoles (h : End w) (i : Bool) {x y : Fin 4 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 4)) (h0 : y 0 = x 0) (h1 : y 1 = x 1) {r : ℝ} (hr : 0 ≤ r)
    (hx2 : x 2 = bif isOver w h then 0 else r) (hx3 : x 3 = bif isOver w h then r else 0)
    (hy2 : y 2 = bif h.2.1 == reversed w (edgeAt w h) then 0 else r)
    (hy3 : y 3 = bif h.2.1 == reversed w (edgeAt w h) then r else 0) :
    coneMap (tetTriangle w (side w (.atPoles h i, false)).1 true)
        (tetTriangle w (side w (.atPoles h i, false)).1 false) x =
      coneMap (tetTriangle w (.inr (edgeAt w h, i)) true)
        (tetTriangle w (.inr (edgeAt w h, i)) false) y := by
  have hrad : coneRadius y = coneRadius x := by simp [coneRadius, h0, h1]
  rcases eq_or_ne (coneRadius x) 0 with hz | hz
  · simp [coneMap, hrad, hz]
  obtain ⟨hρ, -⟩ := coneRadius_mem hx
  have hsum := (coneBase_mem hx hz).2
  simp only [coneBase, Fin.sum_univ_three, Matrix.cons_val] at hsum
  have hbx : coneBase x = ![|x 0 - x 1| / coneRadius x,
      bif isOver w h then 0 else r / coneRadius x, bif isOver w h then r / coneRadius x else 0] := by
    unfold coneBase
    rw [hx2, hx3]
    cases isOver w h <;> simp
  have hby : coneBase y = ![|x 0 - x 1| / coneRadius x,
      bif h.2.1 == reversed w (edgeAt w h) then 0 else r / coneRadius x,
      bif h.2.1 == reversed w (edgeAt w h) then r / coneRadius x else 0] := by
    unfold coneBase
    rw [hrad, h0, h1, hy2, hy3]
    cases (h.2.1 == reversed w (edgeAt w h)) <;> simp
  have key := fun z => tetTriangle_atPoles hgen h i z (div_nonneg (abs_nonneg (x 0 - x 1)) hρ)
    (div_nonneg hr hρ) (by
      rw [hx2, hx3] at hsum
      cases hi : isOver w h <;> simpa [hi] using hsum)
  simp only [coneMap, hrad, h0, h1, hbx, hby, key]

include hgen in
/-- **Glued points go to one point.** -/
theorem tetPoint_glueStep (f : Face w) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (h0 : x (side w (f, false)).2 = 0) :
    tetPoint w (side w (f, true)).1 (x ∘ (perm w f).symm) = tetPoint w (side w (f, false)).1 x := by
  rcases f with h | ⟨h, i⟩ | ⟨e, u⟩
  · have hperm : perm w (.atCrossing h) = 1 := by
      simp [perm, side, toSide]; rfl
    rw [hperm]
    show tetPoint w (.inl (h.1, true, h.2.2)) x = tetPoint w (.inl (h.1, false, h.2.1)) x
    have hk : ∀ b, cornerEnd w (cornerOf w h b) (isOver w h) = h := fun b => cornerEnd_self w h b
    set ko := isOver w h with hko
    have hbase : coneRadius x = 1 ∧ coneBase x = ![x (bif ko then 1 else 0), x 2, x 3] := by
      have h0' : x (bif ko then 0 else 1) = 0 := h0
      cases hb : ko <;> rw [hb] at h0'
      · simpa using coneBase_of_eq_zero hx 1 h0'
      · simpa using coneBase_of_eq_zero hx 0 h0'
    have hmap : ∀ k, coneMap (tetTriangle w (.inl k) true) (tetTriangle w (.inl k) false) x =
        tetTriangle w (.inl k) (!ko) (coneBase x) := fun k => by
      simp only [coneMap, hbase.1, one_smul]
      have h0' : x (bif ko then 0 else 1) = 0 := h0
      cases hb : ko <;> rw [hb] at h0'
      · rw [if_pos (by simp at h0'; simp [h0', hx.1 0])]; rfl
      · split_ifs with hle
        · have hb1 : x 1 = 0 := by simp at h0'; linarith [hx.1 1]
          have hmem := coneBase_mem hx (by rw [hbase.1]; exact one_ne_zero)
          rw [tetTriangle_agree hgen _ hmem (by simp at h0'; simp [coneBase, h0', hb1])]; rfl
        · rfl
    have hmem := coneBase_mem hx (by rw [hbase.1]; exact one_ne_zero)
    unfold tetPoint
    simp only [hmap]
    simp only [tetTriangle, Bool.not_not]
    obtain ⟨hE, hE1⟩ := otherHeight_mem (w := w) h.1
    have hq := cornerWall_mem hE hE1 (x := bif !ko then coneBase x else coneBase x ∘ Equiv.swap 1 2)
      (by cases ko
          · exact hmem
          · exact ⟨fun i => hmem.1 _, (Equiv.sum_comp (Equiv.swap 1 2) (coneBase x)).trans hmem.2⟩)
    have hF : ∀ b, tetFace w (.inl (cornerOf w h b)) =
        tetFace w (.inr (cornerLane w (cornerOf w h b) ko)) := fun b =>
      (tetFace_cornerLane hgen _ _).symm
    have e := hk true
    have e' := hk false
    simp only [cornerOf, cond_true, cond_false] at hF e e'
    obtain ⟨hA0, hD0, hD1⟩ := hq
    have hD2 : (cornerWall (otherHeight w h.1) (bif !ko then coneBase x
        else coneBase x ∘ Equiv.swap 1 2)).1 ≤ 1 := by
      have := (margin_mem true hA0.1 hA0.2).2
      linarith
    have key := columnPoint_halfWall hgen (cornerLane w (h.1, true, h.2.2) ko)
      (cornerLane w (h.1, false, h.2.1) ko) (by simp only [cornerLane, e, e']) (!ko)
      (q := (inward w h (cornerWall (otherHeight w h.1) (bif !ko then coneBase x
        else coneBase x ∘ Equiv.swap 1 2)).1, (cornerWall (otherHeight w h.1) (bif !ko then coneBase x
        else coneBase x ∘ Equiv.swap 1 2)).2))
      (by unfold inward; split_ifs <;> constructor <;> linarith) hA0
    show columnPoint (chart w (tetFace w (.inl (h.1, true, h.2.2)))) _ _ =
      columnPoint (chart w (tetFace w (.inl (h.1, false, h.2.1)))) _ _
    have hFt := hF true
    have hFf := hF false
    simp only [cond_true, cond_false] at hFt hFf
    simp only [hFt, hFf, e, e']
    exact key
  · have hL : tetFace w (side w (.atPoles h i, false)).1 = tetFace w (.inr (edgeAt w h, i)) :=
      tetFace_atPoles hgen h i
    obtain ⟨hxn, hxs⟩ := hx
    rw [Fin.sum_univ_four] at hxs
    set r : ℝ := bif isOver w h then x 3 else x 2 with hr
    have h0' : x (bif isOver w h then 2 else 3) = 0 := h0
    set m := h.2.1 == reversed w (edgeAt w h) with hm
    have hy : ∀ j, (x ∘ (perm w (.atPoles h i)).symm) j =
        x (Equiv.swap (bif isOver w h then (2 : Fin 4) else 3) (bif m then 2 else 3) j) := fun j => by
      simp [perm, side, toSide, hm]
    unfold tetPoint
    show columnPoint (chart w (tetFace w (.inr (edgeAt w h, i)))) _ _ = _
    simp only [hL]
    congr 1
    refine (coneMap_atPoles hgen h i ⟨hxn, by rw [Fin.sum_univ_four]; exact hxs⟩ ?_ ?_ (r := r)
      (by rw [hr]; cases isOver w h <;> simp [hxn]) ?_ ?_ ?_ ?_).symm
    all_goals
      (try rw [hy])
      simp only [hr, hm]
      cases hoh : isOver w h <;> rw [hoh] at h0' <;>
        cases hmm : (h.2.1 == reversed w (edgeAt w h)) <;>
        simp_all [Equiv.swap_apply_of_ne_of_ne]
  · have hperm : perm w (.atEdge e u) = 1 := by
      simp [perm, side, toSide]; rfl
    rw [hperm]
    show tetPoint w (.inr (e, true)) x = tetPoint w (.inr (e, false)) x
    have hh : x (bif u then 1 else 0) = 0 := h0
    have hr1 : coneRadius x = 1 := by
      cases u
      · exact (coneBase_of_eq_zero hx 0 (by simpa using hh)).1
      · exact (coneBase_of_eq_zero hx 1 (by simpa using hh)).1
    have hmem := coneBase_mem hx (by rw [hr1]; exact one_ne_zero)
    have hs : sourceFirst w e (coneBase x) ∈ stdSimplex ℝ (Fin 3) := by
      unfold sourceFirst
      cases reversed w e
      · exact hmem
      · exact ⟨fun i => hmem.1 _, (Equiv.sum_comp (Equiv.swap 1 2) (coneBase x)).trans hmem.2⟩
    unfold tetPoint
    simp only [coneMap, hr1, one_smul]
    have key : ∀ z, columnPoint (chart w (tetFace w (.inr (e, true)))) (chart_apply_two _)
        (tetTriangle w (.inr (e, true)) z (coneBase x)) =
        columnPoint (chart w (tetFace w (.inr (e, false)))) (chart_apply_two _)
        (tetTriangle w (.inr (e, false)) z (coneBase x)) := fun z => by
      obtain ⟨hA, hD⟩ := middleWall_mem (k₀ := hasCorner w z (source w e))
        (k₁ := hasCorner w z (target w e)) hs
      have h2 := (margin_mem (hasCorner w z (source w e)) hA.1 hA.2).1
      have h3 := (margin_mem (hasCorner w z (target w e)) hA.1 hA.2).1
      exact columnPoint_halfWall hgen (e, true) (e, false) rfl z
        ⟨h2.trans hD.1, hD.2.trans (by linarith)⟩ hA
    split_ifs
    · exact key true
    · exact key false

variable (w)

/-- **The map of the glued complex to the sphere.** -/
def sphereMap (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) :
    GluedSpace (side w) (perm w) (fun _ _ => False) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Quot.lift (fun p : Σ _ : Tet w, truncatedTetrahedron (fun _ => False) => tetPoint w p.1 p.2.1)
    (by
      rintro ⟨t, x, hx, _⟩ ⟨t', y, hy, _⟩ ⟨f, hp, h0, hq, he⟩
      dsimp only at hp h0 hq he ⊢
      subst hp; subst hq; subst he
      exact (tetPoint_glueStep hgen f hx h0).symm)

variable {w}

/-- The map is continuous. -/
theorem continuous_sphereMap : Continuous (sphereMap w hgen) :=
  continuous_quot_lift _ (continuous_sigma fun t =>
    ((continuousOn_tetPoint hgen t).comp_continuous continuous_subtype_val fun x => x.2.1))

end QuantumHyperbolic.BraidComplex

end
