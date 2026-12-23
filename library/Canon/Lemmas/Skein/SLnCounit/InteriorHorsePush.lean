/-
The diagrams in the bent cube, pushed into the box.
-/
import Canon.Lemmas.Skein.SLnCounit.InteriorPairRays
import Canon.Lemmas.Skein.SLnCounit.InteriorSinkSource
import Canon.Lemmas.RibbonGraph.Surface.Diagram

/-!
# Diagrams in the bent cube as parts of pictures in the box

The bent cube carries the strands of the diagrams of the bent braids to the parts of the braids
in it, and the legs and the squares of the diagram of a sink next to a source to the cut picture
of the two vertices.

## Main results

* `Skein.SLnCounit.inside_toSurface_image`, `Skein.SLnCounit.outside_toSurface_image`: parts of
  figures in space as figures of the plane times the line.
* `Skein.SLnCounit.map_braidEdges`, `Skein.SLnCounit.map_sinkSourceEdges`,
  `Skein.SLnCounit.horseCubeMap_sinkSourceSquare`: the diagrams pushed into the box.
-/

open CategoryTheory Set Real Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

section Figures

variable {C : Type*} [Category C]

/-- The part of a figure that meets the image of a set. -/
theorem inside_toSurface_image (T : Figure C) (S : Set (ℝ × ℝ × ℝ)) :
    T.toSurface.inside (surfacePt '' S) =
      Figure.toSurface ({z ∈ T.1 | z.1 ∈ S}, {w ∈ T.2 | (range w.1 ∩ S).Nonempty}) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨x, hx, rfl⟩, p, hp, e⟩
    exact ⟨x, ⟨hx, surfacePt_injective (show surfacePt p = surfacePt x.1 from e) ▸ hp⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hS⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, x.1, hS, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, _, ⟨q, rfl⟩, p, hp, e⟩
    exact ⟨x, ⟨hx, x.1 q, ⟨q, rfl⟩,
      surfacePt_injective (show surfacePt p = surfacePt (x.1 q) from e) ▸ hp⟩, rfl⟩
  · rintro ⟨x, ⟨hx, _, ⟨q, rfl⟩, hq⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, _, ⟨q, rfl⟩, x.1 q, hq, rfl⟩

/-- The part of a figure away from the image of a set. -/
theorem outside_toSurface_image (T : Figure C) (S : Set (ℝ × ℝ × ℝ)) :
    T.toSurface.outside (surfacePt '' S) =
      Figure.toSurface ({z ∈ T.1 | z.1 ∉ S}, {w ∈ T.2 | Disjoint (range w.1) S}) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun h => hn ⟨x.1, h, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hS⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨p, hp, e⟩
    exact hS (surfacePt_injective (show surfacePt p = surfacePt x.1 from e) ▸ hp)
  · rintro ⟨⟨x, hx, rfl⟩, hd⟩
    refine ⟨x, ⟨hx, disjoint_left.2 ?_⟩, rfl⟩
    rintro _ ⟨q, rfl⟩ hq
    exact disjoint_left.1 hd ⟨q, rfl⟩ ⟨x.1 q, hq, rfl⟩
  · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨q, rfl⟩ ⟨p, hp, e⟩
    exact disjoint_left.1 hd ⟨q, rfl⟩
      (surfacePt_injective (show surfacePt p = surfacePt (x.1 q) from e) ▸ hp)

/-- A figure pushed by the bent cube. -/
theorem push_horseCube (r : ℝ) (T : Figure C) :
    Figure.push (horseCube r) T = (Figure.map (horseCubeMap r) T).toSurface := by
  have hd : ∀ x w, spaceDeriv (M := ℝ × ℝ) (horseCube r) x w =
      fderiv ℝ (horseCubeMap r) x w :=
    fun x w => spaceDeriv_plane ((contDiff_horseCubeMap r).differentiable (by simp) x) w
  simp only [Figure.push, Figure.toSurface, Figure.map, image_image, hd]
  rfl

/-- The image of the bent cube. -/
theorem image_horseCube_Icc (r : ℝ) : horseCube r '' Icc 0 1 = surfacePt '' horseSolid r :=
  image_comp surfacePt (horseCubeMap r) _

end Figures

variable {n : ℕ}

/-- A strand of a bent braid in the cube is smooth. -/
theorem contDiff_braidEdge (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ContDiff ℝ ∞ (braidEdge n σ i) := by
  rw [← braidBendEdge_zero]
  exact ContDiff.comp (g := fun z : ℝ × ℝ => braidBendEdge σ i z.1 z.2) (f := fun s => ((0 : ℝ), s))
    (contDiff_braidBendEdge σ i) (contDiff_const.prodMk contDiff_id)

/-- **A strand of a bent braid pushed into the box.** -/
theorem horseCubeMap_braidEdge (r : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    horseCubeMap r ∘ braidEdge n σ i =ᶠ[𝓝 s] fun u => braidBox n r σ i
      ((1 - u) * -(5 / 2 + farPos n i) + u * (5 / 2 + farPos n (σ i))) := by
  obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
  obtain ⟨c0, c1⟩ := abs_le.1 (abs_farPos_le n (σ i))
  have hmem : (1 - s) * -(5 / 2 + farPos n i) + s * (5 / 2 + farPos n (σ i)) ∈
      Ioo (-(5 / 2 + farPos n i) - 1 / 25) (5 / 2 + farPos n (σ i) + 1 / 25) :=
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  filter_upwards [(show Continuous fun u : ℝ =>
      (1 - u) * -(5 / 2 + farPos n i) + u * (5 / 2 + farPos n (σ i)) by fun_prop).continuousAt
    (isOpen_Ioo.mem_nhds hmem)] with u hu
  show horseCubeMap r (braidEdge n σ i u) = _
  set b := (1 - u) * -(5 / 2 + farPos n i) + u * (5 / 2 + farPos n (σ i)) with hb
  rw [braidEdge, show braidTime n σ i u = b from rfl, braidBox]
  obtain ⟨h1, -, h3⟩ := braidPoint_facts σ i b
  obtain ⟨e1, e2, e3⟩ := twistPlane_small b (y := (braidPoint n σ i b).2) h1
  refine horseCubeMap_horseCoord r e1 ?_
  rw [show braidPoint n σ i b = (b, (braidPoint n σ i b).2) from rfl]
  by_cases hb2 : |b| ≤ 2
  · linarith [e2 hb2, (abs_le.1 e1).1]
  · rw [e3 (by linarith [not_le.1 hb2]), (h3 (by linarith [not_le.1 hb2])).1]
    rcases lt_abs.1 (not_le.1 hb2) with h | h
    · rw [if_pos (by linarith), abs_of_pos (by linarith : 0 < b)]
      linarith [hu.2]
    · rw [if_neg (by linarith), abs_of_neg (by linarith : b < 0)]
      linarith [hu.1]

/-- **A cut leg in the cube pushed into the box.** -/
theorem horseCubeMap_sinkSourceEdge (r : ℝ) {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 10)
    (right : Bool) (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (horseCubeMap r ∘ fun u => horseCoord flatProfile 0 0
        (pairPath n right i (pairTime n right i e u))) =ᶠ[𝓝 s] fun u => pairBox n r right i
      ((1 - u) * pairTime n right i e 0 + u * pairTime n right i e 1) := by
  obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
  have hlin : ∀ u, (1 - u) * pairTime n right i e 0 + u * pairTime n right i e 1 =
      pairTime n right i e u := fun u => by
    cases right <;> simp only [pairTime, Bool.false_eq_true, if_false, if_true] <;> ring
  set U : Set ℝ := if right then Ioo (1 / 2) (5 / 2 + farPos n i + 1 / 25)
    else Ioo (-(5 / 2 + farPos n i + 1 / 25)) (-1 / 2) with hUdef
  have hU : IsOpen U := by
    cases right <;> simp only [hUdef, Bool.false_eq_true, if_false, if_true] <;> exact isOpen_Ioo
  have hmem : pairTime n right i e s ∈ U := by
    cases right <;>
      simp only [hUdef, pairTime, Bool.false_eq_true, if_false, if_true, mem_Ioo] <;>
      constructor <;> nlinarith [hs.1, hs.2]
  filter_upwards [(show Continuous (pairTime n right i e) by
    unfold pairTime; cases right <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      fun_prop).continuousAt (hU.mem_nhds hmem)] with u hu
  show horseCubeMap r (horseCoord flatProfile 0 0 (pairPath n right i (pairTime n right i e u))) = _
  rw [hlin]
  set b := pairTime n right i e u with hb
  change b ∈ U at hu
  have hbd : b ∈ pairDomain right := by
    cases right <;>
      simp only [hUdef, pairDomain, Bool.false_eq_true, if_false, if_true, mem_Ioo, mem_Icc]
        at hu ⊢ <;>
      constructor <;> linarith [hu.1, hu.2]
  rw [pairBox]
  obtain ⟨f1, f2, f3, -⟩ := pairPath_facts right i hbd
  refine horseCubeMap_horseCoord r f1 ?_
  by_cases hb2 : |b| ≤ 2
  · linarith [f2 hb2, (abs_le.1 f1).1]
  · rw [f3 (by linarith [not_le.1 hb2])]
    cases right <;>
      simp only [hUdef, Bool.false_eq_true, if_false, if_true, mem_Ioo] at hu <;>
      refine abs_le.2 ⟨?_, ?_⟩ <;> simp only <;> linarith [hu.1, hu.2]

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- **The bent braid pushed into the box** is the braid in the bent cube. -/
theorem map_braidEdges {r : ℝ} (hr : 0 < r) (σ : Equiv.Perm (Fin n)) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × VectorCat R n v =>
      (horseCubeMap r z.1, fderiv ℝ (horseCubeMap r) z.1 z.2.1,
        fderiv ℝ (horseCubeMap r) z.1 z.2.2.1, z.2.2.2)) ''
        (⋃ i, (curveFigure (braidEdge n σ i) (fun _ => (1, 0, 0)) 1
          (colour v : VectorCat R n v)).1) =
      (fun z => (z.1, z.2.1, z.2.2, (colour v : VectorCat R n v))) ''
        (braidFrames n r σ ∩ {z | z.1 ∈ horseSolid r}) := by
  rw [braidFrames_inter_horse hr.ne', image_iUnion, image_iUnion]
  refine iUnion_congr fun i => ?_
  obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
  obtain ⟨c0, c1⟩ := abs_le.1 (abs_farPos_le n (σ i))
  exact image_horseCubeMap_curveFigure hr (by linarith)
    ((contDiff_braidEdge σ i).differentiable (by simp))
    ((contDiff_braidBox n r σ i).2.2.differentiable (by simp))
    (fun s hs => horseCubeMap_braidEdge r σ i hs) _

/-- **The cut legs pushed into the box** are the cut sink next to the source in the bent cube. -/
theorem map_sinkSourceEdges {r : ℝ} (hr : 0 < r) {η : ℝ} (hη : 0 < η)
    (hsmall : 8 * (η ^ 2 / r) ^ 2 ≤ twistScale) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × VectorCat R n v =>
      (horseCubeMap r z.1, fderiv ℝ (horseCubeMap r) z.1 z.2.1,
        fderiv ℝ (horseCubeMap r) z.1 z.2.2.1, z.2.2.2)) ''
        (⋃ right, ⋃ i, (curveFigure (fun s => horseCoord flatProfile 0 0
            (pairPath n right i (pairTime n right i (η ^ 2 / r) s))) (fun _ => (1, 0, 0)) 1
            (colour v : VectorCat R n v)).1) =
      (fun z => (z.1, z.2.1, z.2.2, (colour v : VectorCat R n v))) ''
        {z ∈ pairFrames n r | (∀ side k, ∀ s : ℝ, 0 ≤ s →
            s < η ^ 2 * spiderArm (spiderSlope n k) →
          z.1 ≠ boxPoint r (pairCentre side) 0 +
            s • (0, Real.cos (spiderAngle (spiderSlope n k)),
              Real.sin (spiderAngle (spiderSlope n k)))) ∧ z.1 ∈ horseSolid r} := by
  have hts : twistScale < 1 / 100 :=
    (scaleBelow_lt squashScale_pos).trans (scaleBelow_lt (by norm_num))
  have he : 0 < η ^ 2 / r := by positivity
  have he' : η ^ 2 / r ≤ 1 / 10 := by nlinarith
  have key : ∀ right i, (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × VectorCat R n v =>
      (horseCubeMap r z.1, fderiv ℝ (horseCubeMap r) z.1 z.2.1,
        fderiv ℝ (horseCubeMap r) z.1 z.2.2.1, z.2.2.2)) ''
        (curveFigure (fun s => horseCoord flatProfile 0 0
          (pairPath n right i (pairTime n right i (η ^ 2 / r) s))) (fun _ => (1, 0, 0)) 1
          (colour v : VectorCat R n v)).1 =
      (fun z => (z.1, z.2.1, z.2.2, (colour v : VectorCat R n v))) '' framedSet
        (Icc (pairTime n right i (η ^ 2 / r) 0) (pairTime n right i (η ^ 2 / r) 1))
        (pairBox n r right i) (deriv (pairBox n r right i)) fun _ => (1, 0, 0) := fun right i =>
    image_horseCubeMap_curveFigure hr (by
        obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
        cases right <;> simp only [pairTime, Bool.false_eq_true, if_false, if_true] <;> linarith)
      ((contDiff_horseCoord_pairPath n _ right i).differentiable (by simp))
      ((contDiff_pairBox n r right i).2.differentiable (by simp))
      (fun s hs => horseCubeMap_sinkSourceEdge r he he' right i hs) _
  rw [pairFrames_inter_horse hr hsmall]
  simp only [image_iUnion, key]

/-- **The squares of the diagram pushed into the box** are the small squares at the centres, in
the bent cube. -/
theorem horseCubeMap_sinkSourceSquare {r : ℝ} (hr : 0 < r) {η : ℝ}
    (he : η ^ 2 / r ≤ 1 / 10) (right : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    horseCubeMap r (horseCoord flatProfile 0 0 (pairSquare right (η ^ 2 / r) q)) =
        boxPoint r (pairCentre right) 0 + (0, η ^ 2 * (q.1 - 1 / 2), η ^ 2 * (q.2 - 2)) ∧
      horseCubeMap r (horseCoord flatProfile 0 0 (pairSquare right (η ^ 2 / r) q)) ∈
        horseSolid r := by
  set e := η ^ 2 / r with hedef
  have he0 : 0 ≤ e := by positivity
  have hre : r * e = η ^ 2 := by rw [hedef]; field_simp
  obtain ⟨⟨x0, x1⟩, y0, y1⟩ := hq
  have h2 : |e * (q.2 - 2)| ≤ 1 / 5 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h1 : |(if right then 1 / 2 else -1 / 2) + e * (q.1 - 1 / 2)| ≤ 1 := by
    cases right <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  simp only [pairSquare, pairCentre]
  rw [horseCubeMap_horseCoord r (h2.trans (by norm_num))
    (by linarith [(abs_le.1 h2).1])]
  refine ⟨?_, (boxPoint_mem_horseSolid_iff hr.ne' (by norm_num) (h2.trans (by norm_num))).2
    (by linarith [(abs_le.1 h2).1])⟩
  simp only [boxPoint, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> first
    | linear_combination (q.1 - 1 / 2) * hre
    | linear_combination (q.2 - 2) * hre
    | ring

end Skein.SLnCounit

end
