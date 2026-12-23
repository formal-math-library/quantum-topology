/-
The sums over lifts before and after a fold crosses the wall.
-/
import Canon.Lemmas.Skein.SLnCut.ArcRemoval
import Canon.Lemmas.Skein.Wall.Moves

/-!
# The sum over lifts at a fold in standard form

Let a surface be cut along a wall.  In a chart of the wall one web is an arc that turns back in
front of the wall, the other this arc pushed through the wall, and outside the chart they are
equal.  The lifts of the second web have two more states; in the cut surface each is a removable
arc at one side and two strands at the other, and the relation of an arc turning back in front of
a wall says that the two sums over lifts are equal.

## Main results

* `Skein.StatedSLnSkein.IsWallDiscPair`: two half-discs over the two halves of a wall disc.
* `Skein.StatedSLnSkein.IsFoldPair`: the two webs, described in the cut surface.
* `Skein.StatedSLnSkein.IsFoldPair.finsum_lifts_eq`: their sums over lifts are equal.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

noncomputable section

namespace Skein

open WallTangle WebPicture

/-- The point of the wall line of the half-box at the place `y` and the height `h`. -/
def wallLinePoint (y h : ℝ) : EuclideanHalfSpace 2 × ℝ :=
  modelPoint (!₂[0, y], h)

/-- A point of the wall line within the bound `3` lies in the half ball. -/
theorem wallLinePoint_mem {y h : ℝ} (hy : |y| ≤ 3) (hh : |h| ≤ 3) :
    wallLinePoint y h ∈ standardHalfBall := by
  refine StatedSLnSkein.modelPoint_mem_standardHalfBall ⟨le_rfl, fun l => ?_, hh⟩
  fin_cases l
  · simp
  · simpa using hy

/-- A point of the wall line has the first coordinate `0`. -/
theorem wallLinePoint_val (y h : ℝ) :
    (wallLinePoint y h).1.1 = (!₂[0, y] : EuclideanSpace ℝ (Fin 2)) :=
  congrArg Prod.fst (coe_modelPoint (x := (!₂[0, y], h)) le_rfl)

/-- The points of a strand of the picture of two strands at a wall which lie on the wall. -/
theorem eq_wallLinePoint_of_mem_oriented_wallStrand {b : Bool} {a h : ℝ}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hx : x ∈ oriented b (WebPicture.wallStrand a a h)) (h0 : x.1.1.1 0 = 0) :
    x.1 = wallLinePoint a h := by
  rw [oriented_wallStrand] at hx
  obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 hx
  rw [fst_of_mem_upPairs hx] at h0 ⊢
  rw [show (modelPoint (wallStrandPoint a a h t)).1.1 = (wallStrandPoint a a h t).1 from
    congrArg Prod.fst (coe_modelPoint (by exact ht))] at h0
  obtain rfl : t = 0 := h0
  refine congrArg modelPoint (Prod.ext ?_ ?_)
  · simp [wallStrandPoint]
  · simp [wallStrandPoint, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 5 / 2)]

/-- The arc in front of the wall does not meet it. -/
theorem pos_of_mem_capNearWall {b : Bool}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hx : x ∈ capNearWall b) : 0 < x.1.1.1 0 := by
  have h1 : ∀ t : ℝ, 1 ≤ turnProfile t := fun t => by
    rcases le_or_gt t (-1) with h | h
    · rw [turnProfile_of_le h]
      linarith
    rcases le_or_gt 1 t with h' | h'
    · rw [turnProfile_of_ge h']
      linarith
    · exact (turnProfile_mem ⟨h.le, h'.le⟩).1
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ framedPoints (halfCurve
      (fun t => 1 + 2 * t * (Real.smoothTransition ((t + 1) / 2) - 1 / 2))
      (fun t => Real.smoothTransition ((t + 1) / 2) - 1 / 2) fun _ => 0) univ, y.1 = x.1 := by
    cases b
    · exact ⟨_, hx, rfl⟩
    · exact ⟨_, hx, rfl⟩
  obtain ⟨t, -, a, c, d, -, -, rfl⟩ := hy
  rw [← hxy]
  refine lt_of_lt_of_le one_pos ?_
  show 1 ≤ (halfPoint (turnProfile t) (Real.smoothTransition ((t + 1) / 2) - 1 / 2)).1 0
  rw [show (halfPoint (turnProfile t) (Real.smoothTransition ((t + 1) / 2) - 1 / 2)).1 =
    (!₂[turnProfile t, Real.smoothTransition ((t + 1) / 2) - 1 / 2] :
      EuclideanSpace ℝ (Fin 2)) from congrArg Prod.fst (coe_modelPoint
        (x := (!₂[turnProfile t, Real.smoothTransition ((t + 1) / 2) - 1 / 2], 0))
        (zero_le_one.trans (h1 t)))]
  exact h1 t

/-- A boundary component through a point of the wall goes into one component of the wall. -/
theorem IsCutMap.map_connectedComponentIn_boundary_subset {S₀ S : Type u} [TopologicalSpace S₀]
    [ChartedSpace (EuclideanHalfSpace 2) S₀] [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {pr : S₀ → S} {A : Set S}
    (hj : IsCutMap pr A) {x : S₀} (hx : x ∈ (𝓡∂ 2).boundary S₀) (hxA : pr x ∈ A) :
    pr '' connectedComponentIn ((𝓡∂ 2).boundary S₀) x ⊆ connectedComponentIn A (pr x) := by
  have hK : IsPreconnected (pr '' connectedComponentIn ((𝓡∂ 2).boundary S₀) x) :=
    isPreconnected_connectedComponentIn.image _ hj.continuous.continuousOn
  have hmem : pr x ∈ pr '' connectedComponentIn ((𝓡∂ 2).boundary S₀) x :=
    mem_image_of_mem _ (mem_connectedComponentIn hx)
  refine hK.subset_connectedComponentIn hmem ?_
  have hsub : pr '' connectedComponentIn ((𝓡∂ 2).boundary S₀) x ⊆
      A ∪ (𝓡∂ 2).boundary S := by
    rintro _ ⟨y, hy, rfl⟩
    exact ((hj.mem_boundary_iff y).1 (connectedComponentIn_subset _ _ hy)).symm
  by_contra hne
  obtain ⟨z, hz, hzA⟩ := not_subset.1 hne
  obtain ⟨w, -, hw1, hw2⟩ := isPreconnected_closed_iff.1 hK _ _ hj.isClosed_wall
    ((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞) (by simp)) hsub ⟨_, hmem, hxA⟩
    ⟨z, hz, (hsub hz).resolve_left hzA⟩
  exact Set.disjoint_left.1 hj.disjoint_wall_boundary hw1 hw2

namespace StatedSLnSkein

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {pr : S₀ → S} {A : Set S}
  {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}

/-- Two half-discs of the cut surface over the two halves of a disc across the wall. -/
structure IsWallDiscPair (pr : S₀ → S) (A : Set S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
    (ψd : EuclideanSpace ℝ (Fin 2) → S) (ψp ψm : EuclideanHalfSpace 2 → S₀) (f : ℝ → ℝ) :
    Prop where
  /-- The disc meets the wall in its line. -/
  wall : ∀ y : ℝ, ψd !₂[0, y] ∈ A
  /-- The first half-disc. -/
  halfDiscP : IsOrientedHalfDisc o₀ ψp
  /-- The second half-disc. -/
  halfDiscM : IsOrientedHalfDisc o₀ ψm
  /-- The change of heights. -/
  height : IsHeightChange f
  /-- The first half-disc lifts the disc. -/
  liftP : ∀ x, pr (ψp x) = ψd x.1
  /-- The second half-disc lifts the disc turned by a half turn. -/
  liftM : ∀ x, pr (ψm x) = ψd (-x.1)
  /-- The half-discs are apart. -/
  apart : ∀ x ∈ standardHalfDisc, ∀ y ∈ standardHalfDisc, ψp x ≠ ψm y

namespace IsWallDiscPair

variable {ψd : EuclideanSpace ℝ (Fin 2) → S} {ψp ψm : EuclideanHalfSpace 2 → S₀} {f : ℝ → ℝ}
  (h : IsWallDiscPair pr A o₀ ψd ψp ψm f)
include h

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The point of the wall line in the first half-disc lies over the point `(0, y)` of the disc. -/
theorem map_pointP (y t : ℝ) :
    Prod.map pr id (Prod.map ψp f (wallLinePoint y t)) = (ψd !₂[0, y], f t) := by
  refine Prod.ext ?_ rfl
  show pr (ψp (wallLinePoint y t).1) = ψd !₂[0, y]
  rw [h.liftP, wallLinePoint_val]

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The point of the wall line in the second half-disc lies over the point `(0, -y)` of the disc.
-/
theorem map_pointM (y t : ℝ) :
    Prod.map pr id (Prod.map ψm f (wallLinePoint y t)) = (ψd !₂[0, -y], f t) := by
  refine Prod.ext ?_ rfl
  show pr (ψm (wallLinePoint y t).1) = ψd !₂[0, -y]
  rw [h.liftM, wallLinePoint_val]
  congr 1
  ext l
  fin_cases l <;> simp

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The boxes of the two half-discs are disjoint. -/
theorem disjoint_boxes : Disjoint (Prod.map ψp f '' standardHalfBall)
    (Prod.map ψm f '' standardHalfBall) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  exact h.apart x.1 hx.1 y.1 hy.1 (congrArg Prod.fst he).symm

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The lifts of a point of the wall in the disc are the two points of the half-discs. -/
theorem eq_of_map_eq (hj : IsCutMap pr A) {p : S₀ × ℝ} {y t : ℝ} (hy : |y| ≤ 3) (ht : |t| ≤ 3)
    (he : Prod.map pr id p = (ψd !₂[0, y], f t)) :
    p = Prod.map ψp f (wallLinePoint y t) ∨ p = Prod.map ψm f (wallLinePoint (-y) t) := by
  have h1 : pr p.1 = ψd !₂[0, y] := congrArg Prod.fst he
  have h2 : p.2 = f t := congrArg Prod.snd he
  have hP : pr (Prod.map ψp f (wallLinePoint y t)).1 = ψd !₂[0, y] :=
    congrArg Prod.fst (h.map_pointP y t)
  have hM : pr (Prod.map ψm f (wallLinePoint (-y) t)).1 = ψd !₂[0, y] := by
    have := congrArg Prod.fst (h.map_pointM (-y) t)
    rwa [neg_neg] at this
  rcases hj.fibre_le_two p.1 _ _ (h1.trans hP.symm) (hP.trans hM.symm) with h' | h' | h'
  · exact .inl (Prod.ext h' h2)
  · exact absurd h' (h.apart _ (wallLinePoint_mem hy ht).1 _
      (wallLinePoint_mem (by rwa [abs_neg]) ht).1)
  · exact .inr (Prod.ext h' h2)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A boundary point in a lifted component of the wall, over a point of the disc in it, is in the
half-box of that component. -/
theorem mem_box_of_map_eq (hj : IsCutMap pr A) {ψ : EuclideanHalfSpace 2 → S₀}
    (hψ : ψ = ψp ∨ ψ = ψm) {p : S₀ × ℝ}
    (hcomp : connectedComponentIn ((𝓡∂ 2).boundary S₀) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψ 0))
    {y t : ℝ} (hy : |y| ≤ 3) (ht : |t| ≤ 3) (he : Prod.map pr id p = (ψd !₂[0, y], f t)) :
    p ∈ Prod.map ψ f '' standardHalfBall := by
  have h0eq : pr (ψp 0) = ψd 0 ∧ pr (ψm 0) = ψd 0 := by
    rw [h.liftP, h.liftM]
    exact ⟨rfl, congrArg ψd neg_zero⟩
  have hother : connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψp 0) ≠
      connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψm 0) := fun he => by
    refine h.apart 0 (fun k => (abs_zero (α := ℝ)).trans_le (by norm_num)) 0
      (fun k => (abs_zero (α := ℝ)).trans_le (by norm_num))
      (hj.eq_of_mem_component _ _ (h0eq.1.trans h0eq.2.symm) ?_)
    rw [he]
    exact mem_connectedComponentIn ((h.halfDiscM.2.2.2 0).2 rfl)
  have hy' : |-y| ≤ 3 := by rwa [abs_neg]
  rcases h.eq_of_map_eq hj hy ht he with e | e
  · rcases hψ with rfl | rfl
    · exact e ▸ mem_image_of_mem _ (wallLinePoint_mem hy ht)
    · refine absurd ?_ hother
      rw [← hcomp, e]
      exact (connectedComponentIn_wallChart h.halfDiscP (x := (!₂[0, y], t)) rfl).symm
  · rcases hψ with rfl | rfl
    · refine absurd ?_ hother
      rw [← hcomp, e]
      exact connectedComponentIn_wallChart h.halfDiscM (x := (!₂[0, -y], t)) rfl
    · exact e ▸ mem_image_of_mem _ (wallLinePoint_mem hy' ht)

end IsWallDiscPair

/-- The webs `Vp` and `Vm` of the glued surface are the two members of a fold in standard form,
seen in the cut surface: in the half-discs `ψp` and `ψm` over the two halves of the wall disc `ψd`
the preimage of `Vp` is nothing and the arc turning back in front of the wall, that of `Vm` the
arc turning back at the wall and two strands ending on it, and they agree elsewhere. -/
structure IsFoldPair (pr : S₀ → S) (A : Set S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
    (ψd : EuclideanSpace ℝ (Fin 2) → S) (ψp ψm : EuclideanHalfSpace 2 → S₀) (f : ℝ → ℝ)
    (b : Bool) (Vp Vm : FramedWeb (𝓡∂ 2) S n) : Prop
    extends IsWallDiscPair pr A o₀ ψd ψp ψm f where
  /-- The first web has lifts. -/
  liftsP : (Vp.lifts pr).Nonempty
  /-- The second web has lifts. -/
  liftsM : (Vm.lifts pr).Nonempty
  /-- The first web does not meet the first half-box. -/
  frames_pp : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) ⁻¹' Vp.frames ∩
    pairsOver (Prod.map ψp f '' standardHalfBall) = ∅
  /-- The first web is the arc in front of the wall in the second half-box. -/
  frames_pm : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) ⁻¹' Vp.frames ∩
      pairsOver (Prod.map ψm f '' standardHalfBall) =
    tangentPairMap (Prod.map ψm f) '' (capNearWall b ∩ pairsOver standardHalfBall)
  /-- The second web is the arc turning back at the wall in the first half-box. -/
  frames_mp : ∀ i j : Fin n, tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) ⁻¹' Vm.frames ∩
      pairsOver (Prod.map ψp f '' standardHalfBall) =
    tangentPairMap (Prod.map ψp f) '' WallTangle.frames (positiveTurn (!b) j i)
  /-- The second web is two strands ending on the wall in the second half-box. -/
  frames_mm : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) ⁻¹' Vm.frames ∩
      pairsOver (Prod.map ψm f '' standardHalfBall) =
    tangentPairMap (Prod.map ψm f) '' (twoAtWall (!b) b ∩ pairsOver standardHalfBall)
  /-- Outside the two half-boxes the webs are equal. -/
  frames_out : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) ⁻¹' Vp.frames \
      pairsOver (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) =
    tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) ⁻¹' Vm.frames \
      pairsOver (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall)
  /-- The webs have the same vertices. -/
  vertices_eq : Vp.vertices = Vm.vertices
  /-- No vertex lies in the half-boxes. -/
  vertices_notMem : ∀ p, Prod.map pr id p ∈ Vm.vertices →
    p ∉ Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall
  /-- The webs have the same end points with the same states. -/
  states_eq : Vp.states = Vm.states
  /-- Only the two crossings of the fold are at the heights of the boxes. -/
  consecutive : ∀ q ∈ Vm.crossings A,
    connectedComponentIn A q.1 = connectedComponentIn A (ψd 0) → q.2 ∈ f '' Icc (-3) 3 →
    q = (ψd !₂[0, 1 / 2], f (-1 / 2)) ∨ q = (ψd !₂[0, -1 / 2], f (1 / 2))

namespace IsFoldPair

variable {ψd : EuclideanSpace ℝ (Fin 2) → S} {ψp ψm : EuclideanHalfSpace 2 → S₀} {f : ℝ → ℝ}
  {b : Bool} {Vp Vm : FramedWeb (𝓡∂ 2) S n}

variable (h : IsFoldPair pr A o₀ ψd ψp ψm f b Vp Vm)
include h

/-- The points of the second web over the boundary in the first half-box. -/
theorem eq_of_mem_boxP {V : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vm.lifts pr) {p : S₀ × ℝ}
    (hp : p ∈ V.carrier) (hpB : p ∈ Prod.map ψp f '' standardHalfBall)
    (hb : p.1 ∈ (𝓡∂ 2).boundary S₀) (i : Fin n) :
    p = Prod.map ψp f (wallLinePoint (1 / 2) (-1 / 2)) ∨
      p = Prod.map ψp f (wallLinePoint (-1 / 2) (1 / 2)) := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [hV.1] at hx
  obtain ⟨y, hy, rfl⟩ := (h.frames_mp i i).subset ⟨hx, hpB⟩
  obtain ⟨q | q, τ, hτ, a, c, d, -, -, rfl⟩ := mem_iUnion.1 hy
  · exact q.elim0
  have hT := isTangle_positiveTurn (n := n) (!b) i i
  have h0 := (wallChart_mem_boundary_iff h.halfDiscP (hT.zero_le (.inr q) hτ)).1 hb
  have hτ01 : τ = 0 ∨ τ = 1 := by
    by_contra hne
    push Not at hne
    exact (hT.interior (.inr q) τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne.1),
      lt_of_le_of_ne hτ.2 hne.2⟩).ne' h0
  have hval : ∀ (y s : ℝ) (z : ModelVec), z = (!₂[0, y], s) →
      Prod.map ψp f (modelPoint z) = Prod.map ψp f (wallLinePoint y s) := by
    rintro y s z rfl
    rfl
  have e0 : ∀ a c hA hB : ℝ,
      turnPoint a c hA hB (3 * (0 : ℝ) - 3 / 2) = (!₂[0, a], hA) := fun a c hA hB => by
    rw [show (3 : ℝ) * 0 - 3 / 2 = -3 / 2 by norm_num]
    exact turnPoint_start a c hA hB
  have e1 : ∀ a c hA hB : ℝ,
      turnPoint a c hA hB (3 * (1 : ℝ) - 3 / 2) = (!₂[0, c], hB) := fun a c hA hB => by
    rw [show (3 : ℝ) * 1 - 3 / 2 = 3 / 2 by norm_num]
    exact turnPoint_end a c hA hB
  cases b
  · rcases hτ01 with rfl | rfl
    · exact .inr (hval _ _ _ (e0 (-1 / 2) (1 / 2) (1 / 2) (-1 / 2)))
    · exact .inl (hval _ _ _ (e1 (-1 / 2) (1 / 2) (1 / 2) (-1 / 2)))
  · rcases hτ01 with rfl | rfl
    · exact .inl (hval _ _ _ (e0 (1 / 2) (-1 / 2) (-1 / 2) (1 / 2)))
    · exact .inr (hval _ _ _ (e1 (1 / 2) (-1 / 2) (-1 / 2) (1 / 2)))

/-- The two end points of the arc are points of every lift of the second web. -/
theorem pointP_mem {V : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vm.lifts pr) (i : Fin n) :
    Prod.map ψp f (wallLinePoint (1 / 2) (-1 / 2)) ∈ V.carrier ∧
      Prod.map ψp f (wallLinePoint (-1 / 2) (1 / 2)) ∈ V.carrier := by
  have key : ∀ τ ∈ Icc (0 : ℝ) 1,
      Prod.map ψp f (modelPoint ((positiveTurn (!b) i i).pos (.inr 0) τ)) ∈ V.carrier := by
    intro τ hτ
    let T := positiveTurn (!b) i i
    have hy : (⟨(T.curve (.inr 0) τ).proj, (1 : ℝ) • curveVelocity (T.curve (.inr 0)) (Icc 0 1) τ,
        (1 : ℝ) • (T.curve (.inr 0) τ).2 +
          (0 : ℝ) • curveVelocity (T.curve (.inr 0)) (Icc 0 1) τ⟩ : TangentPair _ _) ∈
        WallTangle.frames T :=
      mem_iUnion.2 ⟨.inr 0, τ, hτ, 1, 1, 0, one_pos, one_pos, rfl⟩
    have h' := (h.frames_mp i i).superset (mem_image_of_mem _ hy)
    exact ⟨_, hV.1 ▸ h'.1, rfl⟩
  have h0 := key 0 (left_mem_Icc.2 zero_le_one)
  have h1 := key 1 (right_mem_Icc.2 zero_le_one)
  have e0 : ∀ a c hA hB : ℝ,
      turnPoint a c hA hB (3 * (0 : ℝ) - 3 / 2) = (!₂[0, a], hA) := fun a c hA hB => by
    rw [show (3 : ℝ) * 0 - 3 / 2 = -3 / 2 by norm_num]
    exact turnPoint_start a c hA hB
  have e1 : ∀ a c hA hB : ℝ,
      turnPoint a c hA hB (3 * (1 : ℝ) - 3 / 2) = (!₂[0, c], hB) := fun a c hA hB => by
    rw [show (3 : ℝ) * 1 - 3 / 2 = 3 / 2 by norm_num]
    exact turnPoint_end a c hA hB
  cases b
  · change Prod.map ψp f (modelPoint (turnPoint (-1 / 2) (1 / 2) (1 / 2) (-1 / 2) _)) ∈ _ at h0 h1
    rw [e0] at h0
    rw [e1] at h1
    exact ⟨h1, h0⟩
  · change Prod.map ψp f (modelPoint (turnPoint (1 / 2) (-1 / 2) (-1 / 2) (1 / 2) _)) ∈ _ at h0 h1
    rw [e0] at h0
    rw [e1] at h1
    exact ⟨h0, h1⟩

/-- The points of the second web over the boundary in the second half-box. -/
theorem eq_of_mem_boxM {V : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vm.lifts pr) {p : S₀ × ℝ}
    (hp : p ∈ V.carrier) (hpB : p ∈ Prod.map ψm f '' standardHalfBall)
    (hb : p.1 ∈ (𝓡∂ 2).boundary S₀) :
    p = Prod.map ψm f (wallLinePoint (-1 / 2) (-1 / 2)) ∨
      p = Prod.map ψm f (wallLinePoint (1 / 2) (1 / 2)) := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [hV.1] at hx
  obtain ⟨y, ⟨hy, hyB⟩, rfl⟩ := h.frames_mm.subset ⟨hx, hpB⟩
  have h0 : y.1.1.1 0 = 0 := (h.halfDiscM.2.2.2 _).1 hb
  rcases hy with hy | hy
  · exact .inl (congrArg (Prod.map ψm f) (eq_wallLinePoint_of_mem_oriented_wallStrand hy h0))
  · exact .inr (congrArg (Prod.map ψm f) (eq_wallLinePoint_of_mem_oriented_wallStrand hy h0))

/-- The first web does not meet the wall in the half-boxes. -/
theorem notMem_boxes_of_boundary {V : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vp.lifts pr)
    {p : S₀ × ℝ} (hp : p ∈ V.carrier) (hb : p.1 ∈ (𝓡∂ 2).boundary S₀) :
    p ∉ Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [hV.1] at hx
  rintro (hB | hB)
  · exact (h.frames_pp.subset ⟨hx, hB⟩).elim
  · obtain ⟨y, ⟨hy, -⟩, rfl⟩ := h.frames_pm.subset ⟨hx, hB⟩
    exact (pos_of_mem_capNearWall hy).ne' ((h.halfDiscM.2.2.2 _).1 hb)

/-- Outside the boxes lifts of the two webs have the same points. -/
theorem mem_carrier_out {V W : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vm.lifts pr)
    (hW : W ∈ Vp.lifts pr) {p : S₀ × ℝ}
    (hp : p ∉ Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) :
    p ∈ V.carrier ↔ p ∈ W.carrier := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hW.1 ▸ (h.frames_out.superset ⟨hV.1 ▸ hx, hp⟩).1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hV.1 ▸ (h.frames_out.subset ⟨hW.1 ▸ hx, hp⟩).1, rfl⟩

/-- A state of a lift of the first web lies in neither box. -/
theorem disjoint_states_boxes {V : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vp.lifts pr) (l : Fin n) :
    V.states l ∩ (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨hp, hB⟩ =>
    h.notMem_boxes_of_boundary hV (V.states_subset hp).1 (V.states_subset hp).2 hB

variable (hj : IsCutMap pr A)
include hj

/-- The pushed web has two more crossings with the wall than the other. -/
theorem crossings_eq [Nonempty (Fin n)] :
    Vm.crossings A = insert (ψd !₂[0, 1 / 2], f (-1 / 2))
      (insert (ψd !₂[0, -1 / 2], f (1 / 2)) (Vp.crossings A)) := by
  obtain ⟨V, hV⟩ := h.liftsM
  obtain ⟨W, hW⟩ := h.liftsP
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
  have hneg : (-(-1 / 2) : ℝ) = 1 / 2 := by norm_num
  have hneg' : (-(1 / 2) : ℝ) = -1 / 2 := by norm_num
  ext q
  constructor
  · rintro ⟨hq, hqA⟩
    obtain ⟨z, t⟩ := q
    obtain ⟨y, rfl⟩ := hj.surjective z
    have hy : (y, t) ∈ V.carrier := (hj.mem_carrier_of_mem_lifts hV).2 hq
    have hb : y ∈ (𝓡∂ 2).boundary S₀ := (hj.mem_boundary_iff y).2 (.inr hqA)
    by_cases hB : (y, t) ∈ Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall
    · rcases hB with hB | hB
      · rcases h.eq_of_mem_boxP hV hy hB hb i with e | e
        · exact .inl ((congrArg (Prod.map pr id) e).trans (h.map_pointP _ _))
        · exact .inr (.inl ((congrArg (Prod.map pr id) e).trans (h.map_pointP _ _)))
      · rcases h.eq_of_mem_boxM hV hy hB hb with e | e
        · exact .inl (((congrArg (Prod.map pr id) e).trans (h.map_pointM _ _)).trans
            (by rw [hneg]))
        · exact .inr (.inl (((congrArg (Prod.map pr id) e).trans (h.map_pointM _ _)).trans
            (by rw [hneg'])))
    · exact .inr (.inr ⟨(hj.mem_carrier_of_mem_lifts hW).1
        ((h.mem_carrier_out hV hW hB).1 hy), hqA⟩)
  · rintro (rfl | rfl | ⟨hq, hqA⟩)
    · exact ⟨h.map_pointP _ _ ▸ (hj.mem_carrier_of_mem_lifts hV).1 (h.pointP_mem hV i).1,
        h.wall _⟩
    · exact ⟨h.map_pointP _ _ ▸ (hj.mem_carrier_of_mem_lifts hV).1 (h.pointP_mem hV i).2,
        h.wall _⟩
    · obtain ⟨z, t⟩ := q
      obtain ⟨y, rfl⟩ := hj.surjective z
      have hy : (y, t) ∈ W.carrier := (hj.mem_carrier_of_mem_lifts hW).2 hq
      have hB := h.notMem_boxes_of_boundary hW hy ((hj.mem_boundary_iff y).2 (.inr hqA))
      exact ⟨(hj.mem_carrier_of_mem_lifts hV).1 ((h.mem_carrier_out hV hW hB).2 hy), hqA⟩

/-- The first web does not cross the wall within the box. -/
theorem point_notMem_crossings {y t : ℝ} (hy : |y| ≤ 3) (ht : |t| ≤ 3) :
    (ψd !₂[0, y], f t) ∉ Vp.crossings A := by
  intro hq
  obtain ⟨W, hW⟩ := h.liftsP
  rw [← h.map_pointP y t] at hq
  have hp := (hj.mem_carrier_of_mem_lifts hW).2 hq.1
  exact h.notMem_boxes_of_boundary hW hp
    ((h.halfDiscP.2.2.2 _).2 (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0)
      (wallLinePoint_val y t)))
    (.inl (mem_image_of_mem _ (wallLinePoint_mem hy ht)))

/-- A point of a lift on the wall component of a box, at a height of the box, lies in that box. -/
theorem consecutive_lift [Nonempty (Fin n)] {V : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vm.lifts pr)
    {ψ : EuclideanHalfSpace 2 → S₀} (hψ : ψ = ψp ∨ ψ = ψm) {p : S₀ × ℝ} (hp : p ∈ V.carrier)
    (hb : p.1 ∈ (𝓡∂ 2).boundary S₀)
    (hcomp : connectedComponentIn ((𝓡∂ 2).boundary S₀) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψ 0))
    (hh : p.2 ∈ f '' Icc (-3) 3) : p ∈ Prod.map ψ f '' standardHalfBall := by
  have h00 : ψp 0 ∈ (𝓡∂ 2).boundary S₀ ∧ ψm 0 ∈ (𝓡∂ 2).boundary S₀ :=
    ⟨(h.halfDiscP.2.2.2 0).2 rfl, (h.halfDiscM.2.2.2 0).2 rfl⟩
  have h0eq : pr (ψp 0) = ψd 0 ∧ pr (ψm 0) = ψd 0 := by
    rw [h.liftP, h.liftM]
    exact ⟨rfl, congrArg ψd neg_zero⟩
  have hψ0 : ψ 0 ∈ (𝓡∂ 2).boundary S₀ ∧ pr (ψ 0) = ψd 0 := by
    rcases hψ with rfl | rfl
    exacts [⟨h00.1, h0eq.1⟩, ⟨h00.2, h0eq.2⟩]
  have hd0 : ψd 0 ∈ A := by
    convert h.wall 0 using 2
    ext l
    fin_cases l <;> simp
  have hpc : pr p.1 ∈ connectedComponentIn A (ψd 0) := by
    rw [← hψ0.2]
    exact hj.map_connectedComponentIn_boundary_subset hψ0.1 (hψ0.2 ▸ hd0)
      ⟨p.1, hcomp ▸ mem_connectedComponentIn hb, rfl⟩
  have hq : Prod.map pr id p ∈ Vm.crossings A :=
    ⟨(hj.mem_carrier_of_mem_lifts hV).1 hp, connectedComponentIn_subset _ _ hpc⟩
  rcases h.consecutive _ hq (connectedComponentIn_eq hpc).symm hh with e | e
  · exact h.mem_box_of_map_eq hj hψ hcomp (by norm_num [abs_le]) (by norm_num [abs_le]) e
  · exact h.mem_box_of_map_eq hj hψ hcomp (by norm_num [abs_le]) (by norm_num [abs_le]) e

/-- **The fold keeps the sum over lifts.** -/
theorem finsum_lifts_eq [T2Space S₀] [Nonempty (Fin n)] {R : Type*} [CommRing R] (v : Rˣ) :
    ∑ᶠ V ∈ Vp.lifts pr, StatedSLnSkein.mk o₀ R v V =
      ∑ᶠ V ∈ Vm.lifts pr, StatedSLnSkein.mk o₀ R v V := by
  classical
  obtain ⟨L, hL⟩ := hj.exists_liftsEquiv h.liftsP
  obtain ⟨L', hL'⟩ := hj.exists_liftsEquiv h.liftsM
  set q₁ : S × ℝ := (ψd !₂[0, 1 / 2], f (-1 / 2))
  set q₂ : S × ℝ := (ψd !₂[0, -1 / 2], f (1 / 2))
  have hq12 : q₁ ≠ q₂ := fun e => by
    have := (strictMono_of_deriv_pos h.height.2).injective (congrArg Prod.snd e)
    norm_num at this
  have hcr := h.crossings_eq hj
  have hq₁ : q₁ ∈ Vm.crossings A := by rw [hcr]; exact .inl rfl
  have hq₂ : q₂ ∈ Vm.crossings A := by rw [hcr]; exact .inr (.inl rfl)
  have hold : ∀ {q}, q ∈ Vp.crossings A → q ∈ Vm.crossings A := fun {q} hq => by
    rw [hcr]; exact .inr (.inr hq)
  have hn₁ : q₁ ∉ Vp.crossings A :=
    h.point_notMem_crossings hj (by norm_num [abs_le]) (by norm_num [abs_le])
  have hn₂ : q₂ ∉ Vp.crossings A :=
    h.point_notMem_crossings hj (by norm_num [abs_le]) (by norm_num [abs_le])
  -- the states of the second web
  let ext : (Vp.crossings A → Fin n) × Fin n × Fin n → Vm.crossings A → Fin n := fun a q =>
    if hq : q.1 ∈ Vp.crossings A then a.1 ⟨q.1, hq⟩ else if q.1 = q₁ then a.2.1 else a.2.2
  have hext : ∀ a, (∀ q, ext a ⟨q.1, hold q.2⟩ = a.1 q) ∧ ext a ⟨q₁, hq₁⟩ = a.2.1 ∧
      ext a ⟨q₂, hq₂⟩ = a.2.2 := fun a => by
    refine ⟨fun q => dif_pos q.2, ?_, ?_⟩
    · simp [ext, hn₁]
    · simp [ext, hn₂, hq12.symm]
  have hbij : Function.Bijective ext := by
    refine ⟨fun a a' he => ?_, fun σ => ⟨(fun q => σ ⟨q.1, hold q.2⟩, σ ⟨q₁, hq₁⟩, σ ⟨q₂, hq₂⟩),
      funext fun ⟨q, hq⟩ => ?_⟩⟩
    · refine Prod.ext (funext fun q => ?_) (Prod.ext ?_ ?_)
      · rw [← (hext a).1 q, ← (hext a').1 q, he]
      · rw [← (hext a).2.1, ← (hext a').2.1, he]
      · rw [← (hext a).2.2, ← (hext a').2.2, he]
    · rw [hcr] at hq
      rcases hq with rfl | rfl | hq'
      · exact (hext _).2.1
      · exact (hext _).2.2
      · exact (hext _).1 ⟨q, hq'⟩
  have hstate : ∀ a l (p : S₀ × ℝ) q (hq : q ∈ Vm.crossings A), Prod.map pr id p = q →
      (p ∈ (L' (ext a)).1.states l ↔ ext a ⟨q, hq⟩ = l) := by
    rintro a l p _ hq rfl
    rw [hL' (ext a) l p hq.2]
    exact ⟨fun ⟨_, e⟩ => e, fun e => ⟨hq, e⟩⟩
  -- the webs without the arc
  have hX : ∀ a : (Vp.crossings A → Fin n) × Fin n × Fin n, ∃ X : FramedWeb (𝓡∂ 2) S₀ n,
      X.frames = (L' (ext a)).1.frames \ pairsOver (Prod.map ψp f '' standardHalfBall) ∧
      X.vertices = (L' (ext a)).1.vertices ∧
      (∀ l, X.states l = (L' (ext a)).1.states l \ Prod.map ψp f '' standardHalfBall) ∧
      StatedSLnSkein.mk o₀ R v (L' (ext a)).1 =
        (if a.2.1 = Fin.rev a.2.2 then (((SLnSkein.wallConst v a.2.2)⁻¹ : Rˣ) : R) else 0) •
          StatedSLnSkein.mk o₀ R v X := by
    intro a
    have hV := (L' (ext a)).2
    refine exists_eq_smul_of_hasPicture_turn h.halfDiscP h.height
      (W := (L' (ext a)).1) (d := !b) ⟨?_, ?_, fun l => ?_⟩ ?_
    · rw [hV.1, h.frames_mp a.2.1 a.2.2]
      congr 1
      refine (inter_eq_left.2 fun y hy => ?_).symm
      obtain ⟨q | q, τ, hτ, c₁, c₂, c₃, -, -, rfl⟩ := mem_iUnion.1 hy
      · exact q.elim0
      · exact modelPoint_mem_standardHalfBall
          ((isTangle_positiveTurn (!b) a.2.2 a.2.1).mem_box_inr q τ hτ)
    · rw [hV.2.1, empty_inter, image_empty]
      exact eq_empty_iff_forall_notMem.2 fun p hp => h.vertices_notMem p hp.1 (.inl hp.2)
    · ext p
      have hdesc : states Fin.elim0 (positiveTurn (!b) a.2.2 a.2.1) l =
          {p | (p = wallLinePoint (1 / 2) (-1 / 2) ∧ a.2.1 = l) ∨
            (p = wallLinePoint (-1 / 2) (1 / 2) ∧ a.2.2 = l)} := by
        rw [states_turn]
        ext z
        constructor
        · rintro ⟨i, hi, rfl⟩
          induction i using Fin.addCases with
          | left i => exact i.elim0
          | right i =>
            rw [Fin.append_right] at hi
            simp only [Fin.append_right]
            cases b <;> fin_cases i <;> simp at hi <;>
              first | exact .inl ⟨rfl, hi⟩ | exact .inr ⟨rfl, hi⟩
        · rintro (⟨rfl, hl⟩ | ⟨rfl, hl⟩)
          · cases b
            · exact ⟨Fin.natAdd 0 1, by simpa [Fin.append_right] using hl,
                by simp [wallLinePoint]⟩
            · exact ⟨Fin.natAdd 0 0, by simpa [Fin.append_right] using hl,
                by simp [wallLinePoint]⟩
          · cases b
            · exact ⟨Fin.natAdd 0 0, by simpa [Fin.append_right] using hl,
                by simp [wallLinePoint]⟩
            · exact ⟨Fin.natAdd 0 1, by simpa [Fin.append_right] using hl,
                by simp [wallLinePoint]⟩
      rw [hdesc]
      constructor
      · rintro ⟨hp, hpB⟩
        obtain ⟨hpc, hb⟩ := (L' (ext a)).1.states_subset hp
        rcases h.eq_of_mem_boxP hV hpc hpB hb a.2.1 with rfl | rfl
        · exact ⟨_, ⟨.inl ⟨rfl, (hext a).2.1.symm.trans
            ((hstate a l _ _ hq₁ (h.map_pointP _ _)).1 hp)⟩,
            wallLinePoint_mem (by norm_num [abs_le]) (by norm_num [abs_le])⟩, rfl⟩
        · exact ⟨_, ⟨.inr ⟨rfl, (hext a).2.2.symm.trans
            ((hstate a l _ _ hq₂ (h.map_pointP _ _)).1 hp)⟩,
            wallLinePoint_mem (by norm_num [abs_le]) (by norm_num [abs_le])⟩, rfl⟩
      · rintro ⟨z, ⟨⟨rfl, hl⟩ | ⟨rfl, hl⟩, hzB⟩, rfl⟩
        · exact ⟨(hstate a l _ _ hq₁ (h.map_pointP _ _)).2 ((hext a).2.1.trans hl),
            mem_image_of_mem _ hzB⟩
        · exact ⟨(hstate a l _ _ hq₂ (h.map_pointP _ _)).2 ((hext a).2.2.trans hl),
            mem_image_of_mem _ hzB⟩
    · rintro p ⟨hp, hpB⟩ hb hcomp hh
      exact hpB (h.consecutive_lift hj hV (.inl rfl) hp hb hcomp hh)
  choose X hXf hXv hXs hXm using hX
  -- the relation of the arc in front of the wall
  have hmove : ∀ σ, StatedSLnSkein.mk o₀ R v (L σ).1 = ∑ k : Fin n,
      (((SLnSkein.wallConst v (Fin.rev k))⁻¹ : Rˣ) : R) •
        StatedSLnSkein.mk o₀ R v (X (σ, k, Fin.rev k)) := by
    intro σ
    refine mk_capNearWall (b := b) ?_
    have hW := (L σ).2
    have hsame : ∀ a : (Vp.crossings A → Fin n) × Fin n × Fin n, a.1 = σ →
        FramedWeb.AgreeOutside (Prod.map ψm f '' standardHalfBall) (L σ).1 (X a) := by
      rintro a rfl
      have hV := (L' (ext a)).2
      refine ⟨?_, ?_, fun l => ?_⟩
      · rw [hW.1, hXf, hV.1]
        ext x
        constructor
        · rintro ⟨hx, hxm⟩
          have hxp : x ∉ pairsOver (Prod.map ψp f '' standardHalfBall) :=
            fun hh => (h.frames_pp.subset ⟨hx, hh⟩).elim
          exact ⟨⟨(h.frames_out.subset ⟨hx, fun hh => hh.elim hxp hxm⟩).1, hxp⟩, hxm⟩
        · rintro ⟨⟨hx, hxp⟩, hxm⟩
          exact ⟨(h.frames_out.superset ⟨hx, fun hh => hh.elim hxp hxm⟩).1, hxm⟩
      · rw [hW.2.1, hXv, hV.2.1, h.vertices_eq]
      · rw [hXs]
        ext p
        constructor
        · rintro ⟨hp, hpm⟩
          obtain ⟨hpc, hb⟩ := (L a.1).1.states_subset hp
          have hno := h.notMem_boxes_of_boundary hW hpc hb
          refine ⟨⟨?_, fun hh => hno (.inl hh)⟩, hpm⟩
          rcases (hj.mem_boundary_iff p.1).1 hb with hb' | hA
          · exact (hV.2.2.1 l p hb').2 (h.states_eq ▸ (hW.2.2.1 l p hb').1 hp)
          · obtain ⟨hc, hl⟩ := (hL a.1 l p hA).1 hp
            exact (hstate a l p _ (hold hc) rfl).2 (((hext a).1 ⟨_, hc⟩).trans hl)
        · rintro ⟨⟨hp, hpp⟩, hpm⟩
          obtain ⟨hpc, hb⟩ := (L' (ext a)).1.states_subset hp
          refine ⟨?_, hpm⟩
          rcases (hj.mem_boundary_iff p.1).1 hb with hb' | hA
          · exact (hW.2.2.1 l p hb').2 (h.states_eq.symm ▸ (hV.2.2.1 l p hb').1 hp)
          · have hc : Prod.map pr id p ∈ Vp.crossings A :=
              ⟨(hj.mem_carrier_of_mem_lifts hW).1
                ((h.mem_carrier_out hV hW (fun hh => hh.elim hpp hpm)).1 hpc), hA⟩
            refine (hL a.1 l p hA).2 ⟨hc, ?_⟩
            rw [← (hext a).1 ⟨_, hc⟩]
            exact (hstate a l p _ (hold hc) rfl).1 hp
    refine ⟨ψm, f, h.halfDiscM, h.height, ?_, ?_, ?_⟩
    · rintro (_ | k)
      · refine ⟨?_, ?_, fun l => ?_⟩
        · show (L σ).1.frames ∩ _ = _
          rw [hW.1]
          exact h.frames_pm
        · show (L σ).1.vertices ∩ _ = _
          rw [hW.2.1, empty_inter, image_empty]
          exact eq_empty_iff_forall_notMem.2 fun p hp =>
            h.vertices_notMem p (h.vertices_eq ▸ hp.1) (.inr hp.2)
        · show (L σ).1.states l ∩ _ = Prod.map ψm f '' (∅ ∩ standardHalfBall)
          rw [empty_inter, image_empty]
          exact eq_empty_iff_forall_notMem.2 fun p hp =>
            (h.disjoint_states_boxes hW l).subset ⟨hp.1, .inr hp.2⟩
      · set a : (Vp.crossings A → Fin n) × Fin n × Fin n := (σ, k, Fin.rev k) with ha
        have hV := (L' (ext a)).2
        refine ⟨?_, ?_, fun l => ?_⟩
        · show (X a).frames ∩ _ = _
          rw [hXf, hV.1]
          refine Eq.trans ?_ h.frames_mm
          ext x
          exact ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1,
            fun hh' => Set.disjoint_left.1 h.disjoint_boxes hh' hh.2⟩, hh.2⟩⟩
        · show (X a).vertices ∩ _ = _
          rw [hXv, hV.2.1, empty_inter, image_empty]
          exact eq_empty_iff_forall_notMem.2 fun p hp => h.vertices_notMem p hp.1 (.inr hp.2)
        · show (X a).states l ∩ _ = Prod.map ψm f '' (wallStates ![k, Fin.rev k] l ∩ _)
          rw [hXs]
          have hwp : ∀ i : Fin 2, wallPoint (strandPos 2 i) =
              ![wallLinePoint (-1 / 2) (-1 / 2), wallLinePoint (1 / 2) (1 / 2)] i := by
            intro i
            fin_cases i <;> norm_num [strandPos, wallPoint, halfPoint, wallLinePoint, modelPoint]
          have e1 : ∀ y t, Prod.map pr id (Prod.map ψm f (wallLinePoint y t)) =
              (ψd !₂[0, -y], f t) := h.map_pointM
          ext p
          constructor
          · rintro ⟨⟨hp, -⟩, hpB⟩
            obtain ⟨hpc, hb⟩ := (L' (ext a)).1.states_subset hp
            rcases h.eq_of_mem_boxM hV hpc hpB hb with rfl | rfl
            · refine ⟨_, ⟨⟨0, ?_, (hwp 0).symm⟩,
                wallLinePoint_mem (by norm_num [abs_le]) (by norm_num [abs_le])⟩, rfl⟩
              exact (hext a).2.1.symm.trans
                ((hstate a l _ _ hq₁ ((e1 _ _).trans (by norm_num [q₁]))).1 hp)
            · refine ⟨_, ⟨⟨1, ?_, (hwp 1).symm⟩,
                wallLinePoint_mem (by norm_num [abs_le]) (by norm_num [abs_le])⟩, rfl⟩
              exact (hext a).2.2.symm.trans
                ((hstate a l _ _ hq₂ ((e1 _ _).trans (by norm_num [q₂]))).1 hp)
          · rintro ⟨z, ⟨⟨i, hi, rfl⟩, hzB⟩, rfl⟩
            rw [hwp i] at hzB ⊢
            refine ⟨⟨?_, Set.disjoint_right.1 h.disjoint_boxes (mem_image_of_mem _ hzB)⟩,
              mem_image_of_mem _ hzB⟩
            fin_cases i
            · exact (hstate a l _ _ hq₁ ((e1 _ _).trans (by norm_num [q₁]))).2
                ((hext a).2.1.trans hi)
            · exact (hstate a l _ _ hq₂ ((e1 _ _).trans (by norm_num [q₂]))).2
                ((hext a).2.2.trans hi)
    · rintro (_ | k) (_ | k')
      · exact ⟨rfl, rfl, fun _ => rfl⟩
      · exact hsame _ rfl
      · obtain ⟨e1, e2, e3⟩ := hsame (σ, k, Fin.rev k) rfl
        exact ⟨e1.symm, e2.symm, fun l => (e3 l).symm⟩
      · obtain ⟨e1, e2, e3⟩ := hsame (σ, k, Fin.rev k) rfl
        obtain ⟨d1, d2, d3⟩ := hsame (σ, k', Fin.rev k') rfl
        exact ⟨e1.symm.trans d1, e2.symm.trans d2, fun l => (e3 l).symm.trans (d3 l)⟩
    · have hV := (L' (ext (σ, Classical.arbitrary (Fin n), Classical.arbitrary (Fin n)))).2
      have key : ∀ p ∈ (L' (ext (σ, Classical.arbitrary (Fin n),
            Classical.arbitrary (Fin n)))).1.carrier,
          p ∉ Prod.map ψm f '' standardHalfBall → p.1 ∈ (𝓡∂ 2).boundary S₀ →
          connectedComponentIn ((𝓡∂ 2).boundary S₀) p.1 =
            connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψm 0) →
          p.2 ∉ Icc (f (-1)) (f 1) := by
        intro p hp hpm hb hc hh
        refine hpm (h.consecutive_lift hj hV (.inr rfl) hp hb hc ?_)
        have hm := strictMono_of_deriv_pos h.height.2
        exact intermediate_value_Icc (by norm_num) h.height.1.continuous.continuousOn
          ⟨(hm.monotone (by norm_num : (-3 : ℝ) ≤ -1)).trans hh.1,
            hh.2.trans (hm.monotone (by norm_num : (1 : ℝ) ≤ 3))⟩
      rintro (_ | k) p ⟨hp, hpm⟩ hb hc _ rfl _ rfl
      · refine key p ?_ hpm hb hc
        exact (h.mem_carrier_out hV hW (h.notMem_boxes_of_boundary hW hp hb)).2 hp
      · refine key p ?_ hpm hb hc
        obtain ⟨x, hx, rfl⟩ := hp
        replace hx : x ∈ (X (σ, k, Fin.rev k)).frames := hx
        rw [hXf, (L' (ext (σ, k, Fin.rev k))).2.1] at hx
        exact ⟨x, hV.1 ▸ hx.1, rfl⟩
  -- the sums
  have hfin := (hj.finite_crossings h.liftsP).to_subtype
  have := Fintype.ofFinite (Vp.crossings A)
  have := (hj.finite_crossings h.liftsM).to_subtype
  rw [← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem,
    ← finsum_comp_equiv L, ← finsum_comp_equiv ((Equiv.ofBijective ext hbij).trans L'),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hmove σ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (Fin.rev k)]
  · show _ = StatedSLnSkein.mk o₀ R v (L' (ext (σ, k, Fin.rev k))).1
    rw [hXm, if_pos (Fin.rev_rev k).symm]
  · intro j _ hj'
    show StatedSLnSkein.mk o₀ R v (L' (ext (σ, k, j))).1 = 0
    rw [hXm, if_neg fun e : k = Fin.rev j => hj' (by rw [e, Fin.rev_rev]), zero_smul]
  · exact fun hk => absurd (Finset.mem_univ _) hk

end IsFoldPair

end StatedSLnSkein

end Skein
