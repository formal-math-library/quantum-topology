/-
The standard curves of a vertex in the two half-boxes at a wall.
-/
import Canon.Lemmas.Skein.SLnCut.FoldPicture
import Canon.Lemmas.Skein.SLnCut.VertexCurves
import Canon.Lemmas.Skein.SLnCut.VertexSum

/-!
# The standard curves of a vertex in the two half-boxes

In coordinates `(x, y, h)` in which the wall is `x = 0` the edges of a vertex fan out towards
positive `x`, either from in front of the wall or from behind it, crossing it at different
heights.  Both families are graphs over `x`.  The box around the vertex is cut by the
wall into two halves: the first family gives the vertex in front of the wall in one half and
nothing in the other, the second `n` strands ending on the wall in one half and a star in the
other.

## Main definitions

* `Skein.SLnCut.sideRays`: the oriented framed points of a family of curves in one half.

## Main results

* `Skein.SLnCut.sideRays_vertexFront_one`, `Skein.SLnCut.sideRays_vertexFront_neg_one`.
* `Skein.SLnCut.sideRays_vertexBehind_one`, `Skein.SLnCut.sideRays_vertexBehind_neg_one`.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein.SLnCut

open WallTangle WebPicture

variable {n : ℕ}

/-- The curves in front of the wall are smooth. -/
theorem contDiff_vertexFront (i : Fin n) : ContDiff ℝ ∞ (vertexFront i) := by
  rw [contDiff_euclidean]
  intro l
  fin_cases l
  · exact contDiff_id
  · exact contDiff_const.mul (contDiff_fan.comp (contDiff_id.sub contDiff_const))
  · exact contDiff_const

/-- The curves from behind the wall are smooth. -/
theorem contDiff_vertexBehind (i : Fin n) : ContDiff ℝ ∞ (vertexBehind i) := by
  have hy : ContDiff ℝ ∞ fun x => strandPos n i * fan (x + 1) :=
    contDiff_const.mul (contDiff_fan.comp (contDiff_id.add contDiff_const))
  rw [contDiff_euclidean]
  intro l
  fin_cases l
  · exact contDiff_id
  · exact hy
  · exact hy.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The fan keeps the positions within `1`. -/
theorem abs_strandPos_mul_fan_le_one (i : Fin n) {u : ℝ} (hu : 0 ≤ u) :
    |strandPos n i * fan u| ≤ 1 := by
  have := abs_neg_strandPos_mul_le i (fan_mem hu)
  rwa [neg_mul, abs_neg] at this

/-- From `1` on a curve in front is in the cube exactly up to `3`. -/
theorem vertexFront_mem_foldCube_iff (i : Fin n) {x : ℝ} (hx : 1 ≤ x) :
    vertexFront i x ∈ foldCube ↔ x ≤ 3 := by
  simp only [foldCube, mem_ofPred_eq, vertexFront, Fin.forall_fin_succ]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
  refine ⟨fun h => (abs_le.1 h.1).2, fun h => ⟨abs_le.2 ⟨?_, h⟩, ?_, ?_⟩⟩
  · show -3 ≤ x
    linarith
  · exact (abs_strandPos_mul_fan_le_one i (sub_nonneg.2 hx)).trans (by norm_num)
  · show |(0 : ℝ)| ≤ 3
    norm_num

/-- From `-1` on a curve from behind is in the cube exactly up to `3`. -/
theorem vertexBehind_mem_foldCube_iff (i : Fin n) {x : ℝ} (hx : -1 ≤ x) :
    vertexBehind i x ∈ foldCube ↔ x ≤ 3 := by
  have h1 : |strandPos n i * fan (x + 1)| ≤ 3 :=
    (abs_strandPos_mul_fan_le_one i (by linarith)).trans (by norm_num)
  have h2 : |strandPos n i * fan (x + 1) * smoothTransition (5 / 2 - x)| ≤ 3 := by
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans h1
  simp only [foldCube, mem_ofPred_eq, vertexBehind, Fin.forall_fin_succ]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
  exact ⟨fun h => (abs_le.1 h.1).2,
    fun h => ⟨abs_le.2 ⟨show -3 ≤ x by linarith, h⟩, h1, h2⟩⟩

/-- The oriented framed points of the parts of the curves `M i`, run through at the times in `K`
and directed by `r`, in the half `0 ≤ ε x` of the box, in the coordinates of this half. -/
def sideRays {ι : Type*} (ε r : ℝ) (K : Set ℝ) (M : ι → ℝ → Coords) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  ⋃ i, ⋃ u ∈ {u ∈ K | M i u ∈ foldCube ∧ 0 ≤ ε * M i u 0},
    upPairs (sideVec ε (M i u)) (r • deriv (fun u => sideVec ε (M i u)) u)

/-- Increasing changes of time on a set without isolated directions. -/
theorem biUnion_upPairs_of_eqOn {g h : ℝ → ModelVec} {k : ℝ → ℝ} {s s' : Set ℝ} {σ : ℝ}
    (himg : k '' s = s') (hs : UniqueDiffOn ℝ s) (hk : Differentiable ℝ k)
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (heq : EqOn g (h ∘ k) s)
    (hpos : ∀ u ∈ s, 0 < deriv k u) :
    ⋃ u ∈ s, upPairs (g u) (σ • deriv g u) = ⋃ t ∈ s', upPairs (h t) (σ • deriv h t) := by
  rw [← himg, biUnion_image]
  refine iUnion₂_congr fun u hu => ?_
  have hd : deriv g u = deriv k u • deriv h (k u) :=
    (hs u hu).eq_deriv _ (hg u).hasDerivAt.hasDerivWithinAt
      ((((hh (k u)).hasDerivAt).scomp u (hk u).hasDerivAt).hasDerivWithinAt.congr heq (heq hu))
  rw [hd, smul_comm, upPairs_smul _ _ (hpos u hu), heq hu]
  rfl

/-- The edges in front of the wall do not meet the half behind it. -/
theorem sideRays_vertexFront_neg_one (r : ℝ) :
    sideRays (-1) r (Ici 1) (vertexFront : Fin n → ℝ → Coords) = ∅ := by
  simp only [sideRays, iUnion_eq_empty]
  rintro i x ⟨hx, -, h⟩
  rw [show vertexFront i x 0 = x from rfl] at h
  linarith [mem_Ici.1 hx]

/-- The edges in front of the wall are the vertex in front of it. -/
theorem sideRays_vertexFront_one (n : ℕ) (b : Bool) :
    sideRays 1 (bif b then 1 else -1) (Ici 1) (vertexFront : Fin n → ℝ → Coords) =
      vertexNearWall n b ∩ pairsOver standardHalfBall := by
  have hd : ∀ i, Differentiable ℝ (vertexPoint n i) := fun i =>
    (contDiff_vertexPoint n i).differentiable (by simp)
  have hpic : vertexNearWall n b = ⋃ i, ⋃ t ∈ Ici (1 : ℝ),
      upPairs (vertexPoint n i t) ((bif b then (1 : ℝ) else -1) • deriv (vertexPoint n i) t) := by
    ext x
    simp only [vertexNearWall, mem_oriented_iff,
      show ∀ i, halfCurve (fun t => t) (fun t => strandPos n i * fan (t - 1)) (fun _ => 0) =
        modelCurve (vertexPoint n i) fun _ => (0, 1) from fun i => rfl,
      fun i => framedPoints_modelCurve_up (g := vertexPoint n i) (g' := deriv (vertexPoint n i))
        (fun t _ => (hd i t).hasDerivAt.hasDerivWithinAt)
        (fun t ht => zero_le_one.trans (mem_Ici.1 ht)) (uniqueDiffOn_Ici 1),
      mem_iUnion, ← oriented_upPairs]
  have hfun : ∀ i : Fin n, (fun x => sideVec 1 (vertexFront i x)) = vertexPoint n i := fun i => by
    funext x
    simp [sideVec_apply, vertexFront, vertexPoint]
  rw [hpic, iUnion_inter, sideRays]
  refine iUnion_congr fun i => ?_
  rw [biUnion_upPairs_inter_pairsOver, ← hfun i]
  rw [show {x ∈ Ici (1 : ℝ) | vertexFront i x ∈ foldCube ∧ 0 ≤ 1 * vertexFront i x 0} =
    {x ∈ Ici (1 : ℝ) | modelPoint (sideVec 1 (vertexFront i x)) ∈ standardHalfBall} from ?_]
  ext x
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ?_⟩
  · have := (vertexPoint_mem_box i
      ⟨h.1, (vertexFront_mem_foldCube_iff i h.1).1 h.2.1⟩)
    rw [← hfun i] at this
    exact StatedSLnSkein.modelPoint_mem_standardHalfBall this
  · obtain ⟨h1, h2⟩ := h
    have h0 : 0 ≤ (sideVec 1 (vertexFront i x)).1 0 := by
      simpa [sideVec_apply, vertexFront] using zero_le_one.trans (mem_Ici.1 h1)
    rw [modelPoint_mem_standardHalfBall_iff h0 (abs_one (α := ℝ)),
      sideCoords_sideVec (one_mul 1)] at h2
    exact ⟨h1, h2, by simpa [vertexFront] using zero_le_one.trans (mem_Ici.1 h1)⟩

/-- The edges from behind the wall are strands ending on it in the half in front of it. -/
theorem sideRays_vertexBehind_one (n : ℕ) (b : Bool) :
    sideRays 1 (bif b then 1 else -1) (Ici (-1)) (vertexBehind : Fin n → ℝ → Coords) =
      WebPicture.wallStrands n b ∩ pairsOver standardHalfBall := by
  have hpic : WebPicture.wallStrands n b = ⋃ i, oriented b
      (WebPicture.wallStrand (strandPos n i) (strandPos n i) (strandPos n i)) := by
    ext x
    simp only [WebPicture.wallStrands, mem_oriented_iff, mem_iUnion]
  rw [hpic, iUnion_inter, sideRays]
  refine iUnion_congr fun i => ?_
  rw [oriented_wallStrand, biUnion_upPairs_inter_pairsOver]
  have hset : {x ∈ Ici (-1 : ℝ) | vertexBehind i x ∈ foldCube ∧ 0 ≤ 1 * vertexBehind i x 0} =
      Icc 0 3 := by
    ext x
    refine ⟨fun h => ⟨by simpa [vertexBehind] using h.2.2,
      (vertexBehind_mem_foldCube_iff i h.1).1 h.2.1⟩, fun h =>
      ⟨le_trans (by norm_num) h.1,
        (vertexBehind_mem_foldCube_iff i (le_trans (by norm_num) h.1)).2 h.2,
        by simpa [vertexBehind] using h.1⟩⟩
  have habs : |strandPos n i| ≤ 3 := (abs_strandPos_lt_one i).le.trans (by norm_num)
  have hset' : {t ∈ Ici (0 : ℝ) | modelPoint
      (wallStrandPoint (strandPos n i) (strandPos n i) (strandPos n i) t) ∈ standardHalfBall} =
      Icc 0 3 := by
    ext t
    exact ⟨fun h => ⟨h.1, (modelPoint_wallStrandPoint_mem habs habs h.1).1 h.2⟩,
      fun h => ⟨h.1, (modelPoint_wallStrandPoint_mem habs habs h.1).2 h.2⟩⟩
  rw [hset, hset']
  refine biUnion_upPairs_of_eqOn (k := id) (image_id _) (uniqueDiffOn_Icc three_pos)
    differentiable_id ((sideVec 1).differentiable.comp
      ((contDiff_vertexBehind i).differentiable (by simp)))
    ((contDiff_wallStrandPoint _ _ _).differentiable (by simp)) (fun x hx => ?_) fun x _ => by simp
  simp [sideVec_apply, vertexBehind, wallStrandPoint,
    fan_of_one_le (show 1 ≤ x + 1 by linarith [hx.1])]

/-- The edges from behind the wall are a star in the half behind it. -/
theorem sideRays_vertexBehind_neg_one (n : ℕ) (b : Bool) (st : Fin n → Fin n) :
    sideRays (-1) (bif b then 1 else -1) (Ici (-1)) (vertexBehind : Fin n → ℝ → Coords) =
      WallTangle.frames (starTangle n (!b) st) := by
  have hF := isFan_starCurve n
  rw [starTangle, frames_band hF.deriv fun a u hu => hF.zero_le a hu, sideRays]
  refine iUnion_congr fun i => ?_
  have hset : {x ∈ Ici (-1 : ℝ) | vertexBehind i x ∈ foldCube ∧ 0 ≤ -1 * vertexBehind i x 0} =
      Icc (-1) 0 := by
    ext x
    refine ⟨fun h => ⟨h.1, by simpa [vertexBehind] using h.2.2⟩,
      fun h => ⟨h.1, (vertexBehind_mem_foldCube_iff i h.1).2 (h.2.trans three_pos.le),
        by simpa [vertexBehind] using h.2⟩⟩
  have hsign : bandSign (!b) = bif b then 1 else -1 := by cases b <;> rfl
  rw [hset, hsign]
  simp only [← (hF.deriv i _).deriv]
  refine biUnion_upPairs_of_eqOn (k := fun x => x + 1) ?_ (uniqueDiffOn_Icc (by norm_num))
    (differentiable_id.add_const 1) ((sideVec (-1)).differentiable.comp
      ((contDiff_vertexBehind i).differentiable (by simp)))
    (fun u => (hF.deriv i u).differentiableAt) (fun x hx => ?_) fun x _ => by simp
  · rw [Set.image_add_const_Icc]
    norm_num
  · simp [sideVec_apply, vertexBehind,
      smoothTransition.one_of_one_le (show 1 ≤ 5 / 2 - x by linarith [hx.2])]

end Skein.SLnCut
