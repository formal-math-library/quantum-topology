/-
The sums over lifts before and after a vertex crosses the wall.
-/
import Canon.Lemmas.Skein.SLnCut.FoldSum
import Canon.Lemmas.Skein.SLnCut.PictureRemoval
import Canon.Lemmas.Skein.SLnCut.VertexExpansion

/-!
# The sum over lifts at a vertex in standard form

Let a surface be cut along a wall.  In a chart of the wall one web has a vertex in front of the
wall, the other the vertex pushed through the wall, and outside the chart they are equal.  The
lifts of the second web have `n` more states; in the cut surface each is a removable star at one
side and `n` strands at the other, and the relation of a vertex in front of a wall says that the
two sums over lifts are equal.

## Main results

* `Skein.StatedSLnSkein.exists_eq_smul_of_hasPicture_star`: the removal of a star.
* `Skein.StatedSLnSkein.IsVertexPair`: the two webs, described in the cut surface.
* `Skein.StatedSLnSkein.IsVertexPair.finsum_lifts_eq`: their sums over lifts are equal.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

noncomputable section

namespace Skein

open WallTangle WebPicture

/-- The positions of the strands lie within three of zero. -/
theorem abs_strandPos_le_three {n : ℕ} (i : Fin n) : |strandPos n i| ≤ 3 :=
  (abs_strandPos_lt_one i).le.trans (by norm_num)

/-- The edges of the star. -/
theorem isFan_starCurve (n : ℕ) :
    IsFan (fun (a : Fin n) u =>
        ((!₂[1 - u, -strandPos n a * fan u], strandPos n a * fan u) : ModelVec))
      (fun a u => ((!₂[-1, -strandPos n a * deriv fan u],
        deriv (fun u => strandPos n a * fan u) u) : ModelVec)) := by
  have h := isFan_ray (m := n) (c := 1) (y₀ := 0) (φ := fan)
    (H := fun a u => strandPos n a * fan u) ⟨one_pos, by norm_num⟩
    (neg_injective.comp (strandPos_injective n)) contDiff_fan fan_zero (fun u hu => fan_pos hu.1)
    (by rw [hasDerivAt_fan_zero.deriv]; exact one_ne_zero)
    (fun a => contDiff_const.mul contDiff_fan)
    (fun a a' => by simp [fan_zero])
    (fun a a' e => strandPos_injective n (by simpa [fan_of_one_le le_rfl] using e))
    (fun a u hu => by
      rw [zero_add]
      exact (abs_neg_strandPos_mul_le a (fan_mem hu.1)).trans (by norm_num))
    fun a u hu => by
      have := abs_neg_strandPos_mul_le a (fan_mem hu.1)
      rw [neg_mul, abs_neg] at this
      linarith
  convert h using 1
  · funext a u
    simp [rayCurve]
  · rfl

/-- The points of the strands at a wall which lie on the wall. -/
theorem exists_eq_wallLinePoint_of_mem_wallStrands {n : ℕ} {b : Bool}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hx : x ∈ WebPicture.wallStrands n b) (h0 : x.1.1.1 0 = 0) :
    ∃ i, x.1 = wallLinePoint (strandPos n i) (strandPos n i) := by
  rw [WebPicture.wallStrands, mem_oriented_iff] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact ⟨i, eq_wallLinePoint_of_mem_oriented_wallStrand (mem_oriented_iff.2 hi) h0⟩

/-- The edges of a vertex in front of a wall do not meet it. -/
theorem pos_of_mem_vertexNearWall {n : ℕ} {b : Bool}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hx : x ∈ vertexNearWall n b) : 0 < x.1.1.1 0 := by
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ ⋃ i : Fin n, framedPoints
      (halfCurve (fun t => t) (fun t => strandPos n i * fan (t - 1)) fun _ => 0) (Ici 1),
      y.1 = x.1 := by
    cases b
    · exact ⟨_, hx, rfl⟩
    · exact ⟨_, hx, rfl⟩
  obtain ⟨i, t, ht, a, c, d, -, -, rfl⟩ := mem_iUnion.1 hy
  rw [← hxy]
  refine lt_of_lt_of_le one_pos ?_
  show 1 ≤ (halfPoint t (strandPos n i * fan (t - 1))).1 0
  rw [show (halfPoint t (strandPos n i * fan (t - 1))).1 =
    (!₂[t, strandPos n i * fan (t - 1)] : EuclideanSpace ℝ (Fin 2)) from congrArg Prod.fst
      (coe_modelPoint (x := (!₂[t, strandPos n i * fan (t - 1)], 0))
        (zero_le_one.trans (mem_Ici.1 ht)))]
  exact mem_Ici.1 ht

/-- A point of the wall is the point of the wall line at equal coordinates. -/
theorem wallPoint_eq_wallLinePoint (y : ℝ) : wallPoint y = wallLinePoint y y := by
  simp [wallPoint, wallLinePoint, modelPoint, halfPoint]

namespace StatedSLnSkein

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {pr : S₀ → S} {A : Set S}
  {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}

/-- **A star cut out of a web.**  A web which shows a star in a half-box at a wall, and no other
end at the heights of the box there, is the coefficient of the vertex relation times the web without
the star. -/
theorem exists_eq_smul_of_hasPicture_star [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
    {R : Type*} [CommRing R] {v : Rˣ} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) (hn : 0 < n)
    {W : FramedWeb (𝓡∂ 2) S n} {d : Bool} {st : Fin n → Fin n}
    (hpic : W.HasPicture (Prod.map ψ f) standardHalfBall
      (WallTangle.frames (starTangle n d st)) (WallTangle.vertices Fin.elim0 (starTangle n d st))
      (WallTangle.states Fin.elim0 (starTangle n d st)))
    (hcons : ∀ p ∈ W.carrier \ Prod.map ψ f '' standardHalfBall, p.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
      p.2 ∉ f '' Icc (-3) 3) :
    ∃ X : FramedWeb (𝓡∂ 2) S n,
      X.frames = W.frames \ pairsOver (Prod.map ψ f '' standardHalfBall) ∧
      X.vertices = W.vertices \ Prod.map ψ f '' standardHalfBall ∧
      (∀ k, X.states k = W.states k \ Prod.map ψ f '' standardHalfBall) ∧
      mk o R v W = (∑ σ : Equiv.Perm (Fin n),
        if st = (fun a => σ (Fin.rev a)) then vertexWeight v σ else 0) • mk o R v X := by
  have hT : IsTangle Fin.elim0 Fin.elim0 (starTangle n d st) := isTangle_starTangle st
  have hlt : ∀ q, ∀ τ ∈ Icc (0 : ℝ) 1, (∀ l, |((starTangle n d st).pos q τ).1 l| < 3) ∧
      |((starTangle n d st).pos q τ).2| < 3 := by
    rintro (i | a) τ hτ
    · exact i.elim0
    have hu := depth_mem (b := d) hτ
    have hy := abs_neg_strandPos_mul_le a (fan_mem hu.1)
    refine ⟨fun l => ?_, ?_⟩
    · fin_cases l
      · show |1 - depth d τ| < 3
        rw [abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      · exact hy.trans_lt (by norm_num)
    · show |strandPos n a * fan (depth d τ)| < 3
      rw [neg_mul, abs_neg] at hy
      linarith
  have hreach : ∀ q, ∃ c, ((starTangle n d st).endPos (q, c)).1 0 = 0 := by
    rintro (i | a)
    · exact i.elim0
    refine ⟨!d, ?_⟩
    show 1 - depth d (endTime !d) = (0 : ℝ)
    cases d <;> simp [depth, endTime]
  obtain ⟨nC, nE, c, e, s, hbase, hof, hov, hos, hplug⟩ := exists_plug_eq_of_hasPicture
    (T := starTangle n d st) hψ hf hT hlt hreach hpic hcons
  have h₀ : IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2) Fin.elim0
      (bandTangle d (fun a : Fin 0 => nestArc a) Fin.elim0 Fin.elim0 : Data n 0 0) :=
    (isArcs_nest 0).isTangle
  refine ⟨hbase.plug s h₀, ?_, ?_, fun k => ?_, ?_⟩
  · show webFrames c _ = _
    rw [hbase.webFrames_plug h₀, ← hof]
    simp [WallTangle.frames]
  · show webVertices _ = _
    rw [hbase.webVertices_plug h₀, ← hov]
    simp [WallTangle.vertices]
  · show webStates _ _ k = _
    rw [hbase.webStates_plug h₀, ← hos]
    simp [WallTangle.states]
  · have hT' : IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2) Fin.elim0
        (starTangle n d st) := isTangle_starTangle st
    rw [← hplug hT']
    exact hbase.mk_plug_star hn s hT' h₀

/-- The webs `Vp` and `Vm` of the glued surface are the two members of a vertex crossing the wall
in standard form, seen in the cut surface: in the half-discs `ψp` and `ψm` over the two halves of
the wall disc `ψd` the preimage of `Vp` is the vertex in front of the wall and nothing, that of
`Vm` is `n` strands ending on the wall and the star, and they agree elsewhere. -/
structure IsVertexPair (pr : S₀ → S) (A : Set S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
    (ψd : EuclideanSpace ℝ (Fin 2) → S) (ψp ψm : EuclideanHalfSpace 2 → S₀) (f : ℝ → ℝ)
    (b : Bool) (Vp Vm : FramedWeb (𝓡∂ 2) S n) : Prop
    extends IsWallDiscPair pr A o₀ ψd ψp ψm f where
  /-- The first web has lifts. -/
  liftsP : (Vp.lifts pr).Nonempty
  /-- The second web has lifts. -/
  liftsM : (Vm.lifts pr).Nonempty
  /-- The first web is the vertex in front of the wall in the first half-box. -/
  frames_pp : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) ⁻¹' Vp.frames ∩
      pairsOver (Prod.map ψp f '' standardHalfBall) =
    tangentPairMap (Prod.map ψp f) '' (vertexNearWall n b ∩ pairsOver standardHalfBall)
  /-- The first web does not meet the second half-box. -/
  frames_pm : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) ⁻¹' Vp.frames ∩
    pairsOver (Prod.map ψm f '' standardHalfBall) = ∅
  /-- The second web is strands ending on the wall in the first half-box. -/
  frames_mp : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) ⁻¹' Vm.frames ∩
      pairsOver (Prod.map ψp f '' standardHalfBall) =
    tangentPairMap (Prod.map ψp f) '' (WebPicture.wallStrands n b ∩ pairsOver standardHalfBall)
  /-- The second web is the star in the second half-box. -/
  frames_mm : ∀ st : Fin n → Fin n,
    tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) ⁻¹' Vm.frames ∩
      pairsOver (Prod.map ψm f '' standardHalfBall) =
    tangentPairMap (Prod.map ψm f) '' WallTangle.frames
      (starTangle n (!b) st)
  /-- Outside the two half-boxes the webs are equal. -/
  frames_out : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) ⁻¹' Vp.frames \
      pairsOver (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) =
    tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) ⁻¹' Vm.frames \
      pairsOver (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall)
  /-- The first web has its vertex in the first half-box. -/
  vertices_pp : Prod.map pr (id : ℝ → ℝ) ⁻¹' Vp.vertices ∩ Prod.map ψp f '' standardHalfBall =
    {Prod.map ψp f (halfPoint 1 0, 0)}
  /-- The first web has no vertex in the second half-box. -/
  vertices_pm :
    Prod.map pr (id : ℝ → ℝ) ⁻¹' Vp.vertices ∩ Prod.map ψm f '' standardHalfBall = ∅
  /-- The second web has no vertex in the first half-box. -/
  vertices_mp :
    Prod.map pr (id : ℝ → ℝ) ⁻¹' Vm.vertices ∩ Prod.map ψp f '' standardHalfBall = ∅
  /-- The second web has its vertex in the second half-box. -/
  vertices_mm : Prod.map pr (id : ℝ → ℝ) ⁻¹' Vm.vertices ∩ Prod.map ψm f '' standardHalfBall =
    {Prod.map ψm f (halfPoint 1 0, 0)}
  /-- Outside the two half-boxes the webs have the same vertices. -/
  vertices_out : Prod.map pr (id : ℝ → ℝ) ⁻¹' Vp.vertices \
      (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) =
    Prod.map pr (id : ℝ → ℝ) ⁻¹' Vm.vertices \
      (Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall)
  /-- The webs have the same end points with the same states. -/
  states_eq : Vp.states = Vm.states
  /-- Only the crossings of the edges of the vertex are at the heights of the boxes. -/
  consecutive : ∀ q ∈ Vm.crossings A,
    connectedComponentIn A q.1 = connectedComponentIn A (ψd 0) → q.2 ∈ f '' Icc (-3) 3 →
    ∃ i, q = (ψd !₂[0, strandPos n i], f (strandPos n i))

namespace IsVertexPair

variable {ψd : EuclideanSpace ℝ (Fin 2) → S} {ψp ψm : EuclideanHalfSpace 2 → S₀} {f : ℝ → ℝ}
  {b : Bool} {Vp Vm : FramedWeb (𝓡∂ 2) S n}

variable (h : IsVertexPair pr A o₀ ψd ψp ψm f b Vp Vm)
include h

/-- The points of the second web over the boundary in the first half-box. -/
theorem eq_of_mem_boxP {V : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vm.lifts pr) {p : S₀ × ℝ}
    (hp : p ∈ V.carrier) (hpB : p ∈ Prod.map ψp f '' standardHalfBall)
    (hb : p.1 ∈ (𝓡∂ 2).boundary S₀) :
    ∃ i, p = Prod.map ψp f (wallLinePoint (strandPos n i) (strandPos n i)) := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [hV.1] at hx
  obtain ⟨y, ⟨hy, -⟩, rfl⟩ := h.frames_mp.subset ⟨hx, hpB⟩
  obtain ⟨i, hi⟩ :=
    exists_eq_wallLinePoint_of_mem_wallStrands hy ((h.halfDiscP.2.2.2 _).1 hb)
  exact ⟨i, congrArg (Prod.map ψp f) hi⟩

/-- The points of the second web over the boundary in the second half-box. -/
theorem eq_of_mem_boxM {V : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vm.lifts pr) {p : S₀ × ℝ}
    (hp : p ∈ V.carrier) (hpB : p ∈ Prod.map ψm f '' standardHalfBall)
    (hb : p.1 ∈ (𝓡∂ 2).boundary S₀) :
    ∃ i, p = Prod.map ψm f (wallLinePoint (-strandPos n i) (strandPos n i)) := by
  have hF := isFan_starCurve n
  obtain ⟨x, hx, rfl⟩ := hp
  rw [hV.1] at hx
  obtain ⟨y, hy, rfl⟩ := (h.frames_mm id).subset ⟨hx, hpB⟩
  rw [starTangle, frames_band hF.deriv fun a u hu => hF.zero_le a hu] at hy
  simp only [mem_iUnion, exists_prop] at hy
  obtain ⟨a, u, hu, hy⟩ := hy
  refine ⟨a, ?_⟩
  show Prod.map ψm f y.1 = _
  rw [fst_of_mem_upPairs hy]
  have h0 : y.1.1.1 0 = 0 := (h.halfDiscM.2.2.2 _).1 hb
  rw [fst_of_mem_upPairs hy, show (modelPoint ((!₂[1 - u, -strandPos n a * fan u],
      strandPos n a * fan u) : ModelVec)).1.1 = _ from
    congrArg Prod.fst (coe_modelPoint (hF.mem_box a u hu).1)] at h0
  obtain rfl : u = 1 := by
    change 1 - u = 0 at h0
    linarith
  simp [wallLinePoint, fan_of_one_le]

/-- The ends of the star are points of every lift of the second web. -/
theorem pointM_mem {V : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vm.lifts pr) (i : Fin n) :
    Prod.map ψm f (wallLinePoint (-strandPos n i) (strandPos n i)) ∈ V.carrier := by
  have hF := isFan_starCurve n
  obtain ⟨y, hy⟩ := upPairs_nonempty
    ((!₂[1 - 1, -strandPos n i * fan 1], strandPos n i * fan 1) : ModelVec)
    (bandSign (!b) • ((!₂[-1, -strandPos n i * deriv fan 1],
      deriv (fun u => strandPos n i * fan u) 1) : ModelVec))
  have hy' : y ∈ WallTangle.frames
      (starTangle n (!b) id) := by
    rw [starTangle, frames_band hF.deriv fun a u hu => hF.zero_le a hu]
    exact mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨1, right_mem_Icc.2 zero_le_one, hy⟩⟩
  refine ⟨_, hV.1 ▸ ((h.frames_mm id).superset (mem_image_of_mem _ hy')).1, ?_⟩
  show Prod.map ψm f y.1 = _
  rw [fst_of_mem_upPairs hy]
  simp [wallLinePoint, fan_of_one_le]

/-- The first web does not meet the wall in the half-boxes. -/
theorem notMem_boxes_of_boundary {V : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vp.lifts pr)
    {p : S₀ × ℝ} (hp : p ∈ V.carrier) (hb : p.1 ∈ (𝓡∂ 2).boundary S₀) :
    p ∉ Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [hV.1] at hx
  rintro (hB | hB)
  · obtain ⟨y, ⟨hy, -⟩, rfl⟩ := h.frames_pp.subset ⟨hx, hB⟩
    exact (pos_of_mem_vertexNearWall hy).ne' ((h.halfDiscP.2.2.2 _).1 hb)
  · exact (h.frames_pm.subset ⟨hx, hB⟩).elim

/-- Outside the two half-balls lifts of the two webs have the same points. -/
theorem mem_carrier_out {V W : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vm.lifts pr)
    (hW : W ∈ Vp.lifts pr) {p : S₀ × ℝ}
    (hp : p ∉ Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall) :
    p ∈ V.carrier ↔ p ∈ W.carrier := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hW.1 ▸ (h.frames_out.superset ⟨hV.1 ▸ hx, hp⟩).1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hV.1 ▸ (h.frames_out.subset ⟨hW.1 ▸ hx, hp⟩).1, rfl⟩

variable (hj : IsCutMap pr A)
include hj

/-- The second web crosses the wall at the strands and where the first one does. -/
theorem crossings_eq : Vm.crossings A =
    (range fun i => ((ψd !₂[0, strandPos n i], f (strandPos n i)) : S × ℝ)) ∪
      Vp.crossings A := by
  obtain ⟨V, hV⟩ := h.liftsM
  obtain ⟨W, hW⟩ := h.liftsP
  ext q
  constructor
  · rintro ⟨hq, hqA⟩
    obtain ⟨z, t⟩ := q
    obtain ⟨y, rfl⟩ := hj.surjective z
    have hy : (y, t) ∈ V.carrier := (hj.mem_carrier_of_mem_lifts hV).2 hq
    have hb : y ∈ (𝓡∂ 2).boundary S₀ := (hj.mem_boundary_iff y).2 (.inr hqA)
    by_cases hB : (y, t) ∈ Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall
    · rcases hB with hB | hB
      · obtain ⟨i, e⟩ := h.eq_of_mem_boxP hV hy hB hb
        exact .inl ⟨i, ((congrArg (Prod.map pr id) e).trans (h.map_pointP _ _)).symm⟩
      · obtain ⟨i, e⟩ := h.eq_of_mem_boxM hV hy hB hb
        exact .inl ⟨i, (((congrArg (Prod.map pr id) e).trans (h.map_pointM _ _)).trans
          (by rw [neg_neg])).symm⟩
    · exact .inr ⟨(hj.mem_carrier_of_mem_lifts hW).1
        ((h.mem_carrier_out hV hW hB).1 hy), hqA⟩
  · rintro (⟨i, rfl⟩ | ⟨hq, hqA⟩)
    · refine ⟨?_, h.wall _⟩
      have := (hj.mem_carrier_of_mem_lifts hV).1 (h.pointM_mem hV i)
      rwa [h.map_pointM, neg_neg] at this
    · obtain ⟨z, t⟩ := q
      obtain ⟨y, rfl⟩ := hj.surjective z
      have hy : (y, t) ∈ W.carrier := (hj.mem_carrier_of_mem_lifts hW).2 hq
      have hB := h.notMem_boxes_of_boundary hW hy ((hj.mem_boundary_iff y).2 (.inr hqA))
      exact ⟨(hj.mem_carrier_of_mem_lifts hV).1 ((h.mem_carrier_out hV hW hB).2 hy), hqA⟩

/-- The first web does not cross the wall inside the chart. -/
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

/-- A point of a lift on the wall at the heights of the chart lies in the half-ball of its side. -/
theorem consecutive_lift {V : FramedWeb (𝓡∂ 2) S₀ n} (hV : V ∈ Vm.lifts pr)
    {ψ : EuclideanHalfSpace 2 → S₀} (hψ : ψ = ψp ∨ ψ = ψm) {p : S₀ × ℝ} (hp : p ∈ V.carrier)
    (hb : p.1 ∈ (𝓡∂ 2).boundary S₀)
    (hcomp : connectedComponentIn ((𝓡∂ 2).boundary S₀) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψ 0))
    (hh : p.2 ∈ f '' Icc (-3) 3) : p ∈ Prod.map ψ f '' standardHalfBall := by
  have hψ0 : ψ 0 ∈ (𝓡∂ 2).boundary S₀ ∧ pr (ψ 0) = ψd 0 := by
    rcases hψ with rfl | rfl
    · exact ⟨(h.halfDiscP.2.2.2 0).2 rfl, by rw [h.liftP]; rfl⟩
    · exact ⟨(h.halfDiscM.2.2.2 0).2 rfl, by rw [h.liftM]; exact congrArg ψd neg_zero⟩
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
  obtain ⟨i, e⟩ := h.consecutive _ hq (connectedComponentIn_eq hpc).symm hh
  exact h.mem_box_of_map_eq hj hψ hcomp (abs_strandPos_le_three i) (abs_strandPos_le_three i) e

/-- **The vertex keeps the sum over lifts.** -/
theorem finsum_lifts_eq [T2Space S₀] [Nonempty (Fin n)] {R : Type*} [CommRing R] (v : Rˣ) :
    ∑ᶠ V ∈ Vp.lifts pr, StatedSLnSkein.mk o₀ R v V =
      ∑ᶠ V ∈ Vm.lifts pr, StatedSLnSkein.mk o₀ R v V := by
  classical
  have : NeZero n := ⟨(Fin.pos_iff_nonempty.2 inferInstance).ne'⟩
  obtain ⟨L, hL⟩ := hj.exists_liftsEquiv h.liftsP
  obtain ⟨L', hL'⟩ := hj.exists_liftsEquiv h.liftsM
  set qpt : Fin n → S × ℝ := fun i => (ψd !₂[0, strandPos n i], f (strandPos n i)) with hqpt
  have hqinj : Function.Injective qpt := fun i j e => strandPos_injective n
    ((strictMono_of_deriv_pos h.height.2).injective (congrArg Prod.snd e))
  have hcr := h.crossings_eq hj
  have hq : ∀ i, qpt i ∈ Vm.crossings A := fun i => by rw [hcr]; exact .inl ⟨i, rfl⟩
  have hold : ∀ {q}, q ∈ Vp.crossings A → q ∈ Vm.crossings A := fun {q} hq => by
    rw [hcr]; exact .inr hq
  have hn : ∀ i, qpt i ∉ Vp.crossings A := fun i =>
    h.point_notMem_crossings hj (abs_strandPos_le_three i) (abs_strandPos_le_three i)
  -- the states of the second web
  let ext : (Vp.crossings A → Fin n) × (Fin n → Fin n) → Vm.crossings A → Fin n := fun a q =>
    if hq : q.1 ∈ Vp.crossings A then a.1 ⟨q.1, hq⟩ else a.2 (Function.invFun qpt q.1)
  have hext : ∀ a, (∀ q, ext a ⟨q.1, hold q.2⟩ = a.1 q) ∧
      ∀ i, ext a ⟨qpt i, hq i⟩ = a.2 i := fun a =>
    ⟨fun q => dif_pos q.2, fun i => by simp [ext, hn i, Function.leftInverse_invFun hqinj i]⟩
  have hbij : Function.Bijective ext := by
    refine ⟨fun a a' he => ?_, fun σ => ⟨(fun q => σ ⟨q.1, hold q.2⟩, fun i => σ ⟨qpt i, hq i⟩),
      funext fun ⟨q, hq'⟩ => ?_⟩⟩
    · refine Prod.ext (funext fun q => ?_) (funext fun i => ?_)
      · rw [← (hext a).1 q, ← (hext a').1 q, he]
      · rw [← (hext a).2 i, ← (hext a').2 i, he]
    · rw [hcr] at hq'
      rcases hq' with ⟨i, rfl⟩ | hq''
      · exact (hext _).2 i
      · exact (hext _).1 ⟨q, hq''⟩
  have hstate : ∀ a l (p : S₀ × ℝ) q (hq : q ∈ Vm.crossings A), Prod.map pr id p = q →
      (p ∈ (L' (ext a)).1.states l ↔ ext a ⟨q, hq⟩ = l) := by
    rintro a l p _ hq rfl
    rw [hL' (ext a) l p hq.2]
    exact ⟨fun ⟨_, e⟩ => e, fun e => ⟨hq, e⟩⟩
  have hF := isFan_starCurve n
  have hwl : ∀ i, wallLinePoint (-strandPos n i) (strandPos n i) ∈ standardHalfBall := fun i =>
    wallLinePoint_mem ((abs_neg _).trans_le (abs_strandPos_le_three i)) (abs_strandPos_le_three i)
  -- the webs without the star
  have hX : ∀ a : (Vp.crossings A → Fin n) × (Fin n → Fin n), ∃ X : FramedWeb (𝓡∂ 2) S₀ n,
      X.frames = (L' (ext a)).1.frames \ pairsOver (Prod.map ψm f '' standardHalfBall) ∧
      X.vertices = (L' (ext a)).1.vertices \ Prod.map ψm f '' standardHalfBall ∧
      (∀ l, X.states l = (L' (ext a)).1.states l \ Prod.map ψm f '' standardHalfBall) ∧
      StatedSLnSkein.mk o₀ R v (L' (ext a)).1 =
        (∑ σ : Equiv.Perm (Fin n), if a.2 = (fun i => σ (Fin.rev i)) then vertexWeight v σ else 0) •
          StatedSLnSkein.mk o₀ R v X := by
    intro a
    have hV := (L' (ext a)).2
    refine exists_eq_smul_of_hasPicture_star h.halfDiscM h.height (d := !b)
      (Fin.pos_iff_nonempty.2 inferInstance) ⟨?_, ?_, fun l => ?_⟩ ?_
    · rw [hV.1, h.frames_mm a.2]
      congr 1
      refine (inter_eq_left.2 fun y hy => ?_).symm
      rw [starTangle, frames_band hF.deriv fun a u hu => hF.zero_le a hu] at hy
      simp only [mem_iUnion, exists_prop] at hy
      obtain ⟨a', u, hu, hy⟩ := hy
      show y.1 ∈ standardHalfBall
      rw [fst_of_mem_upPairs hy]
      exact modelPoint_mem_standardHalfBall (hF.mem_box a' u hu)
    · rw [hV.2.1, h.vertices_mm, starTangle, hF.vertices_band,
        show modelPoint ((!₂[(1 : ℝ) - 0, -strandPos n 0 * fan 0], strandPos n 0 * fan 0) :
          ModelVec) = (halfPoint 1 0, 0) by simp [fan_zero, halfPoint, modelPoint],
        inter_eq_left.2, image_singleton]
      refine singleton_subset_iff.2 ?_
      have := modelPoint_mem_standardHalfBall
        (hF.mem_box (Classical.arbitrary (Fin n)) 0 (left_mem_Icc.2 zero_le_one))
      simpa [fan_zero, halfPoint, modelPoint] using this
    · ext p
      rw [starTangle, hF.states_band]
      simp only [fan_of_one_le le_rfl, sub_self, mul_one]
      constructor
      · rintro ⟨hp, hpB⟩
        obtain ⟨hpc, hb⟩ := (L' (ext a)).1.states_subset hp
        obtain ⟨i, rfl⟩ := h.eq_of_mem_boxM hV hpc hpB hb
        refine ⟨_, ⟨⟨i, ?_, rfl⟩, hwl i⟩, rfl⟩
        exact ((hext a).2 i).symm.trans
          ((hstate a l _ _ (hq i) ((h.map_pointM _ _).trans (by rw [neg_neg]))).1 hp)
      · rintro ⟨z, ⟨⟨i, hi, rfl⟩, -⟩, rfl⟩
        exact ⟨(hstate a l _ _ (hq i) ((h.map_pointM _ _).trans (by rw [neg_neg]))).2
          (((hext a).2 i).trans hi), mem_image_of_mem _ (hwl i)⟩
    · rintro p ⟨hp, hpB⟩ hb hcomp hh
      exact hpB (h.consecutive_lift hj hV (.inr rfl) hp hb hcomp hh)
  choose X hXf hXv hXs hXm using hX
  -- the relation of the vertex in front of the wall
  let perm : Equiv.Perm (Fin n) → Fin n → Fin n := fun τ i => τ (Fin.rev i)
  have hmove : ∀ σ, StatedSLnSkein.mk o₀ R v (L σ).1 = ∑ τ : Equiv.Perm (Fin n),
      ((((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) *
        (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount τ) •
        StatedSLnSkein.mk o₀ R v (X (σ, perm τ)) := by
    intro σ
    refine mk_vertexNearWall (b := b) ?_
    have hW := (L σ).2
    have hsame : ∀ st, FramedWeb.AgreeOutside (Prod.map ψp f '' standardHalfBall)
        (L σ).1 (X (σ, st)) := by
      intro st
      have hV := (L' (ext (σ, st))).2
      refine ⟨?_, ?_, fun l => ?_⟩
      · rw [hW.1, hXf, hV.1]
        ext x
        constructor
        · rintro ⟨hx, hxp⟩
          have hxm : x ∉ pairsOver (Prod.map ψm f '' standardHalfBall) :=
            fun hh => (h.frames_pm.subset ⟨hx, hh⟩).elim
          exact ⟨⟨(h.frames_out.subset ⟨hx, fun hh => hh.elim hxp hxm⟩).1, hxm⟩, hxp⟩
        · rintro ⟨⟨hx, hxm⟩, hxp⟩
          exact ⟨(h.frames_out.superset ⟨hx, fun hh => hh.elim hxp hxm⟩).1, hxp⟩
      · rw [hW.2.1, hXv, hV.2.1]
        ext x
        constructor
        · rintro ⟨hx, hxp⟩
          have hxm : x ∉ Prod.map ψm f '' standardHalfBall :=
            fun hh => (h.vertices_pm.subset ⟨hx, hh⟩).elim
          exact ⟨⟨(h.vertices_out.subset ⟨hx, fun hh => hh.elim hxp hxm⟩).1, hxm⟩, hxp⟩
        · rintro ⟨⟨hx, hxm⟩, hxp⟩
          exact ⟨(h.vertices_out.superset ⟨hx, fun hh => hh.elim hxp hxm⟩).1, hxp⟩
      · rw [hXs]
        ext p
        constructor
        · rintro ⟨hp, hpp⟩
          obtain ⟨hpc, hb⟩ := (L σ).1.states_subset hp
          have hno := h.notMem_boxes_of_boundary hW hpc hb
          refine ⟨⟨?_, fun hh => hno (.inr hh)⟩, hpp⟩
          rcases (hj.mem_boundary_iff p.1).1 hb with hb' | hA
          · exact (hV.2.2.1 l p hb').2 (h.states_eq ▸ (hW.2.2.1 l p hb').1 hp)
          · obtain ⟨hc, hl⟩ := (hL σ l p hA).1 hp
            exact (hstate (σ, st) l p _ (hold hc) rfl).2 (((hext (σ, st)).1 ⟨_, hc⟩).trans hl)
        · rintro ⟨⟨hp, hpm⟩, hpp⟩
          obtain ⟨hpc, hb⟩ := (L' (ext (σ, st))).1.states_subset hp
          refine ⟨?_, hpp⟩
          rcases (hj.mem_boundary_iff p.1).1 hb with hb' | hA
          · exact (hW.2.2.1 l p hb').2 (h.states_eq.symm ▸ (hV.2.2.1 l p hb').1 hp)
          · have hc : Prod.map pr id p ∈ Vp.crossings A :=
              ⟨(hj.mem_carrier_of_mem_lifts hW).1
                ((h.mem_carrier_out hV hW (fun hh => hh.elim hpp hpm)).1 hpc), hA⟩
            refine (hL σ l p hA).2 ⟨hc, ?_⟩
            exact ((hext (σ, st)).1 ⟨_, hc⟩).symm.trans ((hstate (σ, st) l p _ (hold hc) rfl).1 hp)
    refine ⟨ψp, f, h.halfDiscP, h.height, ?_, ?_, ?_⟩
    · rintro (_ | τ)
      · refine ⟨?_, ?_, fun l => ?_⟩
        · show (L σ).1.frames ∩ _ = _
          rw [hW.1]
          exact h.frames_pp
        · show (L σ).1.vertices ∩ _ = _
          rw [hW.2.1, h.vertices_pp]
          refine (image_singleton.symm.trans (congrArg _ (inter_eq_left.2 ?_).symm) :)
          refine singleton_subset_iff.2 ?_
          have := modelPoint_mem_standardHalfBall
            (hF.mem_box (Classical.arbitrary (Fin n)) 0 (left_mem_Icc.2 zero_le_one))
          simpa [fan_zero, halfPoint, modelPoint] using this
        · show (L σ).1.states l ∩ _ = Prod.map ψp f '' (∅ ∩ standardHalfBall)
          rw [empty_inter, image_empty]
          exact eq_empty_iff_forall_notMem.2 fun p hp =>
            h.notMem_boxes_of_boundary hW ((L σ).1.states_subset hp.1).1
              ((L σ).1.states_subset hp.1).2 (.inl hp.2)
      · set a : (Vp.crossings A → Fin n) × (Fin n → Fin n) := (σ, perm τ) with ha
        have hV := (L' (ext a)).2
        refine ⟨?_, ?_, fun l => ?_⟩
        · show (X a).frames ∩ _ = _
          rw [hXf, hV.1]
          refine Eq.trans ?_ h.frames_mp
          ext x
          exact ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1,
            fun hh' => Set.disjoint_left.1 h.disjoint_boxes hh.2 hh'⟩, hh.2⟩⟩
        · show (X a).vertices ∩ _ = Prod.map ψp f '' (∅ ∩ standardHalfBall)
          rw [hXv, hV.2.1, empty_inter, image_empty]
          exact eq_empty_iff_forall_notMem.2 fun p hp =>
            (h.vertices_mp.subset ⟨hp.1.1, hp.2⟩).elim
        · show (X a).states l ∩ _ = Prod.map ψp f '' (wallStates (perm τ) l ∩ _)
          rw [hXs]
          ext p
          constructor
          · rintro ⟨⟨hp, -⟩, hpB⟩
            obtain ⟨hpc, hb⟩ := (L' (ext a)).1.states_subset hp
            obtain ⟨i, rfl⟩ := h.eq_of_mem_boxP hV hpc hpB hb
            exact ⟨_, ⟨⟨i,
              ((hext a).2 i).symm.trans ((hstate a l _ _ (hq i) (h.map_pointP _ _)).1 hp),
              (wallPoint_eq_wallLinePoint _).symm⟩,
              wallLinePoint_mem (abs_strandPos_le_three i) (abs_strandPos_le_three i)⟩, rfl⟩
          · rintro ⟨z, ⟨⟨i, hi, rfl⟩, hzB⟩, rfl⟩
            rw [wallPoint_eq_wallLinePoint] at hzB ⊢
            exact ⟨⟨(hstate a l _ _ (hq i) (h.map_pointP _ _)).2 (((hext a).2 i).trans hi),
              Set.disjoint_left.1 h.disjoint_boxes (mem_image_of_mem _ hzB)⟩,
              mem_image_of_mem _ hzB⟩
    · rintro (_ | τ) (_ | τ')
      · exact ⟨rfl, rfl, fun _ => rfl⟩
      · exact hsame _
      · obtain ⟨e1, e2, e3⟩ := hsame (perm τ)
        exact ⟨e1.symm, e2.symm, fun l => (e3 l).symm⟩
      · obtain ⟨e1, e2, e3⟩ := hsame (perm τ)
        obtain ⟨d1, d2, d3⟩ := hsame (perm τ')
        exact ⟨e1.symm.trans d1, e2.symm.trans d2, fun l => (e3 l).symm.trans (d3 l)⟩
    · have hV := (L' (ext (σ, id))).2
      have key : ∀ p ∈ (L' (ext (σ, id))).1.carrier,
          p ∉ Prod.map ψp f '' standardHalfBall → p.1 ∈ (𝓡∂ 2).boundary S₀ →
          connectedComponentIn ((𝓡∂ 2).boundary S₀) p.1 =
            connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψp 0) →
          p.2 ∉ Icc (f (-1)) (f 1) := by
        intro p hp hpp hb hc hh
        refine hpp (h.consecutive_lift hj hV (.inl rfl) hp hb hc ?_)
        have hm := strictMono_of_deriv_pos h.height.2
        exact intermediate_value_Icc (by norm_num) h.height.1.continuous.continuousOn
          ⟨(hm.monotone (by norm_num : (-3 : ℝ) ≤ -1)).trans hh.1,
            hh.2.trans (hm.monotone (by norm_num : (1 : ℝ) ≤ 3))⟩
      rintro (_ | τ) p ⟨hp, hpp⟩ hb hc _ rfl _ rfl
      · refine key p ?_ hpp hb hc
        exact (h.mem_carrier_out hV hW (h.notMem_boxes_of_boundary hW hp hb)).2 hp
      · refine key p ?_ hpp hb hc
        obtain ⟨x, hx, rfl⟩ := hp
        replace hx : x ∈ (X (σ, perm τ)).frames := hx
        rw [hXf, (L' (ext (σ, perm τ))).2.1] at hx
        exact ⟨x, hV.1 ▸ hx.1, rfl⟩
  -- the sums
  have hfin := (hj.finite_crossings h.liftsP).to_subtype
  have := Fintype.ofFinite (Vp.crossings A)
  have := (hj.finite_crossings h.liftsM).to_subtype
  rw [← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem,
    ← finsum_comp_equiv L, ← finsum_comp_equiv ((Equiv.ofBijective ext hbij).trans L'),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hmove σ]
  refine Eq.symm ((Finset.sum_congr rfl fun st _ => hXm (σ, st)).trans ?_)
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    rfl

end IsVertexPair

end StatedSLnSkein

end Skein
