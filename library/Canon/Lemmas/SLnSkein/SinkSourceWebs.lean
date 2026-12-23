/-
A sink next to a source, and the braids of two strands, closed up in the thickened plane.
-/
import Canon.Lemmas.SLnSkein.SpaceEdges

/-!
# Webs over a sink next to a source

A source at `x = -5` joined by two edges to a sink at `x = -1/2`, and a source at `x = 1/2` joined
by two edges to a sink at `x = 5`, form a `2`-web of the thickened plane.  Inside the standard ball
it is the picture of a sink next to a source.  For a permutation `σ` of two letters the braid of
`σ`, closed up at `x = ±5`, is a web that agrees with it outside the ball.

## Main definitions

* `Skein.WebPicture.sinkSourceWeb`: the web with four vertices.
* `Skein.WebPicture.braidWeb σ`: the closed up braid of `σ`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.WebPicture

/-! ### Segments of graphs -/

/-- The piece of `graphCurve g 0` over `[lo, hi]` in the thickened plane, parametrised by
`[0, 1]`. -/
def planeSegment (lo hi : ℝ) (g : ℝ → ℝ) :
    ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  fun s => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit
    (graphCurve g (fun _ => 0) (affineTime lo hi s))

/-- The oriented framed point over the time `t` of a graph in `ℝ³`, with the factors `a`, `b`,
`c`. -/
def graphPoint (g k : ℝ → ℝ) (t a b c : ℝ) : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨(graphCurve g k t).proj, a • curveVelocity (graphCurve g k) univ t,
    b • (graphCurve g k t).2 + c • curveVelocity (graphCurve g k) univ t⟩

/-- The velocity of a graph within a set of times is its velocity. -/
theorem curveVelocity_graph_within {g k : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k)
    {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t) :
    curveVelocity (graphCurve g k) s t = curveVelocity (graphCurve g k) univ t := by
  have h : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => (graphCurve g k t).proj) t :=
    (contMDiff_graph hg hk t).mdifferentiableAt (by simp)
  simp only [curveVelocity, mfderivWithin_univ, mfderivWithin_eq_mfderiv hs.uniqueMDiffWithinAt h]

/-- The oriented framed points of a graph over a set of times. -/
theorem mem_framedPoints_graph {g k : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))} :
    x ∈ framedPoints (graphCurve g k) s ↔
      ∃ t ∈ s, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ x = graphPoint g k t a b c := by
  refine exists_congr fun t => and_congr_right fun ht => ?_
  simp only [graphPoint, curveVelocity_graph_within hg hk (hs t ht)]

variable {g : ℝ → ℝ} {lo hi : ℝ}

/-- The oriented framed points of a segment are the images of those of the graph over
`[lo, hi]`. -/
theorem framedPoints_planeSegment (hg : ContDiff ℝ ∞ g) (h : lo < hi) :
    framedPoints (planeSegment lo hi g) (Icc 0 1) =
      tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit ''
        {x | ∃ t ∈ Icc lo hi, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
          x = graphPoint g (fun _ => 0) t a b c} := by
  have hd : ∀ t, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 3)
      (fun t => (graphCurve g (fun _ => 0) t).proj) univ t := fun t =>
    ((contMDiff_graph hg contDiff_const t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  let G : ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    fun t => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (graphCurve g (fun _ => 0) t)
  have hv : ∀ t, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity G univ t)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (graphCurve g (fun _ => 0) t).proj
        (curveVelocity (graphCurve g fun _ => 0) univ t)) := fun t =>
    curveVelocity_comp_map (fun p => contMDiff_splitEuclidean.mdifferentiable (by simp) p)
      uniqueDiffWithinAt_univ (mem_univ t) (hd t) fun _ _ => rfl
  refine (framedPoints_comp_affine (F := G) (s := univ) h (subset_univ _) fun t _ =>
    (((contMDiff_splitEuclidean.comp (contMDiff_graph hg contDiff_const)) t).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt).trans ?_
  ext x
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    exact ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, tangentPairMap_framed rfl (hv t) a b c⟩
  · rintro ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩
    exact ⟨t, ht, a, b, c, ha, hb, tangentPairMap_framed rfl (hv t) a b c⟩

/-- The velocity of a segment. -/
theorem curveVelocity_planeSegment (hg : ContDiff ℝ ∞ g) (h : lo < hi) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity (planeSegment lo hi g) (Icc 0 1) s)
      (splitDiff (graphCurve g (fun _ => 0) (affineTime lo hi s)).proj ((hi - lo) •
        (!₂[1, deriv g (affineTime lo hi s), 0] : EuclideanSpace ℝ (Fin 3)))) := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞
      fun u => (graphCurve g (fun _ => 0) (affineTime lo hi u)).proj :=
    (contMDiff_graph hg contDiff_const).comp
      (show ContDiff ℝ ∞ (affineTime lo hi) by unfold affineTime; fun_prop).contMDiff
  refine (curveVelocity_comp_map (φ := planeSplit)
    (F := fun u => graphCurve g (fun _ => 0) (affineTime lo hi u))
    (fun p => contMDiff_splitEuclidean.mdifferentiable (by simp) p)
    ((uniqueDiffOn_Icc zero_lt_one) s hs) hs
    ((hsm s).mdifferentiableAt (by simp)).mdifferentiableWithinAt fun _ _ => rfl).trans ?_
  refine congrArg (splitDiff (graphCurve g (fun _ => 0) (affineTime lo hi s)).proj) ?_
  refine (curveVelocity_comp_affine (F := graphCurve g fun _ => 0) (s := univ) h hs
    (subset_univ _) ((contMDiff_graph hg contDiff_const _).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt).trans ?_
  exact congrArg ((hi - lo) • ·)
    (curveVelocity_graph (hg.differentiable (by simp) _).hasDerivAt (hasDerivAt_const _ 0))

/-- A segment is a regular framed curve. -/
theorem isFramedCurve_planeSegment (hg : ContDiff ℝ ∞ g) (h : lo < hi) :
    IsFramedCurve (planeSegment lo hi g) (Icc 0 1) := by
  have hcont : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞
      fun u => (graphCurve g (fun _ => 0) (affineTime lo hi u)).proj :=
    (contMDiff_graph hg contDiff_const).comp
      (show ContDiff ℝ ∞ (affineTime lo hi) by unfold affineTime; fun_prop).contMDiff
  refine ⟨(contMDiff_splitEuclidean.comp hcont).contMDiffOn, ?_, fun s hs => ?_⟩
  · refine ((contMDiff_splitEuclidean.continuous_tangentMap (by simp)).comp ?_).continuousOn
    exact (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      (hcont.continuous.prodMk (continuous_const (y := (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)))))
  · refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    set p := (graphCurve g (fun _ => 0) (affineTime lo hi s)).proj
    set w : EuclideanSpace ℝ (Fin 3) := !₂[1, deriv g (affineTime lo hi s), 0] with hw
    have hl : a • ((hi - lo) • w) + b • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) = 0 := by
      refine injective_mfderiv_planeSplit p ?_
      show splitDiff p _ = splitDiff p 0
      rw [map_zero, map_add, (splitDiff p).map_smul a, (splitDiff p).map_smul b]
      exact (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) × ℝ => a • x + b • y)
        (curveVelocity_planeSegment hg h hs).symm rfl).trans hab
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hl
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hl
    simp [hw, sub_ne_zero.2 h.ne'] at e0 e2
    exact ⟨e0, e2⟩

/-! ### The sink next to the source -/

/-- The sides of the four edges: the first two end in the sink, the last two leave the source. -/
def edgeSide : Fin 4 → Bool :=
  ![false, false, true, true]

/-- The number of each of the four edges on its side. -/
def edgeStrand : Fin 4 → Fin 2 :=
  ![0, 1, 0, 1]

/-- The first time of the edges on a side. -/
def sideStart (d : Bool) : ℝ :=
  bif d then 1 / 2 else -5

/-- The last time of the edges on a side. -/
def sideStop (d : Bool) : ℝ :=
  bif d then 5 else -1 / 2

/-- The profile of the edges on a side. -/
def sideProfile (d : Bool) (t : ℝ) : ℝ :=
  fan (t - sideStart d) * fan (sideStop d - t)

/-- The second coordinate of one of the four edges. -/
def sinkSourceY (i : Fin 4) (t : ℝ) : ℝ :=
  strandPos 2 (edgeStrand i) * sideProfile (edgeSide i) t

/-- One of the four edges. -/
def sinkSourceEdge (i : Fin 4) :
    ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  planeSegment (sideStart (edgeSide i)) (sideStop (edgeSide i)) (sinkSourceY i)

/-- The edges on a side have positive length. -/
theorem sideStart_lt (d : Bool) : sideStart d < sideStop d := by
  cases d <;> norm_num [sideStart, sideStop]

/-- The profile of a side is smooth. -/
theorem contDiff_sideProfile (d : Bool) : ContDiff ℝ ∞ (sideProfile d) :=
  (contDiff_fan'.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_fan'.comp (contDiff_const.sub contDiff_id))

/-- The second coordinates of the four edges are smooth. -/
theorem contDiff_sinkSourceY (i : Fin 4) : ContDiff ℝ ∞ (sinkSourceY i) :=
  contDiff_const.mul (contDiff_sideProfile _)

/-- The profile vanishes at both ends, with the slopes `1` and `-1`. -/
theorem sideProfile_ends (d : Bool) :
    sideProfile d (sideStart d) = 0 ∧ sideProfile d (sideStop d) = 0 ∧
      deriv (sideProfile d) (sideStart d) = 1 ∧ deriv (sideProfile d) (sideStop d) = -1 := by
  have hlen : 1 ≤ sideStop d - sideStart d := by cases d <;> norm_num [sideStart, sideStop]
  have hd : ∀ u : ℝ, HasDerivAt fan (deriv fan u) u := fun u =>
    (contDiff_fan'.differentiable (by simp) u).hasDerivAt
  have h1 : ∀ t : ℝ, HasDerivAt (fun t => fan (t - sideStart d)) (deriv fan (t - sideStart d)) t :=
    fun t => HasDerivAt.comp_sub_const t (sideStart d) (hd _)
  have h2 : ∀ t : ℝ, HasDerivAt (fun t => fan (sideStop d - t)) (-deriv fan (sideStop d - t)) t :=
    fun t => HasDerivAt.comp_const_sub (sideStop d) t (hd _)
  have he : sideProfile d = fun t => fan (t - sideStart d) * fan (sideStop d - t) := rfl
  refine ⟨by simp [sideProfile, fan_zero'], by simp [sideProfile, fan_zero'], ?_, ?_⟩
  · rw [he, ((h1 _).fun_mul (h2 _)).deriv]
    simp [fan_zero', fan_eq_one hlen, hasDerivAt_fan_zero'.deriv]
  · rw [he, ((h1 _).fun_mul (h2 _)).deriv]
    simp [fan_zero', fan_eq_one hlen, hasDerivAt_fan_zero'.deriv]

/-- The profile is positive strictly between the ends. -/
theorem sideProfile_pos {d : Bool} {t : ℝ} (ht : t ∈ Ioo (sideStart d) (sideStop d)) :
    0 < sideProfile d t :=
  mul_pos (fan_pos' (sub_pos.2 ht.1)) (fan_pos' (sub_pos.2 ht.2))

/-- The two strands have different places. -/
theorem strandPos_two_injective : Function.Injective (strandPos 2) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [strandPos] at h ⊢ <;> norm_num at h

/-- An edge is determined by its side and its number there. -/
theorem edge_ext {i j : Fin 4} (hd : edgeSide i = edgeSide j) (hs : edgeStrand i = edgeStrand j) :
    i = j := by
  revert i j
  decide

/-- The time of an end of one of the four edges. -/
theorem affineTime_side (d b : Bool) :
    affineTime (sideStart d) (sideStop d) (endTime b) = bif b then sideStop d else sideStart d := by
  cases b <;> simp [endTime, affineTime]

/-- An end of one of the four edges is a vertex on the axis. -/
theorem endFrame_sinkSourceEdge (i : Fin 4) (b : Bool) :
    (endFrame sinkSourceEdge (i, b)).proj =
      planeSplit !₂[bif b then sideStop (edgeSide i) else sideStart (edgeSide i), 0, 0] := by
  show planeSplit !₂[affineTime _ _ (endTime b), sinkSourceY i (affineTime _ _ (endTime b)), 0] = _
  obtain ⟨h₀, h₁, -⟩ := sideProfile_ends (edgeSide i)
  rw [affineTime_side]
  cases b <;> simp [sinkSourceY, h₀, h₁]

/-- Ends coincide exactly when they are on one side and both tails or both heads. -/
theorem endFrame_sinkSourceEdge_eq_iff (x y : Fin 4 × Bool) :
    (endFrame sinkSourceEdge y).proj = (endFrame sinkSourceEdge x).proj ↔
      edgeSide y.1 = edgeSide x.1 ∧ y.2 = x.2 := by
  obtain ⟨i, b⟩ := x
  obtain ⟨j, b'⟩ := y
  rw [endFrame_sinkSourceEdge, endFrame_sinkSourceEdge]
  refine ⟨fun h => ?_, fun ⟨hd, hb⟩ => by rw [hd]; cases hb; rfl⟩
  have e := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (injective_splitEuclidean h)
  show edgeSide j = edgeSide i ∧ b' = b
  revert e
  cases b <;> cases b' <;> cases edgeSide i <;> cases edgeSide j <;>
    norm_num [sideStart, sideStop]

/-- Two edges meet at equal times on one side, where their second coordinates agree. -/
theorem eq_of_sinkSourceEdge_proj {i j : Fin 4} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (e : (sinkSourceEdge i s).proj = (sinkSourceEdge j s').proj) :
    edgeSide i = edgeSide j ∧ s = s' ∧
      sinkSourceY i (affineTime (sideStart (edgeSide i)) (sideStop (edgeSide i)) s) =
        sinkSourceY j (affineTime (sideStart (edgeSide i)) (sideStop (edgeSide i)) s) := by
  have e' : (!₂[affineTime (sideStart (edgeSide i)) (sideStop (edgeSide i)) s,
      sinkSourceY i (affineTime (sideStart (edgeSide i)) (sideStop (edgeSide i)) s), 0] :
      EuclideanSpace ℝ (Fin 3)) = !₂[affineTime (sideStart (edgeSide j)) (sideStop (edgeSide j)) s',
      sinkSourceY j (affineTime (sideStart (edgeSide j)) (sideStop (edgeSide j)) s'), 0] :=
    injective_splitEuclidean e
  have e0 : affineTime (sideStart (edgeSide i)) (sideStop (edgeSide i)) s =
      affineTime (sideStart (edgeSide j)) (sideStop (edgeSide j)) s' :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e'
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e'
  have hd : edgeSide i = edgeSide j := by
    revert e0
    cases edgeSide i <;> cases edgeSide j <;> intro e0 <;> first
      | rfl
      | (simp only [affineTime, sideStart, sideStop, cond_true, cond_false] at e0
         linarith [hs.1, hs.2, hs'.1, hs'.2])
  refine ⟨hd, ?_, ?_⟩
  · rw [← hd] at e0
    simp only [affineTime] at e0
    have := sideStart_lt (edgeSide i)
    have h : (s - s') * (sideStop (edgeSide i) - sideStart (edgeSide i)) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (by linarith))
  · simpa [e0] using e1

/-- The four edges form a `2`-web. -/
theorem isWebParam_sinkSource :
    IsWebParam 2
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ))
      sinkSourceEdge := by
  have hI : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  refine ⟨fun i => i.elim0, fun j => ⟨isFramedCurve_planeSegment (contDiff_sinkSourceY j)
      (sideStart_lt _), fun _ _ => BoundarylessManifold.isInteriorPoint⟩, fun i => i.elim0,
    fun i => i.elim0, fun i j s hs s' hs' e => ?_, fun x hx => ?_, fun x y hx => ?_,
    fun x _ => ⟨?_, fun y hy => ?_⟩⟩
  · obtain ⟨hd, rfl, hY⟩ := eq_of_sinkSourceEdge_proj hs hs' e
    rcases eq_or_ne i j with rfl | hij
    · exact Or.inl ⟨rfl, rfl⟩
    have hi : s = 0 ∨ s = 1 := by
      by_contra hne
      rw [not_or] at hne
      have h0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne.1)
      have h1 : s < 1 := lt_of_le_of_ne hs.2 hne.2
      have hlt := sideStart_lt (edgeSide i)
      refine hij (edge_ext hd (strandPos_two_injective (mul_right_cancel₀ (sideProfile_pos
        (d := edgeSide i) (t := affineTime (sideStart (edgeSide i)) (sideStop (edgeSide i)) s)
        ?_).ne' ?_)))
      · simp only [affineTime, mem_Ioo]
        constructor <;> nlinarith
      · simpa [sinkSourceY, hd] using hY
    exact Or.inr ⟨hi, hi, BoundarylessManifold.isInteriorPoint⟩
  · exact absurd hx (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  · exact absurd hx (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  · simp only [endFrame_sinkSourceEdge_eq_iff]
    rw [show {y : Fin 4 × Bool | edgeSide y.1 = edgeSide x.1 ∧ y.2 = x.2} =
        (fun j : Fin 4 => (j, x.2)) '' {j | edgeSide j = edgeSide x.1} by
      ext ⟨j, b⟩
      exact ⟨fun ⟨h, hb⟩ => ⟨j, h, Prod.ext rfl hb.symm⟩, fun ⟨j', h, e⟩ => by cases e; exact ⟨h, rfl⟩⟩,
      ncard_image_of_injective _ fun a c e => (Prod.mk.inj e).1]
    obtain ⟨i, b⟩ := x
    rw [ncard_eq_toFinset_card', toFinset_ofPred]
    exact (by decide : ∀ i : Fin 4, (Finset.univ.filter fun j => edgeSide j = edgeSide i).card = 2) i
  · obtain ⟨i, b⟩ := x
    obtain ⟨j, b'⟩ := y
    obtain ⟨hd : edgeSide j = edgeSide i, rfl : b' = b⟩ :=
      (endFrame_sinkSourceEdge_eq_iff _ _).1 hy
    refine ⟨rfl, congrArg (tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit)
        (tangentBundle_ext (injective_splitEuclidean hy) rfl),
      or_iff_not_imp_left.2 fun hne a r _ e => hne ?_⟩
    set lo := sideStart (edgeSide i)
    set up := sideStop (edgeSide i)
    set p := (graphCurve (sinkSourceY i) (fun _ => 0) (affineTime lo up (endTime b'))).proj
    have hp : (graphCurve (sinkSourceY j) (fun _ => 0) (affineTime lo up (endTime b'))).proj = p := by
      refine injective_splitEuclidean (Eq.trans ?_ hy)
      show _ = (planeSegment (sideStart (edgeSide j)) (sideStop (edgeSide j)) _ _).proj
      rw [hd]
      rfl
    have hvi : endVelocity sinkSourceEdge (i, b') = splitDiff p _ :=
      curveVelocity_planeSegment (contDiff_sinkSourceY i) (sideStart_lt _) (hI b')
    have hvj : endVelocity sinkSourceEdge (j, b') = splitDiff p ((up - lo) •
        (!₂[1, deriv (sinkSourceY j) (affineTime lo up (endTime b')), 0] :
          EuclideanSpace ℝ (Fin 3))) := by
      refine (curveVelocity_planeSegment (contDiff_sinkSourceY j) (sideStart_lt _) (hI b')).trans ?_
      rw [hd, hp]
    have hf : endFraming sinkSourceEdge (i, b') =
        splitDiff p (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := rfl
    rw [hvi, hvj, hf, ← (splitDiff p).map_smul a, ← (splitDiff p).map_smul r, ← map_add] at e
    have e' := injective_mfderiv_planeSplit p e
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e'
    have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e'
    have hne0 : up - lo ≠ 0 := sub_ne_zero.2 (sideStart_lt _).ne'
    simp at e0 e1
    have ha : a = 1 := by
      refine mul_right_cancel₀ hne0 ?_
      rw [one_mul]
      linarith
    subst ha
    rw [one_mul] at e1
    have e2 := mul_left_cancel₀ hne0 e1
    obtain ⟨-, -, d₀, d₁⟩ := sideProfile_ends (edgeSide i)
    have hder : ∀ (l : Fin 4) t, deriv (sinkSourceY l) t =
        strandPos 2 (edgeStrand l) * deriv (sideProfile (edgeSide l)) t := fun l t =>
      deriv_const_mul _ ((contDiff_sideProfile _).differentiable (by simp) t)
    rw [affineTime_side, hder, hder, hd] at e2
    refine Prod.ext (edge_ext hd (strandPos_two_injective ?_)) rfl
    cases b'
    · simpa [lo, d₀] using e2
    · simpa [up, d₁] using e2

/-- The web with a source at `-5`, a sink at `-1/2`, a source at `1/2` and a sink at `5`. -/
def sinkSourceWeb : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 where
  frames := webFrames (Fin.elim0 : Fin 0 → _) sinkSourceEdge
  vertices := webVertices sinkSourceEdge
  states := webStates sinkSourceEdge fun _ _ => 0
  exists_param := ⟨_, _, _, _, _, isWebParam_sinkSource, rfl, rfl, rfl⟩

/-- The oriented framed points in `ℝ³` of the four edges. -/
def sinkSourceFrames : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  {x | ∃ i : Fin 4, ∃ t ∈ Icc (sideStart (edgeSide i)) (sideStop (edgeSide i)),
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ x = graphPoint (sinkSourceY i) (fun _ => 0) t a b c}

/-- The framed points of the web are the images of those of its edges. -/
theorem frames_sinkSourceWeb :
    sinkSourceWeb.frames =
      tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit '' sinkSourceFrames := by
  show (⋃ i : Fin 0, _) ∪ (⋃ i : Fin 4, framedPoints (sinkSourceEdge i) (Icc 0 1)) = _
  rw [iUnion_of_empty, empty_union]
  simp only [sinkSourceEdge, fun i => framedPoints_planeSegment (contDiff_sinkSourceY i)
    (sideStart_lt (edgeSide i))]
  rw [← image_iUnion]
  congr 1
  ext x
  simp [sinkSourceFrames]

/-- The vertices of the web. -/
theorem vertices_sinkSourceWeb :
    sinkSourceWeb.vertices = planeSplit '' ({!₂[-5, 0, 0], !₂[5, 0, 0]} ∪ sinkSourceVertices) := by
  ext p
  constructor
  · rintro ⟨-, ⟨i, b⟩, rfl⟩
    refine ⟨_, ?_, (endFrame_sinkSourceEdge i b).symm⟩
    cases b <;> cases edgeSide i <;> simp [sideStart, sideStop, sinkSourceVertices]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨BoundarylessManifold.isInteriorPoint, ?_⟩
    have h : ∀ (i : Fin 4) (b : Bool) (u : ℝ),
        (bif b then sideStop (edgeSide i) else sideStart (edgeSide i)) = u →
        ∃ x, (endFrame sinkSourceEdge x).proj = planeSplit !₂[u, 0, 0] :=
      fun i b u hu => ⟨(i, b), by rw [endFrame_sinkSourceEdge, hu]⟩
    rcases hq with (rfl | rfl) | (rfl | rfl)
    · exact h 0 false _ rfl
    · exact h 2 true _ rfl
    · exact h 0 true _ rfl
    · exact h 2 false _ rfl

/-- The web has no end points. -/
theorem states_sinkSourceWeb (l : Fin 2) : sinkSourceWeb.states l = ∅ :=
  eq_empty_iff_forall_notMem.2 fun p ⟨hp, _⟩ => by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp

/-! ### The closed up braids -/

/-- The second coordinates of the strands of the braid of `σ`, closed up. -/
def braidY (σ : Equiv.Perm (Fin 2)) (i : Fin 2) : ℝ → ℝ :=
  closedStrand (strandPos 2 i) (strandPos 2 (σ i))

/-- The heights of the strands of a braid. -/
def braidZ (i : Fin 2) (t : ℝ) : ℝ :=
  ((i : ℝ) + 1) / 2 * hill t

/-- The heights of the strands of a braid are smooth. -/
theorem contDiff_braidZ (i : Fin 2) : ContDiff ℝ ∞ (braidZ i) :=
  contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id)))

/-- Off the middle interval the strands of a braid have height zero. -/
theorem braidZ_eq_zero (i : Fin 2) {t : ℝ} (ht : 1 ≤ |t|) : braidZ i t = 0 := by
  have h0 : hill t = 0 := by
    rw [hill, smoothTransition.zero_iff_nonpos]
    nlinarith [sq_abs t, abs_nonneg t]
  simp [braidZ, h0]

/-- The strands of the braid of `σ`, closed up, are a pair of edges. -/
theorem isEdgePair_braid (σ : Equiv.Perm (Fin 2)) : IsEdgePair (braidY σ) braidZ := by
  have hne : strandPos 2 (0 : Fin 2) ≠ strandPos 2 1 := strandPos_two_injective.ne (by decide)
  have hne' : strandPos 2 (σ 0) ≠ strandPos 2 (σ 1) :=
    strandPos_two_injective.ne (σ.injective.ne (by decide))
  have hc : closing (-5) = 0 ∧ closing 5 = 0 := by constructor <;> simp [closing, fan_zero']
  refine ⟨fun i => ⟨contDiff_closedStrand _ _, contDiff_braidZ i⟩, fun i => ⟨?_, ?_,
    braidZ_eq_zero i (by norm_num), braidZ_eq_zero i (by norm_num)⟩, ⟨?_, ?_⟩, fun t ht => ?_⟩
  · simp [braidY, closedStrand, hc]
  · simp [braidY, closedStrand, hc]
  · simpa only [braidY, deriv_closedStrand] using hne
  · simpa only [braidY, deriv_closedStrand, ne_eq, neg_inj] using hne'
  · have hcp := closing_pos ht
    by_cases h1 : |t| < 1
    · refine Or.inr fun e => ?_
      have hp : 0 < hill t := smoothTransition.pos_of_pos (by nlinarith [sq_abs t, abs_nonneg t])
      simp [braidZ] at e
      linarith
    · refine Or.inl fun e => ?_
      simp only [braidY] at e
      rcases le_abs.1 (not_lt.1 h1) with h1 | h1
      · rw [closedStrand_of_ge _ _ h1, closedStrand_of_ge _ _ h1] at e
        exact hne' (mul_right_cancel₀ hcp.ne' e)
      · rw [closedStrand_of_le _ _ (by linarith), closedStrand_of_le _ _ (by linarith)] at e
        exact hne (mul_right_cancel₀ hcp.ne' e)

/-- The braid of `σ` closed up at a source and a sink. -/
def braidWeb (σ : Equiv.Perm (Fin 2)) : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 :=
  planeWeb (isEdgePair_braid σ)

/-! ### The pictures -/

/-- Images under the splitting, inside and outside the image of the ball. -/
theorem planeSplit_image_inter_sdiff (A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :
    tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit '' A ∩
        pairsOver (planeSplit '' standardBall) =
      tangentPairMap planeSplit '' (A ∩ pairsOver standardBall) ∧
    tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit '' A \
        pairsOver (planeSplit '' standardBall) =
      tangentPairMap planeSplit '' (A \ pairsOver standardBall) := by
  have hiff : ∀ x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit x ∈
        pairsOver (planeSplit '' standardBall) ↔ x ∈ pairsOver standardBall := fun x =>
    injective_splitEuclidean.mem_set_image
  constructor <;> ext y <;> constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, (hiff x).1 hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hB⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (hiff x).2 hB⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, fun h => hy ((hiff x).2 h)⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hB⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, fun h => hB ((hiff x).1 h)⟩

/-- A point of a graph in the standard ball has its time in `[-3, 3]`. -/
theorem abs_le_of_graphPoint_mem {g k : ℝ → ℝ} {t a b c : ℝ}
    (h : graphPoint g k t a b c ∈ pairsOver standardBall) : |t| ≤ 3 := by
  simpa [graphPoint, graphCurve, spaceCurve] using h 0

/-- The picture of a sink next to a source through graphs. -/
theorem mem_sinkSource_two {x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))} :
    x ∈ sinkSource 2 ↔
      (∃ i, ∃ t ≤ (-1 / 2 : ℝ), ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
        x = graphPoint (fun t => strandPos 2 i * fan (-1 / 2 - t)) (fun _ => 0) t a b c) ∨
      ∃ i, ∃ t ≥ (1 / 2 : ℝ), ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
        x = graphPoint (fun t => strandPos 2 i * fan (t - 1 / 2)) (fun _ => 0) t a b c := by
  rw [sinkSource, mem_union, mem_iUnion, mem_iUnion]
  refine or_congr (exists_congr fun i => ?_) (exists_congr fun i => ?_)
  · exact mem_framedPoints_graph (g := fun t => strandPos 2 i * fan (-1 / 2 - t))
      (k := fun _ => 0) (contDiff_const.mul (contDiff_fan'.comp (contDiff_const.sub contDiff_id)))
      contDiff_const (uniqueDiffOn_Iic _)
  · exact mem_framedPoints_graph (g := fun t => strandPos 2 i * fan (t - 1 / 2))
      (k := fun _ => 0) (contDiff_const.mul (contDiff_fan'.comp (contDiff_id.sub contDiff_const)))
      contDiff_const (uniqueDiffOn_Ici _)

/-- In the standard ball the edges are the picture of a sink next to a source. -/
theorem sinkSourceFrames_inter :
    sinkSourceFrames ∩ pairsOver standardBall = sinkSource 2 ∩ pairsOver standardBall := by
  have key : ∀ (l : Fin 4) {t : ℝ}, |t| ≤ 3 → ∀ a b c : ℝ,
      graphPoint (sinkSourceY l) (fun _ => 0) t a b c =
        graphPoint (fun u => strandPos 2 (edgeStrand l) *
          bif edgeSide l then fan (u - 1 / 2) else fan (-1 / 2 - u)) (fun _ => 0) t a b c :=
    fun l t ht a b c => by
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      refine graphPoint_eq ?_ (EventuallyEq.refl _ _) a b c
      filter_upwards [Ioo_mem_nhds (show (-4 : ℝ) < t by linarith) (show t < 4 by linarith)]
        with u hu
      simp only [sinkSourceY]
      cases edgeSide l
      · simp [sideProfile, sideStart, sideStop, fan_eq_one (u := u + 5) (by linarith [hu.1])]
      · simp [sideProfile, sideStart, sideStop, fan_eq_one (u := 5 - u) (by linarith [hu.2])]
  ext x
  refine ⟨fun ⟨⟨l, t, ht, a, b, c, ha, hb, hx⟩, hB⟩ => ⟨?_, hB⟩, fun ⟨hx, hB⟩ => ⟨?_, hB⟩⟩
  · subst hx
    rw [key l (abs_le_of_graphPoint_mem hB), mem_sinkSource_two]
    revert ht
    cases hs : edgeSide l <;> intro ht
    · exact Or.inl ⟨edgeStrand l, t, ht.2, a, b, c, ha, hb, rfl⟩
    · exact Or.inr ⟨edgeStrand l, t, ht.1, a, b, c, ha, hb, rfl⟩
  · rw [mem_sinkSource_two] at hx
    rcases hx with ⟨i, t, ht, a, b, c, ha, hb, rfl⟩ | ⟨i, t, ht, a, b, c, ha, hb, rfl⟩
    · obtain ⟨h1, -⟩ := abs_le.1 (abs_le_of_graphPoint_mem hB)
      refine ⟨![0, 1] i, t, ?_, a, b, c, ha, hb, ((key _ (abs_le_of_graphPoint_mem hB) a b c).trans
        ?_).symm⟩
      · fin_cases i <;>
          exact ⟨by simp [edgeSide, sideStart]; linarith, by simpa [edgeSide, sideStop] using ht⟩
      · fin_cases i <;> rfl
    · obtain ⟨-, h2⟩ := abs_le.1 (abs_le_of_graphPoint_mem hB)
      refine ⟨![2, 3] i, t, ?_, a, b, c, ha, hb, ((key _ (abs_le_of_graphPoint_mem hB) a b c).trans
        ?_).symm⟩
      · fin_cases i <;>
          exact ⟨by simpa [edgeSide, sideStart] using ht, by simp [edgeSide, sideStop]; linarith⟩
      · fin_cases i <;> rfl

/-- In the standard ball the closed up braid is the braid. -/
theorem braidFrames_inter (σ : Equiv.Perm (Fin 2)) :
    pairFrames (braidY σ) braidZ ∩ pairsOver standardBall =
      braid σ ∩ pairsOver standardBall := by
  have key : ∀ (i : Fin 2) {t : ℝ}, |t| ≤ 3 → ∀ a b c : ℝ,
      graphPoint (braidY σ i) (braidZ i) t a b c =
        graphPoint (fun t => strandPos 2 i +
          (strandPos 2 (σ i) - strandPos 2 i) * smoothTransition ((t + 1) / 2)) (braidZ i) t a b c :=
    fun i t ht a b c => by
      refine graphPoint_eq ?_ (EventuallyEq.refl _ _) a b c
      filter_upwards [(continuous_abs.continuousAt (x := t)).eventually_lt continuousAt_const
        (show |t| < 4 by linarith)] with u hu
      exact closedStrand_of_abs_le _ _ hu.le
  ext x
  refine ⟨fun ⟨⟨i, t, _, a, b, c, ha, hb, hx⟩, hB⟩ => ⟨?_, hB⟩, fun ⟨hx, hB⟩ => ⟨?_, hB⟩⟩
  · subst hx
    exact mem_iUnion.2 ⟨i, t, trivial, a, b, c, ha, hb, key i (abs_le_of_graphPoint_mem hB) a b c⟩
  · obtain ⟨i, t, -, a, b, c, ha, hb, rfl⟩ := mem_iUnion.1 hx
    have ht : |t| ≤ 3 := abs_le_of_graphPoint_mem
      (g := fun t => strandPos 2 i + (strandPos 2 (σ i) - strandPos 2 i) *
        smoothTransition ((t + 1) / 2)) (k := braidZ i) (a := a) (b := b) (c := c) hB
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    exact ⟨i, t, ⟨by linarith, by linarith⟩, a, b, c, ha, hb, (key i ht a b c).symm⟩

/-- Away from the middle interval an edge runs on a line of a braid. -/
theorem sinkSourceY_eventuallyEq (σ : Equiv.Perm (Fin 2)) (i : Fin 4) {t : ℝ}
    (h : bif edgeSide i then 3 / 2 < t else t < -3 / 2) :
    sinkSourceY i =ᶠ[𝓝 t]
        braidY σ (bif edgeSide i then σ.symm (edgeStrand i) else edgeStrand i) ∧
      (fun _ => (0 : ℝ)) =ᶠ[𝓝 t]
        braidZ (bif edgeSide i then σ.symm (edgeStrand i) else edgeStrand i) := by
  revert h
  simp only [sinkSourceY, EventuallyEq]
  cases edgeSide i <;> intro h
  · have hn : ∀ᶠ u in 𝓝 t, u < -3 / 2 := eventually_lt_nhds h
    refine ⟨hn.mono fun u hu => ?_, hn.mono fun u hu => ?_⟩
    · simp [braidY, closedStrand_of_le _ _ (show u ≤ -1 by linarith), closing, sideProfile,
        sideStart, sideStop, fan_eq_one (u := -1 / 2 - u) (by linarith),
        fan_eq_one (u := 5 - u) (by linarith)]
    · exact (braidZ_eq_zero _ (le_abs.2 (.inr (by linarith)))).symm
  · have hn : ∀ᶠ u in 𝓝 t, 3 / 2 < u := eventually_gt_nhds h
    refine ⟨hn.mono fun u hu => ?_, hn.mono fun u hu => ?_⟩
    · simp [braidY, closedStrand_of_ge _ _ (show 1 ≤ u by linarith), closing, sideProfile,
        sideStart, sideStop, fan_eq_one (u := u - 2⁻¹) (by linarith),
        fan_eq_one (u := u + 5) (by linarith)]
    · exact (braidZ_eq_zero _ (le_abs.2 (.inl (by linarith)))).symm

/-- The profile `fan` is between `0` and `1` from `0` on. -/
theorem fan_mem_Icc {u : ℝ} (h : 0 ≤ u) : fan u ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt 1 u with h1 | h1
  · simp [fan_eq_one h1]
  · have h2 := smoothTransition.nonneg (1 - u)
    have h3 := smoothTransition.le_one (1 - u)
    simp only [fan, mem_Icc]
    constructor <;> nlinarith

/-- Outside the standard ball the sink next to the source and a braid have the same points. -/
theorem sinkSourceFrames_sdiff (σ : Equiv.Perm (Fin 2)) :
    sinkSourceFrames \ pairsOver standardBall =
      pairFrames (braidY σ) braidZ \ pairsOver standardBall := by
  have hpos : ∀ m : Fin 2, |strandPos 2 m| ≤ 1 := fun m => by
    fin_cases m <;> norm_num [strandPos, abs_le]
  refine subset_antisymm ?_ ?_
  · rintro x ⟨⟨i, t, ht, a, b, c, ha, hb, rfl⟩, hB⟩
    have h : bif edgeSide i then 3 / 2 < t else t < -3 / 2 := by
      by_contra hc
      refine hB fun l => ?_
      have h1 : |sinkSourceY i t| ≤ 1 := by
        obtain ⟨p1, p2⟩ := fan_mem_Icc (sub_nonneg.2 ht.1)
        obtain ⟨q1, q2⟩ := fan_mem_Icc (sub_nonneg.2 ht.2)
        rw [sinkSourceY, abs_mul]
        refine mul_le_one₀ (hpos _) (abs_nonneg _) ?_
        rw [sideProfile, abs_of_nonneg (mul_nonneg p1 q1)]
        exact mul_le_one₀ p2 q1 q2
      show |(!₂[t, sinkSourceY i t, 0] : EuclideanSpace ℝ (Fin 3)) l| ≤ 3
      revert ht hc
      cases edgeSide i <;> intro ht hc <;> fin_cases l <;>
        simp [sideStart, sideStop, abs_le] at ht hc h1 ⊢ <;> constructor <;>
        linarith [ht.1, ht.2]
    obtain ⟨e₁, e₂⟩ := sinkSourceY_eventuallyEq σ i h
    have he := graphPoint_eq e₁ e₂ a b c
    refine ⟨⟨_, t, ?_, a, b, c, ha, hb, he⟩, hB⟩
    revert ht
    cases edgeSide i <;> intro ht <;> simp [sideStart, sideStop] at ht ⊢ <;>
      constructor <;> linarith [ht.1, ht.2]
  · rintro x ⟨⟨m, t, ht, a, b, c, ha, hb, rfl⟩, hB⟩
    have ht2 : 2 < |t| := by
      by_contra hc
      rw [not_lt] at hc
      refine hB fun l => ?_
      have h4 : |t| ≤ 4 := by linarith
      have s1 := smoothTransition.nonneg ((t + 1) / 2)
      have s2 := smoothTransition.le_one ((t + 1) / 2)
      have h3 : 0 ≤ hill t ∧ hill t ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
      have p1 := abs_le.1 (hpos m)
      have p2 := abs_le.1 (hpos (σ m))
      show |(!₂[t, braidY σ m t, braidZ m t] : EuclideanSpace ℝ (Fin 3)) l| ≤ 3
      rw [abs_le] at hc
      fin_cases l <;> simp [braidY, braidZ, closedStrand_of_abs_le _ _ h4, abs_le]
      · constructor <;> linarith
      · constructor <;> nlinarith
      · have ha' : |hill t| ≤ 1 := abs_le.2 ⟨by linarith [h3.1], h3.2⟩
        fin_cases m <;> simp <;> linarith [abs_nonneg (hill t)]
    obtain ⟨i, hi, hts, hI⟩ : ∃ i : Fin 4,
        (bif edgeSide i then σ.symm (edgeStrand i) else edgeStrand i) = m ∧
        (bif edgeSide i then 3 / 2 < t else t < -3 / 2) ∧
        t ∈ Icc (sideStart (edgeSide i)) (sideStop (edgeSide i)) := by
      rcases lt_abs.1 ht2 with h2 | h2
      · refine ⟨![2, 3] (σ m), ?_⟩
        have hd : edgeSide (![2, 3] (σ m)) = true ∧ edgeStrand (![2, 3] (σ m)) = σ m := by
          generalize σ m = k
          fin_cases k <;> exact ⟨rfl, rfl⟩
        rw [hd.1, hd.2]
        exact ⟨σ.symm_apply_apply m, show 3 / 2 < t by linarith,
          show 1 / 2 ≤ t by linarith, ht.2⟩
      · refine ⟨![0, 1] m, ?_⟩
        have hd : edgeSide (![0, 1] m) = false ∧ edgeStrand (![0, 1] m) = m := by
          fin_cases m <;> exact ⟨rfl, rfl⟩
        rw [hd.1, hd.2]
        exact ⟨rfl, show t < -3 / 2 by linarith, ht.1, show t ≤ -1 / 2 by linarith⟩
    obtain ⟨e₁, e₂⟩ := sinkSourceY_eventuallyEq σ i hts
    rw [hi] at e₁ e₂
    exact ⟨⟨i, t, hI, a, b, c, ha, hb, (graphPoint_eq e₁ e₂ a b c).symm⟩, hB⟩

/-- The outer vertices are outside the ball, the inner ones inside. -/
theorem vertices_inter_sdiff :
    ({!₂[-5, 0, 0], !₂[5, 0, 0]} : Set (EuclideanSpace ℝ (Fin 3))) ∩ standardBall = ∅ ∧
      sinkSourceVertices ⊆ standardBall := by
  constructor
  · refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, hB⟩ => ?_
    rcases hp with rfl | rfl <;>
      · have := hB 0
        norm_num at this
  · rintro p (rfl | rfl) l <;> fin_cases l <;> norm_num [abs_le]

/-- The closed up braid: its picture in the ball, its vertices and its end points. -/
theorem braidWeb_picture (σ : Equiv.Perm (Fin 2)) :
    (braidWeb σ).frames ∩ pairsOver (planeSplit '' standardBall) =
        tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit ''
          (braid σ ∩ pairsOver standardBall) ∧
      (braidWeb σ).vertices ∩ planeSplit '' standardBall = ∅ ∧
      ∀ l, (braidWeb σ).states l = ∅ := by
  refine ⟨?_, ?_, states_planeWeb _⟩
  · rw [braidWeb, frames_planeWeb, (planeSplit_image_inter_sdiff _).1, braidFrames_inter]
  · rw [braidWeb, vertices_planeWeb, ← image_pair planeSplit, ← image_inter (f := planeSplit) injective_splitEuclidean,
      vertices_inter_sdiff.1, image_empty]

/-- The sink next to the source: its picture in the ball, its vertices there, no end points, and
outside the ball the same as every closed up braid. -/
theorem sinkSourceWeb_picture :
    sinkSourceWeb.frames ∩ pairsOver (planeSplit '' standardBall) =
        tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit ''
          (sinkSource 2 ∩ pairsOver standardBall) ∧
      sinkSourceWeb.vertices ∩ planeSplit '' standardBall =
        planeSplit '' (sinkSourceVertices ∩ standardBall) ∧
      (∀ l, sinkSourceWeb.states l = ∅) ∧
      ∀ σ, sinkSourceWeb.frames \ pairsOver (planeSplit '' standardBall) =
          (braidWeb σ).frames \ pairsOver (planeSplit '' standardBall) ∧
        sinkSourceWeb.vertices \ planeSplit '' standardBall =
          (braidWeb σ).vertices \ planeSplit '' standardBall := by
  obtain ⟨hout, hin⟩ := vertices_inter_sdiff
  refine ⟨?_, ?_, states_sinkSourceWeb, fun σ => ⟨?_, ?_⟩⟩
  · rw [frames_sinkSourceWeb, (planeSplit_image_inter_sdiff _).1, sinkSourceFrames_inter]
  · rw [vertices_sinkSourceWeb, ← image_inter (f := planeSplit) injective_splitEuclidean, union_inter_distrib_right,
      hout, empty_union]
  · rw [frames_sinkSourceWeb, braidWeb, frames_planeWeb, (planeSplit_image_inter_sdiff _).2,
      (planeSplit_image_inter_sdiff _).2, sinkSourceFrames_sdiff]
  · rw [vertices_sinkSourceWeb, braidWeb, vertices_planeWeb, ← image_pair planeSplit,
      ← image_sdiff (f := planeSplit) injective_splitEuclidean,
      ← image_sdiff (f := planeSplit) injective_splitEuclidean,
      union_sdiff_distrib, sdiff_eq_empty.2 hin, union_empty]

/-- The sink next to the source and the two closed up braids are different. -/
theorem sinkSourceWebs_ne :
    (∀ σ, sinkSourceWeb ≠ braidWeb σ) ∧ braidWeb 1 ≠ braidWeb (Equiv.swap 0 1) := by
  refine ⟨fun σ he => ?_, fun he => ?_⟩
  · have h : planeSplit !₂[1 / 2, 0, 0] ∈ sinkSourceWeb.vertices := by
      rw [vertices_sinkSourceWeb]
      exact mem_image_of_mem _ (Or.inr (Or.inr rfl))
    rw [he, braidWeb, vertices_planeWeb] at h
    rcases h with h | h <;>
      · have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (injective_splitEuclidean h)
        norm_num at this
  · obtain ⟨X, hX, hX1⟩ : ∃ X ∈ pairFrames (braidY 1) braidZ,
        X.1 = (graphCurve (braidY 1 0) (braidZ 0) 0).proj :=
      ⟨_, ⟨0, 0, ⟨by norm_num, by norm_num⟩, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩
    have hmem : tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit X ∈
        (braidWeb 1).frames := by
      rw [braidWeb, frames_planeWeb]
      exact mem_image_of_mem _ hX
    rw [he, braidWeb, frames_planeWeb] at hmem
    obtain ⟨y, ⟨j, t, -, a, c, d, -, -, rfl⟩, hy⟩ := hmem
    have e := (injective_splitEuclidean (congrArg Sigma.fst hy)).trans hX1
    have e0 : t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    subst e0
    have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
    have hh : hill 0 = 1 := by simp [hill, smoothTransition.one]
    have hs : 0 < smoothTransition (1 / 2) := smoothTransition.pos_of_pos (by norm_num)
    fin_cases j <;>
      simp [graphCurve, spaceCurve, braidY, braidZ, hh, strandPos,
        closedStrand_of_abs_le _ _ (show |(0 : ℝ)| ≤ 4 by norm_num)] at e1 e2
    rcases e1 with e1 | e1 <;> linarith

end Skein.WebPicture

end
