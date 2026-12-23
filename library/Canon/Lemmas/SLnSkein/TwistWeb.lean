/-
Two webs of a source and a sink, one with a full turn of the framing inside the standard ball.
-/
import Canon.Lemmas.SLnSkein.SpaceEdges

/-!
# A twist example in the thickened plane

Two edges from a source at `x = -5` to a sink at `x = 5` form a `2`-web: one along the first
axis, the other around the standard ball.  With a full turn of the framing on the first, or
without, they are the twisted or the straight strand inside the ball and agree outside it.
-/

open scoped Manifold ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.WebPicture

/-- The strand along the first axis whose framing makes one full turn over `[-1, 1]`. -/
def twistCurve : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  fun t => ⟨!₂[t, 0, 0], (!₂[0, -sin (2 * π * smoothTransition ((t + 1) / 2)),
    cos (2 * π * smoothTransition ((t + 1) / 2))] : EuclideanSpace ℝ (Fin 3))⟩

/-- The strand along the first axis with vertical framing. -/
def axisCurve : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  graphCurve (fun _ => 0) fun _ => 0

/-- The picture of a twist consists of the framed points of the twisted strand. -/
theorem twist_eq : twist = framedPoints twistCurve univ := rfl

/-- The picture of a straight strand consists of the framed points of the axis. -/
theorem straight_eq : straight = framedPoints axisCurve univ := by
  have h : (fun t : ℝ => (!₂[t, 0 + (0 - 0) * smoothTransition ((t + 1) / 2), 0 * hill t] :
      EuclideanSpace ℝ (Fin 3))) = fun t => !₂[t, 0, 0] := by
    funext t
    simp
  simp only [straight, strand, axisCurve, graphCurve, h]

/-- Off the middle interval the framing of the twisted strand is vertical. -/
theorem twistCurve_eq {t : ℝ} (ht : 1 ≤ |t|) : twistCurve t = axisCurve t := by
  refine tangentBundle_ext rfl (PiLp.ext fun i => ?_)
  rcases le_abs.1 ht with h | h
  · have hs := smoothTransition.one_of_one_le (x := (t + 1) / 2) (by linarith)
    fin_cases i <;> simp [twistCurve, axisCurve, graphCurve, spaceCurve, hs]
  · have hs := smoothTransition.zero_of_nonpos (x := (t + 1) / 2) (by linarith)
    fin_cases i <;> simp [twistCurve, axisCurve, graphCurve, spaceCurve, hs]

/-- The twisted strand and the axis have the same velocities. -/
theorem curveVelocity_twistCurve (t : ℝ) :
    @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity twistCurve univ t)
      (curveVelocity axisCurve univ t) :=
  curveVelocity_congr (mem_univ t) fun _ _ => rfl

/-- The second coordinates of the axis and of the edge around the ball. -/
def loopY : Fin 2 → ℝ → ℝ :=
  ![fun _ => 0, closedStrand 4 4]

/-- The heights of the two edges, which are zero. -/
def flatZ : Fin 2 → ℝ → ℝ :=
  fun _ _ => 0

/-- The axis and the edge around the ball give a pair of edges. -/
theorem isEdgePair_loop : IsEdgePair loopY flatZ := by
  refine ⟨fun i => ⟨?_, contDiff_const⟩, fun i => ?_, ?_, fun t ht => Or.inl fun e => ?_⟩
  · fin_cases i
    · exact contDiff_const
    · exact contDiff_closedStrand 4 4
  · fin_cases i <;> simp [loopY, flatZ, closedStrand, closing, fan_zero']
  · simp only [loopY, Matrix.cons_val_zero, Matrix.cons_val_one, deriv_const', deriv_closedStrand]
    norm_num
  · simp [loopY, closedStrand] at e
    exact (closing_pos ht).ne' e

/-- The twisted edge, in the thickened plane. -/
def twistedEdge : ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  fun s => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (twistCurve (affineTime (-5) 5 s))

/-- The twisted edge and the edge around the ball. -/
def twistEdges :
    Fin 2 → ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  ![twistedEdge, planeEdge (loopY 1) (flatZ 1)]

/-- The twisted edge is a regular framed curve. -/
theorem isFramedCurve_twistedEdge : IsFramedCurve twistedEdge (Icc 0 1) := by
  have haff : ContDiff ℝ ∞ (affineTime (-5) 5) := by unfold affineTime; fun_prop
  have hp := contMDiff_graph (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (0 : ℝ)))
  refine ⟨(contMDiff_splitEuclidean.comp (hp.comp haff.contMDiff)).contMDiffOn, ?_,
    fun s hs => LinearIndependent.pair_iff.2 fun a b hab => ?_⟩
  · refine ((contMDiff_splitEuclidean.continuous_tangentMap (by simp)).comp ?_).continuousOn
    refine (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      (Continuous.prodMk (hp.continuous.comp haff.continuous) ?_)
    have hst : Continuous fun s => smoothTransition ((affineTime (-5) 5 s + 1) / 2) :=
      smoothTransition.continuous.comp ((haff.continuous.add continuous_const).div_const 2)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · set p := (twistCurve (affineTime (-5) 5 s)).proj
    set u : EuclideanSpace ℝ (Fin 3) := (twistCurve (affineTime (-5) 5 s)).2 with hu
    set w : EuclideanSpace ℝ (Fin 3) := !₂[1, deriv (fun _ : ℝ => (0 : ℝ)) (affineTime (-5) 5 s),
      deriv (fun _ : ℝ => (0 : ℝ)) (affineTime (-5) 5 s)] with hw
    have hv : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity twistedEdge (Icc 0 1) s)
        (splitDiff p ((10 : ℝ) • w)) :=
      Eq.trans (curveVelocity_congr hs fun _ _ => rfl)
        (curveVelocity_planeEdge contDiff_const contDiff_const hs)
    have hl : a • ((10 : ℝ) • w) + b • u = 0 := by
      refine injective_mfderiv_planeSplit p ?_
      show splitDiff p _ = splitDiff p 0
      rw [map_zero, map_add, (splitDiff p).map_smul a, (splitDiff p).map_smul b]
      exact (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) × ℝ => a • x + b • y)
        hv.symm rfl).trans hab
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hl
    have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hl
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hl
    simp [hw, hu, twistCurve] at e0 e1 e2
    subst e0
    refine ⟨rfl, ?_⟩
    set θ := 2 * π * smoothTransition ((affineTime (-5) 5 s + 1) / 2)
    rcases e1 with h | h
    · exact h
    · rcases e2 with h' | h'
      · exact h'
      · have := sin_sq_add_cos_sq θ
        rw [h, h'] at this
        norm_num at this

/-- The twisted edge has the base points of the straight one, and its framings at the ends. -/
theorem twistEdges_spec :
    (∀ i s, (twistEdges i s).proj = (planeEdge (loopY i) (flatZ i) s).proj) ∧
      ∀ x, endFrame twistEdges x = endFrame (fun i => planeEdge (loopY i) (flatZ i)) x := by
  refine ⟨fun i s => ?_, fun ⟨i, b⟩ => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i
    · have ht : 1 ≤ |affineTime (-5) 5 (endTime b)| := by
        cases b <;> norm_num [endTime, affineTime]
      exact congrArg (tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit) (twistCurve_eq ht)
    · rfl

/-- The twisted edge and the edge around the ball form a `2`-web. -/
theorem isWebParam_twistEdges :
    IsWebParam 2
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ))
      twistEdges := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := isWebParam_planeEdges isEdgePair_loop
  obtain ⟨hp, he⟩ := twistEdges_spec
  have hv : ∀ x, endVelocity twistEdges x =
      endVelocity (fun i => planeEdge (loopY i) (flatZ i)) x := fun x => by
    refine curveVelocity_congr ?_ fun r _ => hp x.1 r
    cases x.2 <;> simp [endTime]
  have hf : ∀ x, endFraming twistEdges x =
      endFraming (fun i => planeEdge (loopY i) (flatZ i)) x := fun x =>
    congrArg (fun y : TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) =>
      (show EuclideanSpace ℝ (Fin 2) × ℝ from y.2)) (he x)
  refine ⟨h1, fun j => ⟨?_, fun t _ => BoundarylessManifold.isInteriorPoint⟩, h3, fun i => i.elim0,
    fun i j t ht t' ht' e => ?_, fun x => ?_, fun x y => ?_, fun x => ?_⟩
  · fin_cases j
    · exact isFramedCurve_twistedEdge
    · exact isFramedCurve_planeEdge (isEdgePair_loop.smooth 1).1 (isEdgePair_loop.smooth 1).2
  · rw [hp] at e ⊢
    exact h5 i j t ht t' ht' (e.trans (hp j t'))
  · rw [he, hf]
    exact h6 x
  · simp only [he]
    exact h7 x y
  · simp only [he, hv, hf]
    exact h8 x

/-- The web of the twisted edge and the edge around the ball. -/
def twistedWeb : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 where
  frames := webFrames (Fin.elim0 : Fin 0 → _) twistEdges
  vertices := webVertices twistEdges
  states := webStates twistEdges fun _ _ => 0
  exists_param := ⟨_, _, _, _, _, isWebParam_twistEdges, rfl, rfl, rfl⟩

/-- The twisted and the straight strand, closed up outside the ball. -/
def twistWebs : Fin 2 → FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 :=
  ![twistedWeb, planeWeb isEdgePair_loop]

/-- The oriented framed points of a curve over `[-5, 5]`. -/
def pieceFrames (F : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  {x | ∃ t ∈ Icc (-5 : ℝ) 5, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
    x = ⟨(F t).proj, a • curveVelocity F univ t, b • (F t).2 + c • curveVelocity F univ t⟩}

/-- Inside the ball a curve over `x = t` is its piece over `[-5, 5]`. -/
theorem pieceFrames_inter {F : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hF : ∀ t, (F t).proj 0 = t) :
    pieceFrames F ∩ pairsOver standardBall = framedPoints F univ ∩ pairsOver standardBall := by
  ext x
  refine ⟨fun ⟨⟨t, _, h⟩, hB⟩ => ⟨⟨t, trivial, h⟩, hB⟩, ?_⟩
  rintro ⟨⟨t, -, a, b, c, ha, hb, rfl⟩, hB⟩
  have h3 : |(F t).proj 0| ≤ 3 := hB 0
  rw [hF, abs_le] at h3
  exact ⟨⟨t, ⟨by linarith [h3.1], by linarith [h3.2]⟩, a, b, c, ha, hb, rfl⟩, hB⟩

/-- The edge around the ball does not meet it. -/
theorem pieceFrames_loop_inter :
    pieceFrames (graphCurve (loopY 1) (flatZ 1)) ∩ pairsOver standardBall = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x ⟨⟨t, _, a, b, c, _, _, hx⟩, hB⟩ => ?_
  subst hx
  have h0 : |t| ≤ 3 := hB 0
  have h1 : |loopY 1 t| ≤ 3 := hB 1
  simp [loopY, closedStrand_of_abs_le 4 4 (show |t| ≤ 4 by linarith)] at h1
  norm_num at h1

/-- Outside the ball the twisted strand is the axis. -/
theorem pieceFrames_twist_sdiff :
    pieceFrames twistCurve \ pairsOver standardBall =
      pieceFrames axisCurve \ pairsOver standardBall := by
  have key : ∀ t a b c : ℝ, (⟨(twistCurve t).proj, a • curveVelocity twistCurve univ t,
      b • (twistCurve t).2 + c • curveVelocity twistCurve univ t⟩ :
        TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ∉ pairsOver standardBall →
      (⟨(twistCurve t).proj, a • curveVelocity twistCurve univ t,
        b • (twistCurve t).2 + c • curveVelocity twistCurve univ t⟩ :
          TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
        ⟨(axisCurve t).proj, a • curveVelocity axisCurve univ t,
          b • (axisCurve t).2 + c • curveVelocity axisCurve univ t⟩ := by
    intro t a b c hB
    have ht : 1 ≤ |t| := by
      by_contra hlt
      refine hB fun i => ?_
      fin_cases i <;> simp [twistCurve]
      linarith [not_le.1 hlt]
    refine tangentPair_ext rfl (congrArg (a • ·) (curveVelocity_twistCurve t)) ?_
    exact congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 3) => b • u + c • v)
      (congrArg (fun y : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
        (y.2 : EuclideanSpace ℝ (Fin 3))) (twistCurve_eq ht)) (curveVelocity_twistCurve t)
  ext x
  constructor
  · rintro ⟨⟨t, ht, a, b, c, ha, hb, rfl⟩, hB⟩
    exact ⟨⟨t, ht, a, b, c, ha, hb, key t a b c hB⟩, hB⟩
  · rintro ⟨⟨t, ht, a, b, c, ha, hb, rfl⟩, hB⟩
    exact ⟨⟨t, ht, a, b, c, ha, hb, (key t a b c hB).symm⟩, hB⟩

/-- The framed points of the two webs are the images of the pieces they are drawn from. -/
theorem frames_twistWebs (i : Fin 2) :
    (twistWebs i).frames = tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit ''
      (pieceFrames (![twistCurve, axisCurve] i) ∪
        pieceFrames (graphCurve (loopY 1) (flatZ 1))) := by
  fin_cases i
  · show (⋃ i : Fin 0, _) ∪ (⋃ j : Fin 2, framedPoints (twistEdges j) (Icc 0 1)) = _
    rw [iUnion_of_empty, empty_union, image_union]
    have h0 : framedPoints (twistEdges 0) (Icc 0 1) =
        tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit '' pieceFrames twistCurve :=
      framedPoints_splitCurve (contMDiff_graph contDiff_const contDiff_const)
    have h1 : framedPoints (twistEdges 1) (Icc 0 1) =
        tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit ''
          pieceFrames (graphCurve (loopY 1) (flatZ 1)) :=
      framedPoints_planeEdge (isEdgePair_loop.smooth 1).1 (isEdgePair_loop.smooth 1).2
    ext x
    simp only [mem_iUnion, mem_union, Fin.exists_fin_two, h0, h1]
    rfl
  · show (planeWeb isEdgePair_loop).frames = _
    rw [frames_planeWeb]
    congr 1
    ext x
    simp only [pairFrames, mem_ofPred_eq, mem_union, Fin.exists_fin_two]
    rfl

/-- The two webs have the source and the sink as vertices. -/
theorem vertices_twistWebs (i : Fin 2) :
    (twistWebs i).vertices = {planeSplit !₂[-5, 0, 0], planeSplit !₂[5, 0, 0]} := by
  fin_cases i
  · refine Eq.trans ?_ (vertices_planeWeb isEdgePair_loop)
    show webVertices twistEdges = webVertices _
    simp only [webVertices, twistEdges_spec.2]
  · exact vertices_planeWeb isEdgePair_loop

/-- The two webs have no end points. -/
theorem states_twistWebs (i l : Fin 2) : (twistWebs i).states l = ∅ := by
  fin_cases i
  · exact eq_empty_iff_forall_notMem.2 fun p ⟨hp, _⟩ => by
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
  · exact states_planeWeb isEdgePair_loop l

/-- Inside the ball the two webs are the twist and the straight strand, without vertices, and
outside it they agree. -/
theorem twistWebs_picture :
    (∀ i, (twistWebs i).frames ∩ pairsOver (planeSplit '' standardBall) =
        tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit ''
          (![twist, straight] i ∩ pairsOver standardBall)) ∧
      (∀ i, (twistWebs i).vertices ∩ planeSplit '' standardBall = ∅) ∧
      ∀ i j, (twistWebs i).frames \ pairsOver (planeSplit '' standardBall) =
        (twistWebs j).frames \ pairsOver (planeSplit '' standardBall) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · rw [frames_twistWebs, (image_planeSplit_inter_sdiff _).1, union_inter_distrib_right,
      pieceFrames_loop_inter, union_empty]
    fin_cases i
    · simp [pieceFrames_inter (F := twistCurve) fun t => by simp [twistCurve], twist_eq]
    · simp [pieceFrames_inter (F := axisCurve) fun t => by
        simp [axisCurve, graphCurve, spaceCurve], straight_eq]
  · rw [vertices_twistWebs]
    refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, x, hx, hxp⟩ => ?_
    rcases hp with rfl | rfl <;>
      · have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (injective_splitEuclidean hxp)
        have := abs_le.1 (hx 0)
        simp_all
        norm_num at this
  · have key : ∀ i, (twistWebs i).frames \ pairsOver (planeSplit '' standardBall) =
        (twistWebs 1).frames \ pairsOver (planeSplit '' standardBall) := fun i => by
      fin_cases i
      · rw [frames_twistWebs, frames_twistWebs, (image_planeSplit_inter_sdiff _).2,
          (image_planeSplit_inter_sdiff _).2, union_sdiff_distrib, union_sdiff_distrib]
        simp [pieceFrames_twist_sdiff]
      · rfl
    exact fun i j => (key i).trans (key j).symm

/-- The twisted web is not the straight one. -/
theorem twistWebs_ne : twistWebs 0 ≠ twistWebs 1 := by
  intro he
  have h := congrArg
    (fun W : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 =>
      W.frames ∩ pairsOver (planeSplit '' standardBall)) he
  obtain ⟨hP, -, -⟩ := twistWebs_picture
  simp only [hP 0, hP 1, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hX : (⟨(twistCurve 0).proj, (1 : ℝ) • curveVelocity twistCurve univ 0,
      (1 : ℝ) • (twistCurve 0).2 + (0 : ℝ) • curveVelocity twistCurve univ 0⟩ :
        TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ∈ twist ∩ pairsOver standardBall := by
    refine ⟨⟨0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩, fun i => ?_⟩
    fin_cases i <;> simp [twistCurve]
  obtain ⟨Y, ⟨hY, -⟩, hYX⟩ := h.le (mem_image_of_mem _ hX)
  rw [straight_eq] at hY
  obtain ⟨t, -, a, b, c, -, hb, rfl⟩ := hY
  have ht : t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0)
    (injective_splitEuclidean (congrArg Sigma.fst hYX))
  subst ht
  have e := tangentPairMap_injective (injective_mfderiv_planeSplit _) hYX
  have e2 := congrArg (fun q : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
    (show EuclideanSpace ℝ (Fin 3) from q.2.2) 2) e
  have hv : @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity axisCurve univ (0 : ℝ)) !₂[1, 0, 0] :=
    curveVelocity_graph (hasDerivAt_const _ _) (hasDerivAt_const _ _)
  have hv' : @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity twistCurve univ (0 : ℝ)) !₂[1, 0, 0] :=
    (curveVelocity_twistCurve 0).trans hv
  have hhalf : smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
    have hpos := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [smoothTransition]
    norm_num
    field_simp
    ring
  have e3 : (b • (show EuclideanSpace ℝ (Fin 3) from (axisCurve 0).2) +
        c • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))) 2 =
      ((1 : ℝ) • (show EuclideanSpace ℝ (Fin 3) from (twistCurve 0).2) +
        (0 : ℝ) • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))) 2 :=
    (congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
      (b • (show EuclideanSpace ℝ (Fin 3) from (axisCurve 0).2) + c • v) 2) hv.symm).trans
      (e2.trans (congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
        ((1 : ℝ) • (show EuclideanSpace ℝ (Fin 3) from (twistCurve 0).2) + (0 : ℝ) • v) 2) hv'))
  rw [one_div] at hhalf
  simp [twistCurve, axisCurve, graphCurve, spaceCurve, hhalf] at e3
  rw [show 2 * π * 2⁻¹ = π by ring, cos_pi] at e3
  linarith

end Skein.WebPicture

end
