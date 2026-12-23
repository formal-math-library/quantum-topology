/-
A trivial arc at the wall with a second arc beside it whose ends lie between its heights.
-/
import Canon.Lemmas.SLnSkein.RelatorExamples

/-!
# Two arcs at one wall

The trivial arc at the wall, with the states `0` and `2`, together with an arc over `x₁ ∈ [5, 6]`,
outside the standard half-ball, whose ends have the state `1` and heights between those of the
first one.  So the ends of the first arc are not consecutive on their wall.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.WebPicture

/-- An arc at the wall over `x₁ ∈ [5, 6]` with heights between `-1/4` and `1/4`. -/
def besideEdge : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  halfCurve (fun s => s - s ^ 2) (fun s => 5 + s) fun s => (s - 1 / 2) / 2

/-- The two arcs. -/
def betweenEdges : Fin 2 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  ![capEdge, besideEdge]

/-- The coordinates of a point of one of the two arcs. -/
theorem betweenEdges_coords {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (betweenEdges 0 s).proj.1.1 1 = s - 1 / 2 ∧ (betweenEdges 1 s).proj.1.1 1 = 5 + s ∧
      (betweenEdges 0 s).proj.2 = s - 1 / 2 ∧ (betweenEdges 1 s).proj.2 = (s - 1 / 2) / 2 := by
  have hx : 0 ≤ s - s ^ 2 := by nlinarith [hs.1, hs.2]
  refine ⟨?_, ?_, rfl, rfl⟩
  · show (halfPoint (s - s ^ 2) (s - 1 / 2)).1 1 = _
    rw [coe_halfPoint hx]
    simp
  · show (halfPoint (s - s ^ 2) (5 + s)).1 1 = _
    rw [coe_halfPoint hx]
    simp

/-- The two arcs form a web for every `n`. -/
theorem isWebParam_between (n : ℕ) :
    IsWebParam n (Fin.elim0 : Fin 0 → ℝ →
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) betweenEdges := by
  have hT : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hx : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ s - s ^ 2 := fun s hs => by nlinarith [hs.1, hs.2]
  have hbd : ∀ x : Fin 2 × Bool, (endFrame betweenEdges x).proj.1 ∈
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun ⟨i, b⟩ => by
    rw [mem_boundary_halfPlane]
    fin_cases i <;> cases b <;>
      simp [endFrame, endTime, betweenEdges, capEdge, besideEdge, halfCurve,
        coe_halfPoint (le_refl (0 : ℝ))]
  refine ⟨fun i => i.elim0, fun j => ?_, fun i => i.elim0, fun i => i.elim0,
    fun j j' s hs s' hs' h => Or.inl ?_, fun x _ => ⟨1, one_pos, ?_⟩, fun x y _ _ _ h => ?_,
    fun x hx' => ?_⟩
  · fin_cases j
    · exact (isWebParam_capEdge n).2.1 0
    · refine ⟨⟨contMDiffOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop) hx,
        continuousOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop), fun s hs => ?_⟩,
        fun s hs => ?_⟩
      · have hv := curveVelocity_halfCurve (x := fun s : ℝ => s - s ^ 2) (y := fun s : ℝ => 5 + s)
          (h := fun s : ℝ => (s - 1 / 2) / 2) ((uniqueDiffOn_Icc zero_lt_one) s hs) hs
          ((hasDerivAt_id' s).fun_sub (hasDerivAt_pow 2 s)).hasDerivWithinAt
          ((hasDerivAt_id' s).const_add 5).hasDerivWithinAt
          (((hasDerivAt_id' s).sub_const (1 / 2)).div_const 2).hasDerivWithinAt hx
        change LinearIndependent ℝ ![(curveVelocity besideEdge (Icc 0 1) s :
          EuclideanSpace ℝ (Fin 2) × ℝ), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))]
        rw [besideEdge, hv]
        refine LinearIndependent.pair_iff.2 fun a b hab => ?_
        have hab' : a • ((!₂[1 - 2 * s ^ (2 - 1), 1], 1 / 2) : EuclideanSpace ℝ (Fin 2) × ℝ) +
            b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = 0 := hab
        have h₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1) hab'
        have h₂ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2) hab'
        simp at h₁ h₂
        subst h₁
        simpa using h₂
      · show halfPoint (s - s ^ 2) (5 + s) ∈ _
        rw [mem_interior_halfPlane, coe_halfPoint (hx s (Ioo_subset_Icc_self hs))]
        simp
        nlinarith [hs.1, hs.2]
  · obtain ⟨a0, a1, -, -⟩ := betweenEdges_coords hs
    obtain ⟨b0, b1, -, -⟩ := betweenEdges_coords hs'
    have e := congrArg (fun p : EuclideanHalfSpace 2 × ℝ => p.1.1 1) h
    fin_cases j <;> fin_cases j' <;> simp [a0, a1, b0, b1] at e <;>
      first
        | exact ⟨rfl, by linarith⟩
        | exact absurd e (by intro e; linarith [hs.1, hs.2, hs'.1, hs'.2])
  · obtain ⟨i, b⟩ := x
    fin_cases i <;> rfl
  · obtain ⟨i, b⟩ := x
    obtain ⟨j, b'⟩ := y
    obtain ⟨-, -, a2, a3⟩ := betweenEdges_coords (hT b)
    obtain ⟨-, -, c2, c3⟩ := betweenEdges_coords (hT b')
    fin_cases i <;> fin_cases j <;> cases b <;> cases b' <;>
      simp [endFrame, endTime] at h a2 a3 c2 c3 ⊢ <;> linarith
  · exact absurd (hbd x) (by rwa [← ModelWithCorners.compl_interior, mem_compl_iff, not_not])

/-- The two arcs as a web, with the states `0`, `2` on the first and `1` on the second. -/
def betweenWeb : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 3 where
  frames := webFrames (Fin.elim0 : Fin 0 → _) betweenEdges
  vertices := webVertices betweenEdges
  states := webStates betweenEdges ![fun b => bif b then 2 else 0, fun _ => 1]
  exists_param := ⟨_, _, _, _, _, isWebParam_between 3, rfl, rfl, rfl⟩

/-- The second arc alone, with the state `1`. -/
def besideWeb : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 3 where
  frames := webFrames (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 => besideEdge
  vertices := webVertices fun _ : Fin 1 => besideEdge
  states := webStates (fun _ : Fin 1 => besideEdge) fun _ _ => 1
  exists_param := by
    obtain ⟨-, h2, -, h4, h5, h6, h7, h8⟩ := isWebParam_between 3
    refine ⟨_, _, _, _, _, ⟨fun i => i.elim0, fun _ => h2 1, fun i => i.elim0, fun i => i.elim0,
      fun j j' s hs s' hs' h => ?_, fun x hx => h6 (1, x.2) hx, fun x y hx hy hc h => ?_,
      fun x hx => ?_⟩, rfl, rfl, rfl⟩
    · exact (h5 1 1 s hs s' hs' h).imp_left fun e => ⟨Subsingleton.elim _ _, e.2⟩
    · exact Prod.ext (Subsingleton.elim _ _)
        (Prod.mk.inj (h7 (1, x.2) (1, y.2) hx hy hc h)).2
    · obtain ⟨i, b⟩ := x
      refine absurd hx ?_
      rw [← mem_compl_iff, ModelWithCorners.compl_interior, mem_boundary_halfPlane]
      cases b <;>
        simp [endFrame, endTime, betweenEdges, besideEdge, halfCurve,
          coe_halfPoint (le_refl (0 : ℝ))]

/-- The second arc lies outside the standard half-ball. -/
theorem besideWeb_frames_outside :
    Disjoint besideWeb.frames (pairsOver standardHalfBall) := by
  refine Set.disjoint_left.2 fun x hx hB => ?_
  rcases hx with hx | hx
  · exact (mem_iUnion.1 hx).choose.elim0
  · obtain ⟨_, s, hs, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hx
    have h := hB.1 1
    have hc := (betweenEdges_coords hs).2.1
    change |(betweenEdges 1 s).proj.1.1 1| ≤ 3 at h
    rw [hc, abs_le] at h
    linarith [hs.1, h.2]

/-- The two arcs are the trivial arc and the second one. -/
theorem frames_betweenWeb :
    betweenWeb.frames = capAtWall true ∪ besideWeb.frames := by
  have hcap := frames_capWeb (0 : Fin 3) 2
  have e : ∀ {m : ℕ} (a : Fin m → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (EuclideanHalfSpace 2 × ℝ)),
      webFrames (Fin.elim0 : Fin 0 → _) a = ⋃ j, framedPoints (a j) (Icc 0 1) := fun a => by
    simp [webFrames]
  change webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => capEdge) = _ at hcap
  rw [e, iUnion_const] at hcap
  change webFrames (Fin.elim0 : Fin 0 → _) betweenEdges = _ ∪
    webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => besideEdge)
  rw [e, e, iUnion_const, ← hcap]
  ext x
  simp [Fin.exists_fin_two, betweenEdges]

/-- Neither web has a vertex. -/
theorem vertices_between : betweenWeb.vertices = ∅ ∧ besideWeb.vertices = ∅ := by
  constructor <;> refine eq_empty_iff_forall_notMem.2 ?_ <;> rintro p ⟨hp, ⟨i, b⟩, hx⟩ <;>
    rw [← hx, mem_interior_halfPlane] at hp <;> revert hp <;> fin_cases i <;> cases b <;>
    simp [endFrame, endTime, betweenEdges, capEdge, besideEdge, halfCurve,
      coe_halfPoint (le_refl (0 : ℝ))]

/-- The end points with each state: those of the trivial arc and those of the second one. -/
theorem states_between (k : Fin 3) :
    betweenWeb.states k = wallStates ![0, 2] k ∪ besideWeb.states k := by
  rw [← states_capWeb]
  ext p
  constructor
  · rintro ⟨hp, ⟨i, b⟩, hx, hs⟩
    fin_cases i
    · exact Or.inl ⟨hp, ((0 : Fin 1), b), hx, hs⟩
    · exact Or.inr ⟨hp, ((0 : Fin 1), b), hx, hs⟩
  · rintro (⟨hp, ⟨i, b⟩, hx, hs⟩ | ⟨hp, ⟨i, b⟩, hx, hs⟩)
    · exact ⟨hp, ((0 : Fin 2), b), hx, hs⟩
    · exact ⟨hp, ((1 : Fin 2), b), hx, hs⟩

/-- The end points of the second arc: the state `1`, over `x₁ = 5, 6`, at the heights `±1/4`. -/
theorem states_besideWeb {k : Fin 3} {p : EuclideanHalfSpace 2 × ℝ}
    (hp : p ∈ besideWeb.states k) : k = 1 ∧ p ∉ standardHalfBall := by
  obtain ⟨-, ⟨i, b⟩, hx, hs⟩ := hp
  refine ⟨hs.symm, fun hB => ?_⟩
  have h := hB.1 1
  have ht : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
  rw [← hx] at h
  change |(betweenEdges 1 (endTime b)).proj.1.1 1| ≤ 3 at h
  rw [(betweenEdges_coords ht).2.1, abs_le] at h
  linarith [ht.1, h.2]

/-- An end of the second arc at the height `-1/4`. -/
theorem mem_states_besideWeb :
    ((halfPoint 0 5, -1 / 4) : EuclideanHalfSpace 2 × ℝ) ∈ besideWeb.states 1 := by
  refine ⟨?_, ((0 : Fin 1), false), ?_, rfl⟩
  · rw [mem_boundary_halfPlane, coe_halfPoint le_rfl]
    simp
  · simp [endFrame, endTime, besideEdge, halfCurve]
    norm_num

/-- A point of one of the arcs over the wall is an end point of the second one, at the height
`±1/4`, or lies in the standard half-ball. -/
theorem carrier_between {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hx : x ∈ betweenWeb.frames ∪ besideWeb.frames)
    (hb : x.1.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    x.1 ∈ standardHalfBall ∨ x.1.2 = -1 / 4 ∨ x.1.2 = 1 / 4 := by
  rw [frames_betweenWeb, union_assoc, union_self] at hx
  rcases hx with hx | hx
  · exact Or.inl (capAtWall_subset hx)
  · refine Or.inr ?_
    rcases hx with hx | hx
    · exact (mem_iUnion.1 hx).choose.elim0
    · obtain ⟨_, s, hs, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hx
      rw [mem_boundary_halfPlane] at hb
      change (halfPoint (s - s ^ 2) (5 + s)).1 0 = 0 at hb
      rw [coe_halfPoint (by nlinarith [hs.1, hs.2])] at hb
      show (s - 1 / 2) / 2 = -1 / 4 ∨ (s - 1 / 2) / 2 = 1 / 4
      rcases mul_eq_zero.1 (show s * (1 - s) = 0 by simp at hb; linarith) with h | h
      · exact Or.inl (by rw [h]; norm_num)
      · exact Or.inr (by rw [show s = 1 by linarith]; norm_num)

end Skein.WebPicture

end
