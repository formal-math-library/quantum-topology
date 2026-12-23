/-
Link diagrams on a surface: replacing the graphs of a graph picture inside a box.
-/
import Canon.Lemmas.SurfaceDiagram.GraphPicture

/-!
# Graph surgery

A link diagram which is a graph picture in a window of a smooth plane chart can be changed inside
a box of the window: if new functions agree with the old ones except where both graphs run in a
smaller box, and the new graphs have no common point in the box, there is a link diagram which
is the graph picture of the new functions and agrees with the old diagram outside the box:
`Skein.SurfaceDiagram.IsGraphPicture.exists_of_forall_ne`.  The new diagram is built directly:
its curves are the new graphs in the box and the old curves elsewhere.

A graph picture restricts to a box of its window through which only some of the graphs pass:
`Skein.SurfaceDiagram.IsGraphPicture.restrict`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-- A closed window of the plane is compact. -/
theorem isCompact_closedWindow (z₀ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    IsCompact {z : EuclideanSpace ℝ (Fin 2) | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le ((continuous_plane_apply 0).sub continuous_const).abs
      continuous_const).inter
      (isClosed_le ((continuous_plane_apply 1).sub continuous_const).abs continuous_const)
  · refine (Metric.isBounded_closedBall (x := z₀) (r := |r₁| + |r₂|)).subset fun w hw => ?_
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    have h0 := hw.1.trans (le_abs_self r₁)
    have h1 := hw.2.trans (le_abs_self r₂)
    nlinarith [abs_nonneg (w 0 - z₀ 0), abs_nonneg (w 1 - z₀ 1), sq_abs (w 0 - z₀ 0),
      sq_abs (w 1 - z₀ 1), abs_nonneg r₁, abs_nonneg r₂]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}

/-- A subset of the surface which, near a point of a smooth plane chart, is a subset of the
plane that is a smooth graph near the image of the point, is an arc near the point. -/
theorem isArcAt_of_isGraphAt {K : Set F} (he : IsSmoothChart (𝓡 2) e) {q : F}
    (hq : q ∈ e.source) {P U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hqU : e q ∈ U)
    (hP : ∀ x ∈ e.source, e x ∈ U → (x ∈ K ↔ e x ∈ P)) (hqK : q ∈ K)
    (hg : IsGraphAt P (e q)) : IsArcAt K q := by
  obtain ⟨c, g, V, hgs, hV, hqV, hPV⟩ := hg
  set ψ := graphChart c g (e q c) isOpen_univ hgs.contDiffOn (hU.inter hV)
    (fun _ _ => mem_univ _) with hψ
  refine isArcAt_iff.2 ⟨e ≫ₕ ψ, he.trans
    (contMDiffOn_iff_contDiffOn.2 (contDiffOn_graphChart c g (e q c) isOpen_univ
      hgs.contDiffOn (hU.inter hV) (fun _ _ => mem_univ _)))
    (contMDiffOn_iff_contDiffOn.2 (contDiffOn_graphChart_symm c g (e q c) isOpen_univ
      hgs.contDiffOn (hU.inter hV) (fun _ _ => mem_univ _))), ⟨hq, hqU, hqV⟩, ?_,
    fun x hx => ?_⟩
  · have h1 : e q (1 - c) = g (e q c) := (hPV _ hqV).1 ((hP q hq hqU).1 hqK)
    show ψ (e q) = 0
    rw [hψ, graphChart_apply, h1]
    ext i
    fin_cases i <;> simp
  · have hx1 : x ∈ e.source := hx.1
    have hx2 : e x ∈ U ∩ V := hx.2
    rw [hP x hx1 hx2.1, hPV _ hx2.2]
    show _ ↔ ψ (e x) 1 = 0
    rw [hψ, graphChart_apply]
    simp [sub_eq_zero]

/-- **Graph surgery.**  Let `D` be a graph picture of the graphs `f i` in a window of a smooth
chart, and let the `g i` be smooth functions, with graphs strictly inside the range of heights
of the window, such that `g i x = f i x` unless `x` lies in a range `|x - w₀ 0| ≤ ρ₁'` over
which both graphs run at heights `|y - w₀ 1| ≤ ρ₂'`; let the larger closed box
`|x - w₀ 0| ≤ ρ₁`, `|y - w₀ 1| ≤ ρ₂` lie in the open window and contain no common point of two
of the new graphs.  Then there is a link diagram which is the graph picture of the `g i` in the
window, with the same signs, and agrees with `D` outside the open box. -/
theorem IsGraphPicture.exists_of_forall_ne [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (he : IsSmoothChart (𝓡 2) e)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target) {n : ℕ}
    {f g : Fin n → ℝ → ℝ} {δ : Fin n → Fin n → ℝ → ℝ} {D : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f δ D) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hgW : ∀ i x, |x - z₀ 0| ≤ r₁ → |g i x - z₀ 1| < r₂)
    {w₀ : EuclideanSpace ℝ (Fin 2)} {ρ₁ ρ₂ ρ₁' ρ₂' : ℝ} (hρ₁ : ρ₁' < ρ₁) (hρ₂ : ρ₂' < ρ₂)
    (hsub : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0 - w₀ 0| ≤ ρ₁ → |z 1 - w₀ 1| ≤ ρ₂ →
      |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂)
    (hfg : ∀ i x, |x - z₀ 0| ≤ r₁ → g i x = f i x ∨
      (|x - w₀ 0| ≤ ρ₁' ∧ |f i x - w₀ 1| ≤ ρ₂' ∧ |g i x - w₀ 1| ≤ ρ₂'))
    (hne : ∀ i j, i ≠ j → ∀ x, |x - w₀ 0| ≤ ρ₁ → |g i x - w₀ 1| ≤ ρ₂ → g i x ≠ g j x) :
    ∃ D' : SurfaceDiagram B, IsGraphPicture e z₀ r₁ r₂ g δ D' ∧ AgreeOff e w₀ ρ₁ ρ₂ D D' := by
  classical
  -- the boxes
  set Wo : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0 - w₀ 0| < ρ₁ ∧ |z 1 - w₀ 1| < ρ₂}
    with hWo
  set Wc : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0 - w₀ 0| ≤ ρ₁ ∧ |z 1 - w₀ 1| ≤ ρ₂}
    with hWc
  set Cc : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0 - w₀ 0| ≤ ρ₁' ∧ |z 1 - w₀ 1| ≤ ρ₂'}
    with hCc
  set G : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∃ i, z 1 = g i (z 0)} with hG
  have hWoo : IsOpen Wo := isOpen_window w₀ ρ₁ ρ₂
  have hWcW : ∀ z ∈ Wc, |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂ := fun z hz => hsub z hz.1 hz.2
  have hWct : Wc ⊆ e.target := fun z hz => hW ⟨(hWcW z hz).1.le, (hWcW z hz).2.le⟩
  have hWoc : Wo ⊆ Wc := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hCcWo : Cc ⊆ Wo := fun z hz => ⟨hz.1.trans_lt hρ₁, hz.2.trans_lt hρ₂⟩
  set S : Set F := e.source ∩ e ⁻¹' Wo with hS
  have hSo : IsOpen S := e.isOpen_inter_preimage hWoo
  -- the new curves and the new marks
  set K' : Set F := (D.carrier \ S) ∪ (e.source ∩ e ⁻¹' (Wc ∩ G)) with hK'
  set m' : (q : F) → Filter.Germ (𝓝 q) Prop := fun q =>
    if q ∈ S then ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop) else D.mark q
    with hm'
  -- in the window the new curves are the new graphs
  have hmem : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ K' ↔ ∃ i, e q 1 = g i (e q 0)) := by
    intro q hq h0 h1
    have hDq := hD.mem_iff q hq h0 h1
    constructor
    · rintro (⟨hqD, hqS⟩ | ⟨-, -, hqG⟩)
      · obtain ⟨i, hi⟩ := hDq.1 hqD
        rcases hfg i (e q 0) h0 with h | ⟨ha, hb, -⟩
        · exact ⟨i, by rw [h]; exact hi⟩
        · exact absurd ⟨hq, hCcWo ⟨ha, by rw [hi]; exact hb⟩⟩ hqS
      · exact hqG
    · rintro ⟨i, hi⟩
      by_cases hqWc : e q ∈ Wc
      · exact Or.inr ⟨hq, hqWc, i, hi⟩
      · refine Or.inl ⟨hDq.2 ?_, fun hqS => hqWc (hWoc hqS.2)⟩
        rcases hfg i (e q 0) h0 with h | ⟨ha, -, hc⟩
        · exact ⟨i, by rw [← h]; exact hi⟩
        · exact absurd (hWoc (hCcWo ⟨ha, by rw [hi]; exact hc⟩)) hqWc
  -- outside the open box the new curves are the old ones
  have hoffK : ∀ q, q ∉ S → (q ∈ K' ↔ q ∈ D.carrier) := by
    intro q hqS
    constructor
    · rintro (⟨hqD, -⟩ | ⟨hq, hqWc, i, hi⟩)
      · exact hqD
      · have hw := hWcW _ hqWc
        refine (hD.mem_iff q hq hw.1.le hw.2.le).2 ?_
        rcases hfg i (e q 0) hw.1.le with h | ⟨ha, -, hc⟩
        · exact ⟨i, by rw [← h]; exact hi⟩
        · exact absurd ⟨hq, hCcWo ⟨ha, by rw [hi]; exact hc⟩⟩ hqS
    · intro hqD
      exact Or.inl ⟨hqD, hqS⟩
  -- the smaller closed box is closed in the surface
  have hCct : Cc ⊆ e.target := fun z hz => hWct (hWoc (hCcWo hz))
  have hCcs : IsClosed (e.source ∩ e ⁻¹' Cc) := by
    rw [← e.symm_image_eq_source_inter_preimage hCct]
    exact ((isCompact_closedWindow w₀ ρ₁' ρ₂').image_of_continuousOn
      (e.continuousOn_symm.mono hCct)).isClosed
  -- off the smaller box the new curves are the old ones
  have hCK : K' ∩ (e.source ∩ e ⁻¹' Cc)ᶜ = D.carrier ∩ (e.source ∩ e ⁻¹' Cc)ᶜ := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, and_congr_left_iff]
    intro hx
    by_cases hxS : x ∈ S
    · have hw := hWcW _ (hWoc hxS.2)
      rw [hmem x hxS.1 hw.1.le hw.2.le, hD.mem_iff x hxS.1 hw.1.le hw.2.le]
      constructor
      · rintro ⟨i, hi⟩
        rcases hfg i (e x 0) hw.1.le with h | ⟨ha, -, hc⟩
        · exact ⟨i, by rw [← h]; exact hi⟩
        · exact absurd ⟨hxS.1, ha, by rw [hi]; exact hc⟩ hx
      · rintro ⟨i, hi⟩
        rcases hfg i (e x 0) hw.1.le with h | ⟨ha, hb, -⟩
        · exact ⟨i, by rw [h]; exact hi⟩
        · exact absurd ⟨hxS.1, ha, by rw [hi]; exact hb⟩ hx
    · exact hoffK x hxS
  -- the new curves are compact
  have hGc : IsClosed G := by
    have hG' : G = ⋃ i, {z : EuclideanSpace ℝ (Fin 2) | z 1 = g i (z 0)} := by
      ext z
      simp [hG]
    rw [hG']
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq (continuous_plane_apply 1) ((hg i).continuous.comp (continuous_plane_apply 0))
  have hcomp : IsCompact K' := by
    have h1 : IsCompact (D.carrier \ S) := D.isCompact_carrier.diff hSo
    have h2 : IsCompact (e.symm '' (Wc ∩ G)) :=
      ((isCompact_closedWindow w₀ ρ₁ ρ₂).inter_right hGc).image_of_continuousOn
        (e.continuousOn_symm.mono (inter_subset_left.trans hWct))
    rw [e.symm_image_eq_source_inter_preimage (inter_subset_left.trans hWct)] at h2
    exact h1.union h2
  have hmS : ∀ q ∈ S, m' q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop) :=
    fun q hq => if_pos hq
  have hmoff : ∀ q, q ∉ S → m' q = D.mark q := fun q hq => if_neg hq
  have hSC : ∀ q, q ∉ S → q ∈ (e.source ∩ e ⁻¹' Cc)ᶜ := fun q hqS h => hqS ⟨h.1, hCcWo h.2⟩
  refine ⟨{ carrier := K'
            mark := m'
            isCompact_carrier := hcomp
            local_model := fun q hqK => ?_
            mark_eq := fun q hq => ?_
            end_mem := fun q hqK hb => ?_ }, ⟨hg, hgW, hmem, ?_⟩, fun q hq => ?_⟩
  · by_cases hqS : q ∈ S
    · -- in the open box: an arc along one of the new graphs
      have hw := hWcW _ (hWoc hqS.2)
      have hP : ∀ x ∈ e.source, e x ∈ Wo → (x ∈ K' ↔ e x ∈ G) := fun x hx hxW =>
        hmem x hx (hWcW _ (hWoc hxW)).1.le (hWcW _ (hWoc hxW)).2.le
      have hqG : e q ∈ G := (hP q hqS.1 hqS.2).1 hqK
      exact Or.inl (isArcAt_of_isGraphAt he hqS.1 hWoo hqS.2 hP hqK
        (isGraphAt_iUnion_graph hg (fun i j hij hi hj =>
          hne i j hij (e q 0) hqS.2.1.le (by rw [← hi]; exact hqS.2.2.le)
            (hi.symm.trans hj)) hqG))
    · -- elsewhere: the local model of the diagram
      rcases D.local_model q ((hoffK q hqS).1 hqK) with ha | hc | he'
      · exact Or.inl ((isArcAt_congr hCcs.isOpen_compl (hSC q hqS) hCK).2 ha)
      · refine Or.inr (Or.inl ?_)
        rw [hmoff q hqS]
        exact (isCrossingAt_congr hCcs.isOpen_compl (hSC q hqS) hCK _).2 hc
      · exact Or.inr (Or.inr ((isEndAt_congr hCcs.isOpen_compl (hSC q hqS) hCK).2 he'))
  · by_cases hqS : q ∈ S
    · exact hmS q hqS
    · rw [hmoff q hqS] at hq ⊢
      exact D.mark_eq q fun hc =>
        hq ((isCrossingAt_congr hCcs.isOpen_compl (hSC q hqS) hCK _).2 hc)
  · have hqe : q ∉ e.source := fun hqe =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint q).1
        (isInteriorPoint_of_isSmoothChart he hqe) hb
    exact D.end_mem q ((hoffK q fun h => hqe h.1).1 hqK) hb
  · -- the marks at the common points of two of the new graphs
    intro i j hij x hx hgx
    have hzt : (!₂[x, g i x] : EuclideanSpace ℝ (Fin 2)) ∈ e.target :=
      hW ⟨by simpa using hx.le, by simpa using (hgW i x hx.le).le⟩
    have hez : e (e.symm !₂[x, g i x]) = !₂[x, g i x] := e.right_inv hzt
    have hqs : e.symm !₂[x, g i x] ∈ e.source := e.map_target hzt
    -- the point is outside the closed box
    have hzW : ¬ (|x - w₀ 0| ≤ ρ₁ ∧ |g i x - w₀ 1| ≤ ρ₂) := fun h =>
      hne i j hij.ne x h.1 h.2 hgx
    have hqS : e.symm !₂[x, g i x] ∉ S := fun h => hzW (by
      have h2 := hWoc h.2
      rw [hez] at h2
      exact ⟨by simpa using h2.1, by simpa using h2.2⟩)
    have hfi : g i x = f i x := by
      rcases hfg i x hx.le with h | ⟨ha, -, hc⟩
      · exact h
      · exact absurd ⟨ha.trans hρ₁.le, hc.trans hρ₂.le⟩ hzW
    have hfj : g j x = f j x := by
      rcases hfg j x hx.le with h | ⟨ha, -, hc⟩
      · exact h
      · exact absurd ⟨ha.trans hρ₁.le, by rw [hgx]; exact hc.trans hρ₂.le⟩ hzW
    have hm := hD.mark_eq i j hij x hx (by rw [← hfi, ← hfj, hgx])
    rw [← hfi] at hm
    show m' (e.symm !₂[x, g i x]) = _
    rw [hmoff _ hqS, hm, germ_eq_iff]
    -- near the point the old and the new functions agree
    have hc0 : ContinuousAt (fun p => e p 0) (e.symm !₂[x, g i x]) :=
      (continuous_plane_apply 0).continuousAt.comp (e.continuousAt hqs)
    have hx0 : e (e.symm !₂[x, g i x]) 0 = x := by rw [hez]; simp
    have hev : ∀ k, g k x = g i x → ∀ᶠ p in 𝓝 (e.symm !₂[x, g i x]),
        g k (e p 0) = f k (e p 0) ∨ ¬ (|e p 0 - w₀ 0| ≤ ρ₁' ∧ |g k (e p 0) - w₀ 1| ≤ ρ₂') := by
      intro k hk
      by_cases h1 : |x - w₀ 0| ≤ ρ₁
      · have h2 : ρ₂ < |g k x - w₀ 1| := by
          rw [hk]
          exact not_le.1 fun h => hzW ⟨h1, h⟩
        have hck : ContinuousAt (fun p => |g k (e p 0) - w₀ 1|) (e.symm !₂[x, g i x]) :=
          (((hg k).continuous.continuousAt.comp hc0).sub continuousAt_const).abs
        have h3 : ρ₂' < |g k (e (e.symm !₂[x, g i x]) 0) - w₀ 1| := by
          rw [hx0]
          exact hρ₂.trans h2
        filter_upwards [hck.eventually (lt_mem_nhds h3)] with p hp
        exact Or.inr fun h => absurd h.2 (not_le.2 hp)
      · have hcx : ContinuousAt (fun p => |e p 0 - w₀ 0|) (e.symm !₂[x, g i x]) :=
          (hc0.sub continuousAt_const).abs
        have h3 : ρ₁' < |e (e.symm !₂[x, g i x]) 0 - w₀ 0| := by
          rw [hx0]
          exact hρ₁.trans (not_le.1 h1)
        filter_upwards [hcx.eventually (lt_mem_nhds h3)] with p hp
        exact Or.inr fun h => absurd h.1 (not_le.2 hp)
    have hcW : ContinuousAt (fun p => |e p 0 - z₀ 0|) (e.symm !₂[x, g i x]) :=
      (hc0.sub continuousAt_const).abs
    have hxW : |e (e.symm !₂[x, g i x]) 0 - z₀ 0| < r₁ := by rw [hx0]; exact hx
    filter_upwards [hev i rfl, hev j hgx.symm, hcW.eventually (gt_mem_nhds hxW)]
      with p hpi hpj hpW
    have e1 : g i (e p 0) = f i (e p 0) := by
      rcases hpi with h | h
      · exact h
      · rcases hfg i (e p 0) (le_of_lt hpW) with h' | ⟨ha, -, hc⟩
        · exact h'
        · exact absurd ⟨ha, hc⟩ h
    have e2 : g j (e p 0) = f j (e p 0) := by
      rcases hpj with h | h
      · exact h
      · rcases hfg j (e p 0) (le_of_lt hpW) with h' | ⟨ha, -, hc⟩
        · exact h'
        · exact absurd ⟨ha, hc⟩ h
    rw [e1, e2]
  · -- outside the open box
    have hqS : q ∉ S := fun h => hq h.1 h.2
    exact ⟨(hoffK q hqS).symm, (hmoff q hqS).symm⟩

/-- **Restriction of a graph picture to a box.**  Let `D` be a graph picture of the graphs
`f i` in a window of a plane chart, and let a closed box of the open window be such that over
its range the graphs `f (ι k)`, for a strictly increasing choice `ι` of indices, run strictly
inside the heights of the box, and the other graphs outside these heights.  Then `D` is, in the
box, the graph picture of the chosen graphs, with their signs. -/
theorem IsGraphPicture.restrict [IsManifold (𝓡∂ 2) ∞ F]
    {n m : ℕ} {f : Fin n → ℝ → ℝ} {δ : Fin n → Fin n → ℝ → ℝ}
    {D : SurfaceDiagram B} (hD : IsGraphPicture e z₀ r₁ r₂ f δ D)
    {w₀ : EuclideanSpace ℝ (Fin 2)} {ρ₁ ρ₂ : ℝ}
    (hsub : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0 - w₀ 0| ≤ ρ₁ → |z 1 - w₀ 1| ≤ ρ₂ →
      |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂)
    {ι : Fin m → Fin n} (hι : StrictMono ι)
    (hin : ∀ k x, |x - w₀ 0| ≤ ρ₁ → |f (ι k) x - w₀ 1| < ρ₂)
    (hout : ∀ i, (∀ k, ι k ≠ i) → ∀ x, |x - w₀ 0| ≤ ρ₁ → ρ₂ < |f i x - w₀ 1|) :
    IsGraphPicture e w₀ ρ₁ ρ₂ (fun k => f (ι k)) (fun k l => δ (ι k) (ι l)) D := by
  refine ⟨fun k => hD.contDiff (ι k), hin, fun q hq h0 h1 => ?_, fun k l hkl x hx hxe => ?_⟩
  · have hw := hsub (e q) h0 h1
    rw [hD.mem_iff q hq hw.1.le hw.2.le]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : ∃ k, ι k = i
      · obtain ⟨k, rfl⟩ := h
        exact ⟨k, hi⟩
      · have h2 := hout i (fun k hk => h ⟨k, hk⟩) (e q 0) h0
        rw [← hi] at h2
        exact absurd h1 (not_le.2 h2)
    · rintro ⟨k, hk⟩
      exact ⟨ι k, hk⟩
  · have hρ₂ : 0 ≤ ρ₂ := (abs_nonneg _).trans (hin k x hx.le).le
    have hw := hsub !₂[x, w₀ 1] (by simpa using hx.le) (by simpa using hρ₂)
    exact hD.mark_eq (ι k) (ι l) (hι hkl) x (by simpa using hw.1) hxe

end SurfaceDiagram

end Skein
