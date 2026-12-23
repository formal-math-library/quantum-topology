/-
The plug of a function on a three-manifold with the lines of a closed two-form.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LowerForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Outer
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Sides

/-!
# The plug of a skeleton with bent lines

A skeleton whose lines are changed such that they are those of a closed two-form is a plug. The
lines of the circles stay where they are.

## Main definition

* `SeibergWitten.HeegaardPlug.Plug.IsOver`: the plug comes from the skeleton.

## Main result

* `SeibergWitten.HeegaardPlug.Skeleton.exists_isOver`
-/

open Complex Filter Manifold Metric Module Set Topology
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S} {N N' : Set S}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}

/-- The plug `P` comes from the skeleton `L`: the time is the same, and so are the lines that begin
or end at the saddles. The line of the basepoint does not meet the plug. -/
structure Plug.IsOver {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {c : OpenPartialHomeomorph S ℂ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
    (P : Plug o ι a b c μ β) (L : Skeleton o ι a b) : Prop where
  time_eq : P.time = L.time
  strip_lower (i : Fin g) (p : S) (hp : p ∈ range (a i)) (t : ℝ) (ht : t ∈ Ioc 1 (3 / 2)) :
    P.strip (p, t) = L.line (p, t)
  strip_upper (i : Fin g) (p : S) (hp : p ∈ range (b i)) (t : ℝ) (ht : t ∈ Ico (3 / 2) 2) :
    P.strip (p, t) = L.line (p, t)
  time_mem (x : M) (hx : x ∈ core β P.outer) : L.time x ∈ Icc (0 : ℝ) 3
  line_notMem (t : ℝ) (ht : t ∈ Ioo (-1) 4) : L.line (c.symm 0, t) ∉ core β P.outer

omit [IsManifold (𝓡 3) ∞ M] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The line of the basepoint does not meet the box. -/
theorem IsLowerBox.line_notMem_target {time : M → ℝ} {line : OpenPartialHomeomorph (S × ℝ) M}
    {c : OpenPartialHomeomorph S ℂ} {P : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hP : IsLowerBox time line c P) (h0 : 0 ∈ c.target) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 2)
    (hs : (c.symm 0, t) ∈ line.source) : line (c.symm 0, t) ∉ P.target := by
  intro h
  have h1 : Tendsto (fun q : ℂ × ℝ => line (c.symm q.1, q.2)) (𝓝[≠] 0 ×ˢ 𝓝[>] t)
      (𝓝 (line (c.symm 0, t))) :=
    (line.continuousAt hs).tendsto.comp (((c.continuousAt_symm h0).tendsto.comp
      (tendsto_fst.mono_right nhdsWithin_le_nhds)).prodMk_nhds
        (tendsto_snd.mono_right nhdsWithin_le_nhds))
  have h2 : ∀ᶠ q : ℂ × ℝ in 𝓝[≠] 0 ×ˢ 𝓝[>] t,
      P.symm (line (c.symm q.1, q.2)) = (q.1⁻¹, q.2) := by
    filter_upwards [prod_mem_prod (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 two_pos))) (Ioo_mem_nhdsGT ht.2)] with q hq
    have h3 : ‖q.1‖ < 2 := mem_ball_zero_iff.1 hq.1.2
    have h4 : q.2 ∈ Ioo (0 : ℝ) 2 := ⟨ht.1.trans_lt hq.2.1, hq.2.2⟩
    rw [← hP.apply_inv q.1 hq.1.1 h3 q.2 h4, P.left_inv]
    rw [hP.source_eq]
    refine ⟨⟨by linarith [h4.1], h4.2⟩, fun _ => ?_⟩
    rw [norm_inv, one_div]
    exact inv_strictAnti₀ (norm_pos_iff.2 hq.1.1) h3
  have h3 := (((P.continuousAt_symm h).tendsto.comp h1).congr' h2).fst_nhds.norm
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_norm_cobounded_atTop.comp
    (tendsto_inv₀_nhdsNE_zero.comp tendsto_fst)) _ h3

omit [IsManifold (𝓡 3) ∞ M] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The lower part of the box. -/
theorem IsLowerBox.mem_source {time : M → ℝ} {line : OpenPartialHomeomorph (S × ℝ) M}
    {c : OpenPartialHomeomorph S ℂ} {P : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hP : IsLowerBox time line c P) {q : ℂ × ℝ} (hq : q ∈ closedBall 0 1 ×ˢ Ico 0 1) :
    q ∈ P.source := by
  rw [hP.source_eq]
  exact ⟨⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩, fun h => absurd h (not_le.2 hq.2.2)⟩

/-- **The plug of a skeleton.** -/
theorem Skeleton.exists_isOver [T2Space M] [T2Space S] (L : Skeleton o ι a b)
    {c : OpenPartialHomeomorph S ℂ} (hc : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c)
    (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2)) (hμ : IsAreaPrimitive a b c μ)
    (lo : Band o L.time L.line a N (c.symm '' ball 0 1) μ)
    (up : Band (-o) (fun x => 3 - L.time x) (reverseTime.trans L.line) b N' (c.symm '' ball 0 1) μ)
    (hN : Disjoint N (c.symm '' closedBall 0 2)) (hN' : Disjoint N' (c.symm '' closedBall 0 2))
    {β : OpenPartialHomeomorph (ℂ × ℝ) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β) (hβs : β.source = univ ×ˢ Ioo (-1) 4)
    (hβb : ∀ q ∈ β.source, (β q : EuclideanSpace ℝ (Fin 4)) = boxPoint q) :
    ∃ P : Plug o ι a b c μ β, P.IsOver L := by
  have h12 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have hr := isSmoothChart_reverseTime (S := S)
  have hT := L.contMDiff_time
  have hT' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => 3 - L.time x :=
    (contDiff_const.sub contDiff_id).contMDiff.comp hT
  have hl' := hr.trans L.isSmoothChart_line
  obtain ⟨f, P, Q, hf, hfs, hP, hQ, hfP, hfQ, hC, hCP, hCQ⟩ :=
    L.exists_outer hc hct hca hcb hβ hβs hβb
  obtain ⟨θ₁, h₁, h₁', h₁P, h₁o⟩ := lo.exists_form hT L.isSmoothChart_line L.line_source hc hct hca
    hN hμ hP
  obtain ⟨θ₂, h₂, h₂', h₂Q, h₂o⟩ := up.exists_form hT' hl' L.reverse_source hc hct hcb hN'
    ⟨hμ.1, hμ.2, hμ.3, hμ.5, hμ.4⟩ hQ
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := L.exists_joined_form lo up h₁ h₁' h₂ h₂'
  have hK : IsClosed (c.symm '' closedBall 0 1) := ((isCompact_closedBall _ _).image_of_continuousOn
    (c.continuousOn_symm.mono (h12.trans hct))).isClosed
  obtain ⟨s, hs, hss, hsT, hsl, hsu, hst⟩ := L.exists_strip lo up hK
    (hN.mono_right (image_mono h12)) (hN'.mono_right (image_mono h12))
  have hI (x : M) (hx : L.time x ∈ Ioo (0 : ℝ) 3) := L.mem_interior_iff hct hca hcb hC hx
  have hU (s t : ℝ) : IsOpen (interior (core β f) ∩ L.time ⁻¹' Ioo s t) :=
    isOpen_interior.inter (isOpen_Ioo.preimage hT.continuous)
  let ν : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) :=
    ((Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)).toOpenPartialHomeomorph
  -- the lines near the basepoint
  have hsK (q : S × ℝ) (hq : q ∈ s.source) (hqK : q.1 ∈ c.symm '' closedBall 0 2) :
      s q = L.line q := by
    rcases le_total q.2 (7 / 4) with h | h
    · obtain ⟨h1, h2⟩ := hsl q hq h
      rw [h2, lo.bend_eq q h1 (.inl fun h => disjoint_left.1 hN h hqK)]
    · obtain ⟨h1, h2⟩ := hsu q hq (by linarith)
      rw [h2, up.bend_eq _ h1 (.inl fun h => disjoint_left.1 hN' h hqK), reverseTime_reverseTime]
  have hcyl (q : ℂ × ℝ) (hq : 1 / 2 < ‖q.1‖) : q ∉ cylinder (1 / 2) (1 / 2) (5 / 2) := fun h =>
    hq.not_ge (mem_closedBall_zero_iff.1 h.1)
  have hfl (w : ℂ) (hw0 : w ≠ 0) (hw : ‖w‖ < 2) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 3) :
      f (β (w⁻¹, t)) = L.line (c.symm w, t) := by
    have h1 : 1 / 2 < ‖w⁻¹‖ := by
      rw [norm_inv, one_div]
      exact inv_strictAnti₀ (norm_pos_iff.2 hw0) hw
    rcases lt_or_ge t 2 with h | h
    · rw [← hP.apply_inv w hw0 hw t ⟨ht.1, h⟩]
      refine hfP _ ?_ (hcyl _ h1)
      rw [hP.source_eq]
      exact ⟨⟨by linarith [ht.1], h⟩, fun _ => h1⟩
    · have h2 := hQ.apply_inv w hw0 hw (3 - t) ⟨by linarith [ht.2], by linarith⟩
      have h3 := hfQ (w⁻¹, 3 - t) (by
        rw [hQ.source_eq]
        exact ⟨⟨by linarith [ht.2], by linarith⟩, fun _ => h1⟩) (hcyl _ h1)
      rw [show (3 : ℝ) - (w⁻¹, 3 - t).2 = t from sub_sub_cancel 3 t] at h3
      refine h3.trans (h2.trans ?_)
      exact congrArg L.line (reverseTime_reverseTime (c.symm w, t))
  have hcT (x : M) (hx : x ∈ core β f) : L.time x ∈ Icc (0 : ℝ) 3 := by
    constructor
    · by_contra! h
      obtain ⟨q, hq, rfl⟩ := hCP x hx (by linarith)
      rw [hP.time_apply q (hP.mem_source hq)] at h
      exact h.not_ge hq.2.1
    · by_contra! h
      obtain ⟨q, hq, rfl⟩ := hCQ x hx (by linarith)
      have h1 : 3 - L.time (Q q) = q.2 := hQ.time_apply q (hQ.mem_source hq)
      linarith [hq.2.1]
  -- the shell of the box
  have hp₁ (p : ℂ × ℝ) (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) (h : p.2 < 2) :
      p ∈ P.source := by
    rw [hP.source_eq]
    refine ⟨⟨by linarith [hp.1.2.1], h⟩, fun h1 => ?_⟩
    by_contra! h2
    exact hp.2 ⟨mem_closedBall_zero_iff.2 h2, by linarith, by linarith⟩
  have hp₂ (p : ℂ × ℝ) (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) (h : 1 < p.2) :
      reverseTime p ∈ Q.source ∧ reverseTime p ∉ cylinder (1 / 2) (1 / 2) (5 / 2) := by
    have h0 : (reverseTime p).2 = 3 - p.2 := rfl
    have h0' : (reverseTime p).1 = p.1 := rfl
    have h3 := hp.1.2.2
    refine ⟨?_, fun h1 => hp.2 ⟨h1.1, ?_, ?_⟩⟩
    · rw [hQ.source_eq]
      refine ⟨⟨by linarith, by linarith⟩, fun h1 => ?_⟩
      by_contra! h2
      exact hp.2 ⟨mem_closedBall_zero_iff.2 (h0' ▸ h2), by linarith, by linarith⟩
    · linarith [h1.2.2]
    · linarith [h1.2.1]
  -- the saddles
  have hid (U : Set M) (hU : IsOpen U) : IsSmoothChart (𝓡 3) (𝓡 3) (.ofSet U hU) :=
    ⟨contMDiffOn_id, contMDiffOn_id⟩
  have hν : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ν :=
    have h := (contDiff_fst.prodMk contDiff_snd.neg : ContDiff ℝ ∞ fun q : ℂ × ℝ => (q.1, -q.2))
    ⟨h.contMDiff.contMDiffOn, h.contMDiff.contMDiffOn⟩
  have h0lo (i : Fin g) :
      lo.saddle i 0 ∈ interior (core β f) ∩ L.time ⁻¹' Ioo (5 / 8) (13 / 8) := by
    have h3 : L.time (lo.saddle i 0) = 1 :=
      (lo.time_saddle i 0 (lo.saddle_source i)).trans (by simp)
    refine ⟨(hI _ (by rw [h3]; norm_num)).2 fun q hq _ h => ?_, ?_⟩
    · exact lo.saddle_notMem_target hT L.isSmoothChart_line L.time_line i (h ▸ L.line.map_source hq)
    · rw [mem_preimage, h3]
      norm_num
  have hν0 : ν 0 = 0 := Prod.ext rfl neg_zero
  have h0up (i : Fin g) :
      up.saddle i 0 ∈ interior (core β f) ∩ L.time ⁻¹' Ioo (11 / 8) (19 / 8) := by
    have h3 : 3 - L.time (up.saddle i 0) = 1 :=
      (up.time_saddle i 0 (up.saddle_source i)).trans (by simp)
    have h4 : L.time (up.saddle i 0) = 2 := by linarith
    refine ⟨(hI _ (by rw [h4]; norm_num)).2 fun q hq _ h => ?_, ?_⟩
    · refine up.saddle_notMem_target hT' hl' (fun q hq => L.time_reverse hq) i (h ▸ ?_)
      have h5 : reverseTime q ∈ (reverseTime.trans L.line).source := by
        refine ⟨mem_univ _, ?_⟩
        show reverseTime (reverseTime q) ∈ L.line.source
        rwa [reverseTime_reverseTime]
      exact congrArg L.line (reverseTime_reverseTime q) ▸ OpenPartialHomeomorph.map_source _ h5
    · rw [mem_preimage, h4]
      norm_num
  refine ⟨{ outer := f
            strip := s
            lower := fun i => (lo.saddle i).trans (.ofSet _ (hU (5 / 8) (13 / 8)))
            upper := fun i => ν.trans ((up.saddle i).trans (.ofSet _ (hU (11 / 8) (19 / 8))))
            time := L.time
            form := θ
            isSmoothChart_outer := hf
            outer_source := hfs
            isSmoothChart_strip := hs
            strip_source := hss
            strip_target := ?_
            mem_strip := ?_
            strip_apply := ?_
            strip_outer := ?_
            contMDiff_time := hT
            time_strip := hsT
            time_outer := ?_
            isSmoothForm := hθ
            extDeriv_strip := ?_
            form_outer := ?_
            isSmoothChart_lower := ?_
            lower_source := ?_
            lower_target := ?_
            time_lower := ?_
            form_lower := ?_
            tendsto_lower := ?_
            isSmoothChart_upper := ?_
            upper_source := ?_
            upper_target := ?_
            time_upper := ?_
            form_upper := ?_
            tendsto_upper := ?_
            pos := ?_ }, rfl, ?_, ?_, hcT, ?_⟩
  · intro x hx
    obtain ⟨h3, -, h4⟩ := (hst x).1 hx
    exact (hI x ⟨by linarith [h3.1], by linarith [h3.2]⟩).2 h4
  · intro x hx ht
    exact (hst x).2 ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, L.mem_target ht,
      (hI x ⟨by linarith [ht.1], by linarith [ht.2]⟩).1 hx⟩
  · intro p hp
    have h3 : (p, (3 / 2 : ℝ)) ∈ s.source := by
      rw [hss]
      exact ⟨hp, ⟨by norm_num, by norm_num⟩, fun h => absurd h (by norm_num),
        fun h => absurd h (by norm_num)⟩
    obtain ⟨h4, h5⟩ := hsl _ h3 (show (3 / 2 : ℝ) ≤ 7 / 4 by norm_num)
    rw [h5, lo.bend_eq _ h4 (.inr (show (5 / 4 : ℝ) ≤ 3 / 2 by norm_num)), L.line_apply]
  · intro w hw hw' t ht
    have h3 : c.symm w ∈ c.symm '' closedBall 0 2 :=
      mem_image_of_mem c.symm (mem_closedBall_zero_iff.2 hw'.le)
    have h4 : (c.symm w, t) ∈ s.source := by
      rw [hss]
      refine ⟨?_, ht, fun _ i h => disjoint_left.1 (hca i) h h3,
        fun _ i h => disjoint_left.1 (hcb i) h h3⟩
      rintro ⟨w', hw1, hw2⟩
      rw [c.symm.injOn (hct (h12 hw1)) (hct (mem_closedBall_zero_iff.2 hw'.le)) hw2] at hw1
      exact hw.not_ge (mem_closedBall_zero_iff.1 hw1)
    rw [hsK _ h4 h3, hfl w (norm_pos_iff.1 (one_pos.trans hw)) hw' t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  · intro p hp
    rcases lt_or_ge p.2 2 with h | h
    · rw [hfP p (hp₁ p hp h) hp.2, hP.time_apply p (hp₁ p hp h)]
    · obtain ⟨h3, h4⟩ := hp₂ p hp (by linarith)
      have h5 : 3 - L.time (Q (reverseTime p)) = 3 - p.2 := hQ.time_apply _ h3
      have h6 : f (β (reverseTime (reverseTime p))) = Q (reverseTime p) := hfQ _ h3 h4
      rw [reverseTime_reverseTime] at h6
      rw [h6]
      linarith
  · intro q hq
    have h3 := hsT q hq
    have h4 : q.2 ∈ Ioo (5 / 8) (19 / 8) := (hss.subset hq).2.1
    rcases lt_or_ge q.2 (13 / 8) with h | h
    · have h5 : s =ᶠ[𝓝 q] lo.bend.trans L.line := by
        filter_upwards [s.open_source.mem_nhds hq,
          continuous_snd.continuousAt.eventually_lt_const h] with q' hq' hq2
          using (hsl q' hq' (by linarith)).2
      refine (pullback_apply_congr (extDeriv_congr_of_eventuallyEq (η' := lo.form) ?_)).trans
        ((pullback_eq_of_eventuallyEq _ h5).trans (lo.extDeriv_line q (hsl q hq (by linarith)).1))
      filter_upwards [hT.continuous.continuousAt.eventually (Ioo_mem_nhds (a := 5 / 8) (b := 13 / 8)
        (h3.symm ▸ h4.1) (h3.symm ▸ h))] with x hx using (hθ₁ x hx.2).trans (h₁' x hx.1.le)
    · obtain ⟨h6, -⟩ := hsu q hq (by linarith)
      have h5 : s =ᶠ[𝓝 q] up.bend.trans (reverseTime.trans L.line) ∘ reverseTime := by
        filter_upwards [s.open_source.mem_nhds hq, continuous_snd.continuousAt.eventually_const_lt
          (show 5 / 4 < q.2 by linarith)] with q' hq' hq2 using (hsu q' hq' hq2.le).2
      refine (pullback_apply_congr (extDeriv_congr_of_eventuallyEq (η' := up.form) ?_)).trans
        ((pullback_eq_of_eventuallyEq _ h5).trans
          (pullback_comp_reverseTime ?_ (up.extDeriv_line (reverseTime q) h6)))
      · filter_upwards [hT.continuous.continuousAt.eventually (Ioo_mem_nhds (a := 11 / 8)
          (b := 19 / 8) (by linarith) (h3.symm ▸ h4.2))] with x hx
          using (hθ₂ x hx.1).trans (h₂' x (by linarith [hx.2]))
      · refine ((up.isSmoothChart_bend.trans hl').isLocalDiffeomorphAt ⟨h6, ?_⟩).mdifferentiableAt
          (by simp)
        exact (up.bend_target.subset (up.bend.map_source h6)).1
  · intro p hp v
    have hcl : IsClosed (cylinder (1 / 2) (1 / 2) (5 / 2)) := isClosed_closedBall.prod isClosed_Icc
    rcases lt_or_ge p.2 (13 / 8) with h | h
    · have h3 := hp₁ p hp (by linarith)
      have h4 : f ∘ β =ᶠ[𝓝 p] P := by
        filter_upwards [P.open_source.mem_nhds h3, hcl.isOpen_compl.mem_nhds hp.2] with q hq hq'
          using hfP q hq hq'
      have h5 : L.time (P p) < 13 / 8 := (hP.time_apply p h3).trans_lt h
      refine (congrArg₂ (fun (x : M) (v : EuclideanSpace ℝ (Fin 3)) => θ x fun _ => v)
        h4.eq_of_nhds (congrArg (fun A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v)
          h4.mfderiv_eq)).trans ?_
      dsimp only
      rw [hθ₁ _ h5]
      exact h₁P p ⟨⟨hp.1.1, hp.1.2.1, by linarith⟩,
        fun h => hp.2 ⟨h.1, h.2.1, h.2.2.trans (by norm_num)⟩⟩ (by linarith) v
    · obtain ⟨h3, h3'⟩ := hp₂ p hp (by linarith)
      have h4 : f ∘ β =ᶠ[𝓝 p] Q ∘ reverseTime := by
        have h5 : ContinuousAt (reverseTime : ℂ × ℝ → ℂ × ℝ) p :=
          reverseTime.continuousAt (mem_univ p)
        filter_upwards [h5 (Q.open_source.mem_nhds h3),
          h5 (hcl.isOpen_compl.mem_nhds h3')] with q hq hq'
        have h6 : f (β (reverseTime (reverseTime q))) = Q (reverseTime q) := hfQ _ hq hq'
        rwa [reverseTime_reverseTime] at h6
      have h5 : 3 - L.time (Q (reverseTime p)) = 3 - p.2 := hQ.time_apply _ h3
      have h6 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (Q ∘ reverseTime) p v =
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Q (reverseTime p) (v.1, -v.2) := by
        have h7 : HasFDerivAt (reverseTime : ℂ × ℝ → ℂ × ℝ) _ p :=
          (hasFDerivAt_fst (𝕜 := ℝ)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ)).const_sub 3)
        refine (mfderiv_comp_apply p ((hQ.isSmoothChart.isLocalDiffeomorphAt
          h3).mdifferentiableAt (by simp)) h7.hasMFDerivAt.mdifferentiableAt v).trans ?_
        exact congrArg (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Q (reverseTime p))
          (congrArg (fun A : ℂ × ℝ →L[ℝ] ℂ × ℝ => A v) h7.hasMFDerivAt.mfderiv)
      refine (congrArg₂ (fun (x : M) (v : EuclideanSpace ℝ (Fin 3)) => θ x fun _ => v)
        h4.eq_of_nhds ((congrArg (fun A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v)
          h4.mfderiv_eq).trans h6)).trans ?_
      rw [Function.comp_apply, hθ₂ _ (by linarith)]
      have h7 : (reverseTime p).2 = 3 - p.2 := rfl
      have h8 := hp.1.2.2
      exact h₂Q (reverseTime p) ⟨⟨hp.1.1, by linarith, by linarith⟩,
        fun h => h3' ⟨h.1, h.2.1, h.2.2.trans (by norm_num)⟩⟩ (by linarith) (v.1, -v.2)
  · exact fun i => (lo.isSmoothChart_saddle i).trans (hid _ _)
  · exact fun i => ⟨lo.saddle_source i, h0lo i⟩
  · exact fun i x hx => interior_subset hx.1.1
  · exact fun i q hq => lo.time_saddle i q hq.1
  · intro i q hq v
    have h3 : L.time (lo.saddle i q) ∈ Ioo (5 / 8) (13 / 8) := hq.2.2
    refine Eq.trans ?_ (lo.form_saddle i q hq.1 v)
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ => A fun _ =>
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (lo.saddle i) q v) ((hθ₁ _ h3.2).trans (h₁' _ h3.1.le))
  · intro i p hp
    refine Iff.trans (tendsto_congr' ?_) (lo.tendsto_saddle i p)
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 7 / 4 by norm_num)] with t ht
    refine (hsl (p, t) ?_ ht.2.le).2
    rw [hss]
    exact ⟨hp, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => absurd h (not_le.2 ht.1),
      fun h => absurd (h.trans_lt ht.2) (by norm_num)⟩
  · exact fun i => hν.trans ((up.isSmoothChart_saddle i).trans (hid _ _))
  · intro i
    refine ⟨mem_univ _, ?_, ?_⟩
    · exact hν0.symm ▸ up.saddle_source i
    · show up.saddle i (ν 0) ∈ interior (core β f) ∩ L.time ⁻¹' Ioo (11 / 8) (19 / 8)
      rw [hν0]
      exact h0up i
  · exact fun i x hx => interior_subset hx.1.1.1
  · intro i q hq
    have h3 : 3 - L.time (up.saddle i (ν q)) = 1 + ‖q.1‖ ^ 2 - (-q.2) ^ 2 :=
      up.time_saddle i (ν q) hq.2.1
    have h4 : L.time (up.saddle i (ν q)) = 2 + q.2 ^ 2 - ‖q.1‖ ^ 2 := by
      rw [neg_sq] at h3
      linarith
    exact h4
  · intro i q hq v
    have h3 : L.time (up.saddle i (ν q)) ∈ Ioo (11 / 8) (19 / 8) := hq.2.2.2
    have h4 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (up.saddle i ∘ ν) q v =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (up.saddle i) (ν q) (v.1, -v.2) := by
      have h7 : HasFDerivAt ν _ q :=
        (hasFDerivAt_fst (𝕜 := ℝ)).prodMk (hasFDerivAt_snd (𝕜 := ℝ)).neg
      refine (mfderiv_comp_apply q (((up.isSmoothChart_saddle i).isLocalDiffeomorphAt
        hq.2.1).mdifferentiableAt (by simp)) h7.hasMFDerivAt.mdifferentiableAt v).trans ?_
      exact congrArg (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (up.saddle i) (ν q))
        (congrArg (fun A : ℂ × ℝ →L[ℝ] ℂ × ℝ => A v) h7.hasMFDerivAt.mfderiv)
    have h5 : θ (up.saddle i (ν q)) = up.form (up.saddle i (ν q)) :=
      (hθ₂ _ h3.1).trans (h₂' _ (by linarith [h3.2]))
    refine (congrArg₂ (fun (A : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) v => A fun _ => v)
      h5 h4).trans ((up.form_saddle i (ν q) hq.2.1 (v.1, -v.2)).trans ?_)
    exact (neg_mul_eq_neg_mul _ _).trans (congrArg (· * _) (neg_neg q.2))
  · intro i p hp
    have h3 : 𝓝[>] (1 : ℝ) = map (3 - ·) (𝓝[<] 2) := by
      rw [map_subLeft_nhdsLT]
      norm_num
    have h4 := up.tendsto_saddle i p
    rw [h3, tendsto_map'_iff, ← hν0] at h4
    refine Iff.trans (tendsto_congr' ?_) h4
    filter_upwards [Ioo_mem_nhdsLT (show (5 / 4 : ℝ) < 2 by norm_num)] with t ht
    refine (hsu (p, t) ?_ ht.1.le).2
    rw [hss]
    exact ⟨hp, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => absurd (ht.1.trans_le h)
      (by norm_num), fun h => absurd h (not_le.2 ht.2)⟩
  · intro x hx hl hu v hv
    rcases lt_or_ge (L.time x) (3 / 2) with h | h
    · have h3 : extDeriv (𝓡 3) θ x = extDeriv (𝓡 3) θ₁ x := by
        refine extDeriv_congr_of_eventuallyEq ?_
        filter_upwards [hT.continuous.continuousAt.eventually_lt_const h] with y hy
          using hθ₁ y (by linarith)
      rw [h3]
      exact h₁o x (by linarith) hl (hCP x hx)
        (fun h4 => (hC x ⟨by linarith, by linarith⟩).1 hx) v hv
    · have h3 : extDeriv (𝓡 3) θ x = extDeriv (𝓡 3) θ₂ x := by
        refine extDeriv_congr_of_eventuallyEq ?_
        filter_upwards [hT.continuous.continuousAt.eventually_const_lt
          (show 11 / 8 < L.time x by linarith)] with y hy using hθ₂ y hy
      rw [h3]
      refine sum_pos_of_reverse (hT.mdifferentiable (by simp) x) (h₂o x (by linarith)
        (fun i h4 => hu i (h4.trans (congrArg (up.saddle i) hν0.symm)))
        (fun h4 => hCQ x hx (by linarith)) fun h4 q hq hqc => ?_) v hv
      exact (hC x ⟨by linarith, by linarith⟩).1 hx (reverseTime q) hq.2 hqc
  · intro i p hp t ht
    obtain ⟨h3, h4⟩ := hsl (p, t) (hss ▸ ⟨fun h => disjoint_left.1 (hca i) hp (image_mono h12 h),
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => absurd h (not_le.2 ht.1),
      fun h => absurd (h.trans ht.2) (by norm_num)⟩) (ht.2.trans (by norm_num))
    rw [h4, lo.bend_circle i _ h3 hp]
  · intro i p hp t ht
    obtain ⟨h3, h4⟩ := hsu (p, t) (hss ▸ ⟨fun h => disjoint_left.1 (hcb i) hp (image_mono h12 h),
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => absurd (ht.1.trans h) (by norm_num),
      fun h => absurd h (not_le.2 ht.2)⟩) (le_trans (by norm_num) ht.1)
    rw [h4, up.bend_circle i _ h3 hp, reverseTime_reverseTime]
  · intro t ht hx
    have h2 : (0 : ℂ) ∈ closedBall 0 2 := mem_closedBall_self zero_le_two
    have h3 : (c.symm 0, t) ∈ L.line.source := by
      rw [L.line_source]
      exact ⟨notMem_empty _, ht, fun _ i h => disjoint_left.1 (hca i) h (mem_image_of_mem _ h2),
        fun _ i h => disjoint_left.1 (hcb i) h (mem_image_of_mem _ h2)⟩
    have h4 : L.time (L.line (c.symm 0, t)) = t := L.time_line _ h3
    have h5 := hcT _ hx
    rw [h4] at h5
    rcases h5.1.eq_or_lt with h | h
    · obtain ⟨q, hq, h6⟩ := hCP _ hx (by linarith)
      exact hP.line_notMem_target (hct h2) ⟨h5.1, by linarith⟩ h3
        (h6 ▸ P.map_source (hP.mem_source hq))
    rcases h5.2.eq_or_lt with h' | h'
    · obtain ⟨q, hq, h6⟩ := hCQ _ hx (by linarith)
      have h7 : reverseTime (c.symm 0, 3 - t) = (c.symm 0, t) :=
        reverseTime_reverseTime (c.symm 0, t)
      refine hQ.line_notMem_target (hct h2) (t := 3 - t) ⟨by linarith, by linarith⟩
        ⟨mem_univ _, (congrArg (· ∈ L.line.source) h7).mpr h3⟩ ?_
      rw [show (reverseTime.trans L.line) (c.symm 0, 3 - t) = L.line (c.symm 0, t) from
        congrArg L.line h7, ← h6]
      exact Q.map_source (hQ.mem_source hq)
    · exact (hC _ (h4.symm ▸ ⟨h, h'⟩)).1 hx _ h3 (mem_image_of_mem _ (mem_ball_self one_pos)) rfl

end SeibergWitten.HeegaardPlug
