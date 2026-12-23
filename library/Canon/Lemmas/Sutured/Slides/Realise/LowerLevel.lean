/-
The passage from the middle level to a level above one chosen saddle only.
-/
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Sutured.DiagramOfField.Circles
import Canon.Lemmas.Sutured.DiagramOfField.Reach
import Canon.Lemmas.Sutured.Slides.Realise.HeightChange
import Canon.Lemmas.Sutured.Slides.Realise.LevelPush

/-!
# The level above one saddle

Let the saddle `a j` lie below a level and the other saddles of a side flow above it.  The middle
level without the circles of the other saddles passes down along the orbits to that level, and the
circle of `a j` becomes the whole set of the points of the level that come from `a j`: what the
passage misses are finitely many points, and a circle has no isolated points.

## Main results

* `Sutured.Slides.IsSideFlow.exists_passage`: the passage.
* `Sutured.Slides.IsSideFlow.exists_passageCircle`: the circle of `a j` in the lower level.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Slides.IsSideFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  {d : ℕ} {ι : S → M} {ι' : S' → M} {c : Fin d → Circle → S} {a : Fin d → M} {j : Fin d} {b : ℝ}

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- Off the circles of the saddles above a level the orbits of the middle level get down to it. -/
theorem exists_time_below (H : IsSideFlow ι c a v g Θ) (hb : b ∈ Ioo (-1 : ℝ) 0)
    (hj : g (a j) < b) {z : S} (hz : ∀ l, l ≠ j → z ∉ range (c l)) :
    v (ι z) ≠ 0 ∧ ∃ t, g (Θ t (ι z)) = b := by
  have h := H.flow
  obtain ⟨hzi, hz0⟩ := H.range_eq.subset (mem_range_self z)
  have hv : v (ι z) ≠ 0 := fun h0 => by
    obtain ⟨l, hl⟩ := H.mem_range _ h0 (by rw [hz0]; norm_num) hz0.le
    exact (H.height_neg l).ne (by rw [hl, hz0])
  have hfin : {q | v q = 0 ∧ g q ∈ Icc b (g (ι z))}.Finite := (finite_range a).subset fun q hq =>
    H.mem_range q hq.1 (hb.1.trans_le hq.2.1) (hz0 ▸ hq.2.2)
  rcases h.exists_time_or_tendsto_atBot hv (hz0 ▸ hb.2.le) hfin with ht | ⟨q, hq, hqb, hlim⟩
  · exact ⟨hv, ht⟩
  · obtain ⟨l, rfl⟩ := H.mem_range q hq (hb.1.trans_le hqb.1) (hz0 ▸ hqb.2)
    refine absurd ?_ (hz l fun e => hj.not_ge (e ▸ hqb.1))
    obtain ⟨y, hy, hyz⟩ := (H.image_range l).symm.subset
      (show ι z ∈ {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0 ∧
        Tendsto (fun t => Θ t q) atBot (𝓝 (a l))} from ⟨hzi, hz0, hlim⟩)
    exact H.isEmbedding.injective hyz ▸ hy

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- **The passage** down to a level above the saddle `a j` and below the others. -/
theorem exists_passage (H : IsSideFlow ι c a v g Θ) (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι x)) (hb : b ∈ Ioo (-1 : ℝ) 0)
    (hj : g (a j) < b) (hι' : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι') (hιe' : Topology.IsEmbedding ι')
    (hd' : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι' x))
    (hιr' : range ι' = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = b}) :
    ∃ h' : S → S', ∀ z, (∀ l, l ≠ j → z ∉ range (c l)) →
      ι' (h' z) = levelPoint g Θ b (ι z) ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h' z ∧
        Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h' z) ∧
        ∀ z', (∀ l, l ≠ j → z' ∉ range (c l)) → h' z' = h' z → z' = z := by
  have h := H.flow
  set G := {z : S | ∀ l, l ≠ j → z ∉ range (c l)}
  have hmem : ∀ z ∈ G, levelPoint g Θ b (ι z) ∈ range ι' := fun z hz => by
    rw [hιr']
    exact ⟨h.levelPoint_mem_interior (H.range_eq.subset (mem_range_self z)).1,
      IsHeightFlow.height_levelPoint (H.exists_time_below hb hj hz).2⟩
  have hj0 : c j 1 ∈ G := fun l hl hm =>
    disjoint_left.1 (H.disjoint hl) hm (mem_range_self 1)
  have : Nonempty S' := ⟨(hmem _ hj0).choose⟩
  set h' : S → S' := fun z => invFun ι' (levelPoint g Θ b (ι z))
  have he : ∀ z ∈ G, ι' (h' z) = levelPoint g Θ b (ι z) := fun z hz => invFun_eq (hmem z hz)
  have hGo : IsOpen G := by
    have : G = (⋃ l ∈ ({j}ᶜ : Set (Fin d)), range (c l))ᶜ := by
      ext z; simp [G]
    rw [this]
    exact ((toFinite _).isClosed_biUnion fun l _ =>
      (have := H.isEmbedding.t2Space
       (isCompact_range (H.isEmbedding_circle l).continuous).isClosed)).isOpen_compl
  have hzero : ∀ z, v (ι z) ≠ 0 := fun z h0 => by
    obtain ⟨hzi, hz0⟩ := H.range_eq.subset (mem_range_self z)
    obtain ⟨l, hl⟩ := H.mem_range _ h0 (by rw [hz0]; norm_num) hz0.le
    exact (H.height_neg l).ne (by rw [hl, hz0])
  have hup : ∀ z ∈ G, levelPoint g Θ 0 (ι' (h' z)) = ι z := fun z hz => by
    obtain ⟨-, hz0⟩ := H.range_eq.subset (mem_range_self z)
    rw [he z hz, h.levelPoint_levelPoint (hzero z) ⟨0, by rw [h.map_zero, hz0]⟩,
      h.levelPoint_self (hzero z) hz0]
  refine ⟨h', fun z hz => ⟨he z hz, ?_⟩⟩
  obtain ⟨hv, hex⟩ := H.exists_time_below hb hj hz
  obtain ⟨hzi, hz0⟩ := H.range_eq.subset (mem_range_self z)
  have hev : ι' ∘ h' =ᶠ[𝓝 z] fun z => levelPoint g Θ b (ι z) :=
    Filter.eventuallyEq_of_mem (hGo.mem_nhds hz) fun x hx => he x hx
  have hsm : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (fun z => levelPoint g Θ b (ι z)) z :=
    (h.contMDiffAt_flow_levelTime hzi hv hex).comp z (hι z)
  have hh : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h' z :=
    Manifold.contMDiffAt_of_immersion_comp hι' hιe'.isInducing (hd' _)
      (hsm.congr_of_eventuallyEq hev)
  refine ⟨hh, ?_, fun z' hz' hzz => H.isEmbedding.injective ?_⟩
  · have hyv : v (ι' (h' z)) ≠ 0 := by rw [he z hz]; exact h.field_flow_ne_zero hv _
    have hyex : ∃ t, g (Θ t (ι' (h' z))) = 0 := ⟨-levelTime g Θ b (ι z), by
      rw [he z hz, levelPoint, h.flow_neg_flow, hz0]⟩
    have hL : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (levelPoint g Θ 0) (ι' (h' z)) :=
      h.contMDiffAt_flow_levelTime (hιr'.subset (mem_range_self _)).1 hyv hyex
    have heq : (levelPoint g Θ 0 ∘ ι') ∘ h' =ᶠ[𝓝 z] ι :=
      Filter.eventuallyEq_of_mem (hGo.mem_nhds hz) fun x hx => hup x hx
    have h0 := hd z
    rw [← heq.mfderiv_eq, mfderiv_comp z ((hL.comp _ (hι' _)).mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp))] at h0
    exact Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (levelPoint g Θ 0 ∘ ι') (h' z)) h0
  · rw [← hup z' hz', ← hup z hz, hzz]

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- **The circle of `a j`** in the level above it is the passed circle. -/
theorem exists_passageCircle (H : IsSideFlow ι c a v g Θ) [RiemannSurface S']
    (hsad : ∀ l, ∃ k Φ, IsSaddleChart v (a l) k Φ) (hb : b ∈ Ioo (-1 : ℝ) 0)
    (hj : g (a j) < b) (hjb : -1 < g (a j)) (hhigh : ∀ l, l ≠ j → b < g (a l))
    (hι' : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι') (hιe' : Topology.IsEmbedding ι')
    (hd' : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι' x))
    (hιr' : range ι' = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = b}) {h' : S → S'}
    (hh' : ∀ z, (∀ l, l ≠ j → z ∉ range (c l)) → ι' (h' z) = levelPoint g Θ b (ι z))
    (hcont : ContinuousOn h' (range (c j))) :
    ∃ e : Circle → S', Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ e ∧
      range e = h' '' range (c j) ∧
      range e = {y | Tendsto (fun t => Θ t (ι' y)) atBot (𝓝 (a j))} := by
  have h := H.flow
  obtain ⟨k, Φ, hΦ⟩ := hsad j
  obtain ⟨ψ, hψ, hψ', hψa, hψfix⟩ := FloerAnalysis.BP.exists_increasing_fix (lo := -1) (hi := 1)
    (a := b) (b := b) (m := 1) (d := -b) one_pos le_rfl hb.1 (by linarith [hb.2])
    (by linarith) (by linarith)
  have hψm : StrictMono ψ := strictMono_of_deriv_pos hψ'
  have hψb : ψ b = 0 := by rw [hψa b (left_mem_Icc.2 le_rfl)]; ring
  have hψone : ∀ x, 1 ≤ |x| → ψ x = x := fun x hx => hψfix x fun hx' => by
    rcases le_abs.1 hx with h1 | h1 <;> linarith [hx'.1, hx'.2]
  have hg := h.comp_increasing hψ hψ' hψone
  obtain ⟨L, hL, hLi, hLd, hLr⟩ := hΦ.exists_ascendingCircle hg
    (show ψ (g (a j)) < 0 from hψb ▸ hψm hj) fun q h1 h2 h0 => by
      have h1' : g (a j) < g q := hψm.lt_iff_lt.1 h1
      have h2' : g q ≤ b := hψm.le_iff_le.1 (h2.trans_eq hψb.symm)
      obtain ⟨l, rfl⟩ := H.mem_range q h0 (hjb.trans h1') (h2'.trans hb.2.le)
      rcases eq_or_ne l j with rfl | hl
      · exact h1'.false
      · exact (hhigh l hl).not_ge h2'
  have hLr' : range L = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = b ∧
      Tendsto (fun t => Θ t q) atBot (𝓝 (a j))} := by
    rw [hLr]
    ext q
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    exact ⟨fun e => hψm.injective (e.trans hψb.symm), fun e => (congrArg ψ e).trans hψb⟩
  obtain ⟨e, he, heL⟩ := Sutured.exists_circle_of_immersion hιe' hι'
    (fun z => Manifold.exists_localRetraction hι' (hd' z)) hL hLi hLd
    (by rw [hLr', hιr']; exact fun q hq => ⟨hq.1, hq.2.1⟩)
  have hre : range e = {y | Tendsto (fun t => Θ t (ι' y)) atBot (𝓝 (a j))} := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      show Tendsto (fun t => Θ t (ι' (e u))) atBot _
      rw [show ι' (e u) = L u from congrFun heL u]
      exact (hLr'.subset (mem_range_self u)).2.2
    · intro hy
      obtain ⟨u, hu⟩ := hLr'.symm.subset (show ι' y ∈ {q | q ∈ (𝓡∂ 3).interior M ∧ g q = b ∧
        Tendsto (fun t => Θ t q) atBot (𝓝 (a j))} from
          ⟨(hιr'.subset (mem_range_self y)).1, (hιr'.subset (mem_range_self y)).2, hy⟩)
      exact ⟨u, hιe'.injective ((congrFun heL u).trans hu)⟩
  refine ⟨e, he, ?_, hre⟩
  have hG : ∀ z ∈ range (c j), ∀ l, l ≠ j → z ∉ range (c l) := fun z hz l hl hm =>
    disjoint_left.1 (H.disjoint hl) hm hz
  have hsub : h' '' range (c j) ⊆ range e := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hre]
    show Tendsto (fun t => Θ t (ι' (h' z))) atBot _
    rw [hh' z (hG z hz)]
    simpa [levelPoint, comp_def, h.map_add] using
      ((H.image_range j).subset (mem_image_of_mem ι hz)).2.2.comp
        (tendsto_atBot_add_const_right atBot (levelTime g Θ b (ι z)) tendsto_id)
  refine Subset.antisymm ?_ hsub
  -- outside the passed circle there are only finitely many points of the circle
  have hfin : (e ⁻¹' (h' '' range (c j))ᶜ).Finite := by
    have hends : (⋃ l, {y : S' | v (ι' y) ≠ 0 ∧ g (ι' y) = b ∧
        Tendsto (fun t => Θ t (ι' y)) atTop (𝓝 (a l))}).Finite := finite_iUnion fun l => by
      obtain ⟨k', Φ', hΦ'⟩ := hsad l
      exact (hΦ'.finite_descending_level h (hΦ'.field_centre h) b).1.preimage hιe'.injective.injOn
    refine Finite.of_finite_image (hends.subset ?_) he.isEmbedding.injective.injOn
    rintro _ ⟨u, hy, rfl⟩
    obtain ⟨hyi, hyb⟩ := hιr'.subset (mem_range_self (e u))
    have hlim : Tendsto (fun t => Θ t (ι' (e u))) atBot (𝓝 (a j)) := hre.subset (mem_range_self u)
    have hv : v (ι' (e u)) ≠ 0 := fun h0 => by
      have h1 : ι' (e u) = a j := tendsto_nhds_unique (by simp [h.flow_of_eq_zero h0]) hlim
      rw [h1] at hyb
      exact hj.ne hyb
    by_contra hcon
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_and] at hcon
    by_cases hup : ∃ t, g (Θ t (ι' (e u))) = 0
    · obtain ⟨t, ht⟩ := hup
      obtain ⟨z, hz, hzt⟩ := (H.image_range j).symm.subset (show Θ t (ι' (e u)) ∈
        {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0 ∧ Tendsto (fun t => Θ t q) atBot (𝓝 (a j))} from
          ⟨(h.mem_interior_iff _ _).2 hyi, ht, by
            simpa [comp_def, ← h.map_add] using
              hlim.comp (tendsto_atBot_add_const_right atBot t tendsto_id)⟩)
      refine hy ⟨z, hz, hιe'.injective ?_⟩
      rw [hh' z (hG z hz), hzt, h.levelPoint_flow hv ⟨0, by rw [h.map_zero, hyb]⟩,
        h.levelPoint_self hv hyb]
    · obtain ⟨l, hl⟩ := H.exists_tendsto_atTop (hyb ▸ hb.1) (hyb ▸ hb.2.le) hup
      exact hcon l hv hyb hl
  intro y hy
  obtain ⟨u, rfl⟩ := hy
  by_contra hu
  have hopen : IsOpen (e ⁻¹' (h' '' range (c j))ᶜ) :=
    (((isCompact_range (H.isEmbedding_circle j).continuous).image_of_continuousOn
      hcont).isClosed.isOpen_compl).preimage he.isEmbedding.continuous
  have hclopen : IsClopen (e ⁻¹' (h' '' range (c j))ᶜ) := ⟨hfin.isClosed, hopen⟩
  have huniv := hclopen.eq_univ ⟨u, hu⟩
  have : Nontrivial Circle := ⟨1, Circle.exp Real.pi, fun he => by
    have h' := congrArg (fun z : Circle => (z : ℂ)) he
    norm_num at h'⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  exact infinite_univ (huniv ▸ hfin)

end Sutured.Slides.IsSideFlow

end
