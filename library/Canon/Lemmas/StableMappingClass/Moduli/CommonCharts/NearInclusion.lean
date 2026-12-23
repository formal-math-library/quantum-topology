/-
Maps near the inclusion between curves with common coordinates.
-/
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.Maps
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Approximation

/-!
# Maps near the inclusion

Nodal curves with common coordinates at all special points and at all other points are mapped to
each other, so that the maps tend to the inclusion off the special points and are given by the
common coordinates near these.

## Main results

* `StableMappingClass.Moduli.IsCommonSystem.exists_isBranchChart`
* `StableMappingClass.Moduli.IsCommonSystem.exists_tendsToInclusion`
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- There is a map with given values on the closed unit discs of a coordinate system. -/
theorem IsCoordinateSystem.exists_apply_symm_eq {κ X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [Nonempty Y] {p : κ → X} {z : κ → OpenPartialHomeomorph X ℂ}
    (hz : IsCoordinateSystem p z) (f : κ → ℂ → Y) :
    ∃ F : X → Y, ∀ s w, ‖w‖ ≤ 1 → F ((z s).symm w) = f s w := by
  have h : ∀ x, ∃ y, ∀ s w, ‖w‖ ≤ 1 → (z s).symm w = x → y = f s w := fun x => by
    by_cases hx : ∃ s w, ‖w‖ ≤ 1 ∧ (z s).symm w = x
    · obtain ⟨s, w, hw, rfl⟩ := hx
      refine ⟨f s w, fun s' w' hw' he => ?_⟩
      obtain ⟨rfl, rfl⟩ := hz.eq_of_symm_eq hw' hw he
      rfl
    · exact ⟨Classical.arbitrary Y, fun s w hw he => (hx ⟨s, w, hw, he⟩).elim⟩
  choose F hF using h
  exact ⟨F, fun s w hw => hF _ s w hw rfl⟩

variable {g n : ℕ} {C : StableNodalCurve g n} {α : Type*} {l : Filter α}
  {D : α → StableNodalCurve g n} {E : Type*} [TopologicalSpace E] {i : C.carrier → E}
  {j : ∀ a, (D a).carrier → E}
  {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ} {O : Fin C.nodes → Set E}
  {u : Fin C.nodes → Bool → E → ℂ} {t : Fin C.nodes → α → ℂ} {P : Fin n → Set E}
  {v : Fin n → E → ℂ} {φ : Fin n → ∀ a, OpenPartialHomeomorph (D a).carrier ℂ}

namespace IsCommonSystem

/-- The common node coordinates give charts of the curves far out. -/
theorem exists_isBranchChart [T2Space E] (H : IsCommonSystem l i j z O u t P v φ) :
    ∃ ψ : Fin C.nodes → ∀ a, Bool → OpenPartialHomeomorph (D a).carrier ℂ, ∀ k, ∀ᶠ a in l,
      IsBranchChart (j a) (O k) (u k) (t k a) (ψ k a) := by
  have hne : ∀ a, Nonempty (OpenPartialHomeomorph (D a).carrier ℂ) := fun a =>
    (nonempty_carrier (D a)).map (chartAt ℂ)
  refine ⟨fun k a => Classical.epsilon (IsBranchChart (j a) (O k) (u k) (t k a)), fun k => ?_⟩
  have ht : ∀ᶠ a in l, ‖t k a‖ < 1 :=
    (H.isCommonNode k).tendsto_zero.norm.eventually_lt_const (by simp)
  filter_upwards [(H.isCommonNode k).eventually_isNodeCoordinate, ht] with a ha hta
  exact Classical.epsilon_spec (ha.exists_isBranchChart hta.le)

/-- The coordinates of the marks tend to zero if the marks tend to those of the limit. -/
theorem tendsto_mark (H : IsCommonSystem l i j z O u t P v φ) {m : Fin n}
    (hm : Tendsto (fun a => j a ((D a).mark m)) l (𝓝 (i (C.mark m)))) :
    Tendsto (fun a => v m (j a ((D a).mark m))) l (𝓝 0) := by
  obtain ⟨-, hs, h0, -⟩ := H.isCoordinateSystem.1 (.inr m)
  have hc := H.isCommonChart m
  have hv := hc.continuousOn.continuousAt (hc.isOpen.mem_nhds (hc.mem_of_mem _ hs))
  have h1 := hv.tendsto.comp hm
  rwa [← hc.apply_eq _ hs, h0] at h1

/-- **Maps near the inclusion.**  Curves with common coordinates are mapped to each other, so that
the maps tend to the inclusion off the special points and are given by the coordinates near them. -/
theorem exists_tendsToInclusion (H : IsCommonSystem l i j z O u t P v φ)
    (hx : ∀ x ∉ C.branchSet, ∃ O u z φ, IsCommonChart l i j O u z φ ∧ x ∈ z.source)
    (hm : ∀ m, Tendsto (fun a => j a ((D a).mark m)) l (𝓝 (i (C.mark m))))
    {ψ : Fin C.nodes → ∀ a, Bool → OpenPartialHomeomorph (D a).carrier ℂ}
    (hψ : ∀ k, ∀ᶠ a in l, IsBranchChart (j a) (O k) (u k) (t k a) (ψ k a)) :
    ∃ h : ∀ a, C.carrier → (D a).carrier,
      (∀ x ∉ range (specialPoint C), TendsToInclusion l i j h x) ∧
      (∀ a k β w, ‖w‖ < 1 / 2 → h a ((z (.inl (k, β))).symm w) = (ψ k a β).symm w) ∧
      ∀ a m w, ‖w‖ < 1 / 2 →
        h a ((z (.inr m)).symm w) = (φ m a).symm (w + v m (j a ((D a).mark m))) := by
  classical
  have := C.compactSpace
  have := fun a => nonempty_carrier (D a)
  have hz := H.isCoordinateSystem
  let χ : (Fin C.nodes × Bool) ⊕ Fin n → ∀ a, OpenPartialHomeomorph (D a).carrier ℂ :=
    Sum.elim (fun s a => ψ s.1 a s.2) φ
  let c : (Fin C.nodes × Bool) ⊕ Fin n → α → ℂ :=
    Sum.elim (fun _ _ => 0) fun m a => v m (j a ((D a).mark m))
  choose h₀ hh₀ using fun a => hz.exists_apply_symm_eq fun s w => (χ s a).symm (w + c s a)
  have hT : ∀ s, ball 0 1 \ {0} ⊆ (z s).target := fun s w hw =>
    (hz.1 s).2.2.2 (ball_subset_closedBall hw.1)
  have key : ∀ s, ∀ w ∈ ball (0 : ℂ) 1 \ {0}, TendsToInclusion l i j h₀ ((z s).symm w) := by
    intro s w hw
    have hs := (z s).map_target (hT s hw)
    have hev : ∀ᶠ p in l ×ˢ 𝓝 ((z s).symm w),
        h₀ p.1 p.2 = (χ s p.1).symm (z s p.2 + c s p.1) := by
      filter_upwards [tendsto_snd.eventually (((z s).isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨hs, by rw [mem_preimage, (z s).right_inv (hT s hw)]; exact hw.1⟩)] with p hp
      rw [← hh₀ p.1 s _ (mem_ball_zero_iff.1 hp.2).le, (z s).left_inv hp.1]
    rcases s with ⟨k, β⟩ | m
    · exact ((H.isCommonNode k).isCommonChart (H.isBranchChart k) (hψ k) β).tendsToInclusion
        tendsto_const_nhds (mem_source_punctured.2 ⟨hs, by rwa [(z _).right_inv (hT _ hw)]⟩) hev
    · exact (H.isCommonChart m).tendsToInclusion (H.tendsto_mark (hm m)) hs hev
  -- the maps are extended over the rest of the curve
  have hsub : ∀ s, collar (z s) (1 / 4) (1 / 2) ⊆ (z s).symm '' (ball 0 1 \ {0}) := fun s =>
    image_mono fun w hw => ⟨closedBall_subset_ball (by norm_num) hw.1, fun h0 =>
      hw.2 (h0 ▸ mem_ball_self (by norm_num))⟩
  obtain ⟨h', W', -, hSK, hh', he⟩ := Moduli.exists_tendsToInclusion (l := l) (i := i) (j := j)
    (K := core z (1 / 4)) (h := h₀) (W := ⋃ s, (z s).symm '' (ball 0 1 \ {0}))
    (S := ⋃ s, collar (z s) (1 / 4) (1 / 2)) (hz.isClosed_core (by norm_num)).isCompact
    (fun x hxK => hx x fun hb => disjoint_left.1 (hz.disjoint_core_range (by norm_num)) hxK
      (range_specialPoint C ▸ .inl hb))
    (isOpen_iUnion fun s => (z s).isOpen_image_symm_of_subset_target
      (isOpen_ball.sdiff isClosed_singleton) (hT s))
    (fun x hxW => by
      obtain ⟨s, w, hw, rfl⟩ := mem_iUnion.1 hxW
      exact key s w hw)
    (isClosed_iUnion_of_finite fun s => (((isCompact_closedBall 0 (1 / 2)).diff
      isOpen_ball).image_of_continuousOn ((z s).continuousOn_symm.mono fun w hw =>
        (hz.1 s).2.2.2 (closedBall_subset_closedBall (by norm_num) hw.1))).isClosed)
    (iUnion_mono hsub)
  let h : ∀ a, C.carrier → (D a).carrier := fun a x =>
    if x ∈ core z (1 / 2) then h' a x else h₀ a x
  have hdisc : ∀ a s {w : ℂ}, ‖w‖ < 1 / 2 → h a ((z s).symm w) = (χ s a).symm (w + c s a) :=
    fun a s w hw => (if_neg fun hc => hw.not_ge ((hz.symm_mem_core_iff (by norm_num)
      (by linarith)).1 hc)).trans (hh₀ a s w (by linarith))
  refine ⟨h, fun x hxs => ?_, fun a k β w hw => (hdisc a _ hw).trans (congrArg _ (add_zero w)),
    fun a m w hw => hdisc a _ hw⟩
  by_cases hx1 : x ∈ openCore z (1 / 2)
  · have hxK := core_antitone (r := 1 / 4) (by norm_num) (openCore_subset_core z _ hx1)
    refine (hh' x (hSK (.inr hxK))).congr ?_
    filter_upwards [tendsto_snd.eventually ((hz.isOpen_openCore (by norm_num)).mem_nhds hx1)]
      with p hp
    exact (if_pos (openCore_subset_core z _ hp)).symm
  obtain ⟨s, w, hw, rfl⟩ : ∃ s, x ∈ (z s).symm '' closedBall 0 (1 / 2) := by
    simpa only [openCore, mem_ofPred, not_forall, not_not] using hx1
  refine (key s w ⟨closedBall_subset_ball (by norm_num) hw, fun h0 => hxs ⟨s, ?_⟩⟩).congr ?_
  · rw [mem_singleton_iff.1 h0, ← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]
  by_cases hx2 : (z s).symm w ∈ core z (1 / 2)
  · have hw2 := (hz.symm_mem_core_iff (by norm_num)
      ((mem_closedBall_zero_iff.1 hw).trans (by norm_num))).1 hx2
    filter_upwards [he _ (mem_iUnion.2 ⟨s, w, ⟨hw, fun h => absurd (mem_ball_zero_iff.1 h)
      (by linarith)⟩, rfl⟩)] with p hp
    exact (ite_eq_iff'.2 ⟨fun _ => hp.symm, fun _ => rfl⟩).symm
  · filter_upwards [tendsto_snd.eventually
      ((hz.isClosed_core (by norm_num)).isOpen_compl.mem_nhds hx2)] with p hp
    exact (if_neg hp).symm

end IsCommonSystem

end StableMappingClass.Moduli
