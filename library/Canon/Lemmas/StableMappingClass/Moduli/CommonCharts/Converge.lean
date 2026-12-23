/-
Nodal curves with common coordinates converge.
-/
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.Separation

/-!
# Curves with common coordinates converge

Nodal curves are mapped to one space so that they have common coordinates with a nodal curve `C` and
stay near it.  Then they converge to `C`.

## Main results

* `StableMappingClass.Moduli.IsCommonSystem.eventually_cover`: the curves are covered by the image
  of the part of `C` away from its special points and by neighbourhoods of these.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.IsCommonSystem

variable {g n : ℕ} {C : StableNodalCurve g n} {α : Type*} {l : Filter α}
  {D : α → StableNodalCurve g n} {E : Type*} [TopologicalSpace E] {i : C.carrier → E}
  {j : ∀ a, (D a).carrier → E} {h : ∀ a, C.carrier → (D a).carrier}
  {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ} {O : Fin C.nodes → Set E}
  {u : Fin C.nodes → Bool → E → ℂ} {t : Fin C.nodes → α → ℂ} {P : Fin n → Set E}
  {v : Fin n → E → ℂ} {φ : Fin n → ∀ a, OpenPartialHomeomorph (D a).carrier ℂ}
  {ψ : Fin C.nodes → ∀ a, Bool → OpenPartialHomeomorph (D a).carrier ℂ}

/-- **The curves are covered** by the image of the part of `C` outside discs at the special points
and by neighbourhoods of these. -/
theorem eventually_cover (H : IsCommonSystem l i j z O u t P v φ) (hi : Continuous i)
    (hp : ∀ V ∈ 𝓝ˢ (range i), ∀ᶠ a in l, ∀ y, j a y ∈ V)
    (hm : ∀ m, Tendsto (fun a => j a ((D a).mark m)) l (𝓝 (i (C.mark m))))
    (hψ : ∀ k, ∀ᶠ a in l, IsBranchChart (j a) (O k) (u k) (t k a) (ψ k a))
    (hh : ∀ x ∉ range (specialPoint C), TendsToInclusion l i j h x)
    (hn : ∀ a k β w, ‖w‖ < 1 / 2 → h a ((z (.inl (k, β))).symm w) = (ψ k a β).symm w)
    (hv : ∀ a m w, ‖w‖ < 1 / 2 →
      h a ((z (.inr m)).symm w) = (φ m a).symm (w + v m (j a ((D a).mark m))))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 4) :
    ∀ᶠ a in l, ∀ y, y ∈ h a '' core z r ∨ (∃ k, j a y ∈ O k ∧ ∀ β, ‖u k β (j a y)‖ ≤ r) ∨
      ∃ m, j a y ∈ P m ∧ ‖v m (j a y) - v m (j a ((D a).mark m))‖ ≤ r := by
  have := C.compactSpace
  have hz := H.isCoordinateSystem
  have key : ∀ e ∈ range i, ∀ᶠ p in l ×ˢ 𝓝 e, ∀ y : (D p.1).carrier, j p.1 y = p.2 →
      y ∈ h p.1 '' core z r ∨ (∃ k, j p.1 y ∈ O k ∧ ∀ β, ‖u k β (j p.1 y)‖ ≤ r) ∨
        ∃ m, j p.1 y ∈ P m ∧ ‖v m (j p.1 y) - v m (j p.1 ((D p.1).mark m))‖ ≤ r := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ openCore z r
    · obtain ⟨N, hN, hev⟩ := (hh x (disjoint_left.1 (hz.disjoint_core_range hr)
        (openCore_subset_core z r hx))).exists_nhds_image
          ((hz.isOpen_openCore (by linarith)).mem_nhds hx)
      filter_upwards [tendsto_fst.eventually hev, tendsto_snd.eventually hN] with p hp hpN y hy
      exact .inl (image_mono (openCore_subset_core z r) (hp y (hy ▸ hpN)))
    obtain ⟨s, w, hw, rfl⟩ : ∃ s, x ∈ (z s).symm '' closedBall 0 r := by
      simpa only [openCore, mem_ofPred, not_forall, not_not] using hx
    rw [mem_closedBall_zero_iff] at hw
    have hT : w ∈ (z s).target := (hz.1 s).2.2.2 (mem_closedBall_zero_iff.2 (by linarith))
    rcases s with ⟨k, β⟩ | m
    · have hk := H.isCommonNode k
      have hb := H.isBranchChart k
      have hO := (hb.apply_symm hT).1
      have hev : ∀ᶠ e in 𝓝 (i ((z (.inl (k, β))).symm w)), e ∈ O k ∧ ∀ β', ‖u k β' e‖ < 1 / 2 := by
        refine (hk.isNodeCoordinate.isOpen.eventually_mem hO).and (eventually_all.2 fun β' => ?_)
        refine ((hk.continuousOn β').continuousAt
          (hk.isNodeCoordinate.isOpen.mem_nhds hO)).tendsto.norm.eventually_lt_const ?_
        obtain rfl | rfl : β' = β ∨ β' = !β := by cases β <;> cases β' <;> simp
        · rw [(hb.apply_symm hT).2]
          linarith
        · rw [hk.isNodeCoordinate.apply_not_eq_zero hb rfl (by linarith), norm_zero]
          norm_num
      filter_upwards [tendsto_fst.eventually (hψ k), tendsto_snd.eventually hev]
        with p hp hpO y hy
      rw [← hy] at hpO
      by_cases hle : ∀ β', ‖u k β' (j p.1 y)‖ ≤ r
      · exact .inr (.inl ⟨k, hpO.1, hle⟩)
      obtain ⟨β', hβ'⟩ := not_forall.1 hle
      rw [not_le] at hβ'
      refine .inl ⟨_, (hz.symm_mem_core_iff (s := .inl (k, β')) (by linarith)
        ((hpO.2 β').le.trans (by norm_num))).2 hβ'.le, ?_⟩
      rw [hn _ _ _ _ (hpO.2 β'), hp.symm_apply (hp.mem_source β' y hpO.1
        (norm_pos_iff.1 (hr.trans hβ')))]
    · have hc := H.isCommonChart m
      have hs := (z (.inr m)).map_target hT
      have hO := hc.isOpen.mem_nhds (hc.mem_of_mem _ hs)
      have hev : ∀ᶠ e in 𝓝 (i ((z (.inr m)).symm w)), ‖v m e‖ < 1 / 3 := by
        refine (hc.continuousOn.continuousAt hO).tendsto.norm.eventually_lt_const ?_
        rw [← hc.apply_eq _ hs, (z (.inr m)).right_inv hT]
        linarith
      have hc0 : ∀ᶠ a in l, ‖v m (j a ((D a).mark m))‖ < 1 / 6 :=
        (H.tendsto_mark (hm m)).norm.eventually_lt_const (by norm_num)
      filter_upwards [tendsto_fst.eventually (hc.eventually_chart.and hc0),
        tendsto_snd.eventually (hev.and hO)] with p ⟨⟨_, hφs, hφ⟩, hp0⟩ hpO y hy
      rw [← hy] at hpO
      by_cases hle : ‖v m (j p.1 y) - v m (j p.1 ((D p.1).mark m))‖ ≤ r
      · exact .inr (.inr ⟨m, hpO.2, hle⟩)
      have hlt := (norm_sub_le (v m (j p.1 y)) (v m (j p.1 ((D p.1).mark m)))).trans_lt
        ((add_lt_add hpO.1 hp0).trans_eq (show (1 / 3 + 1 / 6 : ℝ) = 1 / 2 by norm_num))
      have hys : y ∈ (φ m p.1).source := hφs ▸ hpO.2
      refine .inl ⟨_, (hz.symm_mem_core_iff (s := .inr m) (by linarith) (by linarith)).2
        (not_le.1 hle).le, ?_⟩
      rw [hv _ _ _ hlt, sub_add_cancel, ← hφ y hys, (φ m p.1).left_inv hys]
  obtain ⟨q, hq, V, hV, hQ⟩ := eventually_prod_iff.1
    ((isCompact_range hi).mem_prod_nhdsSet_of_forall key)
  filter_upwards [hq, hp (ofPred V) hV] with a h1 h2 y using hQ h1 (h2 y) y rfl

/-- **Curves with common coordinates are nearly within** the limit. -/
theorem eventually_isNearlyWithinBy [T2Space E] (H : IsCommonSystem l i j z O u t P v φ)
    (hi : Continuous i) (hii : ∀ x y, i x = i y ↔ C.toGlued x = C.toGlued y)
    (hj : ∀ᶠ a in l, ∀ x y, j a x = j a y ↔ (D a).toGlued x = (D a).toGlued y)
    (hp : ∀ V ∈ 𝓝ˢ (range i), ∀ᶠ a in l, ∀ y, j a y ∈ V)
    (hm : ∀ m, Tendsto (fun a => j a ((D a).mark m)) l (𝓝 (i (C.mark m))))
    (hψ : ∀ k, ∀ᶠ a in l, IsBranchChart (j a) (O k) (u k) (t k a) (ψ k a))
    (hh : ∀ x ∉ range (specialPoint C), TendsToInclusion l i j h x)
    (hn : ∀ a k β w, ‖w‖ < 1 / 2 → h a ((z (.inl (k, β))).symm w) = (ψ k a β).symm w)
    (hv : ∀ a m w, ‖w‖ < 1 / 2 →
      h a ((z (.inr m)).symm w) = (φ m a).symm (w + v m (j a ((D a).mark m))))
    {r ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 4) (hε : 0 < ε) :
    ∀ᶠ a in l, IsNearlyWithinBy z r ε (D a) (h a) := by
  have := C.compactSpace
  have hz := H.isCoordinateSystem
  have hK : IsCompact (core z r) := (hz.isClosed_core (by linarith)).isCompact
  have hKs : ∀ x ∈ core z r, x ∉ range (specialPoint C) := fun x hx =>
    disjoint_left.1 (hz.disjoint_core_range hr) hx
  have hKb : ∀ x ∈ core z r, x ∉ C.branchSet := fun x hx hb =>
    hKs x hx (range_specialPoint C ▸ .inl hb)
  obtain ⟨U, hU, hKU, hUh⟩ := exists_isOpen_injOn hK (fun x hx => hh x (hKs x hx))
    (fun x hx y hy he => eq_of_toGlued_eq (hKb x hx) ((hii _ _).1 he)) hε
  have hbranch : ∀ᶠ a in l, ∀ x ∈ core z r, h a x ∉ (D a).branchSet :=
    eventually_forall_of_isCompact hK fun x hx => (hh x (hKs x hx)).eventually_notMem_branchSet hj
  have hnode : ∀ k, ∀ᶠ a in l, IsNodeCoordinate (j a) (O k) (u k) (t k a) ∧
      IsBranchChart (j a) (O k) (u k) (t k a) (ψ k a) ∧ ‖t k a‖ < r ^ 2 ∧
      ∀ x ∈ core z (1 / 2), j a (h a x) ∈ O k → ¬ ∀ β, ‖u k β (j a (h a x))‖ ≤ 1 / 4 := fun k =>
    (H.isCommonNode k).eventually_isNodeCoordinate.and ((hψ k).and
      (((H.isCommonNode k).tendsto_zero.norm.eventually_lt_const (by simpa using pow_pos hr 2)).and
        (H.eventually_notMem_node hii hh k)))
  have hmark : ∀ m, ∀ᶠ a in l, (∀ w, ‖w‖ < 1 / 2 →
      w + v m (j a ((D a).mark m)) ∈ (φ m a).target) ∧ (φ m a).source = j a ⁻¹' P m ∧
      (∀ y ∈ (φ m a).source, φ m a y = v m (j a y)) ∧ ‖v m (j a ((D a).mark m))‖ < 1 / 12 ∧
      j a ((D a).mark m) ∈ P m ∧ (∀ y, j a y ∈ P m → y ∉ (D a).branchSet) ∧
      ∀ x ∈ core z (1 / 2), j a (h a x) ∈ P m → 1 / 3 < ‖v m (j a (h a x))‖ := fun m => by
    have hc := H.isCommonChart m
    have hT : closedBall 0 1 ⊆ (z (.inr m)).target := (hz.1 _).2.2.2
    have h1 : ∀ᶠ a in l, ∀ w ∈ closedBall (0 : ℂ) 1, w ∈ (φ m a).target :=
      eventually_forall_of_isCompact (isCompact_closedBall 0 1) fun w hw => by
        have h2 := hc.tendsto_symm _ ((z (.inr m)).map_target (hT hw)) univ univ_mem
        rw [(z (.inr m)).right_inv (hT hw)] at h2
        exact h2.mono fun p hp => hp.1
    have h0 : ∀ᶠ a in l, ‖v m (j a ((D a).mark m))‖ < 1 / 12 :=
      (H.tendsto_mark (hm m)).norm.eventually_lt_const (by norm_num)
    filter_upwards [h1, hc.eventually_chart, h0, hm m (hc.isOpen.mem_nhds (hc.mem_of_mem _
      (hz.1 (.inr m)).2.1)), hc.eventually_notMem_branchSet hj, H.eventually_notMem_mark hii hh m]
      with a h1 ⟨_, h2, h3⟩ h4 h5 h6 h7
    refine ⟨fun w hw => h1 _ (mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_)), h2, h3, h4,
      h5, h6, h7⟩
    linarith
  filter_upwards [hUh, hbranch, eventually_all.2 hnode, eventually_all.2 hmark,
    H.eventually_cover hi hp hm hψ hh hn hv hr hr1] with a hUa hba hna hma hca
  set c : Fin n → ℂ := fun m => v m (j a ((D a).mark m))
  have hdisj : ∀ {s s' : Fin C.nodes ⊕ Fin n} {y : (D a).carrier}, j a y ∈ Sum.elim O P s →
      j a y ∈ Sum.elim O P s' → s = s' := fun hs hs' => by
    by_contra hne
    exact disjoint_left.1 (H.disjoint hne) hs hs'
  -- the points of the core near the special points
  have hloc : ∀ x ∈ core z r, x ∉ core z (1 / 2) →
      ∃ s w, r ≤ ‖w‖ ∧ ‖w‖ < 1 / 2 ∧ (z s).symm w = x := fun x hx hx' => by
    obtain ⟨s, w, hw, rfl⟩ : ∃ s, x ∈ (z s).symm '' ball 0 (1 / 2) := by
      simpa only [core, mem_ofPred, not_forall, not_not] using hx'
    rw [mem_ball_zero_iff] at hw
    exact ⟨s, w, (hz.symm_mem_core_iff (by linarith) (by linarith)).1 hx, hw, rfl⟩
  have hO : ∀ k β w, r ≤ ‖w‖ → ‖w‖ < 1 / 2 → j a (h a ((z (.inl (k, β))).symm w)) ∈ O k ∧
      u k β (j a (h a ((z (.inl (k, β))).symm w))) = w := fun k β w hrw hw => by
    rw [hn a k β w hw]
    exact (hna k).2.1.apply_symm ((hna k).2.1.mem_target β w (by nlinarith [(hna k).2.2.1])
      (by linarith))
  have hP : ∀ m w, ‖w‖ < 1 / 2 → j a (h a ((z (.inr m)).symm w)) ∈ P m ∧
      v m (j a (h a ((z (.inr m)).symm w))) = w + c m := fun m w hw => by
    obtain ⟨hT, hs, hφ, -⟩ := hma m
    have h1 := (φ m a).map_target (hT w hw)
    rw [hv a m w hw, ← hφ _ h1, (φ m a).right_inv (hT w hw)]
    exact ⟨hs.subset h1, rfl⟩
  -- necks
  have hneck : ∀ k, IsNeck (D a) (h a '' rim (z (.inl (k, false))) r)
      (h a '' rim (z (.inl (k, true))) r) {y | j a y ∈ O k ∧ ∀ β, ‖u k β (j a y)‖ ≤ r} := by
    intro k
    have hrim : ∀ β, h a '' rim (z (.inl (k, β))) r = (ψ k a β).symm '' sphere 0 r := fun β => by
      rw [rim, image_image]
      exact image_congr fun w hw => hn a k β w (by rw [mem_sphere_zero_iff_norm.1 hw]; linarith)
    rw [hrim, hrim]
    exact (hna k).1.isNeck (hna k).2.1 hr (by linarith) (hna k).2.2.1 fun m hm =>
      Sum.inl_ne_inr (hdisj (s := .inl k) (s' := .inr m) hm (hma m).2.2.2.2.1)
  have hneckc : ∀ k, {y | j a y ∈ O k ∧ ∀ β, ‖u k β (j a y)‖ ≤ r} ∩ h a '' core z r =
      h a '' rim (z (.inl (k, false))) r ∪ h a '' rim (z (.inl (k, true))) r := by
    intro k
    refine Subset.antisymm ?_ (subset_inter (hneck k).union_subset (union_subset
      (image_mono (hz.rim_subset_core (by linarith) _))
      (image_mono (hz.rim_subset_core (by linarith) _))))
    rintro _ ⟨⟨hy, hyr⟩, x, hx, rfl⟩
    by_cases hx2 : x ∈ core z (1 / 2)
    · exact ((hna k).2.2.2 x hx2 hy fun β => (hyr β).trans hr1).elim
    obtain ⟨s, w, hrw, hw, rfl⟩ := hloc x hx hx2
    rcases s with ⟨k', β⟩ | m
    · obtain ⟨h1, h2⟩ := hO k' β w hrw hw
      obtain rfl : k = k' := Sum.inl.inj (hdisj (s := .inl k) (s' := .inl k') hy h1)
      have h3 := hyr β
      rw [h2] at h3
      have h4 := mem_image_of_mem (h a) (mem_image_of_mem (z (.inl (k, β))).symm
        (mem_sphere_zero_iff_norm.2 (le_antisymm h3 hrw)))
      cases β
      exacts [.inl h4, .inr h4]
    · exact (Sum.inl_ne_inr (hdisj (s := .inl k) (s' := .inr m) hy (hP m w hw).1)).elim
  -- discs at the marks
  let f : Fin n → ℂ → (D a).carrier := fun m w => (φ m a).symm (w + c m)
  have hlt : ∀ w ∈ closedBall (0 : ℂ) r, ‖w‖ < 1 / 2 := fun w hw => by
    linarith [mem_closedBall_zero_iff.1 hw]
  have hfP : ∀ m, ∀ w ∈ closedBall (0 : ℂ) r, j a (f m w) ∈ P m ∧ v m (j a (f m w)) = w + c m :=
    fun m w hw => by
      rw [show f m w = _ from (hv a m w (hlt w hw)).symm]
      exact hP m w (hlt w hw)
  have hf0 : ∀ m, f m 0 = (D a).mark m := fun m => by
    have h1 : (D a).mark m ∈ (φ m a).source := (hma m).2.1.symm.subset (hma m).2.2.2.2.1
    simp only [f, zero_add, c]
    rw [← (hma m).2.2.1 _ h1, (φ m a).left_inv h1]
  have hfi : ∀ m, InjOn (f m) (closedBall 0 r) := fun m w hw w' hw' he =>
    add_right_cancel ((hfP m w hw).2.symm.trans (he ▸ (hfP m w' hw').2))
  have hrim : ∀ m, h a '' rim (z (.inr m)) r = f m '' sphere 0 r := fun m => by
    rw [rim, image_image]
    exact image_congr fun w hw => hv a m w (hlt w (sphere_subset_closedBall hw))
  have hcap : ∀ m, IsMarkedDisc (D a) (h a '' rim (z (.inr m)) r) ((D a).mark m)
      (f m '' closedBall 0 r) := by
    intro m
    rw [hrim, ← hf0]
    refine isMarkedDisc_image hr ((φ m a).continuousOn_symm.comp (by fun_prop) fun w hw =>
      (hma m).1 w (hlt w hw)) (hfi m) (Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨mem_image_of_mem _ (mem_closedBall_self hr.le), .inr ⟨m, (hf0 m).symm⟩⟩))
    rintro _ ⟨⟨w, hw, rfl⟩, hb | ⟨m', hm'⟩⟩
    · exact ((hma m).2.2.2.2.2.1 _ (hfP m w hw).1 hb).elim
    · obtain rfl : m = m' := Sum.inr.inj (hdisj (s := .inr m) (s' := .inr m') (hfP m w hw).1
        (hm' ▸ (hma m').2.2.2.2.1))
      exact hm'.symm.trans (hf0 m).symm
  have hcapc : ∀ m, f m '' closedBall 0 r ∩ h a '' core z r = h a '' rim (z (.inr m)) r := by
    intro m
    refine Subset.antisymm ?_ (subset_inter ((hrim m).subset.trans
      (image_mono sphere_subset_closedBall)) (image_mono (hz.rim_subset_core (by linarith) _)))
    rintro _ ⟨⟨w, hw, hwx⟩, x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := hfP m w hw
    rw [hwx] at h1 h2
    rw [mem_closedBall_zero_iff] at hw
    by_cases hx2 : x ∈ core z (1 / 2)
    · have h3 := (hma m).2.2.2.2.2.2 x hx2 h1
      rw [h2] at h3
      linarith [norm_add_le w (c m), (hma m).2.2.2.1]
    obtain ⟨s, w', hrw, hw', rfl⟩ := hloc x hx hx2
    rcases s with ⟨k, β⟩ | m'
    · exact (Sum.inl_ne_inr (hdisj (s := .inl k) (s' := .inr m) (hO k β w' hrw hw').1 h1)).elim
    · obtain ⟨h3, h4⟩ := hP m' w' hw'
      obtain rfl : m = m' := Sum.inr.inj (hdisj (s := .inr m) (s' := .inr m') h1 h3)
      obtain rfl : w' = w := add_right_cancel (h4.symm.trans h2)
      exact mem_image_of_mem (h a) (mem_image_of_mem _
        (mem_sphere_zero_iff_norm.2 (le_antisymm hw hrw)))
  have hsub : ∀ s y, y ∈ Sum.elim (fun k => {y | j a y ∈ O k ∧ ∀ β, ‖u k β (j a y)‖ ≤ r})
      (fun m => f m '' closedBall 0 r) s → j a y ∈ Sum.elim O P s := by
    rintro (k | m) y hy
    · exact hy.1
    · obtain ⟨w, hw, rfl⟩ := hy
      exact (hfP m w hw).1
  refine ⟨U, fun k => {y | j a y ∈ O k ∧ ∀ β, ‖u k β (j a y)‖ ≤ r}, fun m => f m '' closedBall 0 r,
    hU, hKU, hUa.1, hUa.2.1, hUa.2.2.mono hKU le_rfl, disjoint_left.2 ?_,
    fun k => ⟨hneck k, hneckc k⟩, fun m => ⟨hcap m, hcapc m⟩, fun s s' hne => disjoint_left.2
      fun y hy hy' => hne (hdisj (hsub s y hy) (hsub s' y hy')), eq_univ_of_forall fun y => ?_⟩
  · rintro y hy (hb | ⟨m, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := hy
      exact hba x hx hb
    · obtain ⟨w, hw, he⟩ := ((hcapc m).trans (hrim m)).subset
        ⟨⟨0, mem_closedBall_self hr.le, hf0 m⟩, hy⟩
      rw [hfi m (sphere_subset_closedBall hw) (mem_closedBall_self hr.le)
        (he.trans (hf0 m).symm), mem_sphere_zero_iff_norm, norm_zero] at hw
      exact hr.ne hw
  · rcases hca y with hy | ⟨k, hk⟩ | ⟨m, hm, hmr⟩
    · exact .inl (.inl hy)
    · exact .inl (.inr (mem_iUnion.2 ⟨k, hk⟩))
    · refine .inr (mem_iUnion.2 ⟨m, v m (j a y) - c m, mem_closedBall_zero_iff.2 hmr, ?_⟩)
      have hs : y ∈ (φ m a).source := (hma m).2.1.symm.subset hm
      simp only [f, sub_add_cancel]
      rw [← (hma m).2.2.1 y hs, (φ m a).left_inv hs]

/-- **Curves with common coordinates converge** by maps that tend to the inclusion. -/
theorem exists_isNearlyWithinBy [T2Space E] (H : IsCommonSystem l i j z O u t P v φ)
    (hx : ∀ x ∉ C.branchSet, ∃ O u z φ, IsCommonChart l i j O u z φ ∧ x ∈ z.source)
    (hi : Continuous i) (hii : ∀ x y, i x = i y ↔ C.toGlued x = C.toGlued y)
    (hj : ∀ᶠ a in l, ∀ x y, j a x = j a y ↔ (D a).toGlued x = (D a).toGlued y)
    (hp : ∀ V ∈ 𝓝ˢ (range i), ∀ᶠ a in l, ∀ y, j a y ∈ V)
    (hm : ∀ m, Tendsto (fun a => j a ((D a).mark m)) l (𝓝 (i (C.mark m)))) :
    ∃ h : ∀ a, C.carrier → (D a).carrier,
      (∀ x ∉ range (specialPoint C), TendsToInclusion l i j h x) ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ a in l, IsNearlyWithinBy z r ε (D a) (h a) := by
  obtain ⟨ψ, hψ⟩ := H.exists_isBranchChart
  obtain ⟨h, hh, hn, hv⟩ := H.exists_tendsToInclusion hx hm hψ
  refine ⟨h, hh, fun r hr ε hε => ?_⟩
  have h0 : 0 < min r (1 / 4) := lt_min hr.1 (by norm_num)
  exact (H.eventually_isNearlyWithinBy hi hii hj hp hm hψ hh hn hv h0 (min_le_right _ _) hε).mono
    fun a ha => ha.of_le H.isCoordinateSystem h0 (min_le_left _ _) hr.2

end StableMappingClass.Moduli.IsCommonSystem
