import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueClass
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscOpen
import Canon.Lemmas.Port.Topology.InverseOn

/-!
# Graphs on straight arms

When in a piece of a disc a graph lies on some segments from an inner point, has there a vertex at
this point only, and its half-edges start along these segments, then they run along them to the
frontier.

## Main results

* `RefinedNotions.StringNet.exists_straight`: one half-edge.
* `RefinedNotions.StringNet.isStar_of_starts`: the vertex with straight legs.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set Filter Topology Function
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe s v u

/-- Two segments from an inner point of a convex set to its frontier are the same if they have
another common point. -/
theorem eq_of_mem_segment {Q : Set ℂ} (hQ : Convex ℝ Q) {m z z' x : ℂ} (hm : m ∈ interior Q)
    (hz : z ∈ frontier Q) (hz' : z' ∈ frontier Q) (hx : x ∈ segment ℝ m z)
    (hx' : x ∈ segment ℝ m z') (hne : x ≠ m) : z = z' := by
  rw [segment_eq_image'] at hx hx'
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨s', hs', e⟩ := hx'
  have e : s' • (z' - m) = s • (z - m) := add_left_cancel e
  have hs0 : 0 < s := hs.1.lt_of_ne' fun h => hne (by simp [h])
  have hs0' : 0 < s' := hs'.1.lt_of_ne' fun h => by
    rw [h, zero_smul, eq_comm, smul_eq_zero] at e
    exact hne (show m + s • (z - m) = m by rw [e.resolve_left hs0.ne', smul_zero, add_zero])
  have key : ∀ {z z' : ℂ} {s s' : ℝ}, z ∈ frontier Q → z' ∈ frontier Q → 0 < s → 0 < s' →
      s' • (z' - m) = s • (z - m) → ¬ s < s' := fun {z z' s s'} hz hz' hs hs' e hlt => by
    refine hz'.2 (hQ.openSegment_interior_closure_subset_interior hm hz.1 ?_)
    rw [openSegment_eq_image']
    refine ⟨s / s', ⟨div_pos hs hs', (div_lt_one hs').2 hlt⟩, ?_⟩
    have : (s / s') • (z - m) = z' - m := by
      rw [div_eq_inv_mul, ← smul_smul, ← e, smul_smul, inv_mul_cancel₀ hs'.ne', one_smul]
    simp only [this, add_sub_cancel]
  obtain rfl : s = s' := le_antisymm (not_lt.1 (key hz' hz hs0' hs0 e.symm))
    (not_lt.1 (key hz hz' hs0 hs0' e))
  exact (sub_left_injective (smul_right_injective ℂ hs0.ne' e)).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S} {Q : Set ℂ} {m : ℂ} {q : List ℂ}

/-- **A half-edge that starts along one of the segments** on which the graph lies runs along it to
the frontier. -/
theorem exists_straight (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hm : m ∈ interior Q) (hq : ∀ z ∈ q, z ∈ frontier Q) {a : Fin G.numEdges × Bool}
    (ha : G.germ a 0 = h m) (hone : ∀ w, G.vertex w ∈ h '' Q → G.vertex w = h m)
    (hsup : ∀ x ∈ Q, h x ∈ G.support → ∃ z ∈ q, x ∈ segment ℝ m z) {z : ℂ} (hz : z ∈ q)
    (hstart : ∀ᶠ t in 𝓝[>] (0 : ℝ), G.germ a t ∈ h '' segment ℝ m z) :
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, G.germ a (ψ t) = h ((1 - t : ℝ) * m + (t : ℝ) * z) := by
  have := σ.t2Space
  have hmQ : m ∈ Q := interior_subset hm
  have hzQ : z ∈ Q := hQ.frontier_subset (hq z hz)
  have hzm : z ≠ m := fun e => (hq z hz).2 (e ▸ hm)
  have hseg : segment ℝ m z ⊆ Q := hQ.convex.segment_subset hmQ hzQ
  have hinj : InjOn h Q := hd.injOn.mono hQ.subset
  have hhc : ContinuousOn h Q := (continuousOn_disc hd).mono hQ.subset
  -- the half-edge as a path
  set γ : ℝ → S := G.germ a with hγ
  have hflip : MapsTo (fun t : ℝ => cond a.2 t (1 - t)) (Icc 0 1) (Icc 0 1) := fun t ht => by
    cases a.2
    exacts [⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, ht]
  have hflip' : MapsTo (fun t : ℝ => cond a.2 t (1 - t)) (Ioo 0 1) (Ioo 0 1) := fun t ht => by
    cases a.2
    exacts [⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩, ht]
  have hγc : ContinuousOn γ (Icc 0 1) := (continuousOn_graph_edge G a.1).comp
    (by cases a.2 <;> simp only [cond_true, cond_false] <;> fun_prop) hflip
  have hγi : InjOn γ (Ioo 0 1) := fun s hs t ht e => by
    have := G.edge_injOn a.1 (hflip' hs) (hflip' ht) e
    revert this
    cases a.2 <;> simp
  have hγv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w, G.vertex w ≠ γ t := fun t ht w e =>
    (G.edge_mem a.1 _ (hflip' ht)).2 ⟨w, e⟩
  have hγs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ G.support := fun t ht => edge_mem_support _ _ (hflip ht)
  obtain ⟨w₀, hw₀⟩ : ∃ w, G.vertex w = h m := by
    rw [← ha, hγ]
    obtain ⟨e, b⟩ := a
    cases b
    · exact ⟨G.target e, by simp [GraphData.germ, G.edge_one]⟩
    · exact ⟨G.source e, by simp [GraphData.germ, G.edge_zero]⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w, G.vertex w = γ 1 := by
    rw [hγ]
    obtain ⟨e, b⟩ := a
    cases b
    · exact ⟨G.source e, by simp [GraphData.germ, G.edge_zero]⟩
    · exact ⟨G.target e, by simp [GraphData.germ, G.edge_one]⟩
  have hcs : ∀ z' : ℂ, IsCompact (segment ℝ m z') := fun z' => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hcl : IsClosed (h '' segment ℝ m z) :=
    ((hcs z).image_of_continuousOn (hhc.mono hseg)).isClosed
  -- it stays on the segment until it reaches its end
  have key : ∀ b ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Ioo 0 b, γ t ≠ h z) →
      ∀ t ∈ Icc 0 b, γ t ∈ h '' segment ℝ m z := by
    intro b hb hno
    have hbI : Icc 0 b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hb.2
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {t | γ t ∈ h '' segment ℝ m z})
      ?_ ⟨m, left_mem_segment .., ha.symm⟩ ?_
    · rw [inter_comm]
      exact (hγc.mono hbI).preimage_isClosed_of_isClosed isClosed_Icc hcl
    · rintro t ⟨ht, ht0, htb⟩
      rcases ht0.eq_or_lt with rfl | ht0
      · exact hstart
      have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, htb.trans_le hb.2⟩
      obtain ⟨y, hy, e⟩ := ht
      have hym : y ≠ m := by
        rintro rfl
        exact hγv t htI w₀ (hw₀.trans e)
      have hyi : y ∈ interior Q := by
        refine hQ.convex.openSegment_interior_closure_subset_interior hm (hq z hz).1
          (mem_openSegment_of_ne_left_right hym.symm ?_ hy)
        rintro rfl
        exact hno t ⟨ht0, htb⟩ e.symm
      set W : Set ℂ := interior Q ∩ ⋂ z' ∈ {z' ∈ q.toFinset | z' ≠ z}, (segment ℝ m z')ᶜ with hW
      have hWo : IsOpen W := isOpen_interior.inter (isOpen_biInter_finset fun z' _ =>
        (hcs z').isClosed.isOpen_compl)
      have hyW : y ∈ W := ⟨hyi, mem_iInter₂.2 fun z' hz' hy' => by
        rw [Finset.mem_filter, List.mem_toFinset] at hz'
        exact hz'.2 (eq_of_mem_segment hQ.convex hm (hq z hz) (hq z' hz'.1) hy hy' hym).symm⟩
      have hWS : W ⊆ openUnitSquare := fun x hx =>
        interior_unitSquare ▸ interior_mono hQ.subset hx.1
      have hev := (hγc t (Ioo_subset_Icc_self htI)).eventually
        ((isOpen_image_disc hd hWo hWS).mem_nhds ⟨y, hyW, e⟩)
      have hev : ∀ᶠ s in 𝓝[>] t, γ s ∈ h '' W := by
        refine (hev.filter_mono ?_)
        rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds htI.1 htI.2)]
        exact nhdsWithin_le_nhds
      filter_upwards [hev, Ioo_mem_nhdsGT htI.2] with s ⟨x, hx, hxs⟩ hs
      have hs : s ∈ Icc (0 : ℝ) 1 := ⟨ht0.le.trans hs.1.le, hs.2.le⟩
      obtain ⟨z', hz', hxz⟩ := hsup x (interior_subset hx.1) (hxs ▸ hγs s hs)
      obtain rfl : z' = z := by
        by_contra hne
        exact mem_iInter₂.1 hx.2 z' (by simp [hz', hne]) hxz
      exact ⟨x, hxz, hxs⟩
  -- the place on the segment
  obtain ⟨pos, hpc, hp⟩ : ∃ pos : ℂ → ℝ, Continuous pos ∧
      ∀ s : ℝ, pos (m + s • (z - m)) = s := by
    refine ⟨fun x => ((x - m) / (z - m)).re, by fun_prop, fun s => ?_⟩
    show ((m + s • (z - m) - m) / (z - m)).re = s
    rw [add_sub_cancel_left, Complex.real_smul, mul_div_cancel_right₀ _ (sub_ne_zero.2 hzm),
      Complex.ofReal_re]
  set x : ℝ → ℂ := fun t => invFunOn h Q (γ t)
  have hx : ∀ t, γ t ∈ h '' segment ℝ m z → x t ∈ segment ℝ m z ∧ h (x t) = γ t := by
    rintro t ⟨y, hy, e⟩
    have : x t = y := by
      show invFunOn h Q (γ t) = y
      rw [← e]
      exact hinj.leftInvOn_invFunOn (hseg hy)
    rw [this]
    exact ⟨hy, e⟩
  have hpx : ∀ t, γ t ∈ h '' segment ℝ m z →
      pos (x t) ∈ Icc (0 : ℝ) 1 ∧ x t = m + pos (x t) • (z - m) := fun t ht => by
    have h1 := (hx t ht).1
    rw [segment_eq_image'] at h1
    obtain ⟨s, hs, e⟩ := h1
    rw [← e, hp]
    exact ⟨hs, rfl⟩
  have hxc : ∀ b ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 b, γ t ∈ h '' segment ℝ m z) →
      ContinuousOn (fun t => pos (x t)) (Icc 0 b) := fun b hb hs =>
    hpc.comp_continuousOn (ContinuousOn.comp (g := invFunOn h Q)
      (Port.continuousOn_invFunOn hQ.isCompact hhc hinj)
        (hγc.mono (Icc_subset_Icc_right hb.2)) fun t ht => image_mono hseg (hs t ht))
  have hinjp : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, γ s ∈ h '' segment ℝ m z →
      γ t ∈ h '' segment ℝ m z → pos (x s) = pos (x t) → s = t := fun s hs t ht h1 h2 e =>
    hγi hs ht (by rw [← (hx s h1).2, ← (hx t h2).2, (hpx s h1).2, (hpx t h2).2, e])
  have hp0 : ∀ t, γ t = h m → pos (x t) = 0 := fun t ht => by
    have h1 : γ t ∈ h '' segment ℝ m z := ⟨m, left_mem_segment .., ht.symm⟩
    have : x t = m := hinj (hseg (hx t h1).1) hmQ ((hx t h1).2.trans ht)
    rw [this]
    simpa using hp 0
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ h '' segment ℝ m z → 0 < pos (x t) := fun t ht h1 => by
    refine (hpx t h1).1.1.lt_of_ne' fun e => hγv t ht w₀ (hw₀.trans ?_)
    rw [← (hx t h1).2, (hpx t h1).2, e, zero_smul, add_zero]
  -- it does reach the end
  obtain ⟨τ, hτ, hτz⟩ : ∃ τ ∈ Ioo (0 : ℝ) 1, γ τ = h z := by
    by_contra! hno
    have hall := key 1 ⟨one_pos, le_rfl⟩ hno
    have h1 : γ 1 = h m := by
      rw [← hw₁]
      exact hone w₁ (hw₁ ▸ image_mono hseg (hall 1 ⟨zero_le_one, le_rfl⟩))
    have hc := hxc 1 ⟨one_pos, le_rfl⟩ hall
    have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hh0 := hpos _ hh (hall _ (Ioo_subset_Icc_self hh))
    obtain ⟨s, hs, es⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := 1 / 2) (by norm_num)
      (hc.mono (Icc_subset_Icc_right (by norm_num)))
      (show pos (x (1 / 2)) / 2 ∈ Icc (pos (x 0)) (pos (x (1 / 2))) by
        rw [hp0 0 ha]
        constructor <;> linarith)
    obtain ⟨t, ht, et⟩ := intermediate_value_Icc' (a := (1 / 2 : ℝ)) (b := 1) (by norm_num)
      (hc.mono (Icc_subset_Icc_left (by norm_num)))
      (show pos (x (1 / 2)) / 2 ∈ Icc (pos (x 1)) (pos (x (1 / 2))) by
        rw [hp0 1 h1]
        constructor <;> linarith)
    have es : pos (x s) = pos (x (1 / 2)) / 2 := es
    have et : pos (x t) = pos (x (1 / 2)) / 2 := et
    have hs0 : 0 < s := hs.1.lt_of_ne' fun e => by
      rw [e, hp0 0 ha] at es
      linarith
    have ht1 : t < 1 := ht.2.lt_of_ne fun e => by
      rw [e, hp0 1 h1] at et
      linarith
    have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, by linarith [hs.2]⟩
    have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht1⟩
    obtain rfl := hinjp s hsI t htI (hall s (Ioo_subset_Icc_self hsI))
      (hall t (Ioo_subset_Icc_self htI)) (es.trans et.symm)
    obtain rfl : s = 1 / 2 := le_antisymm hs.2 ht.1
    linarith
  -- up to there its place grows
  have hτI : τ ∈ Ioc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.le⟩
  have hall := key τ hτI fun t ht e => ht.2.ne
    (hγi ⟨ht.1, ht.2.trans hτ.2⟩ hτ (e.trans hτz.symm))
  have hpτ : pos (x τ) = 1 := by
    have h1 := hall τ ⟨hτ.1.le, le_rfl⟩
    have : x τ = z := hinj (hseg (hx τ h1).1) hzQ ((hx τ h1).2.trans hτz)
    rw [this]
    simpa using hp 1
  have hmono : StrictMonoOn (fun t => pos (x t)) (Icc 0 τ) := by
    refine (hxc τ hτI hall).strictMonoOn_of_injOn_Icc hτ.1.le (by
      show pos (x 0) ≤ pos (x τ)
      rw [hp0 0 ha, hpτ]
      exact zero_le_one) fun s hs t ht e => ?_
    have e : pos (x s) = pos (x t) := e
    rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
    · rfl
    · have := hpos t ⟨ht0, ht.2.trans_lt hτ.2⟩ (hall t ht)
      rw [← e, hp0 0 ha] at this
      exact absurd this (lt_irrefl _)
    · have := hpos s ⟨hs0, hs.2.trans_lt hτ.2⟩ (hall s hs)
      rw [e, hp0 0 ha] at this
      exact absurd this (lt_irrefl _)
    · exact hinjp s ⟨hs0, hs.2.trans_lt hτ.2⟩ t ⟨ht0, ht.2.trans_lt hτ.2⟩ (hall s hs) (hall t ht) e
  have hT : MapsTo (fun t : ℝ => τ * t) (Icc 0 1) (Icc 0 τ) := fun t ht =>
    ⟨mul_nonneg hτ.1.le ht.1, mul_le_of_le_one_right hτ.1.le ht.2⟩
  obtain ⟨ψ, ψm, ψc, ψ0, ψ1, ψI, hψ⟩ := exists_inverse_time (φ := fun t => pos (x (τ * t)))
    (fun s hs t ht hst => hmono (hT hs) (hT ht) (mul_lt_mul_of_pos_left hst hτ.1))
    ((hxc τ hτI hall).comp (by fun_prop) hT) (by simpa using hp0 0 ha) (by simpa using hpτ)
  refine ⟨fun t => τ * ψ t, by simp [ψ0], fun s hs t ht hst =>
    mul_lt_mul_of_pos_left (ψm hs ht hst) hτ.1, by fun_prop, fun t ht =>
      ⟨(hT (ψI ht)).1, (hT (ψI ht)).2.trans hτ.2.le⟩, fun t ht => ?_⟩
  have h1 := hall _ (hT (ψI ht))
  have h2 : pos (x (τ * ψ t)) = t := hψ t ht
  rw [← (hx _ h1).2, (hpx _ h1).2, h2]
  congr 1
  rw [Complex.real_smul]
  push_cast
  ring

/-- **A vertex whose half-edges start along the segments** on which the graph lies is a star with
these legs. -/
theorem isStar_of_starts (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hm : m ∈ interior Q) (hq : ∀ z ∈ q, z ∈ frontier Q) {v : Fin G.numVertices}
    (hv : G.vertex v = h m) (hone : ∀ w, G.vertex w ∈ h '' Q → w = v)
    (hsup : ∀ x ∈ Q, h x ∈ G.support → ∃ z ∈ q, x ∈ segment ℝ m z)
    (hlen : q.length = (G.halfEdges v).length)
    (hstart : ∀ (i : ℕ) a z, (G.halfEdges v)[i]? = some a → q[i]? = some z →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), G.germ a t ∈ h '' segment ℝ m z) :
    G.IsStar h Q v m q := by
  refine ⟨hm, hq, hlen, hv, fun i a z ha hz => ?_, hone, fun e t ht => ?_⟩
  · refine exists_straight G hd hQ hm hq ?_ (fun w hw => hone w hw ▸ hv) hsup
      (List.mem_of_getElem? hz) (hstart i a z ha hz)
    obtain ⟨e, b⟩ := a
    have := (G.mem_halfEdges v _).1 (List.mem_of_getElem? ha)
    cases b
    · rw [← hv, ← (show G.target e = v from this), ← G.edge_one]
      simp [GraphData.germ]
    · rw [← hv, ← (show G.source e = v from this), ← G.edge_zero]
      simp [GraphData.germ]
  · rintro ⟨x, hx, e'⟩
    obtain ⟨z, hz, hxz⟩ := hsup x hx (e' ▸ edge_mem_support _ e ht)
    exact ⟨z, hz, x, hxz, e'⟩

end RefinedNotions.StringNet
