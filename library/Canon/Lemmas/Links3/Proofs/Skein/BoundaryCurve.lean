/-
The boundary curves of a triangulated marked surface are the arcs homotopic to boundary edges.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Regular.Curves
import Canon.Lemmas.Manifold.InwardPush
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLink
import Canon.Skein.Muller.LocalizedSkein

/-!
# Boundary curves and boundary edges

A curve of a marked surface is an official boundary curve when it is not contractible and can be
pushed into the boundary over no marked point.  On a triangulated surface with its marked points on
the boundary these are the arcs that are homotopic, with fixed ends and the interior away from the
marked points, to a boundary edge in one of its two directions.

## Main results

* `Published3.Links.BoundaryCurve.exists_isArcHomotopic_edge`
* `Published3.Links.BoundaryCurve.isBoundaryCurve_of_isArcHomotopic`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Published3.Links.BoundaryCurve

open Canon.MarkedSurface Skein.MullerSkein

variable {M : Canon.MarkedSurface}

/-- A path of inner parameters whose points on the arc go to a marked point goes itself to an end
of the parameter interval. -/
lemma exists_tendsto_parameter (e : Canon.IdealArc M) {φ : ℝ → ℝ} {p : M.carrier}
    (hp : p ∈ M.marked) (hφ : ContinuousOn φ (Ioo 0 1)) (hm : MapsTo φ (Ioo 0 1) (Ioo 0 1))
    (hlim : Tendsto (fun t => e (φ t)) (𝓝[>] 0) (𝓝 p)) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ Tendsto φ (𝓝[>] 0) (𝓝 c) := by
  have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t ∈ Ioo (0 : ℝ) 1 :=
    mem_of_superset (Ioo_mem_nhdsGT one_pos) hm
  have hK : ∀ a b : ℝ, 0 < a → b < 1 → ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t ∉ Icc a b := by
    intro a b ha hb
    have hab : Icc a b ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo ha hb
    have hcl : IsClosed (e.toFun '' Icc a b) := (isCompact_Icc.image_of_continuousOn
      (e.continuousOn.mono (hab.trans Ioo_subset_Icc_self))).isClosed
    have hpn : p ∉ e.toFun '' Icc a b := by
      rintro ⟨u, hu, rfl⟩
      exact e.notMem_marked u (hab hu) hp
    filter_upwards [hlim.eventually (hcl.isOpen_compl.mem_nhds hpn)] with t ht h
    exact ht (mem_image_of_mem _ h)
  obtain ⟨τ, hτ, hgap⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (inter_mem (hK (1 / 4) (3 / 4) (by norm_num) (by norm_num)) (Ioo_mem_nhdsGT one_pos))
  have hconn : (φ '' Ioo 0 τ).OrdConnected :=
    (isPreconnected_Ioo.image φ (hφ.mono fun t ht => (hgap ht).2)).ordConnected
  have hnear : Ioo (0 : ℝ) τ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hτ
  by_cases h : ∃ t ∈ Ioo (0 : ℝ) τ, φ t < 1 / 4
  · obtain ⟨t₀, ht₀, hlt⟩ := h
    have hsmall : ∀ t ∈ Ioo (0 : ℝ) τ, φ t < 1 / 4 := by
      intro t ht
      by_contra hge
      have h3 : 3 / 4 < φ t := not_le.1 fun h => (hgap ht).1 ⟨not_lt.1 hge, h⟩
      obtain ⟨u, hu, hu'⟩ := hconn.out (mem_image_of_mem φ ht₀) (mem_image_of_mem φ ht)
        (show (1 / 2 : ℝ) ∈ Icc (φ t₀) (φ t) from ⟨by linarith, by linarith⟩)
      exact (hgap hu).1 ⟨by linarith, by linarith⟩
    refine ⟨0, .inl rfl, tendsto_order.2 ⟨fun a ha => hin.mono fun t ht => ha.trans ht.1,
      fun a ha => ?_⟩⟩
    filter_upwards [hK a (3 / 4) ha (by norm_num), hnear] with t ht ht'
    exact not_le.1 fun h => ht ⟨h, by linarith [hsmall t ht']⟩
  · push Not at h
    refine ⟨1, .inr rfl, tendsto_order.2 ⟨fun a ha => ?_,
      fun a ha => hin.mono fun t ht => ht.2.trans ha⟩⟩
    filter_upwards [hK (1 / 4) a (by norm_num) ha, hnear] with t ht ht'
    exact not_le.1 fun h' => ht ⟨h t ht', h'⟩

/-- A path with marked ends whose inner points lie in an open arc has a continuous parameter, which
starts and ends at an end of the parameter interval. -/
lemma exists_parameter_Icc (e : Canon.IdealArc M) {δ : ℝ → M.carrier}
    (hδ : ContinuousOn δ (Icc 0 1)) (h0 : δ 0 ∈ M.marked) (h1 : δ 1 ∈ M.marked)
    (hI : MapsTo δ (Ioo 0 1) e.inner) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Ioo 0 1) (Ioo 0 1) ∧
      (φ 0 = 0 ∨ φ 0 = 1) ∧ (φ 1 = 0 ∨ φ 1 = 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (φ t) = δ t := by
  obtain ⟨φ, hφ, hm, he⟩ := e.exists_parameter (hδ.mono Ioo_subset_Icc_self) hI
  have hrev : MapsTo (fun t : ℝ => 1 - t) (Ioo 0 1) (Ioo 0 1) := fun t ht =>
    ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
  obtain ⟨c, hc, hc0⟩ := exists_tendsto_parameter e h0 hφ hm <| by
    refine (((hδ 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).tendsto.mono_left
      (nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one' ℝ)).ge).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using (he t ht).symm
  have hflip : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => sub_lt_self 1 ht⟩
  have hflip' : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto' 1 0
      (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t (ht : t < 1) => sub_pos.2 ht⟩
  obtain ⟨d, hd, hd1⟩ := exists_tendsto_parameter e h1
      (hφ.comp (by fun_prop : ContinuousOn (fun t : ℝ => 1 - t) (Ioo 0 1)) hrev)
      (hm.comp hrev) <| by
    refine ((((hδ 1 (right_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).tendsto.mono_left
      (nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one' ℝ)).ge).comp hflip).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using (he _ (hrev ht)).symm
  have hd' : Tendsto φ (𝓝[<] 1) (𝓝 d) :=
    (hd1.comp hflip').congr fun t => by simp
  have hc' : ContinuousOn (extendFrom (Ioo 0 1) φ) (Icc 0 1) :=
    continuousOn_Icc_extendFrom_Ioo hφ hc0 hd'
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, extendFrom (Ioo 0 1) φ t = φ t := extendFrom_extends hφ
  have e0 : extendFrom (Ioo 0 1) φ 0 = c := eq_lim_at_left_extendFrom_Ioo zero_lt_one hc0
  have e1 : extendFrom (Ioo 0 1) φ 1 = d := eq_lim_at_right_extendFrom_Ioo zero_lt_one hd'
  have hmI : MapsTo (extendFrom (Ioo 0 1) φ) (Icc 0 1) (Icc 0 1) := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · rw [e0]; rcases hc with rfl | rfl <;> simp
    · rw [e1]; rcases hd with rfl | rfl <;> simp
    · exact hin t ht' ▸ Ioo_subset_Icc_self (hm ht')
  exact ⟨_, hc', fun t ht => hin t ht ▸ hm ht, e0 ▸ hc, e1 ▸ hd,
    EqOn.of_subset_closure (fun t ht => (congrArg e.toFun (hin t ht)).trans (he t ht))
      (e.continuousOn.comp hc' hmI) hδ Ioo_subset_Icc_self (closure_Ioo zero_ne_one).symm.subset⟩

/-- Two parameters with the same ends give homotopic arcs along one path. -/
lemma isArcHomotopic_comp {e : ℝ → M.carrier} (he : ContinuousOn e (Icc 0 1))
    (hn : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∉ M.marked) {φ m : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (hφI : MapsTo φ (Ioo 0 1) (Ioo 0 1)) (hm : ContinuousOn m (Icc 0 1))
    (hmI : MapsTo m (Ioo 0 1) (Ioo 0 1)) (h0 : φ 0 = m 0) (h1 : φ 1 = m 1) :
    IsArcHomotopic (fun t => e (φ t)) fun t => e (m t) := by
  have hcl : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → MapsTo f (Ioo 0 1) (Ioo 0 1) →
      MapsTo f (Icc 0 1) (Icc 0 1) := fun hf hfI => by
    simpa only [closure_Ioo zero_ne_one] using
      hfI.closure_of_continuousOn (by simpa only [closure_Ioo zero_ne_one] using hf)
  have hfix : ∀ s t : ℝ, φ t = m t → (1 - s) * φ t + s * m t = φ t := fun s t h => by
    rw [← h]; ring
  refine ⟨fun q => e ((1 - q.1) * φ q.2 + q.1 * m q.2), he.comp ?_ fun q hq =>
    (convex_Icc (0 : ℝ) 1) (hcl hφ hφI hq.2) (hcl hm hmI hq.2) (sub_nonneg.2 hq.1.2) hq.1.1
      (sub_add_cancel 1 q.1), fun t _ => by simp, fun t _ => by simp,
    fun s _ => ⟨congrArg e (hfix s 0 h0), congrArg e (hfix s 1 h1)⟩, fun s hs t ht =>
      hn _ ((convex_Ioo (0 : ℝ) 1) (hφI ht) (hmI ht) (sub_nonneg.2 hs.2) hs.1
        (sub_add_cancel 1 s))⟩
  have hs : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) →
      ContinuousOn (fun q : ℝ × ℝ => f q.2) (Icc 0 1 ×ˢ Icc 0 1) := fun hf =>
    hf.comp continuous_snd.continuousOn fun q hq => hq.2
  exact (ContinuousOn.mul (by fun_prop) (hs hφ)).add (continuous_fst.continuousOn.mul (hs hm))

/-- A curve is contractible when a homotopy of curves takes it to a curve along an arc whose
parameter starts and ends at one point. -/
lemma exists_isHomotopy_const (e : Canon.IdealArc M) {γ : ℝ → M.carrier} {G : ℝ × ℝ → M.carrier}
    (hG : IsBoundaryCurve.IsHomotopy (M.marked : Set M.carrier) γ G) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 1)) (hm : MapsTo φ (Icc 0 1) (Icc 0 1)) (h01 : φ 0 = φ 1)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, e (φ t) = G (1, t)) :
    ∃ L, IsBoundaryCurve.IsHomotopy (M.marked : Set M.carrier) γ L ∧
      ∀ t ∈ Icc (0 : ℝ) 1, L (1, t) = L (1, 0) := by
  obtain ⟨hGc, hG0, hGe⟩ := hG
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hl : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → s ≤ 1 / 2 → 2 * s ∈ Icc (0 : ℝ) 1 := fun hs hs' =>
    ⟨by linarith [hs.1], by linarith⟩
  set L : ℝ × ℝ → M.carrier := fun q =>
    if q.1 ≤ 1 / 2 then G (2 * q.1, q.2) else e ((2 - 2 * q.1) * φ q.2 + (2 * q.1 - 1) * φ 0)
    with hL
  have hconv : ∀ {s t : ℝ}, s ∈ Icc (1 / 2 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      (2 - 2 * s) * φ t + (2 * s - 1) * φ 0 ∈ Icc (0 : ℝ) 1 := fun {s t} hs ht =>
    (convex_Icc (0 : ℝ) 1) (hm ht) (hm i0) (show 0 ≤ 2 - 2 * s by linarith [hs.2])
      (show 0 ≤ 2 * s - 1 by linarith [hs.1]) (by ring)
  refine ⟨L, ⟨?_, fun t ht => ?_, fun s hs => ?_⟩, fun t _ => ?_⟩
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro ⟨s, t⟩ ⟨⟨-, ht⟩, hfr⟩
      obtain rfl : s = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hfr
      norm_num
      exact (he t ht).symm
    · rw [IsClosed.closure_eq (isClosed_le continuous_fst continuous_const)]
      exact hGc.comp (by fun_prop) fun q hq => ⟨hl hq.1.1 hq.2, hq.1.2⟩
    · have hsub : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩ closure {q : ℝ × ℝ | ¬q.1 ≤ 1 / 2},
          q.1 ∈ Icc (1 / 2 : ℝ) 1 := fun q hq =>
        ⟨closure_lt_subset_le continuous_const continuous_fst
          (by simpa only [not_le] using hq.2), hq.1.1.2⟩
      refine e.continuousOn.comp ?_ fun q hq => hconv (hsub q hq) hq.1.2
      exact (ContinuousOn.mul (by fun_prop)
        (hφ.comp continuous_snd.continuousOn fun q hq => hq.1.2)).add (by fun_prop)
  · simpa [hL] using hG0 t ht
  · simp only [hL]
    split_ifs with h
    · exact hGe _ (hl hs h)
    · have hend : ∀ t, φ t = φ 0 → (2 - 2 * s) * φ t + (2 * s - 1) * φ 0 = φ 0 := fun t ht => by
        rw [ht]; ring
      rw [hend 0 rfl, hend 1 h01.symm, he 0 i0]
      refine ⟨fun _ => rfl, (hGe 1 i1).2.1, fun h1 => ?_⟩
      rw [← he 0 i0, h01, he 1 i1]
      exact (hGe 1 i1).2.2 h1
  · simp only [hL, if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num)]
    norm_num

/-- **Boundary curves are boundary edges.**  A simple curve of a triangulated surface that is an
official boundary curve is an arc, and it is homotopic to a boundary edge. -/
theorem exists_isArcHomotopic_edge (T : Canon.IdealTriangulation M) (hM : M.BoundaryMarked)
    {a : Bool} {γ : ℝ → M.carrier} (ha : IsSimpleCurve M a γ)
    (hB : IsBoundaryCurve (𝓡∂ 2) (M.marked : Set M.carrier) γ) :
    a = true ∧ ∃ i, (T.edge i).IsBoundary ∧
      ∃ b : Bool, IsArcHomotopic γ fun t => T.edge i (bif b then 1 - t else t) := by
  obtain ⟨⟨G, hG, hGP, hGb⟩, hnull⟩ := hB
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hδ : ContinuousOn (fun t => G (1, t)) (Icc 0 1) :=
    hG.1.comp (by fun_prop) fun t ht => ⟨i1, ht⟩
  cases a
  · -- a loop ends in one open edge, where it contracts
    have hn : ∀ t ∈ Icc (0 : ℝ) 1, G (1, t) ∉ M.marked := fun t ht h =>
      ha.notMem_marked hM trivial (hGP 1 i1 t ht h)
    obtain ⟨i, hi, -⟩ := T.exists_inner_subset_of_isPreconnected
      (C := (fun t => G (1, t)) '' Icc 0 1) ⟨_, mem_image_of_mem _ i0⟩
      (isPreconnected_Icc.image _ hδ) (image_subset_iff.2 hGb) (forall_mem_image.2 hn)
    obtain ⟨φ, hφ, hm, he⟩ := (T.edge i).exists_parameter hδ (mapsTo_iff_image_subset.2 hi)
    have h01 : γ 0 = γ 1 := by simpa using (ha.periodic rfl 0).symm
    exact absurd (exists_isHomotopy_const (T.edge i) hG hφ
      (fun t ht => Ioo_subset_Icc_self (hm ht)) ((T.edge i).injOn (hm i0) (hm i1)
        ((he 0 i0).trans (((hG.2.2 1 i1).1 h01).trans (he 1 i1).symm))) he) hnull
  · have hmk : ∀ b, γ (endParam b) ∈ M.marked := ha.end_mem rfl
    have hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, G (s, t) ∉ M.marked := fun s hs t ht h =>
      ha.notMem_marked hM ht (hGP s hs t (Ioo_subset_Icc_self ht) h)
    have hends : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) = γ 0 ∧ G (s, 1) = γ 1 := fun s hs =>
      ⟨(hG.2.2 s hs).2.1 (hmk false), (hG.2.2 s hs).2.2 (hmk true)⟩
    obtain ⟨i, hi, hib⟩ := T.exists_inner_subset_of_isPreconnected
      (C := (fun t => G (1, t)) '' Ioo 0 1) ((nonempty_Ioo.2 zero_lt_one).image _)
      (isPreconnected_Ioo.image _ (hδ.mono Ioo_subset_Icc_self))
      (image_subset_iff.2 fun t ht => hGb t (Ioo_subset_Icc_self ht))
      (forall_mem_image.2 (hn 1 i1))
    obtain ⟨φ, hφ, hm, h0, h1, he⟩ := exists_parameter_Icc (T.edge i) hδ
      (by simpa [(hends 1 i1).1, endParam] using hmk false)
      (by simpa [(hends 1 i1).2, endParam] using hmk true)
      (mapsTo_iff_image_subset.2 hi)
    have hmI : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      · rcases h0 with h | h <;> simp [h]
      · rcases h1 with h | h <;> simp [h]
      · exact Ioo_subset_Icc_self (hm ht')
    have hne : φ 0 ≠ φ 1 := fun h => hnull (exists_isHomotopy_const (T.edge i) hG hφ hmI h he)
    obtain ⟨b, hb0, hb1⟩ : ∃ b : Bool, φ 0 = (bif b then 1 - 0 else 0) ∧
        φ 1 = bif b then 1 - 1 else 1 := by
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · exact ⟨false, by simp [h0], by simp [h1]⟩
      · exact ⟨true, by simp [h0], by simp [h1]⟩
      · exact absurd (h0.trans h1.symm) hne
    refine ⟨rfl, i, hib, b, IsArcHomotopic.trans (γ' := fun t => G (1, t))
      ⟨G, hG.1, hG.2.1, fun _ _ => rfl, hends, hn⟩ (IsArcHomotopic.congr_left
        (isArcHomotopic_comp (T.edge i).continuousOn (T.edge i).notMem_marked hφ hm ?_ ?_ hb0 hb1)
        fun t ht => (he t ht).symm)⟩
    · cases b <;> simp only [cond_true, cond_false] <;> fun_prop
    · intro t ht
      cases b <;> simp [ht.1, ht.2]

/-- **Boundary edges are boundary curves.**  A path of a triangulated surface that is homotopic to
a boundary edge, with fixed ends and the interior away from the marked points, is an official
boundary curve. -/
theorem isBoundaryCurve_of_isArcHomotopic (T : Canon.IdealTriangulation M) (hM : M.BoundaryMarked)
    {i : Fin T.numEdges} (hi : (T.edge i).IsBoundary) {γ : ℝ → M.carrier} {b : Bool}
    (h : IsArcHomotopic γ fun t => T.edge i (bif b then 1 - t else t)) :
    IsBoundaryCurve (𝓡∂ 2) (M.marked : Set M.carrier) γ := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hmk0, hmk1⟩ : γ 0 ∈ M.marked ∧ γ 1 ∈ M.marked := by
    rw [← h.apply_zero_one.1, ← h.apply_zero_one.2]
    cases b <;> simp [(T.edge i).zero_mem, (T.edge i).one_mem]
  obtain ⟨H, hH, hH0, hH1, hHe, hHm⟩ := id h
  refine ⟨⟨H, ⟨hH, hH0, fun s hs => ⟨fun e => by rw [(hHe s hs).1, (hHe s hs).2, e],
    fun _ => (hHe s hs).1, fun _ => (hHe s hs).2⟩⟩, fun s hs t ht hP => ?_, fun t ht => ?_⟩, ?_⟩
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    exacts [hmk0, hmk1, absurd hP (hHm s hs t ht')]
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact (hHe 1 i1).1 ▸ hM hmk0
    · exact (hHe 1 i1).2 ▸ hM hmk1
    · rw [hH1 t ht]
      exact hi (mem_image_of_mem _ (by cases b <;> simp [ht'.1, ht'.2]))
  · -- a contraction, pushed off the boundary, moves the edge near its marked point
    rintro ⟨G, ⟨hG, hG0, hGe⟩, hconst⟩
    obtain ⟨ψ, hψ, hψ0, -, hψi⟩ :=
      Manifold.exists_inward_push (I := 𝓡∂ 2) (M := M.carrier) isCompact_univ
    have hψc : Continuous fun p : ℝ × M.carrier => ψ p.1 p.2 := hψ.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((hψc.comp (Continuous.prodMk_left (γ 0))).continuousAt.preimage_mem_nhds
        ((T.isOpen_cuspNhd T.depth (γ 0)).mem_nhds (show ψ 0 (γ 0) ∈ _ by
          rw [hψ0]; exact T.mem_cuspNhd T.isSmallDepth_depth.1 hmk0)))
    have hχ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε * (t * (1 - t)) ∧ ε * (t * (1 - t)) < ε := fun t ht =>
      ⟨mul_pos hε (mul_pos ht.1 (sub_pos.2 ht.2)),
        mul_lt_of_lt_one_right hε (by nlinarith [ht.1, ht.2])⟩
    refine T.not_isArcHomotopic_of_mapsTo_cuspNhd (γ := fun t => ψ (ε * (t * (1 - t))) (γ 0))
      (fun t ht => hball ?_) b (IsArcHomotopic.trans (γ' := γ) (IsArcHomotopic.symm
        ⟨fun q => ψ (q.1 * (ε * (q.2 * (1 - q.2)))) (G q), ?_, fun t ht => ?_, fun t ht => ?_,
          fun s hs => ⟨?_, ?_⟩, fun s hs t ht hm => ?_⟩) h)
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hχ t ht).1]
      exact (hχ t ht).2
    · exact hψc.comp_continuousOn (ContinuousOn.prodMk (by fun_prop) hG)
    · simpa [hψ0] using hG0 t ht
    · simp only [one_mul]
      rw [hconst t ht, (hGe 1 i1).2.1 hmk0]
    · simpa [hψ0] using (hGe s hs).2.1 hmk0
    · simpa [hψ0] using (hGe s hs).2.2 hmk1
    · rcases hs.1.eq_or_lt with rfl | hs0
      · refine hHm 0 i0 t ht ?_
        rw [hH0 t (Ioo_subset_Icc_self ht), ← hG0 t (Ioo_subset_Icc_self ht)]
        simpa [hψ0] using hm
      · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hψi _ (mul_pos hs0 (hχ t ht).1) _ (mem_univ _)) (hM hm)

end Published3.Links.BoundaryCurve
