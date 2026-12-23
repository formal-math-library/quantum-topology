import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CrossingChain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.DisjointCurves
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Dual
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides

/-!
# Twists carry any non-separating curve to any other

Two curves which do not separate an open connected set of an oriented surface are joined inside
it by a chain of curves crossing once, by induction on the number of their crossings: two
crossings consecutive on the second curve give, with arcs of both, a curve which does not separate
the set and crosses each of them less. So the curves are twist equivalent, and cut systems of
equally many curves are carried to one another by twists.

## Main results

* `Canon.isCrossingChainIn_of_isPreconnected_diff`
* `Canon.isTwistEquivalentIn_of_isPreconnected_diff`
* `Canon.exists_isTwistGenerated_image_eq`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {U : Set F}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Of the two arcs between two points of a curve, one through a given third point and one not,
one has with a given finite set, which meets the curve only there, an odd number of points in
all. -/
lemma exists_arc_odd {a d : SimpleClosedCurve (𝓡 2) F} {p q w : F} {S : Set F}
    (had : a.range ∩ d.range = {w}) (hp : p ∈ a.range) (hq : q ∈ a.range) (hpq : p ≠ q)
    (hwp : w ≠ p) (hwq : w ≠ q) (hS : (S ∩ d.range).Finite) (hSa : Disjoint S a.range) :
    ∃ x₀ x₁, x₀ < x₁ ∧ x₁ < x₀ + 1 ∧ (a x₀ = p ∧ a x₁ = q ∨ a x₀ = q ∧ a x₁ = p) ∧
      Odd ((a.toFun '' Ioo x₀ x₁ ∪ S) ∩ d.range).ncard := by
  have hw : w ∈ a.range ∩ d.range := had ▸ rfl
  obtain ⟨x₀, x, x₁, h₀, h₁, h, hxw, hends⟩ := a.exists_arc hp hq hw.1 hpq hwp hwq
  have hin : a.toFun '' Ioo x₀ x₁ ∩ d.range = {w} := subset_antisymm
    (fun z hz => had ▸ ⟨image_subset_range _ _ hz.1, hz.2⟩)
    (singleton_subset_iff.2 ⟨⟨x, ⟨h₀, h₁⟩, hxw⟩, hw.2⟩)
  have hout : a.toFun '' Ioo x₁ (x₀ + 1) ∩ d.range = ∅ := eq_empty_iff_forall_notMem.2
    fun z hz => by
      obtain rfl : z = w := (had ▸ ⟨image_subset_range _ _ hz.1, hz.2⟩ : z ∈ ({w} : Set F))
      exact a.notMem_image_arc h₀ h₁ h (hxw.symm ▸ hz.1)
  rcases Nat.even_or_odd (S ∩ d.range).ncard with he | ho
  · refine ⟨x₀, x₁, h₀.trans h₁, h, hends, ?_⟩
    rw [union_inter_distrib_right, hin, singleton_union, ncard_insert_of_notMem
      (fun hm => disjoint_left.1 hSa hm.1 hw.1) hS]
    exact he.add_one
  · refine ⟨x₁, x₀ + 1, h, by linarith, ?_, ?_⟩
    · rw [show a.toFun (x₀ + 1) = a x₀ from a.periodic x₀]
      rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
      · exact .inr ⟨e₁, e₀⟩
      · exact .inl ⟨e₁, e₀⟩
    · rwa [union_inter_distrib_right, hout, empty_union]

/-- Surgery of a curve along an arc of it between two crossings consecutive on a second curve gives
a curve which, away from the two crossings, is the union of the two arcs, and which crosses a
parallel of the second curve fewer times than the first crosses the second. -/
lemma exists_surgery_ncard_lt (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U) (ht : a.IsTransverse b)
    {φ₀ φ₁ x₀ x₁ : ℝ} (hlt : φ₀ < φ₁) (hφlt : φ₁ < φ₀ + 1)
    (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range) (hx : x₀ < x₁) (hx' : x₁ < x₀ + 1)
    (hends : a x₀ = b φ₀ ∧ a x₁ = b φ₁ ∨ a x₀ = b φ₁ ∧ a x₁ = b φ₀) {K : Set F} (hK : IsClosed K)
    (hK₀ : b φ₀ ∉ K) (hK₁ : b φ₁ ∉ K) :
    ∃ γ b' : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U ∧
      γ.range ∩ K = (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ K ∧
      (∀ g : SimpleClosedCurve (𝓡 2) F, g.range ⊆ K → a.IsTransverse g → b.IsTransverse g →
        γ.IsTransverse g) ∧
      b'.range ⊆ U ∧ IsCrossingChainIn U b' b ∧ γ.IsTransverse b' ∧
      (γ.range ∩ b'.range).ncard < (a.range ∩ b.range).ncard := by
  have hfin := finite_inter_range o ht
  obtain ⟨f, hf, hfb, hfU⟩ := exists_annularBand_subset o hU hb
  have hxb : a x₀ ∈ b.range := by
    rcases hends with ⟨e, -⟩ | ⟨e, -⟩ <;> exact ⟨_, e.symm⟩
  obtain ⟨r, hr, -, hrt, hrcard⟩ := hf.exists_parallel_arc o (g := a) (hfb.symm ▸ ht.symm) hx
    hx' (hfb.symm ▸ hxb) one_pos
  set b' := hf.parallel r
  have hbd : Disjoint b.range b'.range := hfb ▸ hf.disjoint_parallel (Ne.symm hr)
  have hnot : ∀ φ, b φ ∉ b'.range := fun φ => disjoint_left.1 hbd ⟨φ, rfl⟩
  have hend : a x₀ ∉ K ∪ b'.range ∧ a x₁ ∉ K ∪ b'.range := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [e₀, e₁] <;>
      simp [hK₀, hK₁, hnot φ₀, hnot φ₁]
  obtain ⟨γ, hγU, hγK, hγt⟩ := exists_surgery_inter o hU ha hb ht hx hx' hlt hφlt hends hfree
    (hK.union b'.isCompact_range.isClosed) hend.1 hend.2
  refine ⟨γ, b', hγU, ?_, fun g hg => hγt g (hg.trans subset_union_left),
    (range_subset_iff.2 fun t => ⟨(t, r), rfl⟩ : b'.range ⊆ range f).trans hfU,
    hfb ▸ IsCrossingChainIn.parallel o hU hf hfU r 0,
    hγt b' subset_union_right hrt.symm (SimpleClosedCurve.isTransverse_of_disjoint hbd), ?_⟩
  · have := congrArg (· ∩ K) hγK
    simpa only [inter_assoc, inter_eq_right.2 (subset_union_left (t := b'.range))] using this
  · have heq : γ.range ∩ b'.range = b'.range ∩ a.toFun '' Ioo x₀ x₁ := by
      have hk := congrArg (· ∩ b'.range) hγK
      simp only [inter_assoc, inter_eq_right.2 (subset_union_right (s := K))] at hk
      rw [hk, union_inter_distrib_right, inter_comm,
        (hbd.mono_left (image_subset_range _ _)).inter_eq, union_empty]
    rw [heq]
    refine lt_of_le_of_lt hrcard ?_
    rw [hfb]
    refine ncard_lt_ncard ⟨fun z hz => ⟨image_subset_range _ _ hz.2, hz.1⟩, fun h => ?_⟩ hfin
    obtain ⟨t, htI, hta⟩ := (h ⟨⟨x₀, rfl⟩, hxb⟩).2
    obtain ⟨m, hm⟩ := a.injective_mod x₀ t hta.symm
    rw [int_eq_zero_of_abs_lt (m := m) (abs_lt.2 ⟨by linarith [htI.1], by linarith [htI.2]⟩),
      Int.cast_zero, add_zero] at hm
    linarith [htI.1]

/-- Non-separating transverse curves of an open connected set are chained inside it. -/
lemma isCrossingChainIn_of_isTransverse (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hc : IsPreconnected U) : ∀ (n : ℕ) (a b : SimpleClosedCurve (𝓡 2) F), a.range ⊆ U →
      b.range ⊆ U → IsPreconnected (U \ a.range) → IsPreconnected (U \ b.range) →
      a.IsTransverse b → (a.range ∩ b.range).ncard = n → IsCrossingChainIn U a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b ha hb hna hnb ht hn
    have hfin := finite_inter_range o ht
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · interval_cases n
      · exact isCrossingChainIn_of_disjoint o hU ha hb
          (disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero hfin).1 hn)) hna hnb
      · exact .of_ncard_eq_one ha hb ht hn
    -- two crossings consecutive along the second curve
    obtain ⟨φ, hφI, hφ⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
      (finite_crossings o ht 0 1)
    obtain ⟨φ₀, φ₁, h₀, h₁, hφlt, hp, hq, hfree⟩ := exists_consecutive o ht (hn ▸ h2)
      (φ := φ) fun h => hφ ⟨Ioo_subset_Icc_self hφI, h⟩
    have hlt : φ₀ < φ₁ := h₀.trans h₁
    have hpq : b φ₀ ≠ b φ₁ := fun h => hlt.ne
      (b.injOn_Ico φ₀ ⟨le_rfl, by linarith⟩ ⟨hlt.le, hφlt⟩ h)
    obtain ⟨e, he, hea, heU⟩ := exists_annularBand_subset o hU ha
    obtain ⟨s, hs, -, hst, hscard⟩ := he.exists_parallel_arc o (g := b) (hea.symm ▸ ht) hlt hφlt
      (hea.symm ▸ hp) one_pos
    set a' := he.parallel s
    have haa' : IsCrossingChainIn U a a' := hea ▸ IsCrossingChainIn.parallel o hU he heU 0 s
    have hda : Disjoint a.range a'.range := hea ▸ he.disjoint_parallel (Ne.symm hs)
    have ha' : a'.range ⊆ U :=
      (range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ : a'.range ⊆ range e).trans heU
    have hle : (a'.range ∩ b.toFun '' Ioo φ₀ φ₁).ncard ≤ 1 := by
      refine hscard.trans ((ncard_le_ncard ?_ (finite_singleton (b φ₁))).trans
        (ncard_singleton _).le)
      rintro - ⟨hza, t, htI, rfl⟩
      rcases htI.2.lt_or_eq with h | rfl
      · exact absurd (hea ▸ hza) (hfree t ⟨htI.1, h⟩)
      · rfl
    have hp' : b φ₀ ∉ a'.range := fun h => disjoint_left.1 hda hp h
    have hq' : b φ₁ ∉ a'.range := fun h => disjoint_left.1 hda hq h
    have harc : ∀ x₀ x₁, (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ a'.range =
        a'.range ∩ b.toFun '' Ioo φ₀ φ₁ := fun x₀ x₁ => by
      rw [union_inter_distrib_right, (hda.mono_left (image_subset_range _ _)).inter_eq, empty_union,
        inter_comm]
    -- conclude from a curve equivalent to the parallel of the first which separates nothing
    have hfinish : ∀ γ b' : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U → b'.range ⊆ U →
        IsCrossingChainIn U b' b → γ.IsTransverse b' →
        (γ.range ∩ b'.range).ncard < (a.range ∩ b.range).ncard →
        IsPreconnected (U \ γ.range) → IsCrossingChainIn U a' γ → IsCrossingChainIn U a b :=
      fun γ b' hγ hb' hbb hγb hlt' hnγ haγ => haa'.trans (haγ.trans ((ih _ (hn ▸ hlt') γ b' hγ
        hb' hnγ (hbb.symm.isPreconnected_diff o hU hnb) hγb rfl).trans hbb))
    rcases Nat.eq_zero_or_pos (a'.range ∩ b.toFun '' Ioo φ₀ φ₁).ncard with h0 | hpos
    · -- no crossing: choose the arc by parity with a dual curve
      obtain ⟨d₀, hd₀, htd, hd1⟩ := exists_dual o hU ha hna
      obtain ⟨g, hg, hgd, hgU⟩ := exists_annularBand_subset o hU hd₀
      obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
        (hg.eventually_ncard_eq o (g := a) (hgd.symm ▸ htd.symm))
      obtain ⟨r, hrI, hrS, hrb⟩ := hg.exists_isTransverse_parallel (fun _ : Unit => b) hδ
        (toFinite ({bandHeight g (b φ₀), bandHeight g (b φ₁)} : Set ℝ))
      obtain ⟨hra, hcard⟩ := hev (show dist r 0 < δ by
        rw [Real.dist_eq, sub_zero, abs_of_pos hrI.1]; exact hrI.2)
      set d := hg.parallel r
      rw [hgd, inter_comm d.range, inter_comm d₀.range, hd1] at hcard
      obtain ⟨w, hw⟩ := ncard_eq_one.1 hcard
      have hdn : b φ₀ ∉ d.range ∧ b φ₁ ∉ d.range := by
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hrS
        exact ⟨fun h => hrS.1 (hg.mem_range_parallel_iff.1 h).2.symm,
          fun h => hrS.2 (hg.mem_range_parallel_iff.1 h).2.symm⟩
      have hwd : w ∈ d.range := (hw ▸ mem_singleton w : w ∈ a.range ∩ d.range).2
      obtain ⟨x₀, x₁, hx, hx', hends, hodd⟩ := exists_arc_odd hw hp hq hpq
        (fun h => hdn.1 (h ▸ hwd)) (fun h => hdn.2 (h ▸ hwd))
        (S := b.toFun '' Ioo φ₀ φ₁)
        ((finite_inter_range o (hrb ()).symm).subset
          (inter_subset_inter_left _ (image_subset_range _ _)))
        (disjoint_left.2 fun z ⟨t, htI, hz⟩ hza => hfree t htI (hz ▸ hza))
      have hdc : IsClosed d.range := d.isCompact_range.isClosed
      obtain ⟨γ, b', hγU, hγK, hγt, hb', hbb, hγb, hlt'⟩ := exists_surgery_ncard_lt o hU ha hb
        ht hlt hφlt hfree hx hx' hends (K := a'.range ∪ d.range)
        (a'.isCompact_range.isClosed.union hdc) (by simp [hp', hdn.1]) (by simp [hq', hdn.2])
      have hres : ∀ S ⊆ a'.range ∪ d.range, γ.range ∩ S =
          (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ S := fun S hS => by
        have hk := congrArg (· ∩ S) hγK
        simpa only [inter_assoc, inter_eq_right.2 hS] using hk
      have hnγ : IsPreconnected (U \ γ.range) :=
        isPreconnected_diff_of_odd o hU hc hγU
          ((range_subset_iff.2 fun t => ⟨(t, r), rfl⟩ : d.range ⊆ range g).trans hgU)
          (hγt d subset_union_right hra.symm (hrb ()).symm) (by rwa [hres _ subset_union_right])
      refine hfinish γ b' hγU hb' hbb hγb hlt' hnγ (isCrossingChainIn_of_disjoint o hU ha' hγU
        ?_ (haa'.isPreconnected_diff o hU hna) hnγ)
      rw [disjoint_iff_inter_eq_empty, inter_comm, hres _ subset_union_left, harc,
        ← ncard_eq_zero ((finite_inter_range o hst).subset
          (inter_subset_inter_right _ (image_subset_range _ _))), h0]
    · -- one crossing: the surgery meets the parallel once
      obtain ⟨u, hu⟩ := hp
      obtain ⟨v, hv, hqv⟩ : ∃ v ∈ Ioc u (u + 1), a v = b φ₁ := by
        obtain ⟨v', hv'⟩ := hq
        obtain ⟨v, hv, e⟩ := a.periodic.exists_mem_Ioc one_pos v' u
        exact ⟨v, hv, e.symm.trans hv'⟩
      have hvu : v < u + 1 := hv.2.lt_of_ne fun h => hpq (by
        rw [← hu, ← hqv, h]
        exact (a.periodic u).symm)
      obtain ⟨γ, b', hγU, hγK, hγt, hb', hbb, hγb, hlt'⟩ := exists_surgery_ncard_lt o hU ha hb
        ht hlt hφlt hfree hv.1 hvu (.inl ⟨hu, hqv⟩) a'.isCompact_range.isClosed hp' hq'
      have htγ : γ.IsTransverse a' :=
        hγt a' subset_rfl (SimpleClosedCurve.isTransverse_of_disjoint hda) hst.symm
      have hone : (γ.range ∩ a'.range).ncard = 1 := by
        rw [hγK, harc]
        omega
      refine hfinish γ b' hγU hb' hbb hγb hlt'
        (isPreconnected_diff_of_odd o hU hc hγU ha' htγ (by simp [hone]))
        (.of_ncard_eq_one ha' hγU htγ.symm (by rw [inter_comm, hone]))

/-- Two curves which do not separate an open connected set are chained inside it. -/
theorem isCrossingChainIn_of_isPreconnected_diff (o : ManifoldOrientation (𝓡 2) F)
    (hU : IsOpen U) (hc : IsPreconnected U) {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U)
    (hb : b.range ⊆ U) (hna : IsPreconnected (U \ a.range))
    (hnb : IsPreconnected (U \ b.range)) : IsCrossingChainIn U a b := by
  obtain ⟨e, he, rfl, heU⟩ := exists_annularBand_subset o hU ha
  obtain ⟨s, -, -, hs⟩ := he.exists_isTransverse_parallel (fun _ : Unit => b) one_pos finite_empty
  have heq := IsCrossingChainIn.parallel o hU he heU 0 s
  exact heq.trans (isCrossingChainIn_of_isTransverse o hU hc _ _ b
    ((range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ : (he.parallel s).range ⊆ range e).trans heU) hb
    (heq.isPreconnected_diff o hU hna) hnb (hs ()) rfl)

/-- Two curves which do not separate an open connected set are twist equivalent inside it. -/
theorem isTwistEquivalentIn_of_isPreconnected_diff (o : ManifoldOrientation (𝓡 2) F)
    (hU : IsOpen U) (hc : IsPreconnected U) {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U)
    (hb : b.range ⊆ U) (hna : IsPreconnected (U \ a.range))
    (hnb : IsPreconnected (U \ b.range)) : IsTwistEquivalentIn U a b :=
  (isCrossingChainIn_of_isPreconnected_diff o hU hc ha hb hna hnb).isTwistEquivalentIn o hU

/-- Cut systems of equally many curves of a connected oriented surface are carried to one another
by maps generated by twists. -/
theorem exists_isTwistGenerated_image_eq (o : ManifoldOrientation (𝓡 2) F) {n : ℕ}
    {x y : Fin n → SimpleClosedCurve (𝓡 2) F} (hx : IsCutSystem x) (hy : IsCutSystem y) :
    ∃ T : F → F, IsTwistGenerated (𝓡 2) T ∧ ∀ i, T '' (y i).range = (x i).range :=
  exists_isTwistGenerated_image_eq_of_step
    (fun _ _ _ hU hc hγ hδ hnγ hnδ =>
      isTwistEquivalentIn_of_isPreconnected_diff o hU hc hγ hδ hnγ hnδ) hx hy

end Canon
