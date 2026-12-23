import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiscRegion
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerChart
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerFrame

/-!
# Crossing every circle by fingers

On a connected surface some circle which is not crossed borders on a region which also borders on
a circle of the other family. A finger between them crosses it and keeps all crossed circles
crossed.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.uncrossed`: the circles without crossing.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_fingerChart_crossing`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem

variable {S : Type*} [TopologicalSpace S] {m k : ℕ}

/-- The circles of either family without a crossing. -/
def uncrossed (H : CurveSystem S m k) : Set (Bool × Fin m) :=
  {p | Disjoint (H.circle p.1 p.2) H.crossings}

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}

namespace CurveFrame

open Nice

variable (F : H.CurveFrame o)

theorem mem_uncrossed_iff {a : Bool} {i : Fin m} :
    (a, i) ∈ H.uncrossed ↔ ¬(F.times a i).Nonempty := by
  show Disjoint (H.circle a i) H.crossings ↔ _
  rw [← F.range_core a i, Set.disjoint_left]
  refine ⟨fun h ⟨t, ht⟩ => h ⟨t, rfl⟩ ht, ?_⟩
  rintro h _ ⟨t, rfl⟩ hc
  exact h ⟨t, hc⟩

variable [T2Space S]

/-- A region whose closure meets a family has a side of a circle of it off the crossings. -/
theorem exists_sideMem_of_closure {R : H.Region} {a : Bool} {y : S}
    (hy : y ∈ closure (H.regionSet R)) (hya : y ∈ H.circleUnion a) :
    ∃ i u v, u ∉ F.times a i ∧ F.SideMem a i u v R := by
  obtain ⟨i, u, rfl⟩ := F.exists_core_eq hya
  by_cases hu : u ∈ F.times a i
  swap
  · obtain ⟨v, hv⟩ := F.exists_sideMem_of_mem_closure hu hy
    exact ⟨i, u, v, hu, hv⟩
  have hyc : F.core a i u ∉ H.complement :=
    notMem_complement_of_crossing ⟨_, hu⟩
  obtain ⟨M, hM, hyM, -, hbox⟩ := F.exists_germ_nhd hyc isOpen_univ (mem_univ _)
  obtain ⟨z, hzM, hzR⟩ := mem_closure_iff.1 hy M hM hyM
  obtain ⟨f, L, hg, T, hTsub, hT, hzT, hfT⟩ :=
    hbox z ⟨hzM, regionSet_subset_complement R hzR⟩
  cases hg with
  | side b j s v hs hsy => exact absurd (show F.core b j s ∈ H.crossings from hsy ▸ hu) hs
  | corner d hd =>
    obtain ⟨w, hw, hw'⟩ := (hfT.and (F.eventually_corner_mem d)).exists
    have hR : dartRegion F.isTransverse d = R := eq_of_mem_regionSet hw'
      (subset_regionSet_of_isPreconnected hT (hTsub.trans inter_subset_right) hzT hzR hw)
    obtain ⟨i', t, σ, v, hA⟩ := F.exists_dartAt a d
    obtain ⟨x, ⟨hx, hnt⟩, hpos⟩ := (((tendsto_sgn_mul σ).eventually
      (hA.eventually_sideMem.and (F.eventually_notMem_times a i' t))).and
        (eventually_sgn_mul_pos σ)).exists
    exact ⟨i', t + sgn σ * x, v, hnt, hR ▸ hx hpos⟩

/-- If a circle is not crossed, one such circle borders on a region bordering also on a circle of
the other family. -/
theorem exists_uncrossed_sideMem [PreconnectedSpace S] [Finite H.Region] {a : Bool} {j : Fin m}
    (hj : ¬(F.times a j).Nonempty) :
    ∃ j' u v R, ¬(F.times a j').Nonempty ∧ F.SideMem a j' u v R ∧
      ∃ i u' v', u' ∉ F.times (!a) i ∧ F.SideMem (!a) i u' v' R := by
  by_contra hcon
  set X : Set H.Region := {R | ∃ i u v, ¬(F.times a i).Nonempty ∧ F.SideMem a i u v R}
  have hX : ∀ R ∈ X, Disjoint (closure (H.regionSet R)) (H.circleUnion !a) := fun R hR => by
    obtain ⟨i, u, v, hi, hv⟩ := hR
    refine Set.disjoint_left.2 fun y hy hyb => ?_
    obtain ⟨i', u', v', hu', hv'⟩ := F.exists_sideMem_of_closure hy hyb
    exact hcon ⟨i, u, v, R, hi, hv, i', u', v', hu', hv'⟩
  set W : Set S := (⋃ i ∈ {i | ¬(F.times a i).Nonempty}, H.circle a i) ∪
    ⋃ R ∈ X, H.regionSet R
  -- the closure of such a region meets only circles which are not crossed
  have hcl : ∀ R ∈ X, closure (H.regionSet R) ⊆ W := by
    intro R hR y hy
    by_cases hyc : y ∈ H.complement
    · exact Or.inr (mem_iUnion₂.2 ⟨R, hR, F.mem_regionSet_of_mem_closure hyc hy⟩)
    have hyb : y ∉ H.circleUnion !a := Set.disjoint_left.1 (hX R hR) hy
    have hya : y ∈ H.circleUnion a := by
      obtain ⟨b, hb⟩ := exists_circleUnion_of_notMem_complement hyc
      cases a <;> cases b <;> first | exact hb | exact absurd hb hyb
    obtain ⟨i, u, rfl⟩ := F.exists_core_eq hya
    refine Or.inl (mem_iUnion₂.2 ⟨i, fun hne => ?_, F.core_mem_circle a i u⟩)
    have hu : u ∉ F.times a i := fun h => hyb ((mem_crossings_iff a).1 h).2
    obtain ⟨v, hv⟩ := F.exists_sideMem_of_mem_closure hu hy
    obtain ⟨t, ht, hlt, hfree⟩ := F.exists_next hne u true
    simp only [sgn_true, one_mul, sub_pos] at hlt hfree
    have hgap : ∀ x ∈ Ioo u t, F.core a i x ∈ closure (H.regionSet R) := fun x hx => by
      have hside : F.SideMem a i x v R := F.sideMem_congr (fun w hw => by
        rw [uIcc_of_le hx.1.le] at hw
        rcases eq_or_lt_of_le hw.1 with h | h
        · exact h ▸ hu
        · exact hfree w h (lt_of_le_of_lt hw.2 hx.2)) hv
      refine mem_closure_of_tendsto ?_ hside
      exact tendsto_nhdsWithin_of_tendsto_nhds (((F.continuous_band a i).comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
    have htR : F.core a i t ∈ closure (H.regionSet R) := by
      have hsub : (fun x => F.core a i x) '' Ioo u t ⊆ closure (H.regionSet R) := by
        rintro _ ⟨x, hx, rfl⟩
        exact hgap x hx
      refine closure_closure.subset (closure_mono hsub ?_)
      exact (((F.continuous_band a i).comp (Continuous.prodMk_left 0)).continuousAt
        |>.continuousWithinAt).mem_closure_image (closure_Ioo hlt.ne ▸ right_mem_Icc.2 hlt.le)
    exact Set.disjoint_left.1 (hX R hR) htR ((mem_crossings_iff a).1 ht).2
  have hclosed : IsClosed W := by
    have h : W = (⋃ i ∈ {i | ¬(F.times a i).Nonempty}, H.circle a i) ∪
        ⋃ R ∈ X, closure (H.regionSet R) := by
      refine Subset.antisymm (union_subset_union_right _ (iUnion₂_mono fun R _ => subset_closure))
        (union_subset subset_union_left (iUnion₂_subset hcl))
    rw [h]
    exact ((Set.toFinite _).isClosed_biUnion fun i _ => (F.isCompact_circle a i).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_closure)
  have hopen : IsOpen W := by
    refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
    rcases hy with hy | hy
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
      rw [← F.range_core a i] at hyi
      obtain ⟨u, rfl⟩ := hyi
      have hu : u ∉ F.times a i := fun h => hi ⟨u, h⟩
      obtain ⟨M, hM, huM, hMU, hbox⟩ := F.exists_germ_nhd
        (fun hc => ((mem_complement_iff a).1 hc).1 (F.core_mem_circleUnion a i u))
        (F.isOpen_avoid a i) (F.core_mem_avoid hu)
      refine ⟨M, fun z hz => ?_, hM, huM⟩
      by_cases hzc : z ∈ H.complement
      · obtain ⟨f, L, hg, T, hTsub, hT, hzT, hfT⟩ := hbox z ⟨hz, hzc⟩
        cases hg with
        | corner d hd => exact absurd (hd ▸ d.1.2 : F.core a i u ∈ H.crossings) hu
        | side b i' s v hs hsy =>
          obtain rfl : b = a := by
            by_contra hne
            obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
            exact hu ((mem_crossings_iff a).2
              ⟨F.core_mem_circleUnion a i u, hsy ▸ F.core_mem_circleUnion (!a) i' s⟩)
          obtain ⟨rfl, n, rfl⟩ := F.eq_of_core_eq hsy.symm
          refine Or.inr (mem_iUnion₂.2 ⟨ConnectedComponents.mk ⟨z, hzc⟩, ⟨_, u + n, v, hi, ?_⟩,
            mem_regionSet.2 ⟨hzc, rfl⟩⟩)
          exact hfT.mono fun w hw => subset_regionSet_of_isPreconnected hT
            (hTsub.trans inter_subset_right) hzT (mem_regionSet.2 ⟨hzc, rfl⟩) hw
      · refine Or.inl (mem_iUnion₂.2 ⟨i, hi, ?_⟩)
        have hav := hMU hz
        obtain ⟨b, hb⟩ := exists_circleUnion_of_notMem_complement hzc
        obtain rfl : b = a := by
          by_contra hne
          obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
          exact hav (Or.inl hb)
        obtain ⟨l, hl⟩ := mem_iUnion.1 hb
        by_contra hzi
        exact hav (Or.inr (mem_iUnion.2 ⟨⟨l, fun h => hzi (h ▸ hl)⟩, hl⟩))
    · obtain ⟨R, hR, hyR⟩ := mem_iUnion₂.1 hy
      refine ⟨H.regionSet R, fun z hz => Or.inr (mem_iUnion₂.2 ⟨R, hR, hz⟩), ?_, hyR⟩
      rw [regionSet_eq_connectedComponentIn hyR]
      have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
      exact F.isOpen_complement.connectedComponentIn
  have huniv : W = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨F.core a j 0, Or.inl (mem_iUnion₂.2 ⟨j, hj, F.core_mem_circle a j 0⟩)⟩
  have hmem := huniv ▸ mem_univ (F.core (!a) j 0)
  rcases hmem with h | h
  · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
    rw [← F.range_core a i] at h
    obtain ⟨t, ht⟩ := h
    have h' := F.core_mem_circleUnion (!a) j 0
    rw [show F.core (!a) j 0 = F.core a i t from ht.symm] at h'
    exact hi ⟨t, (mem_crossings_iff a).2 ⟨F.core_mem_circleUnion a i t, h'⟩⟩
  · obtain ⟨R, -, hR⟩ := mem_iUnion₂.1 h
    exact ((mem_complement_iff (!a)).1 (regionSet_subset_complement R hR)).1
      (F.core_mem_circleUnion (!a) j 0)

include F in
/-- If some circle is not crossed, a finger chart gives systems with fewer such circles. -/
theorem exists_fingerChart_crossing [CompactSpace S] [PreconnectedSpace S] [Finite H.Region]
    (hw : ∀ l, H.base l ∈ H.complement) (h : H.uncrossed.Nonempty) :
    ∃ c : H.FingerChart o, ∀ H' (_ : CurveFrame H' o), c.IsFingered H' →
      H'.uncrossed.ncard < H.uncrossed.ncard := by
  obtain ⟨⟨a, j⟩, hj⟩ := h
  obtain ⟨j', u, v, R, hj', hv, i, u', v', hu', hv'⟩ :=
    F.exists_uncrossed_sideMem (F.mem_uncrossed_iff.1 hj)
  have hu : u ∉ F.times a j' := fun h => hj' ⟨u, h⟩
  obtain ⟨i₁, j₁, w₁, w₂, v₁, v₂, hw₁, hw₂, hR₁, hR₂, hout⟩ :
      ∃ (i₁ j₁ : Fin m) (w₁ w₂ : ℝ) (v₁ v₂ : Bool), w₁ ∉ F.times false i₁ ∧
        w₂ ∉ F.times true j₁ ∧ F.SideMem false i₁ w₁ v₁ R ∧ F.SideMem true j₁ w₂ v₂ R ∧
        ((false, i₁) ∈ H.uncrossed ∨ (true, j₁) ∈ H.uncrossed) := by
    cases a
    · exact ⟨j', i, u, u', v, v', hu, hu', hv, hv', Or.inl (F.mem_uncrossed_iff.2 hj')⟩
    · exact ⟨i, j', u', u, v', v, hu', hu, hv', hv, Or.inr (F.mem_uncrossed_iff.2 hj')⟩
  obtain ⟨c, u₁, u₂, -, -, -, h0, h1, hn, hn'⟩ :=
    F.exists_fingerChart hw₁ hw₂ hR₁ hR₂ hw
  refine ⟨c, fun H' F' hf => ?_⟩
  obtain ⟨FF⟩ := hf.nonempty_fingerFrame F F' h0 h1 hn hn'
  have hkeep : H'.uncrossed ⊆ H.uncrossed := by
    rintro ⟨b, l⟩ hl
    rw [FF.frame.mem_uncrossed_iff] at hl
    refine F.mem_uncrossed_iff.2 fun ⟨t, ht⟩ => hl ⟨t, ?_⟩
    cases b
    exacts [(FF.insertion_beta.mem_times_iff l t).2 (Or.inl ht),
      (FF.insertion_alpha.mem_times_iff l t).2 (Or.inl ht)]
  refine Set.ncard_lt_ncard (hkeep.ssubset_of_ne fun he => ?_) (Set.toFinite _)
  rcases hout with h | h <;> rw [← he, FF.frame.mem_uncrossed_iff] at h
  · exact h ⟨_, (FF.dartAt_beta true true true).mem_times⟩
  · exact h ⟨_, (FF.dartAt_alpha true true true).mem_times⟩

end CurveFrame

end Canon.Floer.Heegaard.CurveSystem

end
