import Canon.Other.Proofs.Lemmas.Manifold.Surface.DualCurves.Band

/-!
# Deleting dual circles in a region

A closed region whose frontier lies on circles of the family, with labels that continue the
outside across them, absorbs the circles in it: what is left is again a dual family.

## Main results

* `Canon.DualCurves.exists_card_lt_of_region`
* `Canon.DualCurves.agrees_of_side`: labels that continue the outside across a circle.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)

namespace Canon.DualCurves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {V : Type*} {T : SimpleGraph V} {x₀ : M} [MulAction (FundamentalGroup M x₀) V]
  (C : DualCurves T x₀)

/-- A closed region absorbs the circles in it when its labels continue those of the outside across
its frontier. -/
theorem exists_card_lt_of_region {K : Set M} (hK : IsClosed K) (hne : ∃ c, C.core c ⊆ K)
    (hcov : ∀ c, C.core c ⊆ K ∨ Disjoint (range (C.band c)) K)
    (Lf : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) K)
    (hfr : ∀ x ∈ frontier K, ∃ (c : Fin C.card) (f : V × V → V)
      (hf : ∀ (g : FundamentalGroup M x₀) e, f (g • e) = g • f e), x ∈ range (C.band c) ∧
      ∀ y (hy : y ∈ range (C.band c)) q,
        (∀ hyK : y ∈ K, Lf.toFun y hyK q = (C.bandLabelling c f hf).toFun y hy q) ∧
        ∀ hyc : y ∈ (bandCores C.band)ᶜ, y ∉ K →
          C.vertex.toFun y hyc q = (C.bandLabelling c f hf).toFun y hy q) :
    ∃ C' : DualCurves T x₀, C'.card < C.card := by
  classical
  let Keep := {c : Fin C.card // ¬ C.core c ⊆ K}
  set m := Fintype.card Keep
  let emb : Fin m → Fin C.card := fun i => ((Fintype.equivFin Keep).symm i).1
  have hemb : Injective emb := Subtype.val_injective.comp (Equiv.injective _)
  set B : Fin m → ℝ × ℝ → M := fun i => C.band (emb i)
  have hsub : bandCores B ⊆ bandCores C.band :=
    iUnion_subset fun i => C.core_subset_bandCores (emb i)
  have hkeep : ∀ c, ¬ C.core c ⊆ K → C.core c ⊆ bandCores B := fun c hc => by
    refine subset_iUnion_of_subset (Fintype.equivFin Keep ⟨c, hc⟩) ?_
    simp only [B, emb, Equiv.symm_apply_apply]
    exact subset_rfl
  have hout : ∀ y ∈ (bandCores B)ᶜ, y ∉ K → y ∈ (bandCores C.band)ᶜ := fun y hy hyK h => by
    obtain ⟨d, hd⟩ := mem_iUnion.1 h
    by_cases hdK : C.core d ⊆ K
    exacts [hyK (hdK hd), hy (hkeep d hdK hd)]
  let val : ∀ y ∈ (bandCores B)ᶜ, Quotient x₀ y → V := fun y hy q =>
    if h : y ∈ K then Lf.toFun y h q else C.vertex.toFun y (hout y hy h) q
  let Lv : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (bandCores B)ᶜ :=
    Labelling.ofLocal val (fun y hy g q => by
      simp only [val]
      split_ifs with h
      exacts [Lf.map_loop y h g q, C.vertex.map_loop y _ g q]) fun z hz => by
    by_cases hzi : z ∈ interior K
    · refine ⟨interior K, isOpen_interior.mem_nhds hzi, fun a b ha hb p η hη => ?_⟩
      have hηK : ∀ t, η t ∈ K := fun t => interior_subset (hη t).1
      simp only [val, dif_pos (η.source ▸ hηK 0), dif_pos (η.target ▸ hηK 1)]
      exact Lf.map_path _ _ _ _ p η hηK
    by_cases hzK : z ∈ K
    · obtain ⟨c, f, hf, hzc, hagree⟩ := hfr z ⟨subset_closure hzK, hzi⟩
      obtain ⟨D, hD, hDe⟩ := (C.isAnnularBand c).exists_isOpenEmbedding_circle
      have hrange : range D = range (C.band c) := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨u, s⟩, rfl⟩
          obtain ⟨x, rfl⟩ := Circle.exp_surjective u
          exact ⟨(x / (2 * Real.pi), s), by rw [← hDe, mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
        · rintro _ ⟨⟨x, s⟩, rfl⟩
          exact ⟨_, hDe x s⟩
      refine ⟨range (C.band c), (hrange ▸ hD.isOpen_range).mem_nhds hzc,
        fun a b ha hb p η hη => ?_⟩
      have hval : ∀ y (hy : y ∈ range (C.band c)) (hyW : y ∈ (bandCores B)ᶜ) q,
          val y hyW q = (C.bandLabelling c f hf).toFun y hy q := fun y hy hyW q => by
        simp only [val]
        split_ifs with h
        exacts [(hagree y hy q).1 h, (hagree y hy q).2 _ h]
      rw [hval b (η.target ▸ (hη 1).1) hb, hval a (η.source ▸ (hη 0).1) ha]
      exact (C.bandLabelling c f hf).map_path _ _ _ _ p η fun t => (hη t).1
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hzK, fun a b ha hb p η hη => ?_⟩
      have haK : a ∉ K := η.source ▸ (hη 0).1
      have hbK : b ∉ K := η.target ▸ (hη 1).1
      simp only [val, dif_neg haK, dif_neg hbK]
      exact C.vertex.map_path _ _ _ _ p η fun t => hout _ (hη t).2 (hη t).1
  refine ⟨{
    card := m
    band := B
    isAnnularBand := fun i => C.isAnnularBand _
    pairwise_disjoint := C.pairwise_disjoint.comp_of_injective hemb
    vertex := Lv
    edge := C.edge.restrict hsub
    adj := fun y hy p => C.adj y (hsub hy) p
    vertex_band := fun i x s h0 hs p => ?_ }, ?_⟩
  · have hnot : C.band (emb i) (x, s) ∉ K := fun h => by
      rcases hcov (emb i) with h' | h'
      exacts [((Fintype.equivFin Keep).symm i).2 h', disjoint_left.1 h' (mem_range_self _) h]
    have hval : val _ hs (p.trans (.mk (bandSegment (C.isAnnularBand (emb i)) x s))) =
        C.vertex.toFun _ (hout _ hs hnot)
          (p.trans (.mk (bandSegment (C.isAnnularBand (emb i)) x s))) := dif_neg hnot
    refine ⟨fun h => hval.trans ?_, fun h => hval.trans ?_⟩
    exacts [(C.vertex_band (emb i) x s (hsub h0) _ p).1 h,
      (C.vertex_band (emb i) x s (hsub h0) _ p).2 h]
  · obtain ⟨c, hc⟩ := hne
    exact (Fintype.card_subtype_lt (p := fun c => ¬ C.core c ⊆ K) (x := c)
      (not_not.2 hc)).trans_eq (Fintype.card_fin _)

/-- A labelling of a region that meets a band in a closed side and has on the circle the other end
of the edge continues the outside across the circle. -/
theorem agrees_of_side {K : Set M}
    (Lf : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) K) (c : Fin C.card)
    {ε : ℝ} (hε : ε ≠ 0) (hside : ∀ x s, C.band c (x, s) ∈ K ↔ 0 ≤ ε * s) {f : V × V → V}
    (hf : ∀ (g : FundamentalGroup M x₀) e, f (g • e) = g • f e)
    (hfε : ∀ e, (0 < ε → f e = e.1) ∧ (ε < 0 → f e = e.2))
    (hLf : ∀ x (h : C.band c (x, 0) ∈ K) p,
      Lf.toFun _ h p = f (C.edge.toFun _ (C.apply_zero_mem c x) p))
    (y : M) (hy : y ∈ range (C.band c)) (q : Quotient x₀ y) :
    (∀ hyK : y ∈ K, Lf.toFun y hyK q = (C.bandLabelling c f hf).toFun y hy q) ∧
      ∀ hyc : y ∈ (bandCores C.band)ᶜ, y ∉ K →
        C.vertex.toFun y hyc q = (C.bandLabelling c f hf).toFun y hy q := by
  obtain ⟨⟨x, s⟩, rfl⟩ := id hy
  obtain ⟨p, rfl⟩ := C.exists_eq_trans_segment c x s q
  rw [C.bandLabelling_segment c f hf x s hy p]
  refine ⟨fun hyK => ?_, fun hyc hyK => ?_⟩
  · have h0 : C.band c (x, 0) ∈ K := (hside x 0).2 (by simp)
    rw [Lf.map_path _ _ h0 hyK p _ fun t => ?_, hLf x h0 p]
    refine (hside x _).2 ?_
    show 0 ≤ ε * AffineMap.lineMap (0 : ℝ) s (t : ℝ)
    rw [AffineMap.lineMap_apply_ring, mul_zero, zero_add, mul_left_comm]
    exact mul_nonneg t.2.1 ((hside x s).1 hyK)
  · have hneg : ε * s < 0 := lt_of_not_ge fun h => hyK ((hside x s).2 h)
    rcases hε.lt_or_gt with h | h
    · rw [(hfε _).2 h]
      exact (C.vertex_band c x s _ hyc p).2 (pos_of_mul_neg_right hneg h.le)
    · rw [(hfε _).1 h]
      exact (C.vertex_band c x s _ hyc p).1 (neg_of_mul_neg_right hneg h.le)

end Canon.DualCurves

end
