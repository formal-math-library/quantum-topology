/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Surface.LoneBandNormalForm
import Canon.Lemmas.Surface.StandardGroup

/-!
# The group of the disc with bands and its boundary circles

The fundamental group of the disc with `2 g` crossed bands and `n` lone bands is free on the
bands.  The small circle of a lone band represents the inverse of its generator, and the large
circle is the product of the twisted commutators of the handles and of the lone generators, in
decreasing order.

## Main statements

* `Surface.BandModel.exists_mulEquiv_loneCarrier`: the group with all boundary circles.
-/

open Set Function Metric MulOpposite Topology

noncomputable section

namespace Surface

namespace BandModel

/-- The first and the last arc of a small circle lie on the disc. -/
theorem holeChain8_apply_mem {G : ℕ} (i : Fin G) {c : C(unitInterval, ℂ × ℝ)}
    (hc : c ∈ [discArc disc (step G * (8 * i + 5 / 2)) (step G * (8 * i + 4)),
      discArc disc (step G * (8 * i + 1)) (step G * (8 * i + 5 / 2))]) :
    range c ⊆ range disc := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rintro _ ⟨t, rfl⟩ <;> exact ⟨_, rfl⟩

/-- **The disc with bands: its group and its boundary circles.**  The group at the first point of
the large circle `c` is free on the bands, `c` is the product of the lone generators and of the
twisted commutators of the handles, both in decreasing order, and every small circle represents
the inverse of its generator. -/
theorem exists_mulEquiv_loneCarrier {g n : ℕ} (hG : 0 < g + n) (c : C(Circle, ↥(loneCarrier g n)))
    (hc : ∀ (i : ℕ) (hi : i < (outerChain g n).length) (s : unitInterval),
      (c (Circle.exp (2 * Real.pi * ((i + s) / (outerChain g n).length))) : ℂ × ℝ) =
        (outerChain g n)[i] s) :
    ∃ ψ : FundamentalGroup ↥(loneCarrier g n) (c 1) ≃* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n),
      ψ (FundamentalGroup.circleClass c) =
        ((List.finRange n).map fun j =>
          (FreeGroup.of (Sum.inr j) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n))).reverse.prod *
        FreeGroup.map Sum.inl ((List.finRange g).map (twistedCommutator g)).reverse.prod ∧
      ∀ (k : Fin n) (δ : C(Circle, ↥(loneCarrier g n))),
        (∀ (j : ℕ) (hj : j < 8) (s : unitInterval),
          (δ (Circle.exp (2 * Real.pi * (((j : ℝ) + s) / 8))) : ℂ × ℝ) =
            ((holeChain8 (g + n) (Fin.natAdd g k))[j]'(by rw [length_holeChain8]; exact hj)) s) →
        FundamentalGroup.RepresentsLoop (ψ.symm (FreeGroup.of (Sum.inr k))⁻¹) δ := by
  classical
  have hM := isMarked_loneCarrier_outerChain (g := g) (n := n) hG
  have hne : outerChain g n ≠ [] := fun h => by
    have := hM.isClosedChain.two_le
    rw [h] at this
    simp at this
  have h0 : 0 < (outerChain g n).length := List.length_pos_iff.2 hne
  have hγ : ∀ (i : ℕ) (hi : i < (outerChain g n).length) (s t : unitInterval),
      (t : ℝ) = (i + s) / (outerChain g n).length →
        ((FundamentalGroup.circleLoop c t : ↥(loneCarrier g n)) : ℂ × ℝ) =
          (outerChain g n)[i] s := by
    intro i hi s t ht
    show ((c (Circle.exp (2 * Real.pi * t)) : ↥(loneCarrier g n)) : ℂ × ℝ) = _
    rw [ht]
    exact hc i hi s
  have hsubD : range disc ⊆ loneCarrier g n := subset_union_left
  have hbase : ((c 1 : ↥(loneCarrier g n)) : ℂ × ℝ) ∈ range disc := by
    have h1 := hγ 0 h0 0 0 (by simp)
    rw [(FundamentalGroup.circleLoop c).source] at h1
    rw [h1]
    have hmem := List.getElem_mem h0
    generalize (outerChain g n)[0] = a at hmem ⊢
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
      exact chain_apply_zero_mem _
        (List.mem_flatMap.2 ⟨Fin.castAdd n j, List.mem_finRange _, hj⟩)
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
      simp only [loneChain, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact chain_apply_zero_mem _
          (List.mem_flatMap.2 ⟨Fin.natAdd g j, List.mem_finRange _, by simp [handleChain]⟩)
      all_goals exact range_arc_subset _ _ ⟨0, rfl⟩
  obtain ⟨ψ, Ψ, hmul, hhom, hΨC, hΨq, hψ⟩ :
      ∃ (ψ : FundamentalGroup ↥(loneCarrier g n) (c 1) ≃* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n))
        (Ψ : ∀ a b : ↥(loneCarrier g n), Path a b → (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n))ᵐᵒᵖ),
        (∀ {a b d : ↥(loneCarrier g n)} (p : Path a b) (r : Path b d),
          Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r) ∧
        (∀ {a b : ↥(loneCarrier g n)} (p r : Path a b), p.Homotopic r → Ψ _ _ p = Ψ _ _ r) ∧
        (∀ {a b : ↥(loneCarrier g n)} (p : Path a b), (∀ t, (p t : ℂ × ℝ) ∈ range disc) →
          Ψ _ _ p = 1) ∧
        (∀ x (s : unitInterval) {a b : ↥(loneCarrier g n)} (p : Path a b),
          (∀ t, (p t : ℂ × ℝ) = loneBand g n x (s, t)) → Ψ _ _ p = op (FreeGroup.of x)) ∧
        ∀ l : Path (c 1) (c 1),
          ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l).unop :=
    FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands (isCompact_range disc.continuous)
      isSimplyConnected_range_disc (loneBand g n) (injective_loneBand g n)
      (fun _ _ h => disjoint_range_loneBand g n h) (range_loneBand_inter_range_disc g n) hbase
  let val : C(unitInterval, ℂ × ℝ) → (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n))ᵐᵒᵖ := fun a =>
    if h : range a ⊆ loneCarrier g n then Ψ _ _ (arcPath a h) else 1
  have hval : ∀ a : C(unitInterval, ℂ × ℝ), range a ⊆ loneCarrier g n →
      ∀ {x x' : ↥(loneCarrier g n)} (p : Path x x'),
      (∀ t, (p t : ℂ × ℝ) = a t) → Ψ _ _ p = val a := by
    intro a h x x' p hp
    simp only [val, dif_pos h]
    exact VanKampen.congr_of_forall_eq Ψ p (arcPath a h) fun t => Subtype.ext (hp t)
  have hvdisc : ∀ a : C(unitInterval, ℂ × ℝ), range a ⊆ range disc → val a = 1 := fun a h => by
    simp only [val, dif_pos (h.trans hsubD)]
    exact hΨC _ fun t => h ⟨t, rfl⟩
  have hvarc : ∀ (i : Fin (g + n)) (k : ℕ), val (arc (g + n) i k) = 1 := fun i k =>
    hvdisc _ (range_arc_subset i k)
  have hsub : ∀ x, range (loneBand g n x) ⊆ loneCarrier g n := fun x =>
    fun y hy => Or.inr (mem_iUnion.2 ⟨x, hy⟩)
  have hvr : ∀ x, val ((loneBand g n x).comp squareRight) = op (FreeGroup.of x) := fun x => by
    have h : range ((loneBand g n x).comp squareRight) ⊆ loneCarrier g n := by
      rintro _ ⟨t, rfl⟩
      exact hsub x ⟨_, rfl⟩
    simp only [val, dif_pos h]
    exact hΨq x 1 _ fun t => rfl
  have hleft : ∀ x, range ((loneBand g n x).comp squareLeft) ⊆ loneCarrier g n := fun x => by
    rintro _ ⟨t, rfl⟩
    exact hsub x ⟨_, rfl⟩
  have hvl : ∀ x, val ((loneBand g n x).comp squareLeft) = (op (FreeGroup.of x))⁻¹ := fun x => by
    simp only [val, dif_pos (hleft x)]
    have h2 := hΨq x 0 (arcPath _ (hleft x)).symm fun t => by
      show loneBand g n x (0, unitInterval.symm (unitInterval.symm t)) = _
      rw [unitInterval.symm_symm]
    exact inv_eq_iff_eq_inv.1 ((VanKampen.map_symm_of_mul hmul hhom _).symm.trans h2)
  refine ⟨ψ, ?_, fun k δ hδ => ?_⟩
  · -- the large circle
    have hprod := map_loop_eq_prod_of_chain Ψ hmul hhom (outerChain g n) hne val
      (fun a ha => hval a (hM.subset a ha)) (FundamentalGroup.circleLoop c) hγ
    have hVl : ∀ j : Fin g, val ((bandV (g + n) (Fin.castAdd n j)).comp squareLeft) =
        (op (FreeGroup.of (Sum.inl (Sum.inl j))))⁻¹ := fun j => hvl (Sum.inl (Sum.inl j))
    have hHl : ∀ j : Fin g, val ((bandH (g + n) (Fin.castAdd n j)).comp squareLeft) =
        (op (FreeGroup.of (Sum.inl (Sum.inr j))))⁻¹ := fun j => hvl (Sum.inl (Sum.inr j))
    have hVr : ∀ j : Fin g, val ((bandV (g + n) (Fin.castAdd n j)).comp squareRight) =
        op (FreeGroup.of (Sum.inl (Sum.inl j))) := fun j => hvr (Sum.inl (Sum.inl j))
    have hHr : ∀ j : Fin g, val ((bandH (g + n) (Fin.castAdd n j)).comp squareRight) =
        op (FreeGroup.of (Sum.inl (Sum.inr j))) := fun j => hvr (Sum.inl (Sum.inr j))
    have hLr : ∀ j : Fin n, val ((bandH (g + n) (Fin.natAdd g j)).comp squareRight) =
        op (FreeGroup.of (Sum.inr j)) := fun j => hvr (Sum.inr j)
    have hword : ((outerChain g n).map val).prod =
        ((List.finRange g).map fun j => op ((FreeGroup.map Sum.inl (twistedCommutator g j) :
          FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n)))).prod *
        ((List.finRange n).map fun j => op (FreeGroup.of (Sum.inr j))).prod := by
      rw [outerChain, List.map_append, List.prod_append, List.map_flatMap, List.map_flatMap,
        List.flatMap_def, List.flatMap_def, List.prod_flatten, List.prod_flatten, List.map_map,
        List.map_map]
      congr 2
      · refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply, handleChain, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, hvarc, hHr, hHl, hVr, hVl, twistedCommutator, map_mul, map_inv,
          FreeGroup.map.of, op_mul, op_inv, mul_one, one_mul, mul_assoc]
      · refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply, loneChain, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, hvarc, hLr, mul_one]
    have h3 : ψ (FundamentalGroup.circleClass c) =
        unop (Ψ (c 1) (c 1) (FundamentalGroup.circleLoop c)) := hψ _
    rw [h3, hprod, hword, unop_mul, unop_list_prod,
      unop_list_prod, List.map_map, List.map_map, map_list_prod, List.map_reverse, List.map_map]
    rfl
  · -- a small circle
    set i := Fin.natAdd g k
    have h8 : (holeChain8 (g + n) i).length = 8 := length_holeChain8 i
    have hδl : ∀ (j : ℕ) (hj : j < (holeChain8 (g + n) i).length) (s t : unitInterval),
        (t : ℝ) = (j + s) / (holeChain8 (g + n) i).length →
          ((FundamentalGroup.circleLoop δ t : ↥(loneCarrier g n)) : ℂ × ℝ) =
            (holeChain8 (g + n) i)[j] s := by
      intro j hj s t ht
      show ((δ (Circle.exp (2 * Real.pi * t)) : ↥(loneCarrier g n)) : ℂ × ℝ) = _
      rw [ht, h8, Nat.cast_ofNat]
      exact hδ j (h8 ▸ hj) s
    have hH := isMarked_loneCarrier_holeChain8 (g := g) k
    have hprod := map_loop_eq_prod_of_chain Ψ hmul hhom (holeChain8 (g + n) i)
      (by intro h; simp [h] at h8) val (fun a ha => hval a (hH.subset a ha))
      (FundamentalGroup.circleLoop δ) hδl
    set L := (bandH (g + n) i).comp squareLeft with hL
    have hLsub : range L ⊆ loneCarrier g n := hleft (Sum.inr k)
    have hsix : ((subdivideArc 6 L).map val).prod = val L := by
      have hmem : ∀ a ∈ subdivideArc 6 L, range a ⊆ loneCarrier g n := fun a ha =>
        (subset_iUnion₂_of_subset a ha Subset.rfl).trans
          ((iUnion_range_subdivideArc (c := L) (by norm_num : 0 < 6)).subset.trans hLsub)
      have h := map_loop_eq_prod_of_chain Ψ hmul hhom (subdivideArc 6 L)
        (by intro h; simpa [h] using length_subdivideArc 6 L) val
        (fun a ha => hval a (hmem a ha)) (arcPath L hLsub) (fun a ha s t ht => by
          show L t = _
          simp only [subdivideArc, List.getElem_ofFn, ContinuousMap.comp_apply]
          congr 1
          refine Subtype.ext ?_
          rw [coe_subInterval, ht, length_subdivideArc])
      rw [← h]
      exact hval L hLsub _ fun t => rfl
    have hδ1 : ((δ 1 : ↥(loneCarrier g n)) : ℂ × ℝ) ∈ range disc := by
      have h1 := hδl 0 (by omega) 0 0 (by simp)
      rw [(FundamentalGroup.circleLoop δ).source] at h1
      rw [h1]
      exact holeChain8_apply_mem i (List.mem_cons_self ..) ⟨0, rfl⟩
    have hdiscPC : IsPathConnected (range disc) :=
      convex_range_disc.isPathConnected ⟨disc ⟨0, by simp⟩, mem_range_self _⟩
    obtain ⟨q, hq⟩ := hdiscPC.joinedIn _ hbase _ hδ1
    let q' : Path (c 1) (δ 1) :=
      { toFun := fun t => ⟨q t, hsubD (hq t)⟩
        continuous_toFun := q.continuous.subtype_mk _
        source' := Subtype.ext q.source
        target' := Subtype.ext q.target }
    let g₀ := (FundamentalGroup.fundamentalGroupMulEquivOfPath q').symm
      (FundamentalGroup.circleClass δ)
    have hg₀ : FundamentalGroup.RepresentsLoop g₀ δ :=
      ⟨q', MulEquiv.apply_symm_apply _ _⟩
    suffices ψ g₀ = (FreeGroup.of (Sum.inr k))⁻¹ by
      rw [← this]
      exact (ψ.symm_apply_apply g₀).symm ▸ hg₀
    have hg : g₀ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (q'.trans ((FundamentalGroup.circleLoop δ).trans q'.symm))) := rfl
    have h3 : ψ g₀ = unop (Ψ (c 1) (c 1)
        (q'.trans ((FundamentalGroup.circleLoop δ).trans q'.symm))) := by
      rw [hg]
      exact hψ _
    rw [h3, hmul, hmul, VanKampen.map_symm_of_mul hmul hhom,
      show Ψ (c 1) (δ 1) q' = 1 from hΨC q' hq, inv_one, one_mul, mul_one, hprod, holeChain8,
      List.map_append, List.map_append, List.prod_append, List.prod_append, hsix,
      show val L = (op (FreeGroup.of (Sum.inr k)))⁻¹ from hvl (Sum.inr k)]
    simp [hvdisc _ (holeChain8_apply_mem i (List.mem_cons_self ..)),
      hvdisc _ (holeChain8_apply_mem i (List.mem_cons_of_mem _ (List.mem_cons_self ..)))]

end BandModel

end Surface
