/-
Compatible charts of compactified configurations with and without the last point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogFormAlgebra
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Chart
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Forget

/-!
# Compatible charts for forgetting the last point

At every limit of configurations of `m + 1` points the tree can forget the last point, as the
axes are least possible, and the tree left is that of the limit without the point, with
transversal axes.  So there are charts around the two limits in which forgetting the point is
`QuantisationTheory.BVBFV.ClusterTree.forgetCoords`.

## Main results

* `QuantisationTheory.BVBFV.exists_forgetPair`: the two charts.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {ε : N → EuclideanSpace ℝ (Fin D)}

omit [TopologicalSpace N] in
/-- A limit of configurations without its last point is a limit of configurations. -/
theorem forgetPoints_mem_closure {z : BlowupSpace D (m + 1)}
    (hz : z ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin (m + 1) → N | Injective y})) :
    forgetPoints Fin.castSucc z ∈
      closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}) := by
  refine closure_mono ?_ (image_closure_subset_closure_image
    (forgetPoints (D := D) Fin.castSucc).continuous (mem_image_of_mem _ hz))
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨y ∘ Fin.castSucc, hy.comp (Fin.castSucc_injective _),
    (forgetPoints_blowupMap (Fin.castSucc_injective m) (ε ∘ y)).symm⟩

/-- The normalised positions of a limit without its last point. -/
theorem forgetPoints_snd (z : BlowupSpace D (m + 1)) (S : Finset (Fin m)) (i : Fin m) :
    (forgetPoints Fin.castSucc z).2 S i = z.2 (ClusterTree.oldPoints S) i.castSucc := by
  show z.2 (S.image Fin.castSucc) i.castSucc = _
  rw [ClusterTree.oldPoints, Finset.map_eq_image]
  rfl

/-- **The nodes at a limit without its last point** are the sets of two or more points which are
nodes, or become one with this point. -/
theorem isNodeAt_forgetPoints {z : BlowupSpace D (m + 1)} (hz : IsBlowupLimit z)
    {T : ClusterTree n (m + 1)} (hnodes : ∀ S, S ∈ T.nodes ↔ IsNodeAt z S)
    {S : Finset (Fin m)} :
    IsNodeAt (forgetPoints Fin.castSucc z) S ↔ S ∈ T.forgetNodes := by
  classical
  rw [T.mem_forgetNodes, hnodes, hnodes]
  set R := ClusterTree.oldPoints S with hR
  constructor
  · rintro ⟨hcard, hpos, hnest⟩
    refine ⟨hcard, ?_⟩
    have hR1 : 1 < R.card := by rwa [hR, ClusterTree.oldPoints, Finset.card_map]
    have hposR : ∀ a ∈ R, ∀ b ∈ R, z.1 a = z.1 b := by
      intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hb
      exact hpos i hi j hj
    obtain ⟨U, -, hU⟩ := T.exists_superset hR1 (p := fun _ => True) fun a ha b hb hab => by
      obtain ⟨U, hU, h1, h2⟩ := hz.exists_isNodeAt_of_eq hab (hposR a ha b hb)
      exact ⟨⟨U, (hnodes U).2 hU⟩, trivial, h1, h2⟩
    obtain ⟨W, hW, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun W : T.Node => R ⊆ W.1) (fun W => W.1.card) ⟨U, by simpa using hU⟩
    have hRW := (Finset.mem_filter.1 hW).2
    have hWnode := (hnodes _).1 W.2
    suffices hsub : W.1 ⊆ insert (Fin.last m) R by
      by_cases hl : Fin.last m ∈ W.1
      · refine Or.inr ?_
        rwa [Finset.Subset.antisymm (Finset.insert_subset hl hRW) hsub]
      · refine Or.inl ?_
        rwa [Finset.Subset.antisymm hRW fun x hx => (Finset.mem_insert.1 (hsub hx)).resolve_left
          fun e => hl (e ▸ hx)]
    by_contra hsub
    obtain ⟨a, haW, ha⟩ := Finset.not_subset.1 hsub
    rw [Finset.mem_insert, not_or] at ha
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 ha.1
    -- within `W` the points of `R` are separated neither with nor without the last point
    have hconst : ∀ a ∈ R, ∀ b ∈ R, z.2 W.1 a = z.2 W.1 b := by
      by_contra! ⟨a, ha', b, hb', hne⟩
      set U : Finset (Fin m) := Finset.univ.filter fun l => l.castSucc ∈ W.1
      have hSU : S ⊂ U := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun l hl => Finset.mem_filter.2
          ⟨Finset.mem_univ _, hRW (ClusterTree.castSucc_mem_oldPoints.2 hl)⟩, fun e => ha.2 ?_⟩
        exact ClusterTree.castSucc_mem_oldPoints.2
          (e ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, haW⟩)
      have hUW : ClusterTree.oldPoints U ⊆ W.1 := fun x hx => by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hx
        exact (Finset.mem_filter.1 hl).2
      have hUcard : 1 < (ClusterTree.oldPoints U).card := by
        rw [ClusterTree.oldPoints, Finset.card_map]
        exact hcard.trans (Finset.card_lt_card hSU)
      refine hne (sub_eq_zero.1 ?_)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hb'
      have hiU : i.castSucc ∈ ClusterTree.oldPoints U :=
        ClusterTree.castSucc_mem_oldPoints.2 (hSU.subset hi)
      have hjU : j.castSucc ∈ ClusterTree.oldPoints U :=
        ClusterTree.castSucc_mem_oldPoints.2 (hSU.subset hj)
      have h := hnest U hSU i hi j hj
      rw [forgetPoints_snd, forgetPoints_snd] at h
      change z.2 W.1 i.castSucc - z.2 W.1 j.castSucc = 0
      rw [← centredPositions_sub (z.2 W.1) hiU hjU, (hz.nested _ _ hUcard hUW).2,
        (hz.nested _ _ hUcard hUW).2, h, sub_self]
    obtain ⟨V, hV, hRV⟩ := T.exists_superset hR1 (p := fun V => V.1 ⊂ W.1) fun a ha' b hb' hab => by
      obtain ⟨V, hV, hVW, h1, h2⟩ := hz.exists_isNodeAt_ssubset hWnode (hRW ha') (hRW hb') hab
        (hconst a ha' b hb')
      exact ⟨⟨V, (hnodes V).2 hV⟩, hVW, h1, h2⟩
    exact (Finset.card_lt_card hV).not_ge
      (hmin V (Finset.mem_filter.2 ⟨Finset.mem_univ _, hRV⟩))
  · rintro ⟨hcard, hW⟩
    have hmem : ∀ i ∈ S, i.castSucc ∈ R := fun i hi => ClusterTree.castSucc_mem_oldPoints.2 hi
    refine ⟨hcard, fun i hi j hj => ?_, fun U hU i hi j hj => ?_⟩
    · rcases hW with h | h
      · exact h.2.1 _ (hmem i hi) _ (hmem j hj)
      · exact h.2.1 _ (Finset.mem_insert_of_mem (hmem i hi)) _
          (Finset.mem_insert_of_mem (hmem j hj))
    · rw [forgetPoints_snd, forgetPoints_snd]
      set RU := ClusterTree.oldPoints U
      have hRU : R ⊂ RU := Finset.map_ssubset_map.2 hU
      rcases hW with h | h
      · exact h.2.2 RU hRU _ (hmem i hi) _ (hmem j hj)
      · set W := insert (Fin.last m) R with hWdef
        set W' := insert (Fin.last m) RU with hW'def
        have hWW' : W ⊂ W' := by
          obtain ⟨x, hx, hxR⟩ := Finset.exists_of_ssubset hRU
          refine (Finset.insert_subset_insert _ hRU.subset).ssubset_of_ne fun e => hxR ?_
          refine (Finset.mem_insert.1 (e ▸ Finset.mem_insert_of_mem hx)).resolve_left fun e' => ?_
          exact ClusterTree.last_notMem_oldPoints _ (e' ▸ hx)
        have hv := h.2.2 W' hWW'
        have hRU1 : 1 < RU.card := h.1.trans_le ((Finset.card_insert_le _ _).trans
          (Finset.card_lt_card hRU))
        by_cases hc : ∀ a ∈ RU, z.2 W' a = z.2 W' i.castSucc
        · obtain ⟨a, ha, b, hb, hne⟩ := hz.exists_ne (hRU1.trans_le
            (Finset.card_le_card (Finset.subset_insert (Fin.last m) RU)))
          have key : ∀ x ∈ W', z.2 W' x = z.2 W' i.castSucc := fun x hx => by
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact hv _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem (hmem i hi))
            · exact hc x hx
          exact absurd ((key a ha).trans (key b hb).symm) hne
        · push Not at hc
          obtain ⟨a, ha, hane⟩ := hc
          exact IsBlowupLimit.eq_of_multiple (hz.nested RU W' hRU1 (Finset.subset_insert _ _)).2
            hRU.subset (fun p hp q hq => hv p (Finset.mem_insert_of_mem hp) q
              (Finset.mem_insert_of_mem hq)) ⟨a, ha, _, hRU.subset (hmem i hi), hane⟩
            (hmem i hi) (hmem j hj)

variable [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N]

/-- **Compatible charts.** Around every limit of configurations of `m + 1` points and the limit
without the last one there are charts whose trees are related by forgetting this point. -/
theorem exists_forgetPair (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {z : BlowupSpace D (m + 1)}
    (hz : z ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin (m + 1) → N | Injective y})) :
    ∃ (C' : TreeChart (n := n) ε (m + 1)) (C : TreeChart (n := n) ε m)
      (hT : C'.tree.IsForgettable), z ∈ C'.domain ∧ forgetPoints Fin.castSucc z ∈ C.domain ∧
      C.tree = C'.tree.forget hT ∧ C.centre = C'.centre ∘ Fin.castSucc := by
  classical
  have hlim : IsBlowupLimit z := isBlowupLimit_of_mem_closure (closure_mono (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨ε ∘ y, h₂.injective.comp hy, rfl⟩) hz)
  have hc : ∀ i, ∃ c, ε c = z.1 i := fun i => by
    have hmem : z.1 i ∈ closure (range ε) :=
      closure_mono (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact mem_range_self (y i))
        (image_closure_subset_closure_image ((continuous_apply i).comp continuous_fst)
          (mem_image_of_mem (fun z : BlowupSpace D (m + 1) => z.1 i) hz))
    rwa [(isCompact_range h₁.continuous).isClosed.closure_eq] at hmem
  choose c hcz using hc
  obtain ⟨T, hnodes, haxes, hleast⟩ := exists_tree h₁ h₂ h₃ hz hcz
  have hT : T.IsForgettable := by
    intro W hW
    by_cases h2 : W.1.card = 2
    · exact Or.inr h2
    · left
      have hlast : Fin.last m ∈ W.1 := hW ▸ T.axisPoint_mem W
      have hcard : 2 ≤ (W.1.erase (Fin.last m)).card := by
        rw [Finset.card_erase_of_mem hlast]
        have := T.one_lt_card W.1 W.2
        omega
      have hv : ∀ a ∈ W.1.erase (Fin.last m), z.2 W.1 a = z.2 W.1 (T.lead W) := fun a ha =>
        hleast W a (Finset.mem_of_mem_erase ha)
          (hW ▸ lt_of_le_of_ne (Fin.le_last a) (Finset.ne_of_mem_erase ha))
      obtain ⟨V, hVW, hV⟩ := T.exists_superset hcard (p := fun V => V.1 ⊂ W.1)
        fun a ha b hb hab => by
          obtain ⟨V, hV, hVW, h1, h3⟩ := hlim.exists_isNodeAt_ssubset ((hnodes _).1 W.2)
            (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
            ((hv a ha).trans (hv b hb).symm)
          exact ⟨⟨V, (hnodes V).2 hV⟩, hVW, h1, h3⟩
      have : W.1.erase (Fin.last m) = V.1 := Finset.eq_of_subset_of_card_le hV (by
        have h3 := Finset.card_lt_card hVW
        rw [Finset.card_erase_of_mem hlast]
        omega)
      exact this ▸ V.2
  obtain ⟨C', hzC', hC'T, hC'c⟩ := exists_treeChart h₁ h₂ h₃ hz hcz T hnodes haxes
  obtain ⟨C, hzC, hCT, hCc⟩ := exists_treeChart h₁ h₂ h₃ (forgetPoints_mem_closure hz)
    (c := c ∘ Fin.castSucc) (fun i => hcz i.castSucc) (T.forget hT)
    (fun S => (isNodeAt_forgetPoints hlim hnodes).symm) fun S => by
      obtain ⟨w, hw, hpos⟩ := haxes (T.lift S)
      obtain ⟨P, O, -, -, -, hO, hcO, hP, -, -, -, -, hPε, -⟩ :=
        exists_localData h₁ h₂ h₃ (c (T.lead (T.lift S)))
      rw [IsAxisAt, comp_apply, ClusterTree.castSucc_lead, forgetPoints_snd, forgetPoints_snd,
        ClusterTree.castSucc_forget_axisPoint, ClusterTree.castSucc_lead]
      show ∃ w' : EuclideanSpace ℝ (Fin n), _ = _ ∧
        0 < T.axisSign (T.lift S) * w' (T.axisComp (T.lift S))
      rcases T.lift_eq S with e | ⟨e, -⟩
      · exact ⟨w, e ▸ hw, hpos⟩
      set R := ClusterTree.oldPoints S.1
      have hR : 1 < R.card := by
        rw [show R.card = S.1.card from Finset.card_map _]
        exact (T.forget hT).one_lt_card _ S.2
      have hsub : R ⊆ (T.lift S).1 := e ▸ Finset.subset_insert _ _
      obtain ⟨hρ, heq⟩ := hlim.nested R _ hR hsub
      set ρ := clusterPairing (z.2 (T.lift S).1) (z.2 R) R
      have hj : T.axisPoint (T.lift S) ∈ R :=
        ClusterTree.castSucc_forget_axisPoint hT S ▸
          ClusterTree.castSucc_mem_oldPoints.2 ((T.forget hT).axisPoint_mem S)
      have hl : T.lead (T.lift S) ∈ R :=
        ClusterTree.castSucc_lead hT S ▸
          ClusterTree.castSucc_mem_oldPoints.2 ((T.forget hT).lead_mem S)
      have hdiff : fderiv ℝ (chartImmersion ε (c (T.lead (T.lift S))))
          (extChartAt (𝓡 n) (c (T.lead (T.lift S))) (c (T.lead (T.lift S)))) w =
          ρ • (z.2 R (T.axisPoint (T.lift S)) - z.2 R (T.lead (T.lift S))) := by
        rw [hw, ← centredPositions_sub (z.2 (T.lift S).1) hj hl, heq, heq, smul_sub]
      have hρ0 : ρ ≠ 0 := fun h0 => by
        rw [h0, zero_smul] at hdiff
        have h := fderiv_apply_fderiv_chartImmersion h₁ _ hO hcO hP hPε w
        rw [hdiff, map_zero] at h
        simp [← h] at hpos
      refine ⟨ρ⁻¹ • w, ?_, ?_⟩
      · rw [map_smul, hdiff, smul_smul, inv_mul_cancel₀ hρ0, one_smul]
      · rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
        exact mul_pos (inv_pos.2 (lt_of_le_of_ne hρ hρ0.symm)) hpos
  subst hC'T
  exact ⟨C', C, hT, hzC', hzC, hCT, hCc.trans (by rw [hC'c])⟩

end QuantisationTheory.BVBFV

end
