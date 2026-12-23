import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleEdges
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleTransfer

/-!
# The splittings at a third Reidemeister move correspond

The brackets of the two diagrams have triangle blocks, with `β` and `β'` as their corrections, and
the two transfers identify the blocks that survive, compatibly with the differentials.
-/

namespace Canon.LinkHomology

open KhovanovGenerator

variable {R : Type*} [CommRing R] {η τ : R}

theorem exists_insert_of_differentialCoeff_ne_zero {D : UnorientedDiagram} {h t : R}
    {g k : KhovanovGenerator D} (hne : differentialCoeff h t g k ≠ 0) :
    ∃ c, c ∉ g.state ∧ k.state = insert c g.state := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨c, (ite_ne_right_iff.1 hc).1⟩

theorem SmallCircleTriangle.d_unit_apply_eq_zero {D : UnorientedDiagram}
    (T : SmallCircleTriangle D) (hD : D.IsPlanar) (v : KhovanovGenerator D → R)
    {z : KhovanovGenerator D} (hr : T.r ∈ z.state) (h : T.p ∉ z.state ∨ T.q ∈ z.state) :
    bracketDifferential R D η τ (T.unit R v) z = 0 := by
  have hv : T.unit R v ∈ LinearMap.range (T.unit R) := ⟨v, rfl⟩
  rw [T.range_unit hD] at hv
  have hX : bracketDifferential R D η τ (T.unit R v) ∈
      supportedChains R D fun k => T.r ∈ k.state → T.p ∈ k.state ∧ T.q ∉ k.state := by
    refine map_mem_of_mem_supportedChains ?_ hv
    intro k hk k' hk'
    rw [bracketDifferential_single]
    by_contra hne
    obtain ⟨c, -, hc⟩ := exists_insert_of_differentialCoeff_ne_zero hne
    refine hk' fun hr' => ?_
    obtain ⟨hp, hq, hr⟩ := (T.block_eq_iff _).2.1.1 hk.1
    have hcr : c = T.r := by
      rw [hc, Finset.mem_insert] at hr'
      exact (hr'.resolve_right hr).symm
    simp [hc, hp, hq, hcr, T.q_ne_r]
  exact hX z fun H => (h.elim (fun e => e (H hr).1) fun e => (H hr).2 e)

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

theorem block_iff (B : Finset (Fin D.numCrossings)) :
    (M.smallCircle.block B = 0 ↔ B ∩ {M.crossingA, M.crossingB, M.crossingC} = ∅) ∧
    (M.smallCircle.block B = 2 ↔
      B ∩ {M.crossingA, M.crossingB, M.crossingC} = {M.crossingA}) ∧
    (M.smallCircle.block B = 3 ↔
      B ∩ {M.crossingA, M.crossingB, M.crossingC} = {M.crossingA, M.crossingB}) ∧
    (M.smallCircle.block B = 4 ↔ B ∩ {M.crossingC} = {M.crossingC}) := by
  obtain ⟨h0, -, h2, h3, h4⟩ := M.smallCircle.inter_crossings_eq B
  rw [M.smallCircle_crossings] at h0 h2 h3
  refine ⟨h0, h2, h3.trans ?_, h4.trans ?_⟩
  · show B ∩ _ = {M.crossingB, M.crossingA} ↔ _
    rw [Finset.pair_comm M.crossingB M.crossingA]
  · exact Finset.inter_eq_right.trans Finset.singleton_subset_iff |>.symm

theorem block'_iff (B : Finset (Fin D'.numCrossings)) :
    (M.slidSmallCircle.block B = 0 ↔
      B ∩ {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC} = ∅) ∧
    (M.slidSmallCircle.block B = 2 ↔
      B ∩ {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC} =
        {M.samePlace M.crossingB}) ∧
    (M.slidSmallCircle.block B = 3 ↔
      B ∩ {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC} =
        {M.samePlace M.crossingA, M.samePlace M.crossingB}) ∧
    (M.slidSmallCircle.block B = 4 ↔
      B ∩ {M.samePlace M.crossingC} = {M.samePlace M.crossingC}) := by
  obtain ⟨h0, -, h2, h3, h4⟩ := M.slidSmallCircle.inter_crossings_eq B
  refine ⟨h0, h2, h3, h4.trans ?_⟩
  exact Finset.inter_eq_right.trans Finset.singleton_subset_iff |>.symm

theorem unit_eq : M.smallCircle.unit R = M.unitMap R := by
  have hlt : M.smallCircle.q < M.smallCircle.p :=
    M.corner_lt_corner (j := 0) (k := 1) (by decide)
  rw [SmallCircleTriangle.unit, SmallCircleTriangle.unitSign, if_pos hlt, one_smul,
    M.smallCircle_crossings]
  show adjoinCircle R _ _ {M.crossingB, M.crossingA} _ _ _ = _
  rw [Finset.pair_comm M.crossingB M.crossingA]
  rfl

theorem unitSign_eq : M.smallCircle.unitSign R = 1 ∧ M.slidSmallCircle.unitSign R = -1 := by
  have hlt : M.crossingA < M.crossingB := M.corner_lt_corner (j := 0) (k := 1) (by decide)
  refine ⟨if_pos hlt, if_neg ?_⟩
  exact fun h => lt_asymm hlt h

theorem unit'_eq : M.slidSmallCircle.unit R = -M.unitMap' R := by
  rw [SmallCircleTriangle.unit, M.unitSign_eq.2]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.smul_apply, neg_one_smul R, LinearMap.neg_apply]
  rfl

variable (R) in
/-- The triangle blocks of `D`. -/
def blocks (hD : D.IsPlanar) (η τ : R := 0) :
    TriangleBlocks (bracketDifferential R D.toUnorientedDiagram η τ) :=
  M.smallCircle.blocks R hD η τ

variable (R) in
/-- The triangle blocks of `D'`. -/
def slidBlocks (hD' : D'.IsPlanar) (η τ : R := 0) :
    TriangleBlocks (bracketDifferential R D'.toUnorientedDiagram η τ) :=
  M.slidSmallCircle.blocks R hD' η τ

theorem proj_eq (hD : D.IsPlanar) (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    (M.blocks R hD η τ).proj 2 v = supportProjection R D.toUnorientedDiagram
      (fun g => g.state ∩ {M.crossingA, M.crossingB, M.crossingC} = {M.crossingA}) v ∧
    (M.blocks R hD η τ).proj 4 v = supportProjection R D.toUnorientedDiagram
      (fun g => g.state ∩ {M.crossingC} = {M.crossingC}) v := by
  constructor <;> funext g <;>
    simp only [blocks, SmallCircleTriangle.blocks, SmallCircleTriangle.proj_apply,
      supportProjection_apply]
  · exact if_congr (M.block_iff _).2.1 rfl rfl
  · exact if_congr (M.block_iff _).2.2.2 rfl rfl

theorem proj'_eq (hD' : D'.IsPlanar) (v : KhovanovGenerator D'.toUnorientedDiagram → R) :
    (M.slidBlocks R hD' η τ).proj 2 v = supportProjection R D'.toUnorientedDiagram
      (fun g => g.state ∩ {M.samePlace M.crossingA, M.samePlace M.crossingB,
        M.samePlace M.crossingC} = {M.samePlace M.crossingB}) v ∧
    (M.slidBlocks R hD' η τ).proj 4 v = supportProjection R D'.toUnorientedDiagram
      (fun g => g.state ∩ {M.samePlace M.crossingC} = {M.samePlace M.crossingC}) v := by
  constructor <;> funext g <;>
    simp only [slidBlocks, SmallCircleTriangle.blocks, SmallCircleTriangle.proj_apply,
      supportProjection_apply]
  · exact if_congr (M.block'_iff _).2.1 rfl rfl
  · exact if_congr (M.block'_iff _).2.2.2 rfl rfl

theorem transfer_proj {S E : Finset (Fin D.numCrossings)} {S' F : Finset (Fin D'.numCrossings)}
    {e : Fin D.numCrossings → Fin D'.numCrossings}
    {φ : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram}
    (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    transferChains R S E S' F e φ
        (supportProjection R D.toUnorientedDiagram (fun g => g.state ∩ S = E) v) =
      transferChains R S E S' F e φ v ∧
    supportProjection R D'.toUnorientedDiagram (fun g => g.state ∩ S' = F)
        (transferChains R S E S' F e φ v) = transferChains R S E S' F e φ v := by
  constructor
  · refine congr($(linearMap_ext_single (T := transferChains R S E S' F e φ ∘ₗ
      supportProjection R D.toUnorientedDiagram (fun g => g.state ∩ S = E))
      (T' := transferChains R S E S' F e φ) fun g => ?_) v)
    simp only [LinearMap.comp_apply, supportProjection_single]
    split_ifs with h
    · rfl
    · rw [map_zero, IsPartEquiv.transfer_single_of_ne h]
  · exact supportProjection_of_mem fun g hg => IsPartEquiv.transfer_apply_eq_zero v hg

section

variable (hD : D.IsPlanar) (hD' : D'.IsPlanar)
include hD hD'

theorem transfer_d_bigon (x : KhovanovGenerator D.toUnorientedDiagram → R) :
    M.bigonTransfer R (bracketDifferential R D.toUnorientedDiagram η τ
        ((M.blocks R hD η τ).proj 2 x)) =
      (M.slidBlocks R hD' η τ).proj 2 (bracketDifferential R D'.toUnorientedDiagram η τ
        (M.bigonTransfer R x)) := by
  have h := congr($(M.isPartEquiv_bigon.transfer_proj_d_proj hD η τ) x)
  rw [(M.proj_eq hD _).1, (M.proj'_eq hD' _).1]
  simp only [LinearMap.comp_apply] at h
  rw [(transfer_proj _).1, (transfer_proj _).2] at h
  exact h

theorem transfer_d_isotopy (x : KhovanovGenerator D.toUnorientedDiagram → R) :
    M.isotopyTransfer R (bracketDifferential R D.toUnorientedDiagram η τ
        ((M.blocks R hD η τ).proj 4 x)) =
      bracketDifferential R D'.toUnorientedDiagram η τ (M.isotopyTransfer R x) := by
  have h := congr($(M.isPartEquiv_isotopy.transfer_proj_d_proj hD η τ) x)
  rw [(M.proj_eq hD _).2]
  simp only [LinearMap.comp_apply] at h
  rw [(transfer_proj _).1, (transfer_proj _).2] at h
  refine h.trans ?_
  rw [← (M.proj'_eq hD' _).2]
  set T := M.slidBlocks R hD' η τ
  have hy : T.proj 4 (M.isotopyTransfer R x) = M.isotopyTransfer R x := by
    rw [(M.proj'_eq hD' _).2]
    exact (transfer_proj x).2
  have hz : ∀ i, i ≠ 4 → T.proj i (bracketDifferential R D'.toUnorientedDiagram η τ
      (M.isotopyTransfer R x)) = 0 := fun i hi => hy ▸ T.d_L _ i hi
  conv_rhs => rw [← T.sum_proj (bracketDifferential R D'.toUnorientedDiagram η τ
    (M.isotopyTransfer R x)), hz 0 (by decide), hz 1 (by decide), hz 2 (by decide),
    hz 3 (by decide)]
  simp [isotopyTransfer]

/-- Leaving the essential blocks commutes with the identifications. -/
theorem transfer_d_essential_single {g : KhovanovGenerator D.toUnorientedDiagram}
    {g' : KhovanovGenerator D'.toUnorientedDiagram}
    (hg : IsPartEquiv.Transferred {M.crossingA, M.crossingB, M.crossingC} {M.crossingA}
      {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC}
      {M.samePlace M.crossingB} M.samePlace M.bigonPoint g g')
    {z : KhovanovGenerator D.toUnorientedDiagram}
    {z' : KhovanovGenerator D'.toUnorientedDiagram}
    (hz : IsPartEquiv.Transferred {M.crossingC} {M.crossingC} {M.samePlace M.crossingC}
      {M.samePlace M.crossingC} M.samePlace M.isotopyPoint z z') :
    bracketDifferential R D.toUnorientedDiagram η τ (Pi.single g 1 +
        M.smallCircle.unit R (bracketDifferential R D.toUnorientedDiagram η τ (Pi.single g 1))) z =
      bracketDifferential R D'.toUnorientedDiagram η τ (Pi.single g' 1 +
        M.slidSmallCircle.unit R
          (bracketDifferential R D'.toUnorientedDiagram η τ (Pi.single g' 1))) z' := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hG := M.bigonEdgeStates hg
  have hZ := M.transferred_isotopy hz
  have zc : M.crossingC ∈ z.state := (mem_of_inter_eq hz.inter_eq (by simp)).2 (by simp)
  have zc' : M.samePlace M.crossingC ∈ z'.state :=
    (mem_of_inter_eq hz.inter_eq' (by simp)).2 (by simp)
  simp only [map_add, Pi.add_apply, bracketDifferential_single]
  set d := bracketDifferential R D.toUnorientedDiagram η τ
  set d' := bracketDifferential R D'.toUnorientedDiagram η τ
  by_cases Hc : z.state = insert M.crossingC g.state
  · obtain ⟨y', hy3, hys, hzs', hlab, he⟩ := M.edge_crossingC (R := R) hD hD' hg hz Hc
    have hzero : d (M.smallCircle.unit R (d (Pi.single g 1))) z = 0 :=
      M.smallCircle.d_unit_apply_eq_zero hD _ zc (Or.inl fun h => hG.memB
        (by simpa [smallCircle, Hc, hbc] using h))
    have hzero' : differentialCoeff η τ g' z' = 0 :=
      differentialCoeff_eq_zero_of_forall fun c _ hc => hG.memB <| by
        have h := (hZ _ hbc).1 (hc ▸ Finset.mem_insert_of_mem hG.memB')
        simpa [Hc, hbc] using h
    have hsign : (g'.state.filter fun b => M.samePlace M.crossingA < b).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨M.samePlace M.crossingB, ?_⟩
      ext c'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hc, hlt⟩ => ?_, by
        rintro rfl; exact ⟨hG.memB', M.corner_lt_corner (j := 0) (k := 1) (by decide)⟩⟩
      by_contra hne
      exact lt_asymm hlt (M.slidSmallCircle.old_lt c' hlt.ne' hne
        fun e => hG.memC' (by rw [e] at hc; exact hc)).1
    rw [hzero, hzero', add_zero, zero_add,
      M.slidSmallCircle.d_unit_apply hD' hy3 hzs' hlab, M.unitSign_eq.2,
      bracketDifferential_single, differentialCoeff_of_insert hG.memC Hc,
      differentialCoeff_of_insert hG.memA' hys, ← he, hsign,
      show (g.state.filter fun b => M.crossingC < b).card = 0 from M.smallCircle.card_later_r _]
    ring
  by_cases Hb : z'.state = insert (M.samePlace M.crossingC) g'.state
  · obtain ⟨y, hy3, hys, hzs, hlab, he⟩ := M.edge_crossingB (R := R) hD hg hz Hb
    have hzero' : d' (M.slidSmallCircle.unit R (d' (Pi.single g' 1))) z' = 0 :=
      M.slidSmallCircle.d_unit_apply_eq_zero hD' _ zc' (Or.inl fun h => hG.memA'
        (by simpa [slidSmallCircle, Hb, M.samePlace_injective.eq_iff, hac] using h))
    have hzero : differentialCoeff η τ g z = 0 :=
      differentialCoeff_eq_zero_of_forall fun c _ hc => hG.memA' <| by
        have h := (hZ _ hac).2 (hc ▸ Finset.mem_insert_of_mem hG.memA)
        simpa [Hb, M.samePlace_injective.eq_iff, hac] using h
    have hsign : (g.state.filter fun b => M.crossingB < b).card = 0 :=
      M.smallCircle.card_later_p (B := g.state.erase M.crossingA) (Finset.notMem_erase _ _)
        (fun h => hG.memC (Finset.mem_of_mem_erase h)) |>.symm.trans (congrArg Finset.card (by
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
          · rfl
          · exact fun h => lt_asymm (Finset.mem_filter.1 h).2
              (M.corner_lt_corner (j := 0) (k := 1) (by decide)))) |>.symm
    rw [hzero, hzero', add_zero, zero_add,
      M.smallCircle.d_unit_apply hD hy3 hzs hlab, M.unitSign_eq.1,
      bracketDifferential_single, differentialCoeff_of_insert hG.memB hys,
      differentialCoeff_of_insert hG.memC' Hb, he, hsign,
      show (g'.state.filter fun b => M.samePlace M.crossingC < b).card = 0 from
        M.slidSmallCircle.card_later_r _]
    ring
  have h1 : differentialCoeff η τ g z = 0 :=
    differentialCoeff_eq_zero_of_forall fun c _ hc => Hc <| by
      have : c = M.crossingC := by
        have h := zc
        rw [hc, Finset.mem_insert] at h
        exact (h.resolve_right hG.memC).symm
      rw [hc, this]
  have h2 : differentialCoeff η τ g' z' = 0 :=
    differentialCoeff_eq_zero_of_forall fun c _ hc => Hb <| by
      have : c = M.samePlace M.crossingC := by
        have h := zc'
        rw [hc, Finset.mem_insert] at h
        exact (h.resolve_right hG.memC').symm
      rw [hc, this]
  have hcov : ∀ c' : Fin D'.numCrossings, ∃ c, M.samePlace c = c' := fun c' =>
    ⟨Fin.cast M.numCrossings_eq.symm c', rfl⟩
  have hcorner : ∀ {c}, c ≠ M.crossingA → c ≠ M.crossingB → c ≠ M.crossingC →
      ∀ k, M.corner k ≠ c := fun ha hb hc k e => by
    fin_cases k
    exacts [ha e.symm, hb e.symm, hc e.symm]
  have h3 : d (M.smallCircle.unit R (d (Pi.single g 1))) z = 0 := by
    by_cases hpq : M.crossingB ∉ z.state ∨ M.crossingA ∈ z.state
    · exact M.smallCircle.d_unit_apply_eq_zero hD _ zc hpq
    simp only [not_or, not_not] at hpq
    obtain ⟨y, hy3, hys, hlab⟩ := M.smallCircle.exists_of_last hD (z := z) hpq.1 hpq.2 zc
    have hys' : y.state = insert M.crossingA (z.state.erase M.crossingC) := hys
    rw [M.smallCircle.d_unit_apply hD hy3 (by
      show z.state = insert M.crossingC (y.state.erase M.crossingA)
      rw [hys', Finset.erase_insert (fun h => hpq.2 (Finset.mem_of_mem_erase h)),
        Finset.insert_erase zc]) hlab,
      bracketDifferential_single, differentialCoeff_eq_zero_of_forall, mul_zero]
    intro e he hye
    have heb : e = M.crossingB := by
      have h : M.crossingB ∈ y.state := by simp [hys', hpq.1, hbc]
      rw [hye, Finset.mem_insert] at h
      exact (h.resolve_right hG.memB).symm
    refine Hb (Finset.ext fun c' => ?_)
    obtain ⟨c, rfl⟩ := hcov c'
    by_cases hc : c = M.crossingC
    · simp [hc, zc']
    rw [hZ c hc, Finset.mem_insert, M.samePlace_injective.eq_iff]
    by_cases ha : c = M.crossingA
    · simp [ha, hpq.2, hG.memA', hac]
    by_cases hb : c = M.crossingB
    · simp [hb, hpq.1, hG.memB']
    rw [hG.agree c (hcorner ha hb hc)]
    have h := Finset.ext_iff.1 (hys'.symm.trans hye) c
    simpa [heb, ha, hb, hc] using h
  have h4 : d' (M.slidSmallCircle.unit R (d' (Pi.single g' 1))) z' = 0 := by
    by_cases hpq : M.samePlace M.crossingA ∉ z'.state ∨ M.samePlace M.crossingB ∈ z'.state
    · exact M.slidSmallCircle.d_unit_apply_eq_zero hD' _ zc' hpq
    simp only [not_or, not_not] at hpq
    obtain ⟨y, hy3, hys, hlab⟩ := M.slidSmallCircle.exists_of_last hD' (z := z') hpq.1 hpq.2 zc'
    have hys' : y.state = insert (M.samePlace M.crossingB)
      (z'.state.erase (M.samePlace M.crossingC)) := hys
    rw [M.slidSmallCircle.d_unit_apply hD' hy3 (by
      show z'.state =
        insert (M.samePlace M.crossingC) (y.state.erase (M.samePlace M.crossingB))
      rw [hys', Finset.erase_insert (fun h => hpq.2 (Finset.mem_of_mem_erase h)),
        Finset.insert_erase zc']) hlab,
      bracketDifferential_single, differentialCoeff_eq_zero_of_forall, mul_zero]
    intro e he hye
    have hea : e = M.samePlace M.crossingA := by
      have h : M.samePlace M.crossingA ∈ y.state := by
        simp [hys', hpq.1, M.samePlace_injective.eq_iff, hac]
      rw [hye, Finset.mem_insert] at h
      exact (h.resolve_right hG.memA').symm
    refine Hc (Finset.ext fun c => ?_)
    by_cases hc : c = M.crossingC
    · simp [hc, zc]
    rw [← hZ c hc, Finset.mem_insert]
    by_cases ha : c = M.crossingA
    · simp [ha, hpq.1, hG.memA]
    by_cases hb : c = M.crossingB
    · simp [hb, hpq.2, hG.memB, hbc]
    rw [← hG.agree c (hcorner ha hb hc)]
    have h := Finset.ext_iff.1 (hys'.symm.trans hye) (M.samePlace c)
    simpa [hea, M.samePlace_injective.eq_iff, ha, hb, hc] using h
  rw [h1, h2, h3, h4]

end

variable (R) in
/-- The two transfers, as a transfer of triangle blocks. -/
def triangleTransfer (hD : D.IsPlanar) (hD' : D'.IsPlanar) (η τ : R := 0) :
    TriangleTransfer (M.blocks R hD η τ) (M.slidBlocks R hD' η τ) where
  mapC := M.bigonTransfer R
  mapL := M.isotopyTransfer R
  mapC_proj x := by rw [(M.proj_eq hD x).1]; exact (transfer_proj x).1
  mapL_proj x := by rw [(M.proj_eq hD x).2]; exact (transfer_proj x).1
  proj_mapC x := by rw [(M.proj'_eq hD' _).1]; exact (transfer_proj x).2
  proj_mapL x := by rw [(M.proj'_eq hD' _).2]; exact (transfer_proj x).2
  mapC_injective x h := by
    refine M.isPartEquiv_bigon.injOn (R := R) ?_ (Submodule.zero_mem _) ?_
    · rw [(M.proj_eq hD x).1]; exact supportProjection_mem x
    · rw [(M.proj_eq hD x).1, map_zero, (transfer_proj x).1]
      exact h
  mapL_injective x h := by
    refine M.isPartEquiv_isotopy.injOn (R := R) ?_ (Submodule.zero_mem _) ?_
    · rw [(M.proj_eq hD x).2]; exact supportProjection_mem x
    · rw [(M.proj_eq hD x).2, map_zero, (transfer_proj x).1]
      exact h
  mapC_surjective y := by
    have h : (M.slidBlocks R hD' η τ).proj 2 y ∈ _ :=
      (M.proj'_eq hD' y).1.symm ▸ supportProjection_mem y
    rw [← resolutionPart, ← M.isPartEquiv_bigon.map_part] at h
    exact h.imp fun _ hw => hw.2
  mapL_surjective y := by
    have h : (M.slidBlocks R hD' η τ).proj 4 y ∈ _ :=
      (M.proj'_eq hD' y).2.symm ▸ supportProjection_mem y
    rw [← resolutionPart, ← M.isPartEquiv_isotopy.map_part] at h
    exact h.imp fun _ hw => hw.2
  mapC_d x := M.transfer_d_bigon hD hD' x
  mapL_d x := M.transfer_d_isotopy hD hD' x
  mapL_d_essential x := by
    set d := bracketDifferential R D.toUnorientedDiagram η τ
    set d' := bracketDifferential R D'.toUnorientedDiagram η τ
    suffices h : M.isotopyTransfer R ∘ₗ d ∘ₗ
        ((M.blocks R hD η τ).proj 2 + (M.blocks R hD η τ).correction) =
        (M.slidBlocks R hD' η τ).proj 4 ∘ₗ d' ∘ₗ
          (LinearMap.id + (M.slidBlocks R hD' η τ).correction) ∘ₗ M.bigonTransfer R by
      simpa using LinearMap.congr_fun h x
    refine linearMap_ext_single fun g => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      TriangleBlocks.correction, (M.proj_eq hD _).1, supportProjection_single]
    by_cases hgC : g.state ∩ {M.crossingA, M.crossingB, M.crossingC} = {M.crossingA}
    swap
    · simp [hgC, bigonTransfer, IsPartEquiv.transfer_single_of_ne hgC]
    obtain ⟨g', hg, hT⟩ := M.isPartEquiv_bigon.exists_transferred (R := R) g hgC
    have hT' : M.bigonTransfer R (Pi.single g 1) = Pi.single g' 1 := hT
    rw [if_pos hgC, hT', (M.proj'_eq hD' _).1, supportProjection_single, if_pos hg.inter_eq',
      (M.proj'_eq hD' _).2]
    funext z'
    rw [supportProjection_apply]
    by_cases hz' : z'.state ∩ {M.samePlace M.crossingC} = {M.samePlace M.crossingC}
    swap
    · rw [if_neg hz', isotopyTransfer, IsPartEquiv.transfer_apply_eq_zero _ hz']
    obtain ⟨z, hz⟩ := M.isPartEquiv_isotopy.exists_transferred_left z' hz'
    rw [if_pos hz', isotopyTransfer, M.isPartEquiv_isotopy.transfer_apply _ hz]
    exact M.transfer_d_essential_single hD hD' hg hz

end ReidemeisterThreeData

end Canon.LinkHomology
