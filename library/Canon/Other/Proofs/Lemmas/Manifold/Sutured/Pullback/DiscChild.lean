import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.TautDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CutLeaf
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.MinusDisc

/-!
# The child over a disc of the sheet

Let a disc of the sheet above the height have its rim in the open plus part. Then the child of a
fine cut through its copy on the positive side is, if taut, a ball with one suture. So when no
leaf is bad, its edge holds a copy of such a disc on the negative side, and if all such copies in
it form one component they are all of its edge above the height on that side.

## Main definitions

* `Canon.Sutured.CutCollar.IsPlusDisc`

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsFine.exists_copy_discChild`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P P' : Piece N} {φ : N → ℂ}

namespace CutCollar

variable (C : CutCollar P φ)

/-- The component of the point in the sheet above the height is a disc whose rim is in the open
plus part. -/
def IsPlusDisc (c : ℝ) (y : N) : Prop :=
  Nonempty (connectedComponentIn (P.sheetAbove φ c) y ≃ₜ closedBall (0 : ℂ) 1) ∧
    ∀ (l : P.rim φ) (t : Ioo (-1 : ℝ) 1), C.depth * t.1 = c →
      C.collar ((⟨l.1, l.2.1⟩ : P.edge), t) ∈ connectedComponentIn (P.sheetAbove φ c) y →
      0 < P.sign l.1

variable {C}

theorem IsPlusDisc.of_mem {c : ℝ} {y y' : N} (h : C.IsPlusDisc c y)
    (hy : y' ∈ connectedComponentIn (P.sheetAbove φ c) y) : C.IsPlusDisc c y' := by
  rwa [IsPlusDisc, ← connectedComponentIn_eq hy]

namespace Bounds.IsFine

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] {B : C.Bounds} {c ε : ℝ}
  (hB : B.IsFine c ε)
include hB

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A disc component of the cut above the height lies over a disc of the sheet whose rim is in
the open plus part, when the feet beside it are. -/
theorem isPlusDisc_of_component (hφ : P.IsSheet φ) {v w : N} (hw : w ∈ P.cutAbove φ c ε)
    (hvw : C.IsOver v w) (hpos : 0 < P.cutSign φ w)
    (hd : Nonempty (connectedComponentIn (P.cutAbove φ c ε) w ≃ₜ closedBall (0 : ℂ) 1))
    (hfeet : ∀ u ∈ connectedComponentIn (P.cutAbove φ c ε) w, ∀ x, C.IsFootOf c ε x u →
      0 < P.sign x.1) : C.IsPlusDisc c v := by
  have hBt := hB.toIsThin
  have hr := hBt.rimLevel_pos_lt
  obtain ⟨e, he⟩ := hB.exists_homeomorph_component hφ hw hvw
  refine ⟨⟨e.symm.trans hd.some⟩, fun l t ht hl => ?_⟩
  let s : Ioo (-1 : ℝ) 1 := ⟨-C.rimLevel c ε, by linarith [hr.2], by linarith [hr.1]⟩
  have hs : |s.1| = C.rimLevel c ε := by
    show |-C.rimLevel c ε| = _
    rw [abs_neg, abs_of_pos hr.1]
  obtain ⟨u, huf⟩ := hBt.exists_point_of_foot hφ (x := C.window (l, s))
    (hBt.le_cutGauge_window hφ hs.ge)
  obtain ⟨x, hx, -, hge⟩ := hBt.exists_foot huf.mem_cutBelow
  have hH : P.height u = c := hge.2 (by
    rw [hx.foot_unique huf]
    exact (hBt.cutGauge_window_le_iff hφ l s).2.2 hs)
  have huA : u ∈ P.cutAbove φ c ε := ⟨huf.mem_cutBelow.1, hH.ge⟩
  obtain ⟨t', ht', hut⟩ := id huf
  have htt : t' = t := Subtype.ext (mul_left_cancel₀ C.depth_pos.ne'
    (by rw [ht, ← C.height_collar (C.window (l, s)) t', hut, hH]))
  obtain ⟨m, hm, hmu⟩ := hB.exists_over hφ huA
  have hmv : m ∈ connectedComponentIn (P.sheetAbove φ c) v := by
    obtain ⟨p, r, hp, hpr⟩ := id hmu
    have := C.mem_component_collar hB.height_pos hB.four_mul_height_le (l := l) (s := s)
      (p := (p, r)) (htt ▸ (show C.depth * t'.1 = c by rw [htt, ht]))
      (hpr.trans (by rw [← htt]; exact hut.symm))
    rw [connectedComponentIn_eq hl, ← hp]
    exact this
  have him : (φ u).im < 0 := by
    rw [← hut, C.apply_collar_window l s ht'.pos.le, C.im_window]
    exact mul_neg_of_pos_of_neg C.width_pos (show -C.rimLevel c ε < 0 by linarith [hr.1])
  have hupos : 0 < P.cutSign φ u :=
    pos_of_mul_neg_left (hB.cutSign_mul_im_neg hφ huA.1 (by linarith [hH, hB.height_pos])) him.le
  have hmem : u ∈ connectedComponentIn (P.cutAbove φ c ε) w := by
    have h := (he (e.symm ⟨m, hmv⟩))
    rw [e.apply_symm_apply] at h
    rw [hB.over_unique hφ huA (connectedComponentIn_subset _ _ (e.symm ⟨m, hmv⟩).2) hmu h.1
      (mul_pos hupos (pos_of_mul_pos_right h.2.2 hpos.le))]
    exact (e.symm ⟨m, hmv⟩).2
  exact (C.sign_window_pos_iff l s).1 (hfeet u hmem _ huf)

/-- The child through the positive copy of a disc of the sheet with rim in the open plus part:
its edge meets the negative part above the height in that copy alone, has all feet in the open
plus part, holds a negative copy of such a disc, and when these are one component it has no
other negative part above the height. -/
theorem exists_copy_discChild (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hleaf : P.HasNoBadLeaf φ)
    (hsep : ∀ y, C.IsPlusDisc c y → ∀ (l : P.rim φ) (t : Ioo (-1 : ℝ) 1), C.depth * t.1 = c →
      C.collar ((⟨l.1, l.2.1⟩ : P.edge), t) ∈ connectedComponentIn (P.sheetAbove φ c) y →
      4 * ε / C.width ^ 3 < P.sign l.1)
    (hQ : P.IsChildOfWidth φ ε P') (ht : P'.IsTaut) {y z : N} (hy : C.IsPlusDisc c y)
    (hz : z ∈ P.cutAbove φ c ε) (hyz : C.IsOver y z) (hneg : P.cutSign φ z < 0)
    (hzQ : z ∈ P'.side) :
    (∀ w ∈ P'.edge, c ≤ P.height w → P.cutSign φ w < 0 →
        w ∈ connectedComponentIn (P.cutAbove φ c ε) z) ∧
      (∀ w ∈ P'.edge, ∀ x, C.IsFootOf c ε x w → 0 < P.sign x.1) ∧
      (∃ w ∈ P'.edge, w ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ w ∧
        ∀ v, C.IsOver v w → C.IsPlusDisc c v) ∧
      ∀ w₀ ∈ P'.edge, w₀ ∈ P.cutAbove φ c ε → 0 < P.cutSign φ w₀ →
        (∀ w ∈ P'.edge, w ∈ P.cutAbove φ c ε → 0 < P.cutSign φ w →
          (∀ v, C.IsOver v w → C.IsPlusDisc c v) →
            w ∈ connectedComponentIn (P.cutAbove φ c ε) w₀) →
        ∀ w ∈ P'.edge, w ∈ P.cutAbove φ c ε → 0 < P.cutSign φ w →
          w ∈ connectedComponentIn (P.cutAbove φ c ε) w₀ := by
  have hBt := hB.toIsThin
  have hc := hB.height_pos
  obtain ⟨hX1, hXhi, hXfeet, hcirc⟩ :=
    hB.exists_disc_rMinus hN hφ hy.1 (hsep y hy) hz hyz hneg
  set X := connectedComponentIn {w | P.cutHeight φ ε w = 0 ∧ P.cutSign φ w ≤ 0} z
  set Km := connectedComponentIn (P.cutAbove φ c ε) z
  have hcutc : Continuous fun w => P.cutHeight φ ε w :=
    P.continuous_cutHeight hφ.contMDiff.continuous ε
  have hsc : Continuous (P.cutSign φ) :=
    (Piece.contMDiff_cutSign (P := P) hφ.contMDiff).continuous
  have hu : Continuous fun w => (φ w).im :=
    Complex.continuous_im.comp hφ.contMDiff.continuous
  -- the edge is closed and open in that of the cut
  obtain ⟨U, hU, hsU, heU⟩ := hQ.2.2.1
  have hedge : P'.edge = {w | P.cutHeight φ ε w = 0} ∩ U := Set.ext fun w =>
    ⟨fun h => ⟨(hQ.edge_eq.subset h).2, hsU (show 0 ≤ P'.height w from h.ge)⟩,
      fun h => show P'.height w = 0 by rw [heU h.2]; exact h.1⟩
  have hEc := P'.isCompact_edge.isClosed
  have hstay : ∀ {S : Set N}, IsPreconnected S → S ⊆ {w | P.cutHeight φ ε w = 0} →
      ∀ {w}, w ∈ S → w ∈ P'.edge → S ⊆ P'.edge := by
    intro S hS hS0 w hwS hwE v hv
    by_contra hvE
    obtain ⟨u, huS, huU, huE⟩ := hS U P'.edgeᶜ hU hEc.isOpen_compl
      (fun u _ => (em (u ∈ P'.edge)).elim (fun h => .inl (hedge.subset h).2) .inr)
      ⟨w, hwS, (hedge.subset hwE).2⟩ ⟨v, hv, hvE⟩
    exact huE (hedge.symm.subset ⟨hS0 huS, huU⟩)
  have hzE : z ∈ P'.edge := hQ.edge_eq.symm.subset ⟨hzQ, hz.1⟩
  -- the minus part is the disc
  have hzM : z ∈ P'.rMinus := hQ.rMinus_eq.symm.subset ⟨hzE, hneg.le⟩
  have hXQ : connectedComponentIn P'.rMinus z = X := by
    refine Subset.antisymm (connectedComponentIn_mono _ fun w hw => ?_)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn ⟨hz.1, hneg.le⟩) fun w hw => ?_)
    · exact ⟨(hedge.subset hw.1).1, (hQ.rMinus_eq.subset hw).2⟩
    · exact hQ.rMinus_eq.symm.subset ⟨hstay isPreconnected_connectedComponentIn
        (fun u hu => (connectedComponentIn_subset _ _ hu).1)
        (mem_connectedComponentIn (F := {v | P.cutHeight φ ε v = 0 ∧ P.cutSign φ v ≤ 0})
          ⟨hz.1, hneg.le⟩) hzE hw, (connectedComponentIn_subset _ _ hw).2⟩
  obtain ⟨hEcon, ⟨dp⟩, ⟨dm⟩⟩ := ht.homeomorph_rPlus_of_disc hN hzM
    (Piece.nonempty_homeomorph_disc_rMinus hN ht.sphereFree_rMinus hzM (hXQ.symm ▸ hX1)
      one_pos)
  have hrM : P'.rMinus = X := by
    rw [← hXQ]
    refine (IsPreconnected.connectedComponentIn ?_ hzM).symm
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    exact isPreconnected_iff_preconnectedSpace.2
      (dm.symm.surjective.denseRange.preconnectedSpace dm.symm.continuous)
  have hminus : ∀ w ∈ P'.edge, P.cutSign φ w ≤ 0 → w ∈ X := fun w hw hs =>
    hrM.subset (hQ.rMinus_eq.symm.subset ⟨hw, hs⟩)
  have hfeet : ∀ w ∈ P'.edge, ∀ x, C.IsFootOf c ε x w → 0 < P.sign x.1 := by
    intro w hw x hx
    refine hB.sign_pos_of_component hφ (z₀ := w) (fun v hv hs => hXfeet v (hminus v ?_ hs))
      ⟨w, mem_connectedComponentIn hx.mem_cutBelow, hx⟩
    exact hstay isPreconnected_connectedComponentIn
      (fun u hu => (connectedComponentIn_subset _ _ hu).1)
      (mem_connectedComponentIn hx.mem_cutBelow) hw hv
  have hhi : ∀ w ∈ P'.edge, c ≤ P.height w → P.cutSign φ w < 0 → w ∈ Km := fun w hw hh hs =>
    hXhi w (hminus w hw hs.le) hh
  -- its Euler characteristic
  have hE2 : HasEulerChar P'.edge 2 := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    have h1 := hasEulerChar_of_contractible.of_homeomorph dm.symm
    have h2 := hasEulerChar_of_contractible.of_homeomorph dp.symm
    have hs : IsLevelSplit P'.edge P'.rMinus P'.rPlus univ P'.height P'.sign :=
      { isOpen := isOpen_univ
        contMDiff_fst := P'.isCompactSide.contMDiff
        contMDiff_snd := P'.contMDiff_sign
        isCompact := P'.isCompact_edge
        isClosed_left := P'.isCompact_rMinus.isClosed
        isClosed_right := P'.isCompact_rPlus.isClosed
        union_eq := (union_comm _ _).trans P'.rPlus_union_rMinus
        inter_subset := subset_univ _
        mem_iff := fun _ _ => Iff.rfl
        left_iff := fun _ _ hT => ⟨fun h => h.2, fun h => ⟨hT, h⟩⟩
        right_iff := fun _ _ hT => ⟨fun h => h.2, fun h => ⟨hT, h⟩⟩
        transverse := fun w hw => surjective_mfderiv_swap_pair
          (P'.contMDiff_sign.mdifferentiableAt (by simp))
          (P'.isCompactSide.contMDiff.mdifferentiableAt (by simp))
          (P'.transverse w hw.1.1 (by
            rw [le_antisymm hw.1.2 hw.2.2, abs_zero]; exact zero_le_one)) }
    simpa using hs.hasEulerChar h1 h2
  have hLa := hB.isLevelPart_above hφ
  have hLb := hB.isLevelPart_below hφ
  -- every part above or below reaches the height
  have htouch : ∀ {S V : Set N}, IsClosed S → IsOpen V →
      S = {w | P.cutHeight φ ε w = 0} ∩ V → ∀ {w}, w ∈ S → w ∈ P'.edge → P'.edge ⊆ S := by
    intro S V hS hV hSV w hwS hwE v hv
    by_contra hvS
    obtain ⟨u, huE, huV, huS⟩ := hEcon.isPreconnected V Sᶜ hV hS.isOpen_compl
      (fun u _ => (em (u ∈ S)).elim (fun h => .inl (hSV.subset h).2) .inr)
      ⟨w, hwE, (hSV.subset hwS).2⟩ ⟨v, hv, hvS⟩
    exact huS (hSV.symm.subset ⟨(hedge.subset huE).1, huV⟩)
  obtain ⟨v₀, hv₀K, hv₀c⟩ := hcirc.nonempty
  have hKmE : Km ⊆ P'.edge := hstay isPreconnected_connectedComponentIn
    (fun u hu => (connectedComponentIn_subset _ _ hu).1) (mem_connectedComponentIn hz) hzE
  have hv₀E : v₀ ∈ P'.edge := hKmE hv₀K
  have hv₀G : v₀ ∈ P.cutBelow φ c ε := ⟨(hedge.subset hv₀E).1, (show P.height v₀ = c from hv₀c).le⟩
  have hlotop : ∀ w ∈ P'.edge, P.height w ≤ c →
      ∃ v ∈ connectedComponentIn (P.cutBelow φ c ε) w, P.height v = c := by
    intro w hw hh
    by_contra! hno
    have hwG : w ∈ P.cutBelow φ c ε := ⟨(hedge.subset hw).1, hh⟩
    obtain ⟨hcl, V, hV, hFV⟩ := hLb.exists_isOpen_component (x := w) hwG
    refine hno v₀ (htouch hcl (hV.inter (isOpen_lt P.continuous_height (continuous_const (y := c))))
      (Set.ext fun u => ?_) (mem_connectedComponentIn hwG) hw hv₀E) hv₀c
    exact ⟨fun hu => ⟨(connectedComponentIn_subset _ _ hu).1, (hFV.subset hu).2,
        lt_of_le_of_ne (connectedComponentIn_subset _ _ hu).2 (hno u hu)⟩,
      fun hu => hFV.symm.subset ⟨⟨hu.1, (show P.height u < c from hu.2.2).le⟩, hu.2.1⟩⟩
  have hhitop : ∀ w ∈ P'.edge, w ∈ P.cutAbove φ c ε →
      ∃ v ∈ connectedComponentIn (P.cutAbove φ c ε) w, P.height v = c := by
    intro w hw hwA
    by_contra! hno
    obtain ⟨hcl, V, hV, hFV⟩ := hLa.exists_isOpen_component (x := w) hwA
    refine hno v₀ (htouch hcl (hV.inter (isOpen_lt (continuous_const (y := c)) P.continuous_height))
      (Set.ext fun u => ?_) (mem_connectedComponentIn hwA) hw hv₀E) hv₀c
    exact ⟨fun hu => ⟨(connectedComponentIn_subset _ _ hu).1, (hFV.subset hu).2,
        lt_of_le_of_ne (connectedComponentIn_subset _ _ hu).2 (hno u hu).symm⟩,
      fun hu => hFV.symm.subset ⟨⟨hu.1, (show c < P.height u from hu.2.2).le⟩, hu.2.1⟩⟩
  have hF0 : ∀ {w}, w ∈ P'.edge → connectedComponentIn (P.cutBelow φ c ε) w ⊆ P'.edge := by
    intro w hw v hv
    exact hstay isPreconnected_connectedComponentIn
      (fun u hu => (connectedComponentIn_subset _ _ hu).1)
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨v, hv⟩)) hw hv
  -- the parts below
  set S₁ := P'.edge ∩ {w | P.height w ≤ c}
  have hS₁c : IsClosed S₁ := hEc.inter (isClosed_le P.continuous_height continuous_const)
  have hS₁U : S₁ = P.cutBelow φ c ε ∩ U := Set.ext fun w =>
    ⟨fun h => ⟨⟨(hedge.subset h.1).1, h.2⟩, (hedge.subset h.1).2⟩,
      fun h => ⟨hedge.symm.subset ⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have hbelow : ∀ w ∈ S₁, ∃ χ, HasEulerChar (connectedComponentIn (P.cutBelow φ c ε) w) χ ∧ χ ≤ 0 ∧
      (χ = 0 → v₀ ∈ connectedComponentIn (P.cutBelow φ c ε) w ∧
        (∃ v ∈ connectedComponentIn (P.cutBelow φ c ε) w, P.height v = c ∧ (φ v).im < 0) ∧
        IsPreconnected (connectedComponentIn (P.cutBelow φ c ε) w ∩
          {v | (c - P.height v) * (P.height v - ε / 8) = 0} ∩ {v | (φ v).im ≤ 0})) := by
    intro w hw
    set F := connectedComponentIn (P.cutBelow φ c ε) w with hF
    have hwG : w ∈ P.cutBelow φ c ε := (hS₁U.subset hw).1
    have hne : ∀ v ∈ F, P.height v = c → (φ v).im ≠ 0 := fun v hv hh =>
      (hBt.near_sheet hφ (connectedComponentIn_subset _ _ hv).1
        (by rw [hh]; linarith)).2.2.2.2
    have htop := hlotop w hw.1 hw.2
    have hσ : ∀ x ∈ C.feet c ε F, 0 < P.sign x.1 := fun x ⟨v, hv, hx⟩ =>
      hfeet v (hF0 hw.1 hv) x hx
    by_cases hp : ∃ v ∈ F, P.height v = c ∧ 0 < (φ v).im
    swap
    · push Not at hp
      obtain ⟨χ, hχ0, hχ⟩ := hB.eulerChar_component_neg hN hφ hleaf hσ (e := -1) (Or.inr rfl)
        (fun v hv hh => by linarith [(hp v hv hh).lt_of_ne (hne v hv hh)]) htop
      exact ⟨χ, hχ, hχ0.le, fun h => absurd h hχ0.ne⟩
    by_cases hm : ∃ v ∈ F, P.height v = c ∧ (φ v).im < 0
    swap
    · push Not at hm
      obtain ⟨χ, hχ0, hχ⟩ := hB.eulerChar_component_neg hN hφ hleaf hσ (e := 1) (Or.inl rfl)
        (fun v hv hh => by linarith [(hm v hv hh).lt_of_ne' (hne v hv hh)]) htop
      exact ⟨χ, hχ, hχ0.le, fun h => absurd h hχ0.ne⟩
    obtain ⟨p, hpF, hpc, hp0⟩ := hp
    obtain ⟨m, hmF, hmc, hm0⟩ := hm
    have hzero : ∀ {v}, P.height v = c → (c - P.height v) * (P.height v - ε / 8) = 0 :=
      fun {v} h => by rw [h, sub_self, zero_mul]
    have hback : ∀ v ∈ F, (c - P.height v) * (P.height v - ε / 8) = 0 → P.height v = c := by
      intro v hv h
      rcases mul_eq_zero.1 h with h | h
      · linarith
      · linarith [hB.width_div_le_height hφ (connectedComponentIn_subset _ _ hv).1, hB.width_pos]
    obtain ⟨χ, hχ, hle, hpre⟩ := hLb.exists_hasEulerChar_component_split hN (x := w) hwG
      (A := {v | (φ v).im ≤ 0}) (A' := {v | 0 ≤ (φ v).im})
      (isClosed_le hu continuous_const) (isClosed_le continuous_const hu)
      (fun v hv h => ⟨fun h1 h2 => hne v hv (hback v hv h) (le_antisymm h1 h2),
        fun h1 => show (φ v).im ≤ 0 from le_of_lt (not_le.1 h1)⟩)
      hmF (hzero hmc) (show (φ m).im ≤ 0 from hm0.le) hpF (hzero hpc)
      (show 0 ≤ (φ p).im from hp0.le)
    refine ⟨χ, hχ, hle, fun h => ⟨?_, ⟨m, hmF, hmc, hm0⟩, hpre h⟩⟩
    have hpK : p ∈ Km := hhi p (hF0 hw.1 hpF) hpc.ge (neg_of_mul_neg_left
      (hB.cutSign_mul_im_neg hφ (connectedComponentIn_subset _ _ hpF).1 (by linarith)) hp0.le)
    rw [hF, connectedComponentIn_eq hpF]
    exact hcirc.isPreconnected.subset_connectedComponentIn (F := P.cutBelow φ c ε)
      (show p ∈ Km ∩ {u | P.height u = c} from ⟨hpK, hpc⟩)
      (fun u hu => ⟨(connectedComponentIn_subset _ _ hu.1).1, (show P.height u = c from hu.2).le⟩)
      ⟨hv₀K, hv₀c⟩
  -- the parts above
  set S₂ := P'.edge ∩ {w | c ≤ P.height w}
  set Sp := S₂ ∩ {w | 0 < P.cutSign φ w}
  have hSpc : IsClosed Sp := by
    rw [show Sp = S₂ ∩ {w | 0 ≤ P.cutSign φ w} from Set.ext fun w => and_congr_right fun h =>
      ⟨le_of_lt (α := ℝ), fun h' => lt_of_le_of_ne h'
        (hB.cutSign_ne_zero hφ ⟨(hedge.subset h.1).1, h.2⟩).symm⟩]
    exact (hEc.inter (isClosed_le continuous_const P.continuous_height)).inter
      (isClosed_le continuous_const hsc)
  have hSpU : Sp = P.cutAbove φ c ε ∩ (U ∩ {w | 0 < P.cutSign φ w}) := Set.ext fun w =>
    ⟨fun h => ⟨⟨(hedge.subset h.1.1).1, h.1.2⟩, (hedge.subset h.1.1).2, h.2⟩,
      fun h => ⟨⟨hedge.symm.subset ⟨h.1.1, h.2.1⟩, h.1.2⟩, h.2.2⟩⟩
  have hSpo : IsOpen (U ∩ {w | 0 < P.cutSign φ w}) := hU.inter (isOpen_lt continuous_const hsc)
  have habove : ∀ w ∈ Sp, ∃ χ, HasEulerChar (connectedComponentIn (P.cutAbove φ c ε) w) χ ∧
      χ ≤ 1 ∧ (0 < χ → ∀ v, C.IsOver v w → C.IsPlusDisc c v) := by
    intro w hw
    have hwA := (hSpU.subset hw).1
    obtain ⟨χ, hχ, hon, -⟩ := hLa.exists_hasEulerChar_component hN (x := w) hwA
    obtain ⟨u, hu, huc⟩ := hhitop w hw.1.1 hwA
    obtain ⟨hle, hdisc⟩ := hon ⟨u, hu, sub_eq_zero.2 huc⟩
    refine ⟨χ, hχ, hle, fun hpos v hv => hB.isPlusDisc_of_component hφ hwA hv hw.2 (hdisc hpos)
      fun q hq x hx => hfeet q ?_ x hx⟩
    exact hstay isPreconnected_connectedComponentIn
      (fun q hq => (connectedComponentIn_subset _ _ hq).1) (mem_connectedComponentIn hwA) hw.1.1 hq
  -- the count
  have hcount : ∀ a, HasEulerChar S₁ a → ∀ b, HasEulerChar Sp b → a + b = 1 := by
    intro a ha b hb
    have hKmS : Km ⊆ S₂ := fun w hw => ⟨hKmE hw, (connectedComponentIn_subset _ _ hw).2⟩
    have hKm1 : HasEulerChar Km 1 := by
      have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
        (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
      obtain ⟨e, -⟩ := hB.exists_homeomorph_component hφ hz hyz
      exact hasEulerChar_of_contractible.of_homeomorph (e.trans hy.1.some).symm
    have hKmneg : ∀ w ∈ Km, P.cutSign φ w < 0 := fun w hw => by
      obtain ⟨e, he⟩ := hB.exists_homeomorph_component hφ hz hyz
      exact neg_of_mul_pos_right (he ⟨w, hw⟩).2.2 hneg.le
    have hs2 : IsLevelSplit S₂ Km Sp ∅ (P.cutSign φ) (P.cutSign φ) :=
      ⟨isOpen_empty, Piece.contMDiff_cutSign hφ.contMDiff, Piece.contMDiff_cutSign hφ.contMDiff,
        P'.isCompact_edge.inter_right (isClosed_le continuous_const P.continuous_height),
        (hLa.exists_isOpen_component (x := z) hz).1, hSpc,
        Subset.antisymm (union_subset hKmS fun w hw => hw.1) (fun w hw =>
          (lt_or_gt_of_ne (hB.cutSign_ne_zero hφ ⟨(hedge.subset hw.1).1, hw.2⟩)).elim
            (fun h => .inl (hhi w hw.1 hw.2 h)) fun h => .inr ⟨hw, h⟩),
        fun w hw => absurd (hKmneg w hw.1) (not_lt.2 hw.2.2.le),
        fun w hw => hw.elim, fun w hw => hw.elim, fun w hw => hw.elim,
        fun w hw => absurd (hKmneg w hw.1) (not_lt.2 hw.2.2.le)⟩
    have h := ((hB.isLevelSplit hφ hEc hU hedge).hasEulerChar ha
        (hs2.hasEulerChar hKm1 hb)).unique hE2
    omega
  have hS₁ : ∃ a, HasEulerChar S₁ a ∧ a ≤ 0 := hLb.exists_hasEulerChar_nonpos hN hS₁c hU hS₁U
    fun w hw => (hbelow w hw).imp fun χ h => ⟨h.1, h.2.1⟩
  refine ⟨hhi, hfeet, ?_, fun w₀ hw₀ hw₀A hw₀s huniq w hw hwA hws => ?_⟩
  · by_contra! hno
    obtain ⟨a, ha, ha0⟩ := hS₁
    obtain ⟨b, hb, hb0⟩ := hLa.exists_hasEulerChar_nonpos hN hSpc hSpo hSpU fun w hw => by
      obtain ⟨χ, hχ, -, hgood⟩ := habove w hw
      refine ⟨χ, hχ, not_lt.1 fun hpos => ?_⟩
      obtain ⟨v, hv, hbad⟩ := hno w hw.1.1 (hSpU.subset hw).1 hw.2
      exact hbad (hgood hpos v hv)
    have := hcount a ha b hb
    omega
  obtain ⟨b, b₀, hb, hb₀, hbb⟩ := hLa.exists_hasEulerChar_le_component hN hSpc hSpo hSpU
    (y₀ := w₀) ⟨⟨hw₀, hw₀A.2⟩, hw₀s⟩ fun v hv hne => by
      obtain ⟨χ, hχ, -, hgood⟩ := habove v hv
      exact ⟨χ, hχ, not_lt.1 fun hpos =>
        hne (huniq v hv.1.1 (hSpU.subset hv).1 hv.2 (hgood hpos))⟩
  obtain ⟨χ₀, hχ₀, hχ₀1, -⟩ := habove w₀ ⟨⟨hw₀, hw₀A.2⟩, hw₀s⟩
  have hb1 : b ≤ 1 := hbb.trans (hb₀.unique hχ₀ ▸ hχ₀1)
  have hzero : ∀ u ∈ S₁, v₀ ∈ connectedComponentIn (P.cutBelow φ c ε) u ∧
      IsPreconnected (connectedComponentIn (P.cutBelow φ c ε) u ∩
        {v | (c - P.height v) * (P.height v - ε / 8) = 0} ∩ {v | (φ v).im ≤ 0}) := by
    intro u hu
    obtain ⟨a, a₀, ha, ha₀, haa⟩ := hLb.exists_hasEulerChar_le_component hN hS₁c hU hS₁U hu
      fun v hv _ => (hbelow v hv).imp fun χ h => ⟨h.1, h.2.1⟩
    obtain ⟨χ, hχ, hle, hf⟩ := hbelow u hu
    have := hcount a ha b hb
    have := hχ.unique ha₀
    obtain ⟨h1, -, h2⟩ := hf (by omega)
    exact ⟨h1, h2⟩
  -- their tops lie in one preconnected set
  set T := connectedComponentIn (P.cutBelow φ c ε) v₀ ∩
      {v | (c - P.height v) * (P.height v - ε / 8) = 0} ∩ {v | (φ v).im ≤ 0}
  have hT : IsPreconnected T := (hzero v₀ ⟨hv₀E, (show P.height v₀ = c from hv₀c).le⟩).2
  have hTA : T ⊆ P.cutAbove φ c ε := by
    rintro v ⟨⟨hv, h0⟩, -⟩
    refine ⟨(connectedComponentIn_subset _ _ hv).1, ?_⟩
    rcases mul_eq_zero.1 (show (c - P.height v) * (P.height v - ε / 8) = 0 from h0) with h | h
    · linarith
    · linarith [hB.width_div_le_height hφ (connectedComponentIn_subset _ _ hv).1, hB.width_pos]
  have hin : ∀ q, q ∈ P'.edge → q ∈ P.cutAbove φ c ε → 0 < P.cutSign φ q →
      ∃ v ∈ T, v ∈ connectedComponentIn (P.cutAbove φ c ε) q := by
    intro q hqE hqA hqs
    obtain ⟨v, hv, hvc⟩ := hhitop q hqE hqA
    have hvA := connectedComponentIn_subset _ _ hv
    have hvE : v ∈ P'.edge := hstay isPreconnected_connectedComponentIn
      (fun q hq => (connectedComponentIn_subset _ _ hq).1) (mem_connectedComponentIn hqA) hqE hv
    obtain ⟨m, -, hm⟩ := hB.exists_over hφ hqA
    obtain ⟨e, he⟩ := hB.exists_homeomorph_component hφ hqA hm
    have hvs : 0 < P.cutSign φ v := pos_of_mul_pos_right (he ⟨v, hv⟩).2.2 hqs.le
    have hvim : (φ v).im < 0 :=
      neg_of_mul_neg_right (hB.cutSign_mul_im_neg hφ hvA.1 (by linarith)) hvs.le
    refine ⟨v, ⟨⟨?_, show _ = (0 : ℝ) by rw [hvc, sub_self, zero_mul]⟩, hvim.le⟩, hv⟩
    have h0 := (hzero v ⟨hvE, hvc.le⟩).1
    rw [← connectedComponentIn_eq h0]
    exact mem_connectedComponentIn ⟨hvA.1, hvc.le⟩
  obtain ⟨v, hvT, hv⟩ := hin w hw hwA hws
  obtain ⟨v', hv'T, hv'⟩ := hin w₀ hw₀ hw₀A hw₀s
  rw [connectedComponentIn_eq hv', connectedComponentIn_eq
    (hT.subset_connectedComponentIn hv'T hTA hvT), ← connectedComponentIn_eq hv]
  exact mem_connectedComponentIn hwA

end Bounds.IsFine

end CutCollar

end Canon.Sutured

end
