import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Incompressible
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.BandDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.DiscComponent
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.TautCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.TautNeg

/-!
# The sheet of a taut cut is incompressible

A disc in the piece with rim in the sheet and interior off it lifts to a fine cut. Its rim bounds
a disc in the plus part of the taut child there, and this disc stays above the small height: an
innermost circle at the height would bound a leaf of Euler characteristic one or a disc of the
sheet with rim in the open plus part. So the disc lies over one in the sheet. In the other case
the edge of the child would be one part without sutures, thus a copy of a closed component of the
sheet, which the child would separate from the edge of the piece.

## Main results

* `Canon.Sutured.Piece.IsTautCut.exists_disc_sheet`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff Topology

namespace Canon.Sutured

/-- A preconnected subset of a set lies in a closed, relatively open part that it meets. -/
private theorem subset_of_closed_relOpen {X : Type*} [TopologicalSpace X] {S T E V : Set X}
    (hS : IsPreconnected S) (hSE : S ⊆ E) (hT : IsClosed T) (hV : IsOpen V) (hTV : T = E ∩ V)
    {x : X} (hxS : x ∈ S) (hxT : x ∈ T) : S ⊆ T := fun v hv => by
  by_contra hvT
  obtain ⟨u, huS, huV, huT⟩ := hS V Tᶜ hV hT.isOpen_compl
    (fun u _ => (em (u ∈ T)).imp (fun h => (hTV.subset h).2) id)
    ⟨x, hxS, (hTV.subset hxT).2⟩ ⟨v, hv, hvT⟩
  exact huT (hTV.symm.subset ⟨hSE huS, huV⟩)

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P P' : Piece N} {φ : N → ℂ}

namespace CutCollar.Bounds.IsFine

variable {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ} (hB : B.IsFine c ε)
include hB

/-- A disc in the part of the edge of a fine cut with positive cut suture function and rim above
the height lies above it, when no leaf is bad and no disc of the sheet has its rim in the open
plus part. -/
private theorem le_height_of_disc (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hleaf : P.HasNoBadLeaf φ) (hnp : ∀ y, ¬ C.IsPlusDisc c y) {D : ℂ → N} (hD : IsDiscMap D)
    (hm : MapsTo D (closedBall 0 1) {x | P.cutHeight φ ε x = 0 ∧ 0 < P.cutSign φ x})
    (hrim : ∀ u ∈ sphere (0 : ℂ) 1, c < P.height (D u)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, c ≤ P.height (D z) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hc := hB.height_pos
  have hε := hB.width_pos
  have hcut := (hB.admissible.2 ε ⟨hε, le_rfl⟩).1
  have hlow : ∀ x, P.cutHeight φ ε x = 0 → ε / 8 < P.height x := fun x hx => by
    linarith [hB.width_div_le_height hφ hx]
  -- the open disc is open in the edge of the cut
  obtain ⟨O, hO, hDO⟩ : ∃ O, IsOpen O ∧
      D '' ball 0 1 = {x | P.cutHeight φ ε x = 0} ∩ O := by
    set E₀ := {x | P.cutHeight φ ε x = 0}
    obtain ⟨hM, hMb⟩ := isTopologicalManifoldWithBoundary_levelPart (L := E₀) (O := univ)
      P.isCompactSide hcut.contMDiff isOpen_univ
      (Set.ext fun x => ⟨fun hx => ⟨trivial, (show 0 ≤ P.height x by linarith [hlow x hx]), hx⟩,
        fun hx => hx.2.2⟩)
      hcut.isCompact_zeros (fun x hx => hB.regular_cutHeight hx)
      fun x hx h0 => absurd h0 (by linarith [hlow x hx] : (0 : ℝ) < P.height x).ne'
    have hPC : HasPlaneCharts E₀ := hasPlaneCharts_of_manifoldInterior_eq_univ
      (eq_univ_of_forall fun x => by_contra fun hx => by
        linarith [hlow x.1 x.2, show P.height x.1 = 0 from hMb.subset hx])
    classical
    let d : ℂ → E₀ := fun z =>
      if h : D z ∈ E₀ then ⟨D z, h⟩ else ⟨D 0, (hm (mem_closedBall_self zero_le_one)).1⟩
    have hd : ∀ z ∈ closedBall (0 : ℂ) 1, (d z : N) = D z := fun z hz => by
      simp only [d, dif_pos (show D z ∈ E₀ from (hm hz).1)]
    have hdd : IsDiscMap d := ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hD.continuousOn.congr hd),
      fun a ha b hb h => hD.injOn ha hb (by rw [← hd a ha, ← hd b hb, h])⟩
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hdd.isOpen_image_ball hPC)
    refine ⟨O, hO, Set.ext fun x => ⟨?_, fun ⟨hx, hxO⟩ => ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(hm (ball_subset_closedBall hz)).1, ?_⟩
      rw [← hd z (ball_subset_closedBall hz)]
      exact hOe.symm.subset (mem_image_of_mem d hz)
    · obtain ⟨z, hz, hzx⟩ := hOe.subset (show (⟨x, hx⟩ : E₀) ∈ Subtype.val ⁻¹' O from hxO)
      exact ⟨z, hz, by rw [← hd z (ball_subset_closedBall hz), hzx]⟩
  -- so feet of its points below the height are in the open plus part
  have hfeet : ∀ q ∈ P.cutBelow φ c ε, q ∈ D '' closedBall 0 1 →
      ∀ x ∈ C.feet c ε (connectedComponentIn (P.cutBelow φ c ε) q), 0 < P.sign x.1 := by
    intro q hq hqD x hx
    refine hB.sign_pos_of_component hφ (fun v hv hs => ?_) hx
    set F := connectedComponentIn (P.cutBelow φ c ε) q
    have hFc : IsClosed F := ((hB.isLevelPart_below hφ).exists_isOpen_component (x := q) hq).1
    have hsub : F ⊆ F ∩ D '' closedBall 0 1 := by
      refine subset_of_closed_relOpen isPreconnected_connectedComponentIn subset_rfl
        (hFc.inter hD.isCompact_image.isClosed) hO (Set.ext fun y => ⟨?_, ?_⟩)
        (mem_connectedComponentIn hq) ⟨mem_connectedComponentIn hq, hqD⟩
      · rintro ⟨hy, z, hz, rfl⟩
        refine ⟨hy, (hDO.subset (mem_image_of_mem D (mem_ball_zero_iff.2
          ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h => ?_)))).2⟩
        exact (hrim z (mem_sphere_zero_iff_norm.2 h)).not_ge
          (connectedComponentIn_subset _ _ hy).2
      · exact fun hy => ⟨hy.1, image_mono ball_subset_closedBall
          (hDO.symm.subset ⟨(connectedComponentIn_subset _ _ hy.1).1, hy.2⟩)⟩
    obtain ⟨z, hz, rfl⟩ := (hsub hv).2
    exact absurd hs (not_le.2 (hm hz).2)
  -- an innermost circle at the height
  intro z hz
  by_contra! hlt
  have hHD : ContinuousOn (fun u => P.height (D u)) (closedBall 0 1) :=
    P.continuous_height.comp_continuousOn hD.continuousOn
  obtain ⟨z₀, hz₀, hz₀c⟩ := (convex_closedBall (0 : ℂ) 1).isPreconnected.intermediate_value hz
    (show (1 : ℂ) ∈ closedBall (0 : ℂ) 1 by simp) hHD
    (show c ∈ Icc (P.height (D z)) (P.height (D 1)) from ⟨hlt.le, (hrim 1 (by simp)).le⟩)
  obtain ⟨T, hT, hTD, hTrim, hTball⟩ := Chartwise.exists_innermost_levelDisc (O := univ)
    (G := P.cutHeight φ ε) (H := fun y => P.height y - c) isOpen_univ hcut.contMDiff
    (fun x _ h0 => hB.regular_cutHeight h0) (P.isCompactSide.contMDiff.sub contMDiff_const) hD
    (fun u hu => ⟨trivial, (hm hu).1⟩)
    (fun u hu h0 => (hB.isLevelPart_above hφ).transverse (D u)
      ⟨(hm hu).1, (sub_eq_zero.1 h0).ge⟩ h0)
    (fun u hu h0 => (hrim u hu).ne' (sub_eq_zero.1 h0)) hz₀ (sub_eq_zero.2 hz₀c)
  have hTm : ∀ u ∈ closedBall (0 : ℂ) 1, T u ∈ D '' closedBall 0 1 ∧
      P.cutHeight φ ε (T u) = 0 ∧ 0 < P.cutSign φ (T u) := fun u hu => by
    obtain ⟨v, hv, hvu⟩ := hTD (mem_image_of_mem T hu)
    exact ⟨⟨v, ball_subset_closedBall hv, hvu⟩, hvu ▸ hm (ball_subset_closedBall hv)⟩
  have hT0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have h1S : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hHT : ContinuousOn (fun u => P.height (T u)) (closedBall 0 1) :=
    P.continuous_height.comp_continuousOn hT.continuousOn
  obtain ⟨e⟩ : Nonempty (closedBall (0 : ℂ) 1 ≃ₜ T '' closedBall 0 1) := by
    have hcont : Continuous (Equiv.Set.imageOfInjOn T (closedBall 0 1) hT.injOn) :=
      (continuousOn_iff_continuous_domRestrict.1 hT.continuousOn).subtype_mk _
    exact ⟨hcont.homeoOfEquivCompactToT2⟩
  by_cases hlo : ∀ u ∈ closedBall (0 : ℂ) 1, P.height (T u) ≤ c
  · -- below, a leaf that is a disc
    set F := connectedComponentIn (P.cutBelow φ c ε) (T 0)
    have hTG : MapsTo T (closedBall 0 1) (P.cutBelow φ c ε) := fun u hu =>
      ⟨(hTm u hu).2.1, hlo u hu⟩
    have hTF : MapsTo T (closedBall 0 1) F := fun u hu =>
      hT.isPreconnected_image.subset_connectedComponentIn (mem_image_of_mem T hT0)
        hTG.image_subset (mem_image_of_mem T hu)
    have himg : T '' closedBall 0 1 = F :=
      (hB.isLevelPart_below hφ).image_disc_eq_component hN (hTG hT0) hT hTF
      (fun u hu => by
        show (c - P.height (T u)) * (P.height (T u) - ε / 8) = 0
        rw [sub_eq_zero.1 (hTrim u hu), sub_self, zero_mul])
      fun u hu => mul_ne_zero (fun h => hTball u hu (by linarith))
        (sub_pos.2 (hlow _ (hTm u (ball_subset_closedBall hu)).2.1)).ne'
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, hT0⟩
    have h1 : HasEulerChar F 1 :=
      (hasEulerChar_of_contractible (X := closedBall (0 : ℂ) 1)).of_homeomorph
        (e.trans (Homeomorph.setCongr himg))
    obtain ⟨χ, hχ0, hχ⟩ := hB.eulerChar_component_neg hN hφ hleaf
      (hfeet _ (hTG hT0) (hTm 0 hT0).1) (e := -1) (Or.inr rfl)
      (fun w hw hh => by
        obtain ⟨u, hu, rfl⟩ := himg.symm.subset hw
        linarith [(hB.toIsThin.cutSign_pos_iff_im hφ (hTm u hu).2.1 (by linarith)).1.1
          (hTm u hu).2.2])
      ⟨T 1, hTF (sphere_subset_closedBall h1S), sub_eq_zero.1 (hTrim 1 h1S)⟩
    have := h1.unique hχ
    omega
  · -- above, a disc of the sheet with rim in the open plus part
    push Not at hlo
    obtain ⟨u₀, hu₀, hu₀c⟩ := hlo
    have hu₀b : u₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hu₀).lt_of_ne fun h =>
        hu₀c.ne' (sub_eq_zero.1 (hTrim u₀ (mem_sphere_zero_iff_norm.2 h))))
    have hhi : ∀ u ∈ closedBall (0 : ℂ) 1, c ≤ P.height (T u) := fun u hu => by
      by_contra hlt'
      have hub : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hu).lt_of_ne fun h =>
          hlt' (sub_eq_zero.1 (hTrim u (mem_sphere_zero_iff_norm.2 h))).ge)
      obtain ⟨v, hv, hvc⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value hub hu₀b
        (hHT.mono ball_subset_closedBall)
        (show c ∈ Icc (P.height (T u)) (P.height (T u₀)) from ⟨(not_le.1 hlt').le, hu₀c.le⟩)
      exact hTball v hv (sub_eq_zero.2 hvc)
    set F := connectedComponentIn (P.cutAbove φ c ε) (T 0)
    have hTA : MapsTo T (closedBall 0 1) (P.cutAbove φ c ε) := fun u hu =>
      ⟨(hTm u hu).2.1, hhi u hu⟩
    have hTF : MapsTo T (closedBall 0 1) F := fun u hu =>
      hT.isPreconnected_image.subset_connectedComponentIn (mem_image_of_mem T hT0)
        hTA.image_subset (mem_image_of_mem T hu)
    have himg : T '' closedBall 0 1 = F :=
      (hB.isLevelPart_above hφ).image_disc_eq_component hN (hTA hT0) hT hTF hTrim hTball
    obtain ⟨v, -, hv⟩ := hB.exists_over hφ (hTA hT0)
    refine hnp v (hB.isPlusDisc_of_component hφ (hTA hT0) hv (hTm 0 hT0).2.2
      ⟨(e.trans (Homeomorph.setCongr himg)).symm⟩ fun w hw x hx => ?_)
    obtain ⟨u, hu, rfl⟩ := himg.symm.subset hw
    exact hfeet _ hx.mem_cutBelow (hTm u hu).1 x
      ⟨_, mem_connectedComponentIn hx.mem_cutBelow, hx⟩

/-- The edge of a child with a point above the height is not one part without sutures of Euler
characteristic zero, when no leaf is bad, no disc of the sheet has its rim in the open plus part
and no closed component of the sheet separates. -/
private theorem false_of_edge (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hleaf : P.HasNoBadLeaf φ) (hnp : ∀ y, ¬ C.IsPlusDisc c y)
    (hcompl : ∀ y ∈ P.sheet φ, Disjoint (connectedComponentIn (P.sheet φ) y) P.edge →
      IsConnected (connectedComponentIn (P.sheet φ) y)ᶜ)
    (hne : P.edge.Nonempty) (hQ : P.IsChildOfWidth φ ε P') (hR : P'.rPlus = P'.edge)
    (hE : IsConnected P'.edge) (hχ : eulerCharacteristic P'.edge = 0) {q₀ : N}
    (hq₀ : q₀ ∈ P'.edge) (hq₀c : c < P.height q₀) : False := by
  have hBt := hB.toIsThin
  have hc := hB.height_pos
  have hw := C.width_pos
  obtain ⟨U, hU, hsU, heU⟩ := hQ.2.2.1
  have hedge : P'.edge = {x | P.cutHeight φ ε x = 0} ∩ U := Set.ext fun x =>
    ⟨fun h => ⟨(hQ.edge_eq.subset h).2, hsU (show 0 ≤ P'.height x from h.ge)⟩,
      fun h => show P'.height x = 0 by rw [heU h.2]; exact h.1⟩
  have hEc : IsClosed P'.edge := P'.isCompact_edge.isClosed
  have hstay : ∀ {L : Set N}, L ⊆ {x | P.cutHeight φ ε x = 0} → ∀ {w}, w ∈ L → w ∈ P'.edge →
      connectedComponentIn L w ⊆ P'.edge := fun hL _ hw hwE =>
    subset_of_closed_relOpen isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans hL) hEc hU hedge (mem_connectedComponentIn hw) hwE
  -- there are no sutures
  have hpos : ∀ w ∈ P'.edge, 0 < P.cutSign φ w := by
    intro w hw
    refine lt_of_le_of_ne (hQ.rPlus_eq.subset (hR.symm.subset hw)).2 fun h0 => ?_
    have hs : w ∈ P'.sutures := hQ.sutures_eq.symm.subset ⟨hw, h0.symm⟩
    obtain ⟨V, hV, S, hSE, -, hSneg, -, hcl⟩ := P'.exists_nhds_isPreconnected_part (a := -1)
      (by simp) hs
    obtain ⟨v, hv⟩ : S.Nonempty := (closure_nonempty_iff (s := S)).1
      ⟨w, hcl w (mem_of_mem_nhds hV) hs.1 (by rw [hs.2, mul_zero])⟩
    linarith [(hR.superset (hSE hv)).2, hSneg v hv]
  have hfeet : ∀ w ∈ P'.edge, ∀ x, C.IsFootOf c ε x w → 0 < P.sign x.1 := fun w hw x hx =>
    hB.sign_pos_of_component hφ (z₀ := w)
      (fun v hv hs => absurd hs (not_le.2 (hpos v
        (hstay (fun y hy => hy.1) hx.mem_cutBelow hw hv))))
      ⟨w, mem_connectedComponentIn hx.mem_cutBelow, hx⟩
  have hLa := hB.isLevelPart_above hφ
  have hLb := hB.isLevelPart_below hφ
  -- no part below
  have habove : ∀ w ∈ P'.edge, c < P.height w := by
    by_contra! hlo
    obtain ⟨w₁, hw₁, hw₁c⟩ := hlo
    have htop : ∀ w ∈ P'.edge, P.height w ≤ c →
        ∃ v ∈ connectedComponentIn (P.cutBelow φ c ε) w, P.height v = c := by
      intro w hw hh
      by_contra! hno
      have hwG : w ∈ P.cutBelow φ c ε := ⟨(hedge.subset hw).1, hh⟩
      obtain ⟨hcl, V, hV, hFV⟩ := hLb.exists_isOpen_component (x := w) hwG
      refine ((connectedComponentIn_subset _ _ (subset_of_closed_relOpen hE.isPreconnected
        (fun y hy => (hedge.subset hy).1) hcl
        (hV.inter (isOpen_lt P.continuous_height (continuous_const (y := c)))) (Set.ext fun y => ?_)
        hw (mem_connectedComponentIn hwG) hq₀)).2).not_gt hq₀c
      exact ⟨fun hy => ⟨(connectedComponentIn_subset _ _ hy).1, (hFV.subset hy).2,
          lt_of_le_of_ne (connectedComponentIn_subset _ _ hy).2 (hno y hy)⟩,
        fun hy => hFV.symm.subset ⟨⟨hy.1, (show P.height y < c from hy.2.2).le⟩, hy.2.1⟩⟩
    obtain ⟨v₁, hv₁, hv₁c⟩ := htop w₁ hw₁ hw₁c
    have hv₁E : v₁ ∈ P'.edge :=
      hstay (L := P.cutBelow φ c ε) (fun y hy => hy.1) ⟨(hedge.subset hw₁).1, hw₁c⟩ hw₁ hv₁
    have hbelow : ∀ w ∈ P'.edge, P.height w ≤ c →
        ∃ χ, χ < 0 ∧ HasEulerChar (connectedComponentIn (P.cutBelow φ c ε) w) χ := by
      intro w hw hh
      have hsub : connectedComponentIn (P.cutBelow φ c ε) w ⊆ P'.edge :=
        hstay (fun y hy => hy.1) ⟨(hedge.subset hw).1, hh⟩ hw
      exact hB.eulerChar_component_neg hN hφ hleaf
        (fun x ⟨v, hv, hx⟩ => hfeet v (hsub hv) x hx) (e := -1) (Or.inr rfl)
        (fun v hv hvc => by
          linarith [(hBt.cutSign_pos_iff_im hφ (hedge.subset (hsub hv)).1 (by linarith)).1.1
            (hpos v (hsub hv))]) (htop w hw hh)
    obtain ⟨b, hb, hb0⟩ := hLa.exists_hasEulerChar_nonpos hN
      (S := P'.edge ∩ {w | c ≤ P.height w})
      (hEc.inter (isClosed_le continuous_const P.continuous_height)) hU
      (Set.ext fun w => ⟨fun h => ⟨⟨(hedge.subset h.1).1, h.2⟩, (hedge.subset h.1).2⟩,
        fun h => ⟨hedge.symm.subset ⟨h.1.1, h.2⟩, h.1.2⟩⟩) fun w hw => by
      have hwA : w ∈ P.cutAbove φ c ε := ⟨(hedge.subset hw.1).1, hw.2⟩
      obtain ⟨χ, hχ', hon, -⟩ := hLa.exists_hasEulerChar_component hN (x := w) hwA
      refine ⟨χ, hχ', not_lt.1 fun hpos' => ?_⟩
      obtain ⟨u, hu, huc⟩ : ∃ u ∈ connectedComponentIn (P.cutAbove φ c ε) w, P.height u = c := by
        by_contra! hno
        obtain ⟨hcl, V, hV, hFV⟩ := hLa.exists_isOpen_component (x := w) hwA
        refine hno v₁ (subset_of_closed_relOpen hE.isPreconnected
          (fun y hy => (hedge.subset hy).1) hcl
          (hV.inter (isOpen_lt (continuous_const (y := c)) P.continuous_height))
          (Set.ext fun y => ?_) hw.1 (mem_connectedComponentIn hwA) hv₁E) hv₁c
        exact ⟨fun hy => ⟨(connectedComponentIn_subset _ _ hy).1, (hFV.subset hy).2,
            lt_of_le_of_ne (connectedComponentIn_subset _ _ hy).2 (hno y hy).symm⟩,
          fun hy => hFV.symm.subset ⟨⟨hy.1, (show c < P.height y from hy.2.2).le⟩, hy.2.1⟩⟩
      obtain ⟨v, -, hv⟩ := hB.exists_over hφ hwA
      exact hnp v (hB.isPlusDisc_of_component hφ hwA hv (hpos w hw.1)
        ((hon ⟨u, hu, sub_eq_zero.2 huc⟩).2 hpos')
        fun q hq x hx => hfeet q (hstay (fun y hy => hy.1) hwA hw.1 hq) x hx)
    obtain ⟨a, a₀, ha, ha₀, haa⟩ := hLb.exists_hasEulerChar_le_component hN
      (S := P'.edge ∩ {w | P.height w ≤ c})
      (hEc.inter (isClosed_le P.continuous_height continuous_const)) hU
      (Set.ext fun w => ⟨fun h => ⟨⟨(hedge.subset h.1).1, h.2⟩, (hedge.subset h.1).2⟩,
        fun h => ⟨hedge.symm.subset ⟨h.1.1, h.2⟩, h.1.2⟩⟩) (y₀ := w₁) ⟨hw₁, hw₁c⟩
      fun w hw _ => (hbelow w hw.1 hw.2).imp fun χ h => ⟨h.2, h.1.le⟩
    obtain ⟨χ₁, hχ₁0, hχ₁⟩ := hbelow w₁ hw₁ hw₁c
    have hab := ((hB.isLevelSplit hφ hEc hU hedge).hasEulerChar ha hb).eulerCharacteristic_eq
    rw [hχ] at hab
    have := hχ₁.unique ha₀
    omega
  -- so it is a copy of a component of the sheet
  have hq₀A : q₀ ∈ P.cutAbove φ c ε := ⟨(hedge.subset hq₀).1, hq₀c.le⟩
  set Kp := connectedComponentIn (P.cutAbove φ c ε) q₀
  have hKp : Kp = P'.edge := (hstay (fun y hy => hy.1) hq₀A hq₀).antisymm
    (hE.isPreconnected.subset_connectedComponentIn hq₀
      fun y hy => ⟨(hedge.subset hy).1, (habove y hy).le⟩)
  obtain ⟨y₀, hy₀, hy₀q⟩ := hB.exists_over hφ hq₀A
  set K := connectedComponentIn (P.sheetAbove φ c) y₀
  obtain ⟨e, he⟩ : ∃ e : Kp ≃ₜ K, ∀ w, C.IsOver (e w).1 w.1 ∧
      (P.height (e w).1 = c ↔ P.height w.1 = c) ∧ 0 < P.cutSign φ q₀ * P.cutSign φ w.1 :=
    hB.exists_homeomorph_component hφ hq₀A hy₀q
  have hKc : ∀ v ∈ K, c < P.height v := fun v hv => by
    refine lt_of_le_of_ne (connectedComponentIn_subset _ _ hv).2 fun h => ?_
    have h1 := (he (e.symm ⟨v, hv⟩)).2.1
    rw [e.apply_symm_apply] at h1
    exact (habove _ (hKp.subset (e.symm ⟨v, hv⟩).2)).ne' (h1.1 h.symm)
  have h4 := hB.four_mul_height_le
  obtain ⟨ρ, hρc, hρm, hρe, -⟩ := C.exists_retraction hφ hc (by linarith [C.depth_pos])
  set S := connectedComponentIn (P.sheet φ) y₀
  have hSK : S = K := by
    refine Subset.antisymm (fun v hv => ?_)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hy₀) fun w hw => (connectedComponentIn_subset _ _ hw).1)
    have hρS : ∀ w ∈ S, ρ w ∈ K := fun w hw =>
      (isPreconnected_connectedComponentIn.image ρ (hρc.mono (connectedComponentIn_subset _ _))
        ).subset_connectedComponentIn (F := P.sheetAbove φ c)
        ⟨y₀, mem_connectedComponentIn hy₀.1, hρe hy₀⟩
        (image_subset_iff.2 fun u hu => hρm (connectedComponentIn_subset _ _ hu))
        (mem_image_of_mem ρ hw)
    have hge : ∀ w ∈ S, c ≤ P.height w → w ∈ K := fun w hw hh => by
      have h := hρS w hw
      rwa [hρe ⟨connectedComponentIn_subset _ _ hw, hh⟩] at h
    refine hge v hv (not_lt.1 fun hlt => ?_)
    obtain ⟨w, hwS, hwc⟩ := isPreconnected_connectedComponentIn.intermediate_value hv
      (mem_connectedComponentIn hy₀.1) P.continuous_height.continuousOn
      (show c ∈ Icc (P.height v) (P.height y₀) from ⟨hlt.le, hy₀.2⟩)
    exact (hKc w (hge w hwS hwc.ge)).ne' hwc
  have hSc := hcompl y₀ hy₀.1 (disjoint_left.2 fun v hv (hv0 : P.height v = 0) => by
    linarith [hKc v (hSK ▸ hv)])
  have hKcomp : IsCompact K := by
    have : CompactSpace Kp := isCompact_iff_compactSpace.1 (hKp ▸ P'.isCompact_edge)
    exact isCompact_iff_compactSpace.2 e.compactSpace
  set K' : Set {l // l ∈ P.sheet φ ∧ 0 < P.height l} := Subtype.val ⁻¹' K
  have hK'c : IsCompact K' := Subtype.isCompact_iff.2 (by
    rwa [image_preimage_eq_of_subset]
    intro v hv
    exact ⟨⟨v, (connectedComponentIn_subset _ _ hv).1, hc.trans (hKc v hv)⟩, rfl⟩)
  have hK'o : IsOpen K' := by
    have := hB.locallyConnectedSpace_sheetAbove hφ
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨y₀, hy₀⟩ : P.sheetAbove φ c)))
    have hKO : K = P.sheetAbove φ c ∩ O := by
      rw [show K = Subtype.val '' connectedComponent (⟨y₀, hy₀⟩ : P.sheetAbove φ c) from
        connectedComponentIn_eq_image hy₀, ← hOe, Subtype.image_preimage_coe]
    rw [show K' = Subtype.val ⁻¹' (O ∩ {v | c < P.height v}) from Set.ext fun l =>
      ⟨fun h => ⟨(hKO.subset h).2, hKc _ h⟩,
        fun h => hKO.symm.subset ⟨⟨l.2.1, (show c < P.height l.1 from h.2).le⟩, h.1⟩⟩]
    exact (hO.inter (isOpen_lt continuous_const P.continuous_height)).preimage
      continuous_subtype_val
  have hband : ∀ l ∈ K', ∀ s, c ≤ P.height (C.sheetBand (l, s)) := fun l hl s =>
    ((IsThin.le_height_sheetBand_iff (by linarith [C.depth_pos]) l s).1).2 (hKc _ hl).le
  have hfar : ∀ l ∈ K', ∀ s : Ioo (-1 : ℝ) 1, 1 / 2 ≤ |s.1| →
      0 < P.cutHeight φ ε (C.sheetBand (l, s)) := by
    intro l hl s hs
    have h1 := sq_im_le_normSq_sub_one (φ (C.sheetBand (l, s)))
    rw [C.im_sheetBand, mul_pow] at h1
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ s.1 ^ 2 := by
      rw [← sq_abs s.1]
      exact pow_le_pow_left₀ (by norm_num) hs 2
    have h3 : C.width ^ 2 / 4 ≤ Piece.cutGauge φ (C.sheetBand (l, s)) := by
      rw [Piece.cutGauge]
      nlinarith [h1, h2, sq_nonneg C.width]
    show 0 < Piece.cutGauge φ (C.sheetBand (l, s)) * P.height (C.sheetBand (l, s)) - ε
    nlinarith [mul_le_mul h3 (hband l hl s) hc.le (le_trans (by positivity) h3), hB.width_height,
      hB.width_pos]
  -- points of the negative side over it on the cut are in the edge of the child
  have honcut : ∀ l ∈ K', ∀ s : Ioo (-1 : ℝ) 1, s.1 < 0 →
      P.cutHeight φ ε (C.sheetBand (l, s)) = 0 → C.sheetBand (l, s) ∈ P'.edge := by
    intro l hl s hs h0
    have hA : C.sheetBand (l, s) ∈ P.cutAbove φ c ε := ⟨h0, hband l hl s⟩
    have him : (φ (C.sheetBand (l, s))).im < 0 := by
      rw [C.im_sheetBand]
      exact mul_neg_of_pos_of_neg hw hs
    refine hKp.subset (hB.mem_component_of_over hφ hq₀A hA hy₀q ⟨l, s, rfl, rfl⟩ hl
      (mul_pos (hpos q₀ hq₀) ((hBt.cutSign_pos_iff_im hφ h0 (by linarith [hA.2])).1.2 him)))
  let a : Ioo (-1 : ℝ) 1 := ⟨-(1 / 2), by norm_num⟩
  let o : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have ha : (a : ℝ) = -(1 / 2) := rfl
  have hcutc : Continuous (P.cutHeight φ ε) :=
    P.continuous_cutHeight hφ.contMDiff.continuous ε
  -- the child and the band beside it
  set A := P'.side ∪ (C.sheetBand '' (K' ×ˢ Icc a o) ∩ {x | P.cutHeight φ ε x ≤ 0})
  set V := (U ∩ {x | 0 < P.cutHeight φ ε x}) ∪
    ((U ∪ {x | P.cutHeight φ ε x < 0}) ∩ C.sheetBand '' (K' ×ˢ Ioo a o))
  have hV : IsOpen V := (hU.inter (isOpen_lt continuous_const hcutc)).union
    ((hU.union (isOpen_lt hcutc continuous_const)).inter
      (C.isOpenEmbedding_sheetBand.isOpenMap _ (hK'o.prod isOpen_Ioo)))
  have hA : IsClosed A := P'.isCompact_side.isClosed.union
    (((hK'c.prod (Subtype.isCompact_iff.2 (by
      rw [image_subtype_val_Icc]; exact isCompact_Icc))).image
      C.isOpenEmbedding_sheetBand.continuous).isClosed.inter (isClosed_le hcutc continuous_const))
  have hside : ∀ {x}, x ∈ U → 0 ≤ P.cutHeight φ ε x → x ∈ P'.side := fun {x} hx h =>
    show 0 ≤ P'.height x by rwa [heU hx]
  have hVA : V ⊆ A \ S := by
    rintro x (⟨hxU, hx⟩ | ⟨hxU, ⟨l, s⟩, ⟨hl, hs⟩, rfl⟩)
    · exact ⟨.inl (hside hxU (le_of_lt hx)), fun h =>
        (hQ.side_subset (hside hxU (le_of_lt hx))).2 (connectedComponentIn_subset _ _ h)⟩
    refine ⟨?_, fun h => ?_⟩
    · rcases le_or_gt (P.cutHeight φ ε (C.sheetBand (l, s))) 0 with h | h
      · exact .inr ⟨⟨(l, s), ⟨hl, hs.1.le, hs.2.le⟩, rfl⟩, h⟩
      · exact .inl (hside (hxU.resolve_right fun h' => lt_asymm h h') h.le)
    · have h1 := C.im_sheetBand l s
      rw [(connectedComponentIn_subset _ _ h).2, Complex.one_im] at h1
      exact (show s.1 < 0 from hs.2).ne
        ((mul_eq_zero.1 h1.symm).resolve_left hw.ne')
  have hAV : A \ S ⊆ V := by
    rintro x ⟨hx | ⟨⟨⟨l, s⟩, ⟨hl, hs⟩, rfl⟩, hx0⟩, hxS⟩
    · rcases (show 0 ≤ P.cutHeight φ ε x from hQ.cutHeight_nonneg hx).lt_or_eq with h | h
      · exact .inl ⟨hsU hx, h⟩
      have hxE : x ∈ P'.edge := hQ.edge_eq.symm.subset ⟨hx, h.symm⟩
      obtain ⟨⟨l, s, hl, rfl⟩, -⟩ := he ⟨x, hKp.symm.subset hxE⟩
      have hlK : l ∈ K' := show l.1 ∈ K from hl ▸ (e _).2
      have him := (hBt.cutSign_pos_iff_im hφ h.symm (by linarith [habove _ hxE])).1.1 (hpos _ hxE)
      rw [C.im_sheetBand] at him
      have hs0 : s.1 < 0 := neg_of_mul_neg_right him hw.le
      have hsa : a.1 < s.1 := by
        by_contra hle
        exact (hfar l hlK s (by rw [abs_of_neg hs0]; rw [ha] at hle; linarith [not_lt.1 hle])).ne h
      exact .inr ⟨.inl (hsU hx), (l, s), ⟨hlK, hsa, hs0⟩, rfl⟩
    · have hs0 : s.1 < 0 := lt_of_le_of_ne hs.2 fun h => hxS (by
        rw [show s = ⟨0, by norm_num⟩ from Subtype.ext h, C.sheetBand_zero, hSK]
        exact hl)
      have hsa : a.1 < s.1 := lt_of_le_of_ne hs.1 fun h => by
        have := hfar l hl s (le_of_eq (by
          rw [← h, ha]; norm_num))
        exact this.not_ge hx0
      refine .inr ⟨?_, (l, s), ⟨hl, hsa, hs0⟩, rfl⟩
      rcases (show P.cutHeight φ ε (C.sheetBand (l, s)) ≤ 0 from hx0).lt_or_eq with h | h
      · exact .inr h
      · exact .inl (hsU (show 0 ≤ P'.height _ from (honcut l hl s hs0 h).ge))
  have hall : Sᶜ ⊆ V := by
    refine hSc.isPreconnected.subset_left_of_subset_union hV hA.isOpen_compl
      (disjoint_compl_right.mono_left (hVA.trans sdiff_subset))
      (fun x hx => (em (x ∈ A)).imp (fun h => hAV ⟨h, hx⟩) id) ?_
    have hq : q₀ ∉ S := fun h => (hQ.side_subset (show 0 ≤ P'.height q₀ from hq₀.ge)).2
      (connectedComponentIn_subset _ _ h)
    exact ⟨q₀, hq, hAV ⟨.inl (show 0 ≤ P'.height q₀ from hq₀.ge), hq⟩⟩
  obtain ⟨x, hx⟩ := hne
  have hx0 : P.height x = 0 := hx
  have hxS : x ∉ S := fun h => by linarith [hKc x (hSK ▸ h)]
  rcases (hVA (hall hxS)).1 with h | ⟨⟨⟨l, s⟩, ⟨hl, -⟩, rfl⟩, -⟩
  · exact (hQ.side_subset h).1.ne' hx0
  · linarith [hband l hl s]

end CutCollar.Bounds.IsFine

namespace Piece

/-- A disc in the piece with rim in the sheet and the rest off it, near the rim on the negative
side, has the rim of a disc in the sheet. -/
private theorem exists_disc_sheet_of_side (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hcompl : ∀ y ∈ P.sheet φ, Disjoint (connectedComponentIn (P.sheet φ) y) P.edge →
      IsConnected (connectedComponentIn (P.sheet φ) y)ᶜ)
    (hleaf : P.HasNoBadLeaf φ)
    (ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ Q, P.IsChildOfWidth φ δ Q → Q.IsTaut)
    (hne : P.rMinus.Nonempty) {f : ℂ → N} (hf : IsDiscMap f)
    (hm : MapsTo f (closedBall 0 1) {x | 0 < P.height x})
    (hball : MapsTo f (ball 0 1) (P.sheet φ)ᶜ) (hb : MapsTo f (sphere 0 1) (P.sheet φ))
    (hside : ∃ r < 1, ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ < 1 → (φ (f z)).im < 0) :
    ∃ D, IsDiscMap D ∧ MapsTo D (closedBall 0 1) (P.sheet φ) ∧
      D '' sphere 0 1 = f '' sphere 0 1 := by
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨r, hr, s, hs, hband⟩ :=
    CutCollar.exists_annulus (C := C) hφ hf.continuousOn hm hball hb
  obtain rfl : s = -1 := by
    refine hs.resolve_left fun h1 => ?_
    obtain ⟨r', hr', hneg⟩ := hside
    have hn : ‖((max r r' : ℝ) : ℂ)‖ = max r r' := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_of_le_left hr.1.le)]
    have h := (hband _ (hn.symm ▸ le_max_left _ _) (hn.trans_le (max_le hr.2.le hr'.le))).2
      (hn.trans_lt (max_lt hr.2 hr'))
    rw [h1, one_mul] at h
    exact lt_asymm h (hneg _ (hn.symm ▸ le_max_right _ _) (hn.trans_lt (max_lt hr.2 hr')))
  -- the height and the width
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c₁, hc₁, hnp⟩ := C.exists_forall_not_isPlusDisc hN hφ hleaf ht hne
  obtain ⟨c₂, hc₂, hfine⟩ := B.exists_isFine hφ
  obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one) (P.continuous_height.comp_continuousOn hf.continuousOn)
  have hmz : 0 < P.height (f z₁) := hm hz₁
  set c := min (min c₁ c₂) (P.height (f z₁) / 2)
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (half_pos hmz)
  have hH : ∀ z ∈ closedBall (0 : ℂ) 1, c < P.height (f z) := fun z hz =>
    lt_of_lt_of_le ((min_le_right _ _).trans_lt (half_lt_self hmz)) (hmin hz)
  obtain ⟨ε₀, hε₀, hfε⟩ := hfine c ⟨hc, (min_le_left _ _).trans (min_le_right _ _)⟩
  have hsmall : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
  obtain ⟨z₂, hz₂, hmin₂⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMinOn
    (nonempty_closedBall.2 hr.1.le)
    (((contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height).comp_continuousOn
      (hf.continuousOn.mono (hsmall.trans ball_subset_closedBall)))
  have hμ : 0 < cutGauge φ (f z₂) * P.height (f z₂) := by
    refine mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 fun h => ?_))
      (hm (ball_subset_closedBall (hsmall hz₂)))
    exact hball (hsmall hz₂) ⟨(hm (ball_subset_closedBall (hsmall hz₂))).le, h⟩
  obtain ⟨ε, htaut, hε⟩ := (ht.and (Ioc_mem_nhdsGT (lt_min hε₀ (half_pos hμ)))).exists
  have hε' := le_min_iff.1 hε.2
  have hB := hfε ε ⟨hε.1, hε'.1⟩
  -- the lift and its child
  obtain ⟨F, hFc, hFi, hFm, hFs⟩ := hB.exists_lifted_disc hφ hf hH hb hr
    (fun z h1 h2 => ⟨(hband z h1 h2).1, fun h3 => by linarith [(hband z h1 h2).2 h3]⟩)
    fun z hz => lt_of_lt_of_le (hε'.2.trans_lt (half_lt_self hμ)) (hmin₂ hz)
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨Q, hQ, hQs⟩ := hφ.exists_isChildOfWidth hB.admissible (hFm h0)
  have hFQ : MapsTo F (closedBall 0 1) Q.side := fun z hz => by
    rw [hQs]
    exact ((convex_closedBall (0 : ℂ) 1).isPreconnected.image F hFc).subset_connectedComponentIn
      (mem_image_of_mem F h0) hFm.image_subset (mem_image_of_mem F hz)
  have hFE : ∀ z ∈ sphere (0 : ℂ) 1, F z ∈ Q.edge := fun z hz =>
    hQ.edge_eq.symm.subset ⟨hFQ (sphere_subset_closedBall hz), (hFs z hz).1.1⟩
  obtain ⟨D, hD, hDm, hDrim⟩ | ⟨hR, hE, hχ⟩ := (htaut Q hQ).exists_disc_rPlus hN hFc hFi hFQ
    fun z hz => ⟨hQ.rPlus_eq.symm.subset ⟨hFE z hz, (hFs z hz).2.1.le⟩,
      fun h => (hFs z hz).2.1.ne' (hQ.sutures_eq.subset h).2⟩
  · have hDpos : MapsTo D (closedBall 0 1) {x | P.cutHeight φ ε x = 0 ∧ 0 < P.cutSign φ x} := by
      intro z hz
      obtain ⟨hzR, hzS⟩ := hDm hz
      have hzR' := hQ.rPlus_eq.subset hzR
      exact ⟨(hQ.edge_eq.subset hzR'.1).2, lt_of_le_of_ne hzR'.2 fun h =>
        hzS (hQ.sutures_eq.symm.subset ⟨hzR'.1, h.symm⟩)⟩
    have hnp' := hnp c ⟨hc, (min_le_left _ _).trans (min_le_left _ _)⟩
    have hge := hB.le_height_of_disc hN hφ hleaf hnp' hD hDpos fun u hu => by
      obtain ⟨v, hv, hvu⟩ := hDrim.subset (mem_image_of_mem D hu)
      exact hvu ▸ (hFs v hv).2.2.2
    obtain ⟨E, hE, -⟩ := hB.exists_copy_sign hφ (a := 1) one_ne_zero
    classical
    let g : ℂ → N := fun z =>
      if h : D z ∈ {x | x ∈ P.cutAbove φ c ε ∧ 0 < 1 * P.cutSign φ x} then (E ⟨D z, h⟩).1
      else D z
    have hDA : MapsTo D (closedBall 0 1) {x | x ∈ P.cutAbove φ c ε ∧ 0 < 1 * P.cutSign φ x} :=
      fun z hz => ⟨⟨(hDpos hz).1, hge z hz⟩, by rw [one_mul]; exact (hDpos hz).2⟩
    have hg : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), g z = (E ⟨D z, hDA hz⟩).1 := fun z hz =>
      dif_pos (hDA hz)
    refine ⟨g, ⟨?_, fun z hz w hw h => ?_⟩, fun z hz => ?_, ?_⟩
    · exact continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp
        (E.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 hD.continuousOn).subtype_mk
          fun z => hDA z.2))).congr fun z => (hg z.1 z.2).symm)
    · rw [hg z hz, hg w hw] at h
      exact hD.injOn hz hw (congrArg Subtype.val (E.injective (Subtype.ext h)))
    · rw [hg z hz]
      exact (E _).2.1
    · have hover : ∀ z ∈ sphere (0 : ℂ) 1, ∀ u ∈ sphere (0 : ℂ) 1, D z = F u → g z = f u :=
        fun z hz u hu h => by
          rw [hg z (sphere_subset_closedBall hz)]
          refine (hE _).eq ?_
          show C.IsOver (f u) (D z)
          rw [h]
          exact (hFs u hu).2.2.1
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨u, hu, hu'⟩ := hDrim.subset (mem_image_of_mem D hz)
        exact ⟨u, hu, (hover z hz u hu hu'.symm).symm⟩
      · rintro _ ⟨u, hu, rfl⟩
        obtain ⟨z, hz, hz'⟩ := hDrim.symm.subset (mem_image_of_mem F hu)
        exact ⟨z, hz, hover z hz u hu hz'⟩
  · exact (hB.false_of_edge hN hφ hleaf (hnp c ⟨hc, (min_le_left _ _).trans (min_le_left _ _)⟩)
      hcompl (hne.mono fun x hx => hx.1) hQ hR hE hχ (hFE 1 (by simp))
      (hFs 1 (by simp)).2.2.2).elim

/-- The sheet of a taut cut is incompressible: the rim of a disc in the piece that meets the sheet
in the rim only bounds a disc in the sheet. -/
theorem IsTautCut.exists_disc_sheet (hN : IsOrientableManifold 3 N) (h : P.IsTautCut φ)
    {f : ℂ → N} (hf : IsDiscMap f) (hm : MapsTo f (closedBall 0 1) {x | 0 < P.height x})
    (hball : MapsTo f (ball 0 1) (P.sheet φ)ᶜ) (hb : MapsTo f (sphere 0 1) (P.sheet φ)) :
    ∃ D, IsDiscMap D ∧ MapsTo D (closedBall 0 1) (P.sheet φ) ∧
      D '' sphere 0 1 = f '' sphere 0 1 := by
  obtain ⟨C⟩ := h.isSheet.nonempty_cutCollar
  obtain ⟨r, hr, e, rfl | rfl, hband⟩ :=
    CutCollar.exists_annulus (C := C) h.isSheet hf.continuousOn hm hball hb
  swap
  · exact exists_disc_sheet_of_side hN h.isSheet h.isConnected_compl h.hasNoBadLeaf
      h.eventually_taut h.rMinus_nonempty hf hm hball hb
      ⟨r, hr.2, fun z h1 h2 => by linarith [(hband z h1 h2.le).2 h2]⟩
  have := exists_disc_sheet_of_side (P := P.neg) (φ := starRingEnd ℂ ∘ φ) hN h.isSheet.neg
    (by rw [sheet_neg]; exact h.isConnected_compl) h.hasNoBadLeaf.neg
    (eventually_isTaut_neg h.isSheet h.eventually_taut)
    (by rw [rMinus_neg]; exact h.rPlus_nonempty) hf hm
    (by rw [sheet_neg]; exact hball) (by rw [sheet_neg]; exact hb)
    ⟨r, hr.2, fun z h1 h2 => by
      simp only [comp_apply, Complex.conj_im]
      linarith [(hband z h1 h2.le).2 h2]⟩
  rwa [sheet_neg] at this

end Piece

end Canon.Sutured

end
