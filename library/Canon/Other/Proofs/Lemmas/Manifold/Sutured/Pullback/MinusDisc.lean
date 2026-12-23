import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Pushed
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CutComponents
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.LevelComponent
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerLines

/-!
# The disc of a minus part over a disc of the sheet

Over a disc component of the sheet above the height whose rim is in the open plus part, the minus
part of a fine cut has a component that is the copy of the disc with a collar below the height, so
again a disc.

## Main results

* `Canon.Sutured.Piece.nonempty_homeomorph_disc_rMinus`
* `Canon.Sutured.CutCollar.Bounds.IsFine.exists_disc_rMinus`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}

/-- A component of `R₋` without spheres of positive Euler characteristic is a disc. -/
theorem Piece.nonempty_homeomorph_disc_rMinus (hN : IsOrientableManifold 3 N)
    (hfree : SphereFree P.rMinus) {x : N} (hx : x ∈ P.rMinus) {χ : ℤ}
    (hχ : HasEulerChar (connectedComponentIn P.rMinus x) χ) (hpos : 0 < χ) :
    Nonempty (connectedComponentIn P.rMinus x ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨g, hg, ⟨e⟩⟩ := P.exists_isCompetitor_part (a := 1) abs_one (R := P.rMinus)
    (by ext; simp [rMinus]) hfree
  have hL : IsLevelPart (P.side ∩ g ⁻¹' {0}) univ P.height g :=
    { isCompactSide := P.isCompactSide
      contMDiff := hg.contMDiff
      isOpen := isOpen_univ
      eq := Set.ext fun y => ⟨fun h => ⟨trivial, h.1, h.2⟩, fun h => h.2⟩
      isCompact := P.isCompact_side.inter_right
        (isClosed_singleton.preimage hg.contMDiff.continuous)
      regular := fun y hy => hg.regular y hy.1 hy.2
      transverse := fun y hy h0 => surjective_mfderiv_swap_pair
        (hg.contMDiff.mdifferentiableAt (by simp))
        (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hg.transverse y h0 hy.2) }
  obtain ⟨d, -⟩ := exists_homeomorph_connectedComponentIn e.symm hx
  obtain ⟨a, ha, hon, hoff⟩ := hL.exists_hasEulerChar_component hN (e.symm ⟨x, hx⟩).2
  obtain rfl := (hχ.of_homeomorph d).unique ha
  by_cases hy : ∃ y ∈ connectedComponentIn (P.side ∩ g ⁻¹' {0}) (e.symm ⟨x, hx⟩).1, P.height y = 0
  · exact ⟨d.trans ((hon hy).2 hpos).some⟩
  · push Not at hy
    exact absurd (hoff hy ⟨fun s => (hfree x hx).false (d.trans s)⟩) hpos.not_ge

namespace CutCollar.Bounds.IsFine

variable {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ} (hB : B.IsFine c ε)
include hB

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The cut suture function is positive exactly where the suture function exceeds the level. -/
theorem cutSign_pos_iff {z : N} (hz : P.cutHeight φ ε z = 0) :
    0 < P.cutSign φ z ↔ crossLevel φ ε z < P.sign z := by
  have hD : 0 < Piece.cutGauge φ z := by
    refine lt_of_le_of_ne (Complex.normSq_nonneg _) fun h => hB.width_pos.ne ?_
    rw [← sub_eq_zero.1 hz, ← show (0 : ℝ) = Piece.cutGauge φ z from h, zero_mul]
  rw [hB.cutSign_eq hz, mul_pos_iff_of_pos_left hD, sub_pos]

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Beside a rim point of positive suture function the positive part of the cut suture function is
closed away from the rim. -/
theorem cutSign_pos_right (hφ : P.IsSheet φ) {l : P.rim φ} (hσ : 0 < P.sign l.1)
    {s s' t t' : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε (C.window (l, s)) t) (h' : IsOnCut C c ε (C.window (l, s')) t')
    (hs : s.1 ≤ s'.1) (hpos : 0 < s.1)
    (hc : 0 < P.cutSign φ (C.collar (C.window (l, s), t))) :
    0 < P.cutSign φ (C.collar (C.window (l, s'), t')) := by
  have hε := hB.width_pos
  have hpos' : 0 < s'.1 := hpos.trans_le hs
  have hss : |s.1| ≤ |s'.1| := by rw [abs_of_pos hpos, abs_of_pos hpos']; exact hs
  have hq : ∀ {r r' : Ioo (-1 : ℝ) 1}, 0 < r.1 → 0 ≤ r'.1 →
      crossLevel φ ε (C.collar (C.window (l, r), r')) =
        ε * |(φ (C.window (l, r)).1).im| / Piece.cutGauge φ (C.window (l, r)).1 ^ 2 := by
    intro r r' hr hr'
    rw [crossLevel_eq_of_mem ⟨_, rfl⟩ hr', C.im_window, abs_of_pos (mul_pos C.width_pos hr)]
  have h0 : ∀ {x : P.edge} {r : Ioo (-1 : ℝ) 1}, IsOnCut C c ε x r →
      P.cutHeight φ ε (C.collar (x, r)) = 0 := fun {x r} hr =>
    (show C.IsFootOf c ε x _ from ⟨r, hr, rfl⟩).mem_cutBelow.1
  rw [hB.cutSign_pos_iff (h0 h), hq hpos h.pos.le] at hc
  rw [hB.cutSign_pos_iff (h0 h'), hq hpos' h'.pos.le]
  have hmono := hB.level_antitone hφ (l := l) hpos.ne' hss
  rcases lt_or_ge |P.sign l.1| C.margin with hl | hl
  · rw [C.sign_collar_window_eq s t hl] at hc
    rw [C.sign_collar_window_eq s' t' hl]
    linarith
  rw [abs_of_pos hσ] at hl
  by_cases hp : C.margin / 2 ≤
      ε * |(φ (C.window (l, s')).1).im| / Piece.cutGauge φ (C.window (l, s')).1 ^ 2
  · have := abs_le.1
      (hB.abs_sign_sub_le hφ h h' (mul_pos hpos hpos') hss (IsThin.cube_im_le hφ hε hpos'.ne' hp))
    linarith
  · linarith [C.half_margin_le_sign s' t' hl]

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Far from a rim point of suture function above the outer levels the cut suture function is
positive. -/
theorem cutSign_pos_outer (hφ : P.IsSheet φ) {l : P.rim φ}
    (hσ : 4 * ε / C.width ^ 3 < P.sign l.1) {s t : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε (C.window (l, s)) t) (hs : 3 / 4 ≤ s.1) :
    0 < P.cutSign φ (C.collar (C.window (l, s), t)) := by
  have hε := hB.width_pos
  have hw := C.width_pos
  rw [hB.cutSign_pos_iff (show C.IsFootOf c ε (C.window (l, s)) _ from ⟨t, h, rfl⟩).mem_cutBelow.1,
    crossLevel_eq_of_mem ⟨_, rfl⟩ h.pos.le]
  set v := (φ (C.window (l, s)).1).im
  have hv : 3 / 4 * C.width ≤ v := by
    rw [show v = C.width * s.1 from C.im_window l s, mul_comm C.width]
    exact mul_le_mul_of_nonneg_right hs hw.le
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  set D := Piece.cutGauge φ (C.window (l, s)).1
  have hD : v ^ 2 ≤ D := sq_im_le_normSq_sub_one _
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  rcases lt_or_ge |P.sign l.1| C.margin with hl | hl
  · rw [C.sign_collar_window_eq s t hl]
    refine lt_of_le_of_lt ?_ hσ
    have h1 : (3 / 4 * C.width) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ (by positivity) hv 3
    calc ε * v / D ^ 2 ≤ ε * v / (v ^ 2) ^ 2 := by gcongr
      _ = ε / v ^ 3 := by field_simp
      _ ≤ ε / ((3 / 4 * C.width) ^ 3) := by gcongr
      _ ≤ 4 * ε / C.width ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hε (pow_pos hw 3)]
  · have hσ0 : 0 < P.sign l.1 := lt_trans (by positivity) hσ
    rw [abs_of_pos hσ0] at hl
    have h1 := hB.abs_crossLevel_le hφ h fun _ => by rw [abs_of_pos hv0]; linarith
    rw [crossLevel_eq_of_mem ⟨_, rfl⟩ h.pos.le] at h1
    linarith [(abs_le.1 h1).2, C.half_margin_le_sign s t hl, C.margin_pos]

/-- A disc of the sheet above the height with rim of positive suture function gives a component
of the minus part of the cut: its copy on the positive side with a collar below the height, of
Euler characteristic one. -/
theorem exists_disc_rMinus (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ) {y z : N}
    (hd : Nonempty (connectedComponentIn (P.sheetAbove φ c) y ≃ₜ closedBall (0 : ℂ) 1))
    (hσ : ∀ (l : P.rim φ) (t : Ioo (-1 : ℝ) 1), C.depth * t.1 = c →
      C.collar ((⟨l.1, l.2.1⟩ : P.edge), t) ∈ connectedComponentIn (P.sheetAbove φ c) y →
      4 * ε / C.width ^ 3 < P.sign l.1)
    (hz : z ∈ P.cutAbove φ c ε) (hyz : C.IsOver y z) (hneg : P.cutSign φ z < 0) :
    HasEulerChar
        (connectedComponentIn {w | P.cutHeight φ ε w = 0 ∧ P.cutSign φ w ≤ 0} z) 1 ∧
      (∀ w ∈ connectedComponentIn {w | P.cutHeight φ ε w = 0 ∧ P.cutSign φ w ≤ 0} z,
        c ≤ P.height w → w ∈ connectedComponentIn (P.cutAbove φ c ε) z) ∧
      (∀ w ∈ connectedComponentIn {w | P.cutHeight φ ε w = 0 ∧ P.cutSign φ w ≤ 0} z,
        ∀ x, C.IsFootOf c ε x w → 0 < P.sign x.1) ∧
      IsConnected (connectedComponentIn (P.cutAbove φ c ε) z ∩ {w | P.height w = c}) := by
  have hBt := hB.toIsThin
  have hc := hB.height_pos
  have hw := C.width_pos
  have hdepth := C.depth_pos
  have hr := hBt.rimLevel_pos_lt
  have h4 := hB.four_mul_height_le
  let tc : Ioo (-1 : ℝ) 1 :=
    ⟨c / C.depth, by linarith [div_pos hc hdepth], (div_lt_one hdepth).2 (by linarith)⟩
  have htc : C.depth * tc.1 = c := mul_div_cancel₀ _ hdepth.ne'
  have htc0 : 0 ≤ tc.1 := (div_pos hc hdepth).le
  let a₀ : Ioo (-1 : ℝ) 1 := ⟨C.rimLevel c ε, by linarith [hr.1], by linarith [hr.2]⟩
  let col : P.rim φ → N := fun l => C.collar ((⟨l.1, l.2.1⟩ : P.edge), tc)
  have hcolc : Continuous col := C.isOpenEmbedding_collar.continuous.comp (by fun_prop)
  set K := connectedComponentIn (P.sheetAbove φ c) y with hK
  set Km := connectedComponentIn (P.cutAbove φ c ε) z with hKm
  obtain ⟨e, he⟩ := hB.exists_homeomorph_component hφ hz hyz
  have hKmA : Km ⊆ P.cutAbove φ c ε := connectedComponentIn_subset _ _
  have hKmneg : ∀ w ∈ Km, P.cutSign φ w < 0 := fun w hw' =>
    neg_of_mul_pos_right (he ⟨w, hw'⟩).2.2 hneg.le
  -- the points over the disc of negative sign
  have hinKm : ∀ {w v : N}, w ∈ P.cutAbove φ c ε → P.cutSign φ w < 0 → v ∈ K → C.IsOver v w →
      w ∈ Km := fun {w v} hw' hs hv hvw => by
    have h := (he (e.symm ⟨v, hv⟩)).1
    rw [e.apply_symm_apply] at h
    rw [hB.over_unique hφ hw' (hKmA (e.symm ⟨v, hv⟩).2) hvw h
      (mul_pos_of_neg_of_neg hs (hKmneg _ (e.symm ⟨v, hv⟩).2))]
    exact (e.symm ⟨v, hv⟩).2
  -- the points of the cut at the height over the rim of the disc
  have hover : ∀ {l : P.rim φ} {s t : Ioo (-1 : ℝ) 1} {v w : N}, C.depth * t.1 = c →
      C.collar (C.window (l, s), t) = w → C.IsOver v w →
      connectedComponentIn (P.sheetAbove φ c) (col l) =
        connectedComponentIn (P.sheetAbove φ c) v := by
    rintro l s t v w ht hwe ⟨m, r, rfl, hm⟩
    obtain rfl : t = tc := Subtype.ext (mul_left_cancel₀ hdepth.ne' (ht.trans htc.symm))
    exact connectedComponentIn_eq
      (C.mem_component_collar hc h4 htc (p := (m, r)) (hm.trans hwe.symm))
  set L : Set (P.rim φ) := {l | col l ∈ K}
  have htop : ∀ w ∈ Km, P.height w = c → ∃ l ∈ L, C.IsFootOf c ε (C.window (l, a₀)) w := by
    intro w hw' hh
    obtain ⟨l, s, t, ht, -, hwe, hfoot, habs, him⟩ :=
      hBt.exists_window_of_height_eq hφ (hKmA hw').1 hh
    have hpos : 0 < C.width * s.1 := by
      have h := hB.cutSign_mul_im_neg hφ (hKmA hw').1 (by linarith [(hKmA hw').2])
      rw [him] at h
      exact pos_of_mul_neg_right h (hKmneg w hw').le
    have hs : s = a₀ := Subtype.ext (by
      show s.1 = C.rimLevel c ε
      rw [← habs, abs_of_pos (pos_of_mul_pos_right hpos hw.le)])
    refine ⟨l, ?_, hs ▸ hfoot⟩
    show col l ∈ K
    rw [hK, connectedComponentIn_eq (e ⟨w, hw'⟩).2, ← hover ht hwe (he ⟨w, hw'⟩).1]
    exact mem_connectedComponentIn ⟨C.collar_mem_sheet l.2.2 htc0, by rw [C.height_collar, htc]⟩
  have hbottom : ∀ l ∈ L, ∀ {w}, C.IsFootOf c ε (C.window (l, a₀)) w →
      w ∈ Km ∧ P.height w = c := by
    intro l hl w hwf
    obtain ⟨x, hx, -, hge⟩ := hBt.exists_foot hwf.mem_cutBelow
    have hH : P.height w = c := hge.2 (by
      rw [hx.foot_unique hwf]
      exact (hBt.cutGauge_window_le_iff hφ l a₀).2.2 (abs_of_pos hr.1))
    have hwA : w ∈ P.cutAbove φ c ε := ⟨hwf.mem_cutBelow.1, hH.ge⟩
    obtain ⟨v, hv, hvw⟩ := hB.exists_over hφ hwA
    obtain ⟨t, ht, hwt⟩ := id hwf
    have him : 0 < (φ w).im := by
      rw [← hwt, C.apply_collar_window l a₀ ht.pos.le, C.im_window]
      exact mul_pos hw hr.1
    refine ⟨hinKm hwA (neg_of_mul_neg_left
      (hB.cutSign_mul_im_neg hφ hwA.1 (by linarith)) him.le) ?_ hvw, hH⟩
    rw [hK, connectedComponentIn_eq hl,
      hover (by rw [← C.height_collar (C.window (l, a₀)) t, hwt, hH]) hwt hvw]
    exact mem_connectedComponentIn hv
  -- the circle
  have hS : IsClosed (P.sheet φ) := (isClosed_le continuous_const P.continuous_height).inter
    (isClosed_eq hφ.contMDiff.continuous continuous_const)
  have hKc : IsClosed K := by
    obtain ⟨d⟩ := hd
    have : CompactSpace K := d.symm.compactSpace
    exact (isCompact_iff_compactSpace.2 this).isClosed
  have hLc : IsClosed L := hKc.preimage hcolc
  have hrimc : CompactSpace (P.rim φ) := compactSpace_rim hφ
  have hLP := hB.isLevelPart_above hφ
  obtain ⟨f, hfc, hfi, himg, hsph⟩ : ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧
      InjOn f (closedBall 0 1) ∧ f '' closedBall 0 1 = Km ∧
      f '' sphere 0 1 = Km ∩ {w | P.height w = c} := by
    obtain ⟨f, h1, h2, h3, h4⟩ := exists_map_of_homeomorph_disc (e.trans hd.some)
    obtain ⟨-, -, -, hbd⟩ := hLP.surface_component hN (x := z) hz
    refine ⟨f, h1, h2, h3, h4.trans ?_⟩
    erw [hbd]
    ext w
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨v.2, sub_eq_zero.1 hv⟩,
      fun h => ⟨⟨w, h.1⟩, sub_eq_zero.2 h.2, rfl⟩⟩
  have hcirc : IsConnected (Km ∩ {w | P.height w = c}) := by
    rw [← hsph]
    exact (isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 zero_le_one).image
      f (hfc.mono sphere_subset_closedBall)
  have hLχ : HasEulerChar L 0 := by
    have : CompactSpace (sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    have : CompactSpace L := isCompact_iff_compactSpace.1 hLc.isCompact
    have hcircχ : HasEulerChar ↥(Km ∩ {w | P.height w = c}) 0 := by
      let g : sphere (0 : ℂ) 1 → ↥(Km ∩ {w | P.height w = c}) := fun u =>
        ⟨f u.1, hsph.subset (mem_image_of_mem f u.2)⟩
      have hg : Bijective g := ⟨fun u v h => Subtype.ext (hfi (sphere_subset_closedBall u.2)
        (sphere_subset_closedBall v.2) (congrArg Subtype.val h)), fun w => by
          obtain ⟨u, hu, huw⟩ := hsph.superset w.2
          exact ⟨⟨u, hu⟩, Subtype.ext huw⟩⟩
      have hgc : Continuous g :=
        ((hfc.mono sphere_subset_closedBall).domRestrict).subtype_mk _
      exact (hasEulerChar_circle : HasEulerChar ↥(sphere (0 : ℂ) 1) 0).of_homeomorph
        (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg) hgc)
    let eK : ↥(Km ∩ {w | P.height w = c}) ≃ₜ {v : K // P.height v.1 = c} :=
      { toFun := fun w => ⟨e ⟨w.1, w.2.1⟩, (he _).2.1.2 w.2.2⟩
        invFun := fun v => ⟨(e.symm v.1).1, (e.symm v.1).2,
          (he (e.symm v.1)).2.1.1 (by rw [e.apply_symm_apply]; exact v.2)⟩
        left_inv := fun w => Subtype.ext (by simp)
        right_inv := fun v => Subtype.ext (by simp)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let g : L → {v : K // P.height v.1 = c} := fun l =>
      ⟨⟨col l.1, l.2⟩, by show P.height (col l.1) = c; rw [C.height_collar, htc]⟩
    have hg : Bijective g := by
      refine ⟨fun l l' h => ?_, fun v => ?_⟩
      · have h1 : col l.1 = col l'.1 := congrArg (fun q => q.1.1) h
        have h2 := C.isOpenEmbedding_collar.injective h1
        exact Subtype.ext (Subtype.ext (congrArg (fun q => q.1.1) h2))
      · obtain ⟨x, hx, t, -, hxt⟩ := C.exists_collar_eq_of_mem_sheet
          (connectedComponentIn_subset _ _ v.1.2).1 (by rw [v.2]; linarith)
        have ht : C.depth * t.1 = c := by rw [← C.height_collar x t, hxt, v.2]
        obtain rfl : t = tc := Subtype.ext (mul_left_cancel₀ hdepth.ne' (ht.trans htc.symm))
        exact ⟨⟨⟨x.1, x.2, hx⟩, show C.collar (x, tc) ∈ K by rw [hxt]; exact v.1.2⟩,
          Subtype.ext (Subtype.ext hxt)⟩
    have hgc : Continuous g :=
      ((hcolc.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    exact (hcircχ.of_homeomorph eK).of_homeomorph
      (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg) hgc).symm
  -- the minus part falls apart
  set M₀ : Set N := {w | P.cutHeight φ ε w = 0 ∧ P.cutSign φ w ≤ 0}
  have hcutc : Continuous fun w => P.cutHeight φ ε w :=
    P.continuous_cutHeight hφ.contMDiff.continuous ε
  have hsc : Continuous (P.cutSign φ) :=
    (Piece.contMDiff_cutSign (P := P) hφ.contMDiff).continuous
  have hM₀ : IsClosed M₀ := (isClosed_eq hcutc continuous_const).inter
    (isClosed_le hsc continuous_const)
  have hLo : IsOpen L := by
    obtain ⟨hAc, V, hV, hKV⟩ := hLP.exists_isOpen_component (x := z) hz
    have : L = (fun l => C.window (l, a₀)) ⁻¹' {x | ∀ w, C.IsFootOf c ε x w → w ∈ V} := by
      ext l
      refine ⟨fun hl w hwf => (hKV.subset (hbottom l hl hwf).1).2, fun h => ?_⟩
      obtain ⟨w, hwf⟩ := hBt.exists_point_of_foot hφ (x := C.window (l, a₀))
        (hBt.le_cutGauge_window hφ (le_abs_self _))
      obtain ⟨x, hx, -, hge⟩ := hBt.exists_foot hwf.mem_cutBelow
      have hH : P.height w = c := hge.2 (by
        rw [hx.foot_unique hwf]
        exact (hBt.cutGauge_window_le_iff hφ l a₀).2.2 (abs_of_pos hr.1))
      have hwK : w ∈ Km := hKV.symm.subset ⟨⟨hwf.mem_cutBelow.1, hH.ge⟩, h w hwf⟩
      obtain ⟨l', hl', hfoot'⟩ := htop w hwK hH
      have := congrArg Prod.fst (C.isOpenEmbedding_window.injective (hwf.foot_unique hfoot'))
      exact (show l = l' from this) ▸ hl'
    rw [this]
    obtain ⟨fG, hfG⟩ := hBt.exists_homeomorph_feet hφ (F := P.cutBelow φ c ε) subset_rfl
    have hcont : Continuous fun l : P.rim φ => C.window (l, a₀) :=
      C.isOpenEmbedding_window.continuous.comp (Continuous.prodMk_left a₀)
    have hmem : ∀ l : P.rim φ, C.window (l, a₀) ∈ C.feet c ε (P.cutBelow φ c ε) := fun l =>
      let ⟨w, hwf⟩ := hBt.exists_point_of_foot hφ (x := C.window (l, a₀))
        (hBt.le_cutGauge_window hφ (le_abs_self _))
      ⟨w, hwf.mem_cutBelow, hwf⟩
    have key : (fun l => C.window (l, a₀)) ⁻¹' {x | ∀ w, C.IsFootOf c ε x w → w ∈ V} =
        (fun l => (fG.symm ⟨_, hmem l⟩).1) ⁻¹' V := by
      ext l
      have h1 : C.IsFootOf c ε (C.window (l, a₀)) (fG.symm ⟨_, hmem l⟩).1 := by
        have h := hfG (fG.symm ⟨_, hmem l⟩)
        rwa [fG.apply_symm_apply] at h
      exact ⟨fun h => h _ h1, fun h w hwf => hBt.point_unique h1 hwf ▸ h⟩
    rw [key]
    exact hV.preimage (continuous_subtype_val.comp
      (fG.symm.continuous.comp (hcont.subtype_mk hmem)))
  set W : Set P.edge := C.window '' (L ×ˢ {s | 0 < s.1}) with hW
  have hWo : IsOpen (C.collar '' (W ×ˢ univ)) := C.isOpenEmbedding_collar.isOpenMap _
    ((C.isOpenEmbedding_window.isOpenMap _ (hLo.prod
      (isOpen_lt continuous_const continuous_subtype_val))).prod isOpen_univ)
  have hlev : ∀ {w : N}, w ∈ M₀ → P.height w ≤ c → w ∈ C.collar '' (W ×ˢ univ) →
      ∃ l ∈ L, ∃ s : Ioo (-1 : ℝ) 1, C.IsFootOf c ε (C.window (l, s)) w ∧
        C.rimLevel c ε ≤ s.1 ∧ s.1 < 3 / 4 := by
    rintro _ hwM hh ⟨⟨_, t⟩, ⟨⟨⟨l, s⟩, ⟨hl, hs⟩, rfl⟩, -⟩, rfl⟩
    obtain ⟨x, ⟨t', ht', hxt⟩, hgx, -⟩ :=
      hBt.exists_foot (show C.collar (C.window (l, s), t) ∈ P.cutBelow φ c ε from ⟨hwM.1, hh⟩)
    have hxe := C.isOpenEmbedding_collar.injective hxt
    obtain rfl : x = C.window (l, s) := congrArg Prod.fst hxe
    obtain rfl : t' = t := congrArg Prod.snd hxe
    refine ⟨l, hl, s, ⟨t', ht', rfl⟩, ?_, ?_⟩
    · by_contra hlt
      obtain ⟨h1, h2⟩ := hBt.cutGauge_window_le_iff hφ l s
      have habs : |s.1| = s.1 := abs_of_pos hs
      rw [habs] at h1 h2
      exact (not_le.1 hlt).ne (h2.1 (le_antisymm (h1.2 (not_le.1 hlt).le) hgx))
    · by_contra h34
      exact (hB.cutSign_pos_outer hφ (hσ l tc htc hl) ht' (not_lt.1 h34)).not_ge hwM.2
  let q34 : Ioo (-1 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
  set Y : Set N := {w | w ∈ M₀ ∧ P.height w ≤ c ∧ w ∈ C.collar '' (W ×ˢ univ)} with hY
  have hYeq : Y = M₀ ∩ {w | P.height w ≤ c} ∩
      C.collar '' ((C.window '' (L ×ˢ Icc a₀ q34)) ×ˢ Icc ⟨0, by norm_num⟩ tc) := by
    ext w
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨l, hl, s, ⟨t, ht, rfl⟩, hs, hs'⟩ := hlev h1 h2 h3
      refine ⟨⟨h1, h2⟩, _, ⟨⟨(l, s), ⟨hl, hs, hs'.le⟩, rfl⟩, ht.pos.le, ?_⟩, rfl⟩
      exact Subtype.coe_le_coe.1 (le_of_mul_le_mul_left (ht.le.trans_eq htc.symm) hdepth)
    · rintro ⟨⟨h1, h2⟩, ⟨_, t⟩, ⟨⟨⟨l, s⟩, ⟨hl, hs, -⟩, rfl⟩, -⟩, rfl⟩
      exact ⟨h1, h2, _, ⟨⟨(l, s), ⟨hl, lt_of_lt_of_le hr.1 hs⟩, rfl⟩, trivial⟩, rfl⟩
  have hIcc : ∀ a b : Ioo (-1 : ℝ) 1, IsCompact (Icc a b) := fun a b =>
    Subtype.isCompact_iff.2 (by rw [image_subtype_val_Icc]; exact isCompact_Icc)
  have hYc : IsClosed Y := by
    rw [hYeq]
    exact (hM₀.inter (isClosed_le P.continuous_height continuous_const)).inter
      (((hLc.isCompact.prod (hIcc _ _)).image C.isOpenEmbedding_window.continuous |>.prod
        (hIcc _ _)).image C.isOpenEmbedding_collar.continuous).isClosed
  obtain ⟨hKmc, V, hV, hKmV⟩ := hLP.exists_isOpen_component (x := z) hz
  set rest : Set N := M₀ ∩ ({w | P.height w ≤ c} ∩ (C.collar '' (W ×ˢ univ))ᶜ ∪
    {w | c ≤ P.height w} ∩ Vᶜ) with hrest
  have hrestc : IsClosed rest := hM₀.inter
    (((isClosed_le P.continuous_height continuous_const).inter hWo.isClosed_compl).union
      ((isClosed_le continuous_const P.continuous_height).inter hV.isClosed_compl))
  have hKmM : Km ⊆ M₀ := fun w hw' => ⟨(hKmA hw').1, (hKmneg w hw').le⟩
  set X' : Set N := Km ∪ Y
  have hX'M : X' ⊆ M₀ := union_subset hKmM fun w hw' => hw'.1
  have hYtop : ∀ w ∈ Y, c ≤ P.height w → w ∈ Km := by
    rintro w ⟨h1, h2, h3⟩ h4
    obtain ⟨l, hl, s, hfoot, hs, -⟩ := hlev h1 h2 h3
    obtain ⟨x, hx, -, hge⟩ := hBt.exists_foot hfoot.mem_cutBelow
    rw [hx.foot_unique hfoot] at hge
    have hs' : s = a₀ := Subtype.ext (by
      show s.1 = C.rimLevel c ε
      rw [← abs_of_pos (lt_of_lt_of_le hr.1 hs)]
      exact (hBt.cutGauge_window_le_iff hφ l s).2.1 (hge.1 (le_antisymm h2 h4)))
    exact (hbottom l hl (hs' ▸ hfoot)).1
  have hKmY : ∀ w ∈ Km, P.height w ≤ c → w ∈ Y := by
    intro w hw' hh
    obtain ⟨l, hl, t, ht, hwt⟩ := htop w hw' (le_antisymm hh (hKmA hw').2)
    exact ⟨hKmM hw', hh, _, ⟨⟨(l, a₀), ⟨hl, hr.1⟩, rfl⟩, trivial⟩, hwt⟩
  have hdisj : Disjoint X' rest := by
    rw [disjoint_left]
    rintro w (hwK | hwY) ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact h2 (hKmY w hwK h1).2.2
    · exact h2 (hKmV.subset hwK).2
    · exact h2 hwY.2.2
    · exact h2 (hKmV.subset (hYtop w hwY h1)).2
  have hcover : M₀ ⊆ X' ∪ rest := by
    intro w hw'
    rcases le_total (P.height w) c with h | h
    · by_cases hc' : w ∈ C.collar '' (W ×ˢ univ)
      · exact .inl (.inr ⟨hw', h, hc'⟩)
      · exact .inr ⟨hw', .inl ⟨h, hc'⟩⟩
    · by_cases hc' : w ∈ V
      · exact .inl (.inl (hKmV.symm.subset ⟨⟨hw'.1, h⟩, hc'⟩))
      · exact .inr ⟨hw', .inr ⟨h, hc'⟩⟩
  have hseg : ∀ {l : P.rim φ}, l ∈ L → ∀ {s : Ioo (-1 : ℝ) 1} {w : N},
      C.IsFootOf c ε (C.window (l, s)) w → C.rimLevel c ε ≤ s.1 → P.cutSign φ w ≤ 0 →
      ∀ {r : Ioo (-1 : ℝ) 1} {v : N}, C.IsFootOf c ε (C.window (l, r)) v →
        C.rimLevel c ε ≤ r.1 → r.1 ≤ s.1 → P.cutSign φ v ≤ 0 := by
    intro l hl s w hwf hs hsgn r v hvf hr' hrs
    by_contra hpos
    obtain ⟨t, ht, rfl⟩ := hwf
    obtain ⟨t', ht', rfl⟩ := hvf
    exact (hB.cutSign_pos_right hφ (lt_trans (by have := hB.width_pos; positivity) (hσ l tc htc hl))
      ht' ht hrs (lt_of_lt_of_le hr.1 hr') (not_le.1 hpos)).not_ge hsgn
  have hpre : IsPreconnected X' := by
    refine isPreconnected_of_forall z ?_
    rintro w (hw' | ⟨h1, h2, h3⟩)
    · exact ⟨Km, subset_union_left, mem_connectedComponentIn hz, hw',
        isPreconnected_connectedComponentIn⟩
    obtain ⟨l, hl, s, hfoot, hs, -⟩ := hlev h1 h2 h3
    set S : Set P.edge := (fun r => C.window (l, r)) '' Icc a₀ s
    have hS' : IsPreconnected S := IsPreconnected.image
      (IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [image_subtype_val_Icc]; exact isPreconnected_Icc))
      _ (C.isOpenEmbedding_window.continuous.comp (Continuous.prodMk_right l)).continuousOn
    have hSG : ∀ x ∈ S, ε / c ≤ Piece.cutGauge φ x.1 := by
      rintro _ ⟨r, hr', rfl⟩
      exact hBt.le_cutGauge_window hφ (le_trans hr'.1 (le_abs_self _))
    obtain ⟨v, hv⟩ := hBt.exists_point_of_foot hφ (hSG _ ⟨a₀, left_mem_Icc.2 hs, rfl⟩)
    refine ⟨Km ∪ {u | ∃ x ∈ S, C.IsFootOf c ε x u}, union_subset subset_union_left ?_,
      .inl (mem_connectedComponentIn hz), .inr ⟨_, ⟨s, right_mem_Icc.2 hs, rfl⟩, hfoot⟩,
      isPreconnected_connectedComponentIn.union v (hbottom l hl hv).1
        ⟨_, ⟨a₀, left_mem_Icc.2 hs, rfl⟩, hv⟩ (hBt.isPreconnected_points hφ hS' hSG)⟩
    rintro u ⟨_, ⟨r, hr', rfl⟩, hu⟩
    obtain ⟨t, ht, rfl⟩ := id hu
    exact .inr ⟨⟨hu.mem_cutBelow.1, hseg hl hfoot hs h1.2 hu hr'.1 hr'.2⟩, hu.mem_cutBelow.2,
      _, ⟨⟨(l, r), ⟨hl, lt_of_lt_of_le hr.1 hr'.1⟩, rfl⟩, trivial⟩, rfl⟩
  have hX : connectedComponentIn M₀ z = X' := by
    have hzX : z ∈ X' := .inl (mem_connectedComponentIn hz)
    refine Subset.antisymm ?_ (hpre.subset_connectedComponentIn hzX hX'M)
    have hsub : connectedComponentIn M₀ z ⊆ X' ∪ rest :=
      (connectedComponentIn_subset _ _).trans hcover
    intro w hw'
    refine (hsub hw').resolve_right fun hwr => ?_
    obtain ⟨v, -, hv1, hv2⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn X'
      rest (hKmc.union hYc) hrestc hsub ⟨z, mem_connectedComponentIn (hX'M hzX), hzX⟩
      ⟨w, hw', hwr⟩
    exact disjoint_left.1 hdisj hv1 hv2
  refine ⟨?_, fun w hw' hh => (hX.subset hw').elim id fun h => hYtop w h hh, fun w hw' x hx => ?_,
    hcirc⟩
  · rw [hX]
    -- its Euler characteristic
    set O := restᶜ ∩ {w | P.cutSign φ w < 0} with hO
    have hA : X' ∩ {w | P.height w ≤ c} = Y := by
      ext w
      exact ⟨fun h => h.1.elim (fun h' => hKmY w h' h.2) id, fun h => ⟨.inr h, h.2.1⟩⟩
    have hB' : X' ∩ {w | c ≤ P.height w} = Km := by
      ext w
      exact ⟨fun h => h.1.elim id fun h' => hYtop w h' h.2, fun h => ⟨.inl h, (hKmA h).2⟩⟩
    have hcut := hB.admissible.2 ε ⟨hB.width_pos, le_rfl⟩
    have hsplit : IsLevelSplit X' Y Km O (P.cutHeight φ ε) (fun w => P.height w - c) :=
      { isOpen := hrestc.isOpen_compl.inter (isOpen_lt hsc continuous_const)
        contMDiff_fst := hcut.1.contMDiff
        contMDiff_snd := P.isCompactSide.contMDiff.sub contMDiff_const
        isCompact := hcut.1.isCompact_zeros.of_isClosed_subset (hKmc.union hYc)
          fun w hw' => (hX'M hw').1
        isClosed_left := hYc
        isClosed_right := hKmc
        union_eq := union_comm _ _
        inter_subset := fun w hw' => ⟨disjoint_left.1 hdisj (.inr hw'.1), hKmneg w hw'.2⟩
        mem_iff := fun w hw' => ⟨fun h => (hX'M h).1,
          fun h => (hcover ⟨h, hw'.2.le⟩).resolve_right hw'.1⟩
        left_iff := fun w _ hT => ⟨fun h => sub_nonpos.2 h.2.1,
          fun h => hA.subset ⟨hT, sub_nonpos.1 h⟩⟩
        right_iff := fun w _ hT => ⟨fun h => sub_nonneg.2 (hKmA h).2,
          fun h => hB'.subset ⟨hT, sub_nonneg.1 h⟩⟩
        transverse := fun w hw' => surjective_mfderiv_swap_pair
          ((P.isCompactSide.contMDiff.sub contMDiff_const).mdifferentiableAt (by simp))
          (hcut.1.contMDiff.mdifferentiableAt (by simp))
          ((hB.isLevelPart_above hφ).transverse w (hKmA hw'.2)
            (sub_eq_zero.2 (le_antisymm hw'.1.2.1 (hKmA hw'.2).2))) }
    have hKm1 : HasEulerChar Km 1 := by
      have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
        (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
      exact hasEulerChar_of_contractible.of_homeomorph (e.trans hd.some).symm
    suffices HasEulerChar Y 0 by simpa using hsplit.hasEulerChar this hKm1
    obtain ⟨fY, hfY⟩ := hBt.exists_homeomorph_feet hφ (F := Y)
      (fun w hw' => ⟨hw'.1.1, hw'.2.1⟩)
    refine HasEulerChar.of_homeomorph ?_ fY.symm
    set F : Set (L × Ioo (-1 : ℝ) 1) := {p | C.rimLevel c ε ≤ p.2.1 ∧
      ∀ w, C.IsFootOf c ε (C.window (p.1.1, p.2)) w → P.cutSign φ w ≤ 0} with hF
    have hfeet : C.feet c ε Y = (fun p : L × Ioo (-1 : ℝ) 1 => C.window (p.1.1, p.2)) '' F := by
      ext x
      constructor
      · rintro ⟨w, ⟨h1, h2, h3⟩, hwx⟩
        obtain ⟨l, hl, s, hfoot, hs, -⟩ := hlev h1 h2 h3
        exact ⟨(⟨l, hl⟩, s), ⟨hs, fun u hu => hBt.point_unique hfoot hu ▸ h1.2⟩,
          hfoot.foot_unique hwx⟩
      · rintro ⟨⟨⟨l, hl⟩, s⟩, ⟨hs, hall⟩, rfl⟩
        obtain ⟨w, hwf⟩ := hBt.exists_point_of_foot hφ (x := C.window (l, s))
          (hBt.le_cutGauge_window hφ (le_trans hs (le_abs_self _)))
        obtain ⟨t, ht, hwt⟩ := id hwf
        exact ⟨w, ⟨⟨hwf.mem_cutBelow.1, hall w hwf⟩, hwf.mem_cutBelow.2,
          _, ⟨⟨(l, s), ⟨hl, lt_of_lt_of_le hr.1 hs⟩, rfl⟩, trivial⟩, hwt⟩, hwf⟩
    rw [hfeet]
    refine hasEulerChar_of_star (e := fun p : L × Ioo (-1 : ℝ) 1 => C.window (p.1.1, p.2)) (F := F)
      (C.isOpenEmbedding_window.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id))
      a₀ (fun l => ⟨le_rfl, fun w hwf => (hKmM (hbottom l.1 l.2 hwf).1).2⟩)
      (fun l s s' hs hs' => ?_) hLχ
    have hs'' : s' ∈ Icc a₀ s := uIcc_of_ge (show a₀ ≤ s from hs.1) ▸ hs'
    refine ⟨hs''.1, fun v hv => ?_⟩
    obtain ⟨w, hwf⟩ := hBt.exists_point_of_foot hφ (x := C.window (l.1, s))
      (hBt.le_cutGauge_window hφ (le_trans hs.1 (le_abs_self _)))
    exact hseg l.2 hwf hs.1 (hs.2 w hwf) hv hs''.1 hs''.2
  · obtain ⟨t, ht, hwt⟩ := id hx
    have hY' : w ∈ Y := (hX.subset hw').elim (fun h => hKmY w h hx.mem_cutBelow.2) id
    obtain ⟨l, hl, s, hfoot, -, -⟩ := hlev hY'.1 hY'.2.1 hY'.2.2
    rw [hx.foot_unique hfoot, C.sign_window_pos_iff]
    exact lt_trans (by have := hB.width_pos; positivity) (hσ l tc htc hl)

end CutCollar.Bounds.IsFine

end Canon.Sutured

end
