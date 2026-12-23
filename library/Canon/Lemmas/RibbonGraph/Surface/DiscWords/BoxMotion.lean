/-
An isotopy of the box of tangles between two tangles of diagrams is pushed into the cube of
ribbon diagrams.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Ends
import Canon.Lemmas.RibbonGraph.HeightProfiles
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Motions of the box of tangles as motions of the cube

The box of tangles is twice as deep as the rotated cube of ribbon diagrams. An ambient isotopy
of the box between the images of two diagrams is squashed in the depth: after a smooth increasing
map of the depth that is the identity where the two diagrams lie, it stays inside the cube and
still ends on the second diagram.

* `RibbonGraphB.exists_squash`: the map of the depth.
* `RibbonGraphB.Diagram.exists_isotopicB_of_boxMotion`: the isotopy of diagrams.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- A smooth map of the line with positive derivative that is the identity on `[-a, a]`, for
`a < 1 / 2`, and carries `[-1, 1]` into `(-1 / 2, 1 / 2)`. -/
theorem exists_squash {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ y, 0 < deriv Φ y) ∧ (∀ y, |y| ≤ a → Φ y = y) ∧
      ∀ y, |y| ≤ 1 → |Φ y| < 1 / 2 := by
  have hid : ∀ t : ℝ, 0 < deriv (id : ℝ → ℝ) t := fun t => by simp
  obtain ⟨h, p, hh, hh', hp1, hp2, hl, hr⟩ := exists_glue_affine (f := id) contDiff_id hid
    (a := (1 / 2 - a) / 4) (b := a + (1 / 2 - a) / 4) (u := a) (p := 1) (by linarith)
    (by linarith) (by simp only [id_eq]; linarith)
  have h1 : h 1 < 1 / 2 := by
    rw [hr 1 hp2.le]
    linarith
  have hd : ∀ y, HasDerivAt h (deriv h y) y := fun y =>
    ((hh.differentiable (by simp)) y).hasDerivAt
  have hd' : ∀ y, HasDerivAt (fun y => -h (-y)) (deriv h (-y)) y := fun y =>
    (((hd (-y)).comp y ((hasDerivAt_id y).neg)).neg).congr_deriv (by simp)
  have hm : StrictMono h := strictMono_of_deriv_pos hh'
  have hm' : StrictMono fun y => -h (-y) := fun x y hxy => neg_lt_neg (hm (neg_lt_neg hxy))
  refine ⟨fun y => h (-h (-y)), hh.comp (hh.comp contDiff_neg).neg, fun y => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · rw [show deriv (fun y => h (-h (-y))) y = deriv h (-h (-y)) * deriv h (-y) from
      ((hd (-h (-y))).comp y (hd' y)).deriv]
    exact mul_pos (hh' _) (hh' _)
  · obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    simp only
    rw [hl (-y) (by linarith)]
    simpa using hl y hy2
  · obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    simp only
    rcases le_or_gt (-a) y with hy3 | hy3
    · rw [hl (-y) (by linarith)]
      simp only [id_eq, neg_neg]
      refine abs_lt.2 ⟨?_, (hm.monotone hy2).trans_lt h1⟩
      have : h (-a) = -a := hl _ (by linarith)
      linarith [hm.monotone hy3]
    · have e1 : -h (-y) ≤ -a := by
        have := hm.monotone (show a ≤ -y by linarith)
        rw [show h a = a from hl a le_rfl] at this
        linarith
      have e2 : -h 1 ≤ -h (-y) := neg_le_neg (hm.monotone (by linarith))
      rw [hl _ (by linarith), id_eq]
      exact abs_lt.2 ⟨by linarith, by linarith⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' : Boundary C}

/-- A point of a diagram lies strictly inside the slab of the box of tangles of depth `1`. -/
theorem abs_toBox_snd_lt (D : Diagram A B) {p : ℝ × ℝ × ℝ} (hp : p ∈ D.support) :
    |(toBox p).2.1| < 1 / 2 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := D.fst_mem_openSquare_of_mem_support hp
  exact abs_lt.2 ⟨by simp only [toBox]; linarith, by simp only [toBox]; linarith⟩

/-- **A motion of the box becomes a motion of the cube.** Let an ambient isotopy of space that is
the identity outside a box at a positive distance from the faces of the box of tangles of width
and height `1` carry the oriented image of a tangle of the diagram `D` without coupons to that of
a tangle of a diagram `E`. Then `D` is isotopic to a diagram with that oriented image, whose
framing vectors include those of `D` carried along by the isotopy. -/
theorem exists_isotopicB_of_boxMotion (D : Diagram A B) (h0 : D.graph.coupons = 0)
    (E : Diagram A' B') {n c : ℕ} {T T' : FramedTangleB n c} (hT : D.IsTangle T)
    (hT' : E.IsTangle T') {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (∅ : Set (ℝ × ℝ × ℝ)) H)
    (off : ∀ u x, x ∉ Ioo ρ (1 - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (1 - ρ)) → H u x = x)
    (img : TangleB.pushPair (H 1) '' T.orientedCarrier = T'.orientedCarrier) :
    ∃ D₁ : Diagram A B, D.IsotopicB D₁ ∧
      (fun z => (toBox z.1, -toBoxL z.2.1)) '' D₁.figure.1 = T'.orientedCarrier ∧
      ∀ q ∈ TangleB.pushPair (H 1) '' T.framing, ∃ z ∈ D₁.figure.1,
        q = (toBox z.1, toBoxL z.2.2.1) := by
  -- the depth of the two diagrams
  obtain ⟨a, ha, hdepth⟩ : ∃ a, IsGreatest
      (insert (0 : ℝ) ((fun p => |(toBox p).2.1|) '' (D.support ∪ E.support))) a ∧ a < 1 / 2 := by
    have hc : IsCompact (insert (0 : ℝ)
        ((fun p => |(toBox p).2.1|) '' (D.support ∪ E.support))) :=
      ((D.isCompact_support.union E.isCompact_support).image
        (continuous_abs.comp contDiff_toBox.continuous.snd.fst)).insert 0
    obtain ⟨a, ha⟩ := hc.exists_isGreatest (insert_nonempty _ _)
    refine ⟨a, ha, ?_⟩
    rcases ha.1 with rfl | ⟨p, hp | hp, rfl⟩
    · norm_num
    · exact D.abs_toBox_snd_lt hp
    · exact E.abs_toBox_snd_lt hp
  have ha0 : 0 ≤ a := ha.2 (mem_insert _ _)
  have hle : ∀ p ∈ D.support ∪ E.support, |(toBox p).2.1| ≤ a := fun p hp =>
    ha.2 (mem_insert_of_mem _ ⟨p, hp, rfl⟩)
  obtain ⟨b, hb1, hb2⟩ := exists_between hdepth
  have hb0 : 0 < b := lt_of_le_of_lt ha0 hb1
  obtain ⟨Φ, hΦc, hΦd, hΦid, hΦ1⟩ := exists_squash hb0.le hb2
  let β : ContDiffBump (0 : ℝ) := ⟨b, 1 / 2, hb0, hb2⟩
  -- the squashed motion in the box
  obtain ⟨sq, hsq⟩ : ∃ sq : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, sq = fun q => (q.1, Φ q.2.1, q.2.2) :=
    ⟨_, rfl⟩
  have hsqc : ContDiff ℝ ∞ sq :=
    hsq ▸ contDiff_fst.prodMk ((hΦc.comp contDiff_snd.fst).prodMk contDiff_snd.snd)
  have hsqid : ∀ q : ℝ × ℝ × ℝ, |q.2.1| ≤ b → sq q = q := fun q hq => by simp [hsq, hΦid _ hq]
  have hsqinj : Function.Injective sq := by
    intro q q' e
    simp only [hsq, Prod.mk.injEq] at e
    exact Prod.ext e.1 (Prod.ext ((strictMono_of_deriv_pos hΦd).injective e.2.1) e.2.2)
  have hsqd : ∀ q w : ℝ × ℝ × ℝ, fderiv ℝ sq q w = 0 → w = 0 := by
    intro q w hw
    have h1 : HasFDerivAt sq ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((deriv Φ q.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) q := by
      rw [hsq]
      refine hasFDerivAt_fst.prodMk (HasFDerivAt.prodMk ?_ ?_)
      · exact ((hΦc.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt q
          hasFDerivAt_snd.fst
      · exact hasFDerivAt_snd.snd
    rw [h1.fderiv] at hw
    simp [(hΦd q.2.1).ne', Prod.ext_iff] at hw
    exact Prod.ext hw.1 (Prod.ext hw.2.1 hw.2.2)
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      J = fun u q => q + β q.2.1 • (sq (H u q) - sq q) := ⟨_, rfl⟩
  have hJc : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => J z.1 z.2 := by
    simp only [hJ]
    exact contDiff_snd.add ((β.contDiff.comp contDiff_snd.snd.fst).smul
      ((hsqc.comp hH.1).sub (hsqc.comp contDiff_snd)))
  -- near a point of `D` the motion is squashed and nothing else
  have hJev : ∀ u, ∀ p ∈ D.support, J u =ᶠ[𝓝 (toBox p)] fun q => sq (H u q) := by
    intro u p hp
    have ho : IsOpen {q : ℝ × ℝ × ℝ | |q.2.1| < b} :=
      isOpen_lt continuous_snd.fst.abs continuous_const
    filter_upwards [ho.mem_nhds (lt_of_le_of_lt (hle p (Or.inl hp)) hb1)] with q hq
    have hβ : β q.2.1 = 1 := β.one_of_mem_closedBall (by
      show dist q.2.1 0 ≤ b
      rw [Real.dist_eq, sub_zero]
      exact hq.le)
    simp [hJ, hβ, hsqid q hq.le]
  have hHd : ∀ u q w, fderiv ℝ (H u) q w = 0 → w = 0 := by
    intro u q w hw
    obtain ⟨⟨G, hG, hGl, -⟩, -⟩ := hH.2.2 u
    have hHu : ContDiff ℝ ∞ (H u) := hH.1.comp (contDiff_const.prodMk contDiff_id)
    have e : fderiv ℝ (G ∘ H u) q = ContinuousLinearMap.id ℝ _ := by
      rw [show G ∘ H u = id from funext hGl, fderiv_id]
    rw [fderiv_comp q ((hG.differentiable (by simp)) _) ((hHu.differentiable (by simp)) _)] at e
    simpa [hw] using (congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L w) e).symm
  -- the motion in the cube
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, K = fun u p => ofBox (J u (toBox p)) :=
    ⟨_, rfl⟩
  have hKc : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => K z.1 z.2 := by
    simp only [hK]
    exact contDiff_ofBox.comp (hJc.comp (contDiff_fst.prodMk (contDiff_toBox.comp contDiff_snd)))
  have hKd : ∀ u, ∀ p ∈ D.support, ∀ w, toBoxL (fderiv ℝ (K u) p w) =
      fderiv ℝ sq (H u (toBox p)) (fderiv ℝ (H u) (toBox p) (toBoxL w)) := by
    intro u p hp w
    have hHu : ContDiff ℝ ∞ (H u) := hH.1.comp (contDiff_const.prodMk contDiff_id)
    have h1 : HasFDerivAt (J u)
        ((fderiv ℝ sq (H u (toBox p))).comp (fderiv ℝ (H u) (toBox p))) (toBox p) :=
      (((hsqc.differentiable (by simp)) _).hasFDerivAt.comp (toBox p)
        ((hHu.differentiable (by simp)) _).hasFDerivAt).congr_of_eventuallyEq (hJev u p hp)
    have h2 : HasFDerivAt (K u) (ofBoxL.comp
        (((fderiv ℝ sq (H u (toBox p))).comp (fderiv ℝ (H u) (toBox p))).comp toBoxL)) p := by
      rw [hK]
      exact (hasFDerivAt_ofBox _).comp p (h1.comp p (hasFDerivAt_toBox p))
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, toBoxL_ofBoxL]
  have hfix : ∀ u, ∀ p ∉ openCube, K u p = p := by
    intro u p hp
    suffices J u (toBox p) = toBox p by simp only [hK, this, ofBox_toBox]
    rcases le_or_gt (1 / 2) |(toBox p).2.1| with hy | hy
    · have : β (toBox p).2.1 = 0 := β.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
      simp [hJ, this]
    · suffices H u (toBox p) = toBox p by simp [hJ, this]
      refine off u _ fun ⟨⟨h1, h2⟩, _, h5, h6⟩ => hp ⟨⟨?_, ?_⟩, ?_⟩
      · obtain ⟨h7, h8⟩ := abs_lt.1 hy
        simp only [toBox] at h7 h8
        exact ⟨by linarith, by linarith⟩
      · simp only [toBox] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · simp only [toBox] at h5 h6
        exact ⟨by linarith, by linarith⟩
  have hKsupp : ∀ u, ∀ p ∈ D.support, K u p = ofBox (sq (H u (toBox p))) := fun u p hp => by
    rw [hK]
    exact congrArg ofBox (hJev u p hp).self_of_nhds
  have hK0 : ∀ p, K 0 p = p := fun p => by simp [hK, hJ, hH.2.1]
  have hinj : ∀ u, InjOn (K u) D.support := fun u p hp p' hp' e => by
    rw [hKsupp u p hp, hKsupp u p' hp'] at e
    obtain ⟨⟨G, -, hl, -⟩, -⟩ := hH.2.2 u
    exact toBox_injective (hl.injective (hsqinj
      ((Function.LeftInverse.injective toBox_ofBox) e)))
  have hface : ∀ u, ∃ δ > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2) → K u p = p := by
    refine fun u => ⟨ρ, hρ, fun p hp => ?_⟩
    have : H u (toBox p) = toBox p := off u _ fun ⟨_, _, h5, h6⟩ => by
      simp only [toBox] at h5 h6
      rcases hp with hp | hp <;> linarith
    simp [hK, hJ, this]
  have hcube : ∀ u, ∀ p ∈ D.support, p ∈ openCube → K u p ∈ openCube := by
    intro u p hp hpc
    rw [hKsupp u p hp]
    by_cases hW : H u (toBox p) ∈ Ioo ρ (1 - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (1 - ρ))
    · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hW
      obtain ⟨h7, h8⟩ := abs_lt.1 (hΦ1 (H u (toBox p)).2.1 (abs_le.2 ⟨by linarith, by linarith⟩))
      simp only [hsq, ofBox]
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [hH.eq_self_of_apply_notMem off u hW,
        hsqid _ ((hle p (Or.inl hp)).trans hb1.le), ofBox_toBox]
      exact hpc
  have hstrand : ∀ u, ∀ z ∈ D.figure.1,
      LinearIndependent ℝ ![fderiv ℝ (K u) z.1 z.2.1, fderiv ℝ (K u) z.1 z.2.2.1] := by
    intro u z hz
    have hp := D.fst_mem_support_of_mem_figure hz
    obtain ⟨h1, h2⟩ := D.ne_of_mem_figure hz
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hxy
    have h3 := congrArg toBoxL hxy
    rw [hKd u z.1 hp, map_zero] at h3
    have h4 := toBoxL_injective ((hHd u _ _ (hsqd _ _ h3)).trans (map_zero toBoxL).symm)
    by_cases hy : y = 0
    · rw [hy, zero_smul, add_zero] at h4
      exact ⟨(smul_eq_zero.1 h4).resolve_right h1, hy⟩
    · exfalso
      refine h2 (-(x / y)) ?_
      rw [← smul_right_inj hy, smul_smul, mul_neg, mul_div_cancel₀ x hy, neg_smul]
      exact eq_neg_of_add_eq_zero_right h4
  have hEmp := D.isEmpty_coupons_of_figure ((coupons_eq_zero_iff_figure D).1 h0)
  obtain ⟨D₁, hD₁⟩ := D.exists_map (contDiff_slice hKc 1) (hinj 1) (hface 1) (hcube 1) (hstrand 1)
    (fun c => hEmp.elim c) (fun c => hEmp.elim c)
  refine ⟨D₁, isotopic_of_maps_of_no_coupon ((coupons_eq_zero_iff_figure D).1 h0) hKc hK0 hfix
    (fun u _ => ⟨hinj u, hface u, hcube u, hstrand u⟩) hD₁, ?_⟩
  -- at time `1` nothing is squashed
  have hone : ∀ z ∈ D.figure.1, toBox (K 1 z.1) = H 1 (toBox z.1) ∧
      ∀ w, toBoxL (fderiv ℝ (K 1) z.1 w) = fderiv ℝ (H 1) (toBox z.1) (toBoxL w) := by
    intro z hz
    have hp := D.fst_mem_support_of_mem_figure hz
    have hmem : TangleB.pushPair (H 1) (toBox z.1, -toBoxL z.2.1) ∈ T'.orientedCarrier := by
      rw [← img, hT.2.2.1]
      exact mem_image_of_mem _ (mem_image_of_mem _ hz)
    rw [hT'.2.2.1] at hmem
    obtain ⟨z', hz', e⟩ := hmem
    have e1 : H 1 (toBox z.1) = toBox z'.1 := (congrArg Prod.fst e).symm
    have hy : |(H 1 (toBox z.1)).2.1| < b := by
      rw [e1]
      exact lt_of_le_of_lt (hle _ (Or.inr (E.fst_mem_support_of_mem_figure hz'))) hb1
    refine ⟨by rw [hKsupp 1 _ hp, toBox_ofBox, hsqid _ hy.le], fun w => ?_⟩
    have hev : sq =ᶠ[𝓝 (H 1 (toBox z.1))] id := by
      have ho : IsOpen {q : ℝ × ℝ × ℝ | |q.2.1| < b} :=
        isOpen_lt continuous_snd.fst.abs continuous_const
      filter_upwards [ho.mem_nhds hy] with q hq
      exact hsqid q hq.le
    rw [hKd 1 _ hp, hev.fderiv_eq, fderiv_id]
    rfl
  have hfig : D₁.figure.1 = (fun z => (K 1 z.1, fderiv ℝ (K 1) z.1 z.2.1,
      fderiv ℝ (K 1) z.1 z.2.2.1, z.2.2.2)) '' D.figure.1 := by
    rw [hD₁]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← img, hT.2.2.1, hfig, image_image, image_image]
    refine image_congr fun z hz => ?_
    obtain ⟨e1, e2⟩ := hone z hz
    simp only [TangleB.pushPair, e1, e2, map_neg]
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hT.2.2.2 q hq
    obtain ⟨e1, e2⟩ := hone z hz
    exact ⟨_, hfig ▸ mem_image_of_mem _ hz, by simp only [TangleB.pushPair, e1, e2]⟩

end Diagram

end RibbonGraphB

end
