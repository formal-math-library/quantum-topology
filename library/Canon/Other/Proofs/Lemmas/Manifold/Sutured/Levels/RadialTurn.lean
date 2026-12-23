import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.EdgeTurn
import Canon.Other.Proofs.Lemmas.TQFT.Surface.MorseExistence
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A sheet made constant along lines in boxes of a tube

In boxes of a tube in which the first coordinate is the height of a piece, a sheet can be turned,
along sheets that keep their values on the edge, to the sheet that has on each line of the second
coordinate its value on the edge.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_radialTurn`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

/-- A bump: one on `|x| ≤ 1 / 2`, zero from `|x| = 1` on. -/
private def boxCut (x : ℝ) : ℝ := Real.smoothTransition (2 - 2 * x ^ 2)

private theorem contDiff_boxCut : ContDiff ℝ ∞ boxCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

private theorem boxCut_of_le {x : ℝ} (hx : |x| ≤ 1 / 2) : boxCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs x, abs_nonneg x])

private theorem boxCut_of_ge {x : ℝ} (hx : 1 ≤ |x|) : boxCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x, abs_nonneg x])

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {tube : Circle × ℂ → N}

/-- In one box of the tube: the logarithm of the quotient of the values on the edge by the values,
cut off and extended by zero. -/
private theorem exists_turnMap (hφ : P.IsSheet φ) (hemb : IsOpenEmbedding tube)
    (hld : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tube)
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) {ρ : ℝ} (hρ : 0 < ρ)
    (hsq : Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ ⊆ e.target) (he : ContDiffOn ℝ ∞ e e.source)
    (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (hH : ∀ θ, ∀ w ∈ e.source, P.height (tube (θ, w)) = (e w).1) :
    ∃ (E : N → ℂ) (κ : ℝ), 0 < κ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E ∧ EqOn E 0 P.edge ∧
      (∀ y ∈ P.side, (E y).re = 0) ∧
      (∀ y, E y ≠ 0 → ∃ θ, ∃ w ∈ e.source, tube (θ, w) = y) ∧
      ∀ θ, ∀ w ∈ e.source, |(e w).1| < κ → |(e w).2| ≤ ρ / 2 →
        φ (tube (θ, w)) * Complex.exp (E (tube (θ, w))) =
          φ (tube (θ, e.symm (0, (e w).2))) := by
  classical
  have hρ0 : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨by linarith, hρ.le⟩
  set b : Circle × ℝ × ℝ → ℂ := fun q => φ (tube (q.1, e.symm (q.2.1, q.2.2)))
  have hb0 : ∀ q : Circle × ℝ × ℝ, q.2.1 = 0 → q.2.2 ∈ Icc (-ρ) ρ → ‖b q‖ = 1 := fun q h0 hl => by
    have hm : (q.2.1, q.2.2) ∈ e.target := hsq ⟨by rw [h0]; exact hρ0, hl⟩
    refine hφ.norm_eq_one _ (le_of_eq ?_)
    rw [hH _ _ (e.map_target hm), e.right_inv hm, h0]
  have hbc : ∀ q : Circle × ℝ × ℝ, (q.2.1, q.2.2) ∈ e.target → ContinuousAt b q := fun q hq =>
    (hφ.contMDiff.continuous.comp hemb.continuous).continuousAt.comp
      (continuousAt_fst.prodMk ((hes.continuousOn.continuousAt (e.open_target.mem_nhds hq)).comp
        (f := fun q : Circle × ℝ × ℝ => (q.2.1, q.2.2)) (by fun_prop)))
  -- near the edge in the box the quotient is near one
  have hnear : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ (univ : Set Circle) ×ˢ Icc (-ρ) ρ,
      b (p.1, h, p.2) ≠ 0 ∧ b (p.1, 0, p.2) / b (p.1, h, p.2) ∈ Complex.slitPlane := by
    refine (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun p hp => ?_
    have hne : b (p.1, 0, p.2) ≠ 0 := norm_ne_zero_iff.1 (by
      rw [hb0 (p.1, 0, p.2) rfl hp.2]
      exact one_ne_zero)
    have ht : ((0 : ℝ), p.2) ∈ e.target := hsq ⟨hρ0, hp.2⟩
    have hden : ContinuousAt (fun x : ℝ × Circle × ℝ => b (x.2.1, x.1, x.2.2)) (0, p) :=
      (hbc (p.1, 0, p.2) ht).comp (f := fun x : ℝ × Circle × ℝ => (x.2.1, x.1, x.2.2))
        (x := ((0 : ℝ), p)) (by fun_prop)
    have hnum : ContinuousAt (fun x : ℝ × Circle × ℝ => b (x.2.1, 0, x.2.2)) (0, p) :=
      (hbc (p.1, 0, p.2) ht).comp (f := fun x : ℝ × Circle × ℝ => (x.2.1, (0 : ℝ), x.2.2))
        (x := ((0 : ℝ), p)) (by fun_prop)
    exact (hden.eventually_ne hne).and ((hnum.div hden hne).preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (show b (p.1, 0, p.2) / b (p.1, 0, p.2) ∈ _ by
        rw [div_self hne]; exact Complex.one_mem_slitPlane)))
  obtain ⟨κ, hκ, hκρ, hκ1⟩ : ∃ κ > 0, κ ≤ ρ ∧ ∀ h, |h| ≤ κ → ∀ p ∈ (univ : Set Circle) ×ˢ
      Icc (-ρ) ρ, b (p.1, h, p.2) ≠ 0 ∧ b (p.1, 0, p.2) / b (p.1, h, p.2) ∈ Complex.slitPlane := by
    obtain ⟨κ, hκ, hκn⟩ := Metric.eventually_nhds_iff.1 hnear
    exact ⟨min (κ / 2) ρ, lt_min (half_pos hκ) hρ, min_le_right _ _, fun h hh => hκn
      (by rw [Real.dist_eq, sub_zero]; linarith [min_le_left (κ / 2) ρ])⟩
  set K : Set (Circle × ℂ) := univ ×ˢ (e.symm '' (Icc (-κ) κ ×ˢ Icc (-ρ) ρ))
  have hsqκ : Icc (-κ) κ ×ˢ Icc (-ρ) ρ ⊆ e.target :=
    (prod_mono (Icc_subset_Icc (by linarith) hκρ) subset_rfl).trans hsq
  have hK : IsCompact K := isCompact_univ.prod
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hes.continuousOn.mono hsqκ))
  set g : Circle × ℂ → ℂ := fun a => (boxCut ((e a.2).1 / κ) * boxCut ((e a.2).2 / ρ) : ℝ) *
    Complex.log (φ (tube (a.1, e.symm (0, (e a.2).2))) / φ (tube a))
  set G : Circle × ℂ → ℂ := fun a => if a.2 ∈ e.source then g a else 0
  have hoff : ∀ a, a ∉ K → G a = 0 := fun a ha => by
    simp only [G]
    split_ifs with has
    · have hnot : ¬(|(e a.2).1| ≤ κ ∧ |(e a.2).2| ≤ ρ) := fun h => ha
        ⟨mem_univ _, e a.2, ⟨abs_le.1 h.1, abs_le.1 h.2⟩, e.left_inv has⟩
      rcases not_and_or.1 hnot with h | h
      · simp [g, boxCut_of_ge (show 1 ≤ |(e a.2).1 / κ| by
          rw [abs_div, abs_of_pos hκ, le_div_iff₀ hκ]; linarith)]
      · simp [g, boxCut_of_ge (show 1 ≤ |(e a.2).2 / ρ| by
          rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]; linarith)]
    · rfl
  -- the facts at a point of the box
  have hbox : ∀ a : Circle × ℂ, a.2 ∈ e.source → |(e a.2).1| ≤ κ → |(e a.2).2| ≤ ρ →
      φ (tube a) ≠ 0 ∧
        φ (tube (a.1, e.symm (0, (e a.2).2))) / φ (tube a) ∈ Complex.slitPlane := by
    intro a has h1 h2
    have h := hκ1 _ h1 (a.1, (e a.2).2) ⟨mem_univ _, abs_le.1 h2⟩
    simpa [b, e.left_inv has] using h
  have hG : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ G := fun a => by
    by_cases ha : a ∈ K
    swap
    · exact (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds ha) hoff)
    obtain ⟨-, q, hq, hqa⟩ := ha
    have has : a.2 ∈ e.source := hqa ▸ e.map_target (hsqκ hq)
    have hqe : e a.2 = q := hqa ▸ e.right_inv (hsqκ hq)
    obtain ⟨hne, hslit⟩ := hbox a has (abs_le.2 (hqe ▸ hq.1)) (abs_le.2 (hqe ▸ hq.2))
    have hsnd : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (Prod.snd : Circle × ℂ → ℂ) a :=
      contMDiffAt_snd
    have hea : ContDiffAt ℝ ∞ e a.2 := he.contDiffAt (e.open_source.mem_nhds has)
    have hL : ContDiffAt ℝ ∞ (fun w => e.symm (0, (e w).2)) a.2 :=
      (hes.contDiffAt (e.open_target.mem_nhds
        (hsq ⟨hρ0, hqe ▸ hq.2⟩))).comp a.2 (contDiffAt_const.prodMk hea.snd)
    have hcut : ContDiffAt ℝ ∞
        (fun w => ((boxCut ((e w).1 / κ) * boxCut ((e w).2 / ρ) : ℝ) : ℂ)) a.2 :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp a.2
        ((contDiff_boxCut.contDiffAt.comp a.2 (hea.fst.div_const κ)).mul
          (contDiff_boxCut.contDiffAt.comp a.2 (hea.snd.div_const ρ)))
    have hnum : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun a : Circle × ℂ => φ (tube (a.1, e.symm (0, (e a.2).2)))) a :=
      ((hφ.contMDiff.comp hld.contMDiff).contMDiffAt).comp a
        (contMDiffAt_fst.prodMk (hL.contMDiffAt.comp a hsnd))
    have hden : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun a : Circle × ℂ => φ (tube a)) a := (hφ.contMDiff.comp hld.contMDiff).contMDiffAt
    set z₀ : ℂ × ℂ × ℂ := (((boxCut ((e a.2).1 / κ) * boxCut ((e a.2).2 / ρ) : ℝ) : ℂ),
      φ (tube (a.1, e.symm (0, (e a.2).2))), φ (tube a))
    have h12 : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ × ℂ => z.2.1) z₀ :=
      (contDiff_fst.comp contDiff_snd).contDiffAt
    have h22 : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ × ℂ => z.2.2) z₀ :=
      (contDiff_snd.comp contDiff_snd).contDiffAt
    have hdiv : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ × ℂ => z.2.1 / z.2.2) z₀ :=
      (h12.mul (h22.inv (show z₀.2.2 ≠ 0 from hne))).congr_of_eventuallyEq
        (Eventually.of_forall fun z => div_eq_mul_inv z.2.1 z.2.2)
    have hlog : ContDiffAt ℝ ∞ Complex.log (z₀.2.1 / z₀.2.2) :=
      (Complex.contDiffAt_log hslit).restrict_scalars ℝ
    have hF : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ × ℂ => z.1 * Complex.log (z.2.1 / z.2.2)) z₀ :=
      contDiffAt_fst.mul (hlog.comp z₀ (f := fun z : ℂ × ℂ × ℂ => z.2.1 / z.2.2) hdiv)
    have hg : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ g a :=
      hF.contMDiffAt.comp a ((hcut.contMDiffAt.comp a hsnd).prodMk_space (hnum.prodMk_space hden))
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [(e.open_source.preimage continuous_snd).mem_nhds has] with a' ha'
    exact if_pos ha'
  set E := Function.extend tube G fun _ => 0
  have hEtube : ∀ a, E (tube a) = G a := fun a => hemb.injective.extend_apply G _ a
  have hEout : ∀ y ∉ range tube, E y = 0 := fun y hy => Function.extend_apply' _ _ _ hy
  have hact : ∀ a, a.2 ∈ e.source → G a ≠ 0 → |(e a.2).1| ≤ κ ∧ |(e a.2).2| ≤ ρ := by
    intro a has ha
    by_contra h
    refine ha (hoff a fun ⟨_, q, hq, hqa⟩ => h ?_)
    rw [← hqa, e.right_inv (hsqκ hq)]
    exact ⟨abs_le.2 hq.1, abs_le.2 hq.2⟩
  refine ⟨E, κ / 2, half_pos hκ, contMDiff_extend_zero hemb hld hG hK hoff, fun y hy => ?_,
    fun y hy => ?_, fun y hy => ?_, fun θ w hw h1 h2 => ?_⟩
  · by_contra hne
    obtain ⟨⟨θ, w⟩, rfl⟩ : y ∈ range tube := by_contra fun h => hne (hEout y h)
    change E (tube (θ, w)) ≠ 0 at hne
    rw [hEtube] at hne
    have hw : w ∈ e.source := by_contra fun h => hne (if_neg h)
    obtain ⟨h1, h2⟩ := hact (θ, w) hw hne
    have he0 : (e w).1 = 0 := (hH θ w hw).symm.trans hy
    refine hne ?_
    simp only [G, if_pos hw, g]
    rw [show ((0 : ℝ), (e w).2) = e w from Prod.ext he0.symm rfl, e.left_inv hw,
      div_self (hbox (θ, w) hw h1 h2).1, Complex.log_one, mul_zero]
  · by_contra hne
    have hE0 : E y ≠ 0 := fun h => hne (by simp [h])
    obtain ⟨⟨θ, w⟩, rfl⟩ : y ∈ range tube := by_contra fun h => hE0 (hEout y h)
    rw [hEtube] at hne hE0
    have hw : w ∈ e.source := by_contra fun h => hE0 (if_neg h)
    obtain ⟨-, h2⟩ := hact (θ, w) hw hE0
    refine hne ?_
    have hn : ‖φ (tube (θ, e.symm (0, (e w).2)))‖ = 1 := hb0 (θ, 0, (e w).2) rfl (abs_le.1 h2)
    simp [G, g, hw, Complex.log_re, hn, hφ.norm_eq_one _ hy]
  · obtain ⟨⟨θ, w⟩, rfl⟩ : y ∈ range tube := by_contra fun h => hy (hEout y h)
    exact ⟨θ, w, by_contra fun h => hy ((hEtube _).trans (if_neg h)), rfl⟩
  · obtain ⟨hne, hslit⟩ := hbox (θ, w) hw (h1.le.trans (by linarith)) (h2.trans (by linarith))
    rw [hEtube]
    simp only [G, if_pos hw, g]
    rw [boxCut_of_le (show |(e w).1 / κ| ≤ 1 / 2 by
        rw [abs_div, abs_of_pos hκ, div_le_iff₀ hκ]; linarith),
      boxCut_of_le (show |(e w).2 / ρ| ≤ 1 / 2 by
        rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]; linarith), one_mul, Complex.ofReal_one,
      one_mul, Complex.exp_log (Complex.slitPlane_ne_zero hslit), mul_div_cancel₀ _ hne]

variable [IsManifold (𝓡 3) ∞ N]

/-- A sheet is turned along sheets, keeping its values on the edge, to one which in narrow boxes
of the tube is constant on the lines of the second coordinate, with the value on the edge. -/
theorem IsSheet.exists_radialTurn (hφ : P.IsSheet φ) (hemb : IsOpenEmbedding tube)
    (hld : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tube) {ι : Type*} [Finite ι]
    (e : ι → OpenPartialHomeomorph ℂ (ℝ × ℝ)) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hsq : ∀ i, Icc (-ρ i) (ρ i) ×ˢ Icc (-ρ i) (ρ i) ⊆ (e i).target)
    (he : ∀ i, ContDiffOn ℝ ∞ (e i) (e i).source)
    (hes : ∀ i, ContDiffOn ℝ ∞ (e i).symm (e i).target)
    (hdisj : Pairwise fun i j => Disjoint (e i).source (e j).source)
    (hH : ∀ i θ, ∀ w ∈ (e i).source, P.height (tube (θ, w)) = (e i w).1) :
    ∃ (Φ : ℝ → N → ℂ) (κ : ℝ), 0 < κ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × N => Φ p.1 p.2) ∧ Φ 0 = φ ∧
      (∀ s, EqOn (Φ s) φ P.edge) ∧ (∀ s ∈ Icc (0 : ℝ) 1, P.IsSheet (Φ s)) ∧
      ∀ i θ, ∀ w ∈ (e i).source, |(e i w).1| < κ → |(e i w).2| ≤ ρ i / 2 →
        Φ 1 (tube (θ, w)) = φ (tube (θ, (e i).symm (0, (e i w).2))) := by
  classical
  have := Fintype.ofFinite ι
  choose E k hk hE hE0 hre hsupp hval using fun i =>
    exists_turnMap hφ hemb hld (e i) (hρ i) (hsq i) (he i) (hes i) (hH i)
  set F : N → ℂ := fun y => ∑ i, E i y
  have hF0 : EqOn F 0 P.edge := fun y hy => Finset.sum_eq_zero fun i _ => hE0 i hy
  obtain ⟨κ, ⟨hsheet, hκi⟩, hκ⟩ :=
    (((hφ.eventually_isSheet_edgeTurned (E := F) (contMDiff_finsetSum fun i _ => hE i) hF0
      (fun y hy => by simp [F, Complex.re_sum, hre _ y hy])).and
      (eventually_all.2 fun i => nhdsWithin_le_nhds (gt_mem_nhds (hk i)))).and
      self_mem_nhdsWithin).exists
  refine ⟨P.edgeTurned φ F κ, κ / 2, half_pos hκ,
    contMDiff_edgeTurned hφ.contMDiff (contMDiff_finsetSum fun i _ => hE i) κ, edgeTurned_zero,
    fun s y hy => edgeTurned_eq_of_eq_zero (hF0 hy), hsheet, fun i θ w hw h1 h2 => ?_⟩
  have hh : P.height (tube (θ, w)) ≤ κ / 2 := by
    rw [hH i θ w hw]
    exact (le_abs_self _).trans h1.le
  have hFi : F (tube (θ, w)) = E i (tube (θ, w)) :=
    Finset.sum_eq_single i (fun j _ hj => by_contra fun hne => by
      obtain ⟨θ', w', hw', heq⟩ := hsupp j _ hne
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (hemb.injective heq)
      exact disjoint_left.1 (hdisj hj) hw' hw) (by simp)
  rw [edgeTurned_of_le_half hκ hh, hFi, Complex.ofReal_one, one_mul,
    hval i θ w hw (h1.trans (by linarith [hκi i])) h2]

end Canon.Sutured.Piece

end
