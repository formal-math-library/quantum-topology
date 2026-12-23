/-
A plane tangle with one maximum and one minimum is isotopic to a vertical strand.
-/
import Canon.Lemmas.PlaneTangle.Framings
import Canon.Lemmas.PlaneTangle.Push
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Zigzag

/-!
# Zigzags of plane tangles

A half twist of the plane carries a vertical strand onto a strand with one minimum and one maximum.

## Main results

* `PlaneTangle.isIsotopic_of_isPreconnected`: framed tangles that are the same strand are isotopic.
* `PlaneTangle.exists_isIsotopic_zig`: **zigzags are straightened.**
-/

open Set Filter Topology FurtherTheorems FurtherTheorems.FramedCurves ShadedPlanar Autonomous.WordCat
  FurtherNotions.PlanarIsotopy ShortProofs.TuraevViroExtended
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PlaneTangle

variable {a b : List Bool} {x : Bool}

/-! ### Strands -/

/-- The normal vectors of two framed tangles with the same curves are parallel. -/
theorem exists_nor_eq_smul_of_pic_eq {c d : List Bool} {M : FramedCurves 0 a b}
    {N : FramedCurves 0 c d} (h : pic M = pic N) {z : ℂ} (hz : z ∈ pic M) :
    ∃ r : ℝ, nor N z = r • nor M z := by
  have hc : M.carrier = N.carrier := by
    ext y
    simpa [pic] using Set.ext_iff.1 h (spot y)
  have h1 : point z ∈ M.carrier := hz
  have h2 : point z ∈ N.carrier := hc ▸ h1
  have h3 : range (M.framing.frame ⟨_, h1⟩) = {M.framing.frame ⟨_, h1⟩ 0} :=
    (range_eq_iff _ _).2 ⟨fun j => congrArg _ (Fin.ext (by simp)), fun y hy => ⟨0, hy.symm⟩⟩
  have h4 : N.framing.frame ⟨_, h2⟩ 0 ∈ Submodule.span ℝ {M.framing.frame ⟨_, h1⟩ 0} := by
    have h5 : N.framing.frame ⟨_, h2⟩ 0 ∈ (HigherBord.tangentSpace N.carrier (point z))ᗮ :=
      (N.framing.span_frame ⟨_, h2⟩).le (Submodule.subset_span (mem_range_self 0))
    have h6 : (HigherBord.tangentSpace N.carrier (point z))ᗮ ≤
        (HigherBord.tangentSpace M.carrier (point z))ᗮ := by rw [hc]
    rw [← h3, M.framing.span_frame]
    exact h6 h5
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h4
  exact ⟨r, by rw [nor, nor, M.frameAt_eq h1, N.frameAt_eq h2, ← map_smul, hr]⟩

/-- The directions of the normal vectors are continuous. -/
theorem continuousOn_dir_nor (M : FramedCurves 0 a b) :
    ContinuousOn (fun z => dir (nor M z)) (pic M) := fun z hz =>
  (continuousWithinAt_pi.1 ((isMovie_still M).framed (z, 0) hz).continuousWithinAt 0).comp
    (f := fun z => (z, (0 : ℝ))) (by fun_prop) fun _ h => h

/-- **Strands.** Framed tangles that are the same connected curve are isotopic. -/
theorem isIsotopic_of_isPreconnected {M N : FramedCurves 0 [x] b} (h : pic M = pic N)
    (hc : IsPreconnected (pic M)) : M.IsIsotopic N := by
  have hg : ContinuousOn (fun z => ⟪dir (nor M z), dir (nor N z)⟫) (pic M) :=
    (continuousOn_dir_nor M).inner (𝕜 := ℝ) (h ▸ continuousOn_dir_nor N)
  have key : ∀ z ∈ pic M, ∃ r c : ℝ, r ≠ 0 ∧ 0 < c ∧ nor N z = r • nor M z ∧
      ⟪dir (nor M z), dir (nor N z)⟫ = c * r := fun z hz => by
    obtain ⟨r, hr⟩ := exists_nor_eq_smul_of_pic_eq h hz
    have h1 : 0 < ‖nor M z‖ := norm_pos_iff.2 (nor_ne_zero hz)
    have h2 : 0 < ‖nor N z‖ := norm_pos_iff.2 (nor_ne_zero (h ▸ hz))
    refine ⟨r, ‖nor N z‖⁻¹ * ‖nor M z‖, ?_, by positivity, hr, ?_⟩
    · rintro rfl
      exact h2.ne' (by rw [hr, zero_smul, norm_zero])
    · rw [dir, dir, real_inner_smul_left, real_inner_smul_right]
      nth_rw 2 [hr]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
  -- the lower ends have the same direction
  obtain ⟨z₀, hz₀, h₀⟩ : ∃ z ∈ pic M, 0 < ⟪dir (nor M z), dir (nor N z)⟫ := by
    obtain ⟨l, hl, -, hM⟩ := (isMovie_still M).bottom 0
    obtain ⟨l', hl', -, hN⟩ := (isMovie_still N).bottom 0
    obtain ⟨⟨r, s⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hl
    obtain ⟨⟨r', _⟩, rfl, hx⟩ := List.map_eq_singleton_iff.1 hl'
    simp only [List.mem_singleton, exists_eq_left, forall_eq, mem_Iic, mem_ofPred_eq] at hM hN hx
    obtain ⟨c, hc, e⟩ := (hM r (by simp)).2 (by simp)
    have h1 : (r : ℂ) ∈ pic M := (hM r (by simp)).1.2 (by simp)
    obtain ⟨c', hc', e'⟩ := (hN r (by simp)).2 ((hN r (by simp)).1.1 (h ▸ h1))
    refine ⟨r, h1, ?_⟩
    rw [e, e', hx]
    have := mul_pos hc hc'
    cases s <;> simpa [Complex.inner, mul_comm] using this
  refine isIsotopic_of_shows (shows_self M) ⟨h.symm, fun z hz => ?_⟩
  obtain ⟨r, c, hr, hc0, e, e'⟩ := key z hz
  refine ⟨r, lt_of_not_ge fun h1 => ?_, e⟩
  obtain ⟨w, hw, h3⟩ := hc.intermediate_value hz hz₀ hg
    ⟨e'.trans_le (mul_nonpos_of_nonneg_of_nonpos hc0.le h1), h₀.le⟩
  obtain ⟨r, c, hr, hc0, -, e⟩ := key w hw
  exact mul_ne_zero hc0.ne' hr (e.symm.trans h3)

/-! ### Twists -/

/-- A twist about the centre of the square moves the curves inside the square. -/
theorem isPush_planeTwist {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ z : ℂ, 1 / 4 ≤ ‖z - Complex.I / 2‖ → f (‖z - Complex.I / 2‖ ^ 2) = 0) :
    IsPush fun y => planeTwist (Complex.I / 2) (y.2 • f) y.1 := by
  have hV : ContDiff ℝ ∞ fun y : ℂ × ℝ => planeTwist (Complex.I / 2) (y.2 • f) y.1 :=
    (contDiff_planeTwist_smul (Complex.I / 2) hf).comp (contDiff_snd.prodMk contDiff_fst)
  have hfar : ∀ (z : ℂ) (u : ℝ), 1 / 4 ≤ ‖z - Complex.I / 2‖ →
      planeTwist (Complex.I / 2) (u • f) z = z := fun z u hz =>
    planeTwist_of_eq_zero (by rw [Pi.smul_apply, h z hz, smul_zero])
  have hlevel : ∀ s : Set ℝ, (∀ t ∈ s, 1 / 4 < |t - 1 / 2|) →
      IsLevel (fun y => planeTwist (Complex.I / 2) (y.2 • f) y.1) s := fun s hs u => by
    refine ⟨.refl ℝ, fun z hz => ?_⟩
    have h1 : 1 / 4 < ‖z - Complex.I / 2‖ :=
      (hs _ hz).trans_le (by simpa using Complex.abs_im_le_norm (z - Complex.I / 2))
    have h2 : (fun y : ℂ × ℝ => planeTwist (Complex.I / 2) (y.2 • f) y.1) =ᶠ[𝓝 (z, u)]
        Prod.fst := by
      have h3 : Continuous fun y : ℂ × ℝ => ‖y.1 - Complex.I / 2‖ := by fun_prop
      filter_upwards [h3.continuousAt.eventually_const_lt h1] with y hy using hfar _ _ hy.le
    rw [h2.fderiv_eq, fderiv_fst, h2.self_of_nhds]
    exact ⟨hz, rfl, 1, one_pos, fun v => (one_mul _).symm⟩
  refine ⟨hV, fun z => by simp [planeTwist], fun y v => ?_, fun y hy => ?_,
    hlevel _ fun t ht => ?_, hlevel _ fun t ht => ?_⟩
  · -- the inverse twist
    have h1 : Differentiable ℝ fun z => planeTwist (Complex.I / 2) (-(y.2 • f)) z := by
      have := ((contDiff_planeTwist_smul (Complex.I / 2) hf).comp
        (contDiff_const (c := -y.2).prodMk contDiff_id)).differentiable (by simp)
      simpa [Function.comp_def] using this
    set z := planeTwist (Complex.I / 2) (y.2 • f) y.1 with hz
    have h2 : planeTwist (Complex.I / 2) (-(y.2 • f)) z = y.1 := planeTwist_neg _ _ _
    have h3 := (hV.differentiable (by simp)
      (planeTwist (Complex.I / 2) (-(y.2 • f)) z, y.2)).hasFDerivAt.comp z
        ((h1 z).hasFDerivAt.prodMk (hasFDerivAt_const y.2 z))
    have h4 := h3.unique ((hasFDerivAt_id z).congr_of_eventuallyEq
      (.of_forall fun w => planeTwist_neg' _ _ _))
    refine ⟨fderiv ℝ (fun z => planeTwist (Complex.I / 2) (-(y.2 • f)) z) z v, ?_⟩
    have h5 := DFunLike.congr_fun h4 v
    rw [h2] at h5
    exact h5
  · rw [hfar]
    · exact hy
    · have := Complex.abs_re_le_norm (y.1 - Complex.I / 2)
      simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.I_re, zero_div, sub_zero] at this
      linarith
  · rw [abs_of_neg (by linarith [mem_Iic.1 ht])]
    linarith [mem_Iic.1 ht]
  · rw [abs_of_pos (by linarith [mem_Ici.1 ht])]
    linarith [mem_Ici.1 ht]

/-- **Zigzags are straightened.** -/
theorem exists_isIsotopic_zig (x : Bool) : ∃ M N : FramedCurves 0 [x] [x], M.IsIsotopic N ∧
    Draws M [] ∧ Draws N [⟨[], .cup x, [x]⟩, ⟨[x], .cap x, []⟩] := by
  have hl : Real.exp (Real.log (1 / 4) - Real.pi / 8 + Real.pi / 8) = 1 / 4 := by
    rw [sub_add_cancel, Real.exp_log (by norm_num)]
  obtain ⟨f, hf, hfar, hd⟩ := exists_isDrawing_planeTwist (fun _ : Empty => (false, 0)) (fun _ => 0)
    (σ := 1) (.inl rfl) (Complex.I / 2) (Real.log (1 / 4) - Real.pi / 8)
  rw [hl] at hfar hd
  obtain ⟨F, -, hF⟩ := exists_isOrientedDiffeo_planeTwist (Complex.I / 2) hf
  have hS := hd F (1 / 2) hF (by norm_num)
  rw [show (Complex.I / 2).re = 0 by simp, show (Complex.I / 2).im = 1 / 2 by simp, sub_self,
    add_halves, abs_zero, zero_add, if_pos rfl, if_pos rfl] at hS
  obtain ⟨M, hM, -, hM'⟩ := exists_draws_of_isDrawing (show IsPath [x] [] [x] from rfl)
    (isDrawing_line (fun _ : Empty => (false, 0)) (fun _ => 0) one_half_pos) (by simp)
  obtain ⟨P, hP, -, hP'⟩ := exists_draws_of_isDrawing (a := [x]) (b := [x])
    (show IsPath (S := strandSig) [x] [⟨[], .cup x, [x]⟩, ⟨[x], .cap x, []⟩] [x] from
      ⟨rfl, rfl, rfl⟩) hS (by simp)
  obtain ⟨N, h, hN⟩ :=
    (isPush_planeTwist (f := -f) hf.neg fun z hz => by simp [hfar z hz]).exists_shows M
  have h1 : pic N = F '' lines {0} := by
    rw [hN.1, hM]
    ext z
    obtain ⟨z, rfl⟩ := F.surjective z
    rw [F.injective.mem_set_image, hF]
    simp [planeTwist_neg]
  refine ⟨M, P, h.trans (isIsotopic_of_isPreconnected (h1.trans ?_) ?_), hM', hP'⟩
  · simpa using hP.symm
  · rw [h1]
    have h2 := (convex_singleton (0 : ℝ)).is_linear_preimage Complex.reLm.isLinear
    exact h2.isPreconnected.image _ F.continuous.continuousOn

end PlaneTangle
