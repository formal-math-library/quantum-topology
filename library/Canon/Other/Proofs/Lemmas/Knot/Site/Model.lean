import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.Band.Configuration
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfArcs

/-!
# The model of a band site

The caps of the model are the regular zero set `x² + 2χ(y) = 1` of the plane `z = 0` in the ball.
Away from a compact core of the open ball they are the strands, and a smooth field is tangent to
both there, equal to `x ∂/∂y` on the strands. No closed regular curve runs in the caps.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cut-off of the model is smooth. -/
lemma contDiff_siteCutoff : ContDiff ℝ ∞ siteCutoff :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

/-- The cut-off vanishes away from the middle of the strands. -/
lemma siteCutoff_eq_zero {y : ℝ} (h : 3 / 2 ≤ y ^ 2) : siteCutoff y = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off decreases away from the middle of the strands. -/
lemma siteCutoff_le_of_sq_le {y y' : ℝ} (h : y ^ 2 ≤ y' ^ 2) : siteCutoff y' ≤ siteCutoff y :=
  smoothTransition.monotone (by linarith)

/-- The cut-off has nonzero derivative where it is a half. -/
lemma deriv_siteCutoff_ne_zero {y : ℝ} (h : siteCutoff y = 1 / 2) : deriv siteCutoff y ≠ 0 := by
  set a := 3 - 2 * y ^ 2 with ha
  have h' : smoothTransition a = 1 / 2 := h
  have h0 : 0 < a := by
    by_contra hn
    rw [smoothTransition.zero_of_nonpos (not_lt.1 hn)] at h'
    norm_num at h'
  have h1 : a < 1 := by
    by_contra hn
    rw [smoothTransition.one_of_one_le (not_lt.1 hn)] at h'
    norm_num at h'
  have hy : y ≠ 0 := by
    rintro rfl
    norm_num [ha] at h1
  have hd : HasDerivAt (fun z : ℝ => 3 - 2 * z ^ 2) (-(4 * y)) y :=
    (((hasDerivAt_pow 2 y).const_mul 2).const_sub 3).congr_deriv (by norm_num; ring)
  have hd' : HasDerivAt siteCutoff (deriv smoothTransition a * -(4 * y)) y :=
    ((smoothTransition.contDiff.differentiable (n := 1) (by simp) a).hasDerivAt).comp y hd
  rw [hd'.deriv]
  exact mul_ne_zero (deriv_smoothTransition_pos h0 h1).ne' (by simp [hy])

/-- The compact part of the model outside which the caps are the strands. -/
def siteCore : Set E3 :=
  {p | p ∈ closedBall 0 2 ∧ p 2 = 0 ∧ p 0 ^ 2 ≤ 1 ∧ p 1 ^ 2 ≤ 3 / 2}

/-- The core is compact. -/
lemma isCompact_siteCore : IsCompact siteCore := by
  refine (isCompact_closedBall (0 : E3) 2).inter_right
    (show IsClosed ({p : E3 | p 2 = 0} ∩ ({p | p 0 ^ 2 ≤ 1} ∩ {p | p 1 ^ 2 ≤ 3 / 2})) from
      (isClosed_eq ?_ continuous_const).inter
        ((isClosed_le ?_ continuous_const).inter (isClosed_le ?_ continuous_const)))
  all_goals fun_prop

/-- The core lies inside the open ball. -/
lemma siteCore_subset_ball : siteCore ⊆ ball 0 2 := fun p ⟨_, h2, h0, h1⟩ => by
  have := EuclideanSpace.norm_sq_eq p
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, h2] at this
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg p]

/-- Outside the core the caps are the strands. -/
lemma mem_siteCaps_iff {p : E3} (hp : p ∉ siteCore) : p ∈ siteCaps ↔ p ∈ siteStrands := by
  have key : ∀ h : p ∈ closedBall (0 : E3) 2, p 2 = 0 → p 0 ^ 2 ≤ 1 → siteCutoff (p 1) = 0 :=
    fun hb h2 h0 => siteCutoff_eq_zero (le_of_not_ge fun h1 => hp ⟨hb, h2, h0, h1⟩)
  constructor
  · rintro ⟨hb, h2, h⟩
    have hn : 0 ≤ siteCutoff (p 1) := smoothTransition.nonneg _
    rw [key hb h2 (by linarith)] at h
    exact ⟨hb, h2, by linarith⟩
  · rintro ⟨hb, h2, h⟩
    exact ⟨hb, h2, by rw [key hb h2 h.le, h]; ring⟩

/-- The caps are compact. -/
lemma isCompact_siteCaps : IsCompact siteCaps := by
  have := contDiff_siteCutoff.continuous
  refine (isCompact_closedBall (0 : E3) 2).inter_right ((isClosed_eq ?_ continuous_const).inter
    (isClosed_eq ?_ ?_))
  all_goals fun_prop

/-- The field of the model: tangent to the caps and, away from their middle, to the strands. -/
def siteField (p : E3) : E3 := !₂[-deriv siteCutoff (p 1), p 0, 0]

/-- The field is smooth. -/
lemma contDiff_siteField : ContDiff ℝ ∞ siteField := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [siteField]
  · exact ((contDiff_infty_iff_deriv.1 contDiff_siteCutoff).2.comp
      (contDiff_piLp_apply 2 (i := 1))).neg
  · exact contDiff_piLp_apply 2
  · exact contDiff_const

/-- The field has no zero on the caps. -/
lemma siteField_ne_zero {p : E3} (hp : p ∈ siteCaps) : siteField p ≠ 0 := fun h => by
  have h0 : deriv siteCutoff (p 1) = 0 := by simpa [siteField] using congrArg (fun v : E3 => v 0) h
  have h1 : p 0 = 0 := by simpa [siteField] using congrArg (fun v : E3 => v 1) h
  refine deriv_siteCutoff_ne_zero ?_ h0
  have := hp.2.2
  rw [h1] at this
  linarith

/-- On the strands outside the core the field is `x ∂/∂y`. -/
lemma siteField_eq_of_notMem {p : E3} (hp : p ∈ siteStrands) (hc : p ∉ siteCore) :
    siteField p = p 0 • EuclideanSpace.single 1 1 := by
  have h1 : 3 / 2 < p 1 ^ 2 := by
    by_contra h
    exact hc ⟨hp.1, hp.2.1, hp.2.2.le, not_lt.1 h⟩
  have hd : deriv siteCutoff (p 1) = 0 := by
    have he : siteCutoff =ᶠ[𝓝 (p 1)] fun _ => (0 : ℝ) := by
      filter_upwards [((continuous_id.pow 2).isOpen_preimage _ isOpen_Ioi).mem_nhds
        (show p 1 ^ 2 ∈ Ioi (3 / 2 : ℝ) from h1)] with y hy
      exact siteCutoff_eq_zero (le_of_lt hy)
    rw [he.deriv_eq, deriv_const]
  ext i
  fin_cases i <;> simp [siteField, hd]

/-- The two equations of the caps. -/
def siteEquation (p : E3) : ℂ :=
  ((p 0 ^ 2 + 2 * siteCutoff (p 1) - 1 : ℝ) : ℂ) + ((p 2 : ℝ) : ℂ) * Complex.I

/-- In the ball, the caps are the zeros of their equations. -/
lemma mem_siteCaps_iff_siteEquation {p : E3} (hp : p ∈ closedBall (0 : E3) 2) :
    p ∈ siteCaps ↔ siteEquation p = 0 := by
  simp only [siteCaps, mem_ofPred_eq, hp, true_and, siteEquation, Complex.ext_iff]
  simp [pow_two]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- The equations are smooth, with differential `(2x dx + 2χ' dy, dz)`. -/
lemma hasFDerivAt_siteEquation (p : E3) :
    ContDiff ℝ ∞ siteEquation ∧ ∀ v : E3, fderiv ℝ siteEquation p v =
      ((2 * p 0 * v 0 + 2 * deriv siteCutoff (p 1) * v 1 : ℝ) : ℂ) +
        ((v 2 : ℝ) : ℂ) * Complex.I := by
  have hs : ContDiff ℝ ∞ siteEquation :=
    (Complex.ofRealCLM.contDiff.comp ((((contDiff_piLp_apply 2).pow 2).add
      (contDiff_const.mul (contDiff_siteCutoff.comp (contDiff_piLp_apply 2 (i := 1))))).sub
      contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2 (i := 2))).mul contDiff_const)
  refine ⟨hs, fun v => ?_⟩
  have h : HasDerivAt (fun t : ℝ => siteEquation (p + t • v)) (fderiv ℝ siteEquation p v) 0 :=
    (hs.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (f := fun t : ℝ => p + t • v)
      ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul ℝ v)) (by simp)
  have hpi : ∀ i, HasDerivAt (fun t : ℝ => (p + t • v) i) (v i) 0 := fun i => by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  have hχ : HasDerivAt (fun t : ℝ => siteCutoff ((p + t • v) 1))
      (deriv siteCutoff (p 1) * v 1) 0 :=
    (contDiff_siteCutoff.differentiable (by simp) _).hasDerivAt.comp_of_eq 0 (hpi 1) (by simp)
  exact h.unique (((((((hpi 0).pow 2).add (hχ.const_mul 2)).sub_const 1).ofReal_comp).add
    (((hpi 2).ofReal_comp).mul_const Complex.I)).congr_deriv (by simp [mul_assoc]))

/-- Near each of their points in the open ball the caps are a straight line in smooth coordinates
along the field. -/
lemma exists_siteChart {p : E3} (hp : p ∈ siteCaps) (hb : p ∈ ball (0 : E3) 2) :
    ∃ ψ : OpenPartialHomeomorph E3 (ℝ × ℂ), p ∈ ψ.source ∧ ψ.source ⊆ ball 0 2 ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source, q ∈ siteCaps ↔ (ψ q).2 = 0) ∧
      ∀ q ∈ ψ.source, (fderiv ℝ ψ q (siteField q)).2 = 0 := by
  set f : E3 → ℝ × ℂ := fun q => (inner ℝ (siteField p) q, siteEquation q)
  have hs := (hasFDerivAt_siteEquation p).1
  have hf : ContDiff ℝ ∞ f := (contDiff_const.inner ℝ contDiff_id).prodMk hs
  have hfd : ∀ q v, fderiv ℝ f q v = (inner ℝ (siteField p) v, fderiv ℝ siteEquation q v) := by
    intro q v
    have h : HasFDerivAt f ((innerSL ℝ (siteField p)).prod (fderiv ℝ siteEquation q)) q :=
      ((innerSL ℝ (siteField p)).hasFDerivAt).prodMk (hs.differentiable (by simp) q).hasFDerivAt
    rw [h.fderiv]
    simp
  have hinj : Injective (fderiv ℝ f p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hfd, (hasFDerivAt_siteEquation p).2 v, Prod.ext_iff, Complex.ext_iff] at hv
    simp [siteField, PiLp.inner_apply, Fin.sum_univ_three] at hv
    obtain ⟨hl, he, hz⟩ := hv
    have hne : p 0 ^ 2 + deriv siteCutoff (p 1) ^ 2 ≠ 0 := fun h => by
      have h0 : p 0 = 0 := by nlinarith [sq_nonneg (deriv siteCutoff (p 1))]
      have h1 : deriv siteCutoff (p 1) = 0 := by nlinarith
      exact siteField_ne_zero hp (by ext i; fin_cases i <;> simp [siteField, h0, h1])
    have h0 : v 0 = 0 := (mul_eq_zero.1 (show (p 0 ^ 2 + deriv siteCutoff (p 1) ^ 2) * v 0 = 0 by
      linear_combination p 0 / 2 * he - deriv siteCutoff (p 1) * hl)).resolve_left hne
    have h1 : v 1 = 0 := (mul_eq_zero.1 (show (p 0 ^ 2 + deriv siteCutoff (p 1) ^ 2) * v 1 = 0 by
      linear_combination deriv siteCutoff (p 1) / 2 * he + p 0 * hl)).resolve_left hne
    ext i
    fin_cases i <;> simp [h0, h1, hz]
  obtain ⟨ψ, hpψ, hψe, hψs⟩ := exists_chart_of_bijective_fderiv hf (x := p)
    ⟨hinj, ((fderiv ℝ f p).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp)).1 hinj⟩
  refine ⟨ψ.restrOpen _ isOpen_ball, ⟨hpψ, hb⟩, inter_subset_right,
    hf.contDiffOn.congr fun q _ => hψe q, hψs.mono inter_subset_left, fun q hq => ?_,
    fun q hq => ?_⟩
  · show _ ↔ (ψ q).2 = 0
    rw [hψe, mem_siteCaps_iff_siteEquation (ball_subset_closedBall hq.2)]
  · show (fderiv ℝ ψ q (siteField q)).2 = 0
    rw [show (ψ : E3 → ℝ × ℂ) = f from funext hψe, hfd,
      (hasFDerivAt_siteEquation q).2 (siteField q)]
    simp [siteField]
    ring

/-- No regular closed curve runs in the caps. -/
lemma exists_notMem_siteCaps {c : ℝ → E3} (hc : Differentiable ℝ c) (hper : Periodic c 1)
    (hne : ∀ t, deriv c t ≠ 0) : ∃ t, c t ∉ siteCaps := by
  by_contra! h
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (show ContinuousOn (fun t => c t 1 ^ 2) (Icc (0 : ℝ) 1) by
      have := hc.continuous; fun_prop)
  have hmax : ∀ t, c t 1 ^ 2 ≤ c t₀ 1 ^ 2 := fun t => by
    obtain ⟨u, hu, hut⟩ := hper.exists_mem_Ico₀ one_pos t
    rw [hut]
    exact ht₀ (Ico_subset_Icc_self hu)
  have hci : ∀ i t, HasDerivAt (fun t => c t i) (deriv c t i) t := fun i t =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hc t).hasDerivAt
  have hy : c t₀ 1 ≠ 0 := fun e => by
    have := (h t₀).2.2
    rw [e, show siteCutoff 0 = 1 from smoothTransition.one_of_one_le (by norm_num)] at this
    nlinarith
  have h1 : deriv c t₀ 1 = 0 := by
    have := IsLocalMax.hasDerivAt_eq_zero (f := fun t => c t 1 ^ 2) (Eventually.of_forall hmax)
      ((hci 1 t₀).pow 2)
    simpa [hy] using this
  have h2 : ∀ t, deriv c t 2 = 0 := fun t =>
    (hci 2 t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => (h u).2.1))
  have heq : ∀ t, 2 * c t 0 * deriv c t 0 +
      2 * deriv siteCutoff (c t 1) * deriv c t 1 = 0 := fun t => by
    have hd := (((hci 0 t).pow 2).add
      ((((contDiff_siteCutoff.differentiable (by simp)) (c t 1)).hasDerivAt.comp t
        (hci 1 t)).const_mul 2)).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun u => by
            show c u 0 ^ 2 + 2 * siteCutoff (c u 1) = 1
            rw [(h u).2.2]; ring))
    simp [mul_assoc] at hd ⊢
    linarith
  have h0 : deriv c t₀ 0 ≠ 0 := fun e => hne t₀ (by
    ext i; fin_cases i <;> simp [e, h1, h2])
  have hx : c t₀ 0 = 0 := by simpa [h1, h0] using heq t₀
  refine h0 ((hci 0 t₀).unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun u => ?_)))
  show c u 0 = 0
  have := (h u).2.2
  have e := (h t₀).2.2
  rw [hx] at e
  nlinarith [siteCutoff_le_of_sq_le (hmax u), sq_nonneg (c u 0)]

end Canon
