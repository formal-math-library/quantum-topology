/-
Turning a straight end of an arc and moving it along the vertical line over its puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Straighten
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Turning straight ends

A straight end with velocity `ζ`, centre height `h` and half-width `w` is isotopic, through ends
that differ from it only near the puncture, to the straight end with velocity `ζ exp γ`, centre
`h'` and half-width `w'`, provided the interval spanned by both segments over the puncture meets
no other point of the link.  The imaginary part of `γ` says how the end turns around the puncture.

## Main statements

* `Skein.RogerYang.Straighten.exists_turn`: turning and moving one straight end.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Straighten

/-- The horizontal part of a straight end of velocity `ζ` turned by the multiple `k t` of `γ`. -/
def turnFst (ζ γ : ℂ) (k : ℝ → ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) * ζ * Complex.exp ((k t : ℂ) * γ)

theorem hasDerivAt_turnFst {ζ γ : ℂ} {k : ℝ → ℝ} {k' t : ℝ} (hk : HasDerivAt k k' t) :
    HasDerivAt (turnFst ζ γ k)
      (ζ * Complex.exp ((k t : ℂ) * γ) * (1 + ((t * k' : ℝ) : ℂ) * γ)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * ζ) ζ t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ζ
  have h2 : HasDerivAt (fun t : ℝ => (k t : ℂ) * γ) ((k' : ℂ) * γ) t :=
    hk.ofReal_comp.mul_const γ
  refine (h1.fun_mul h2.cexp).congr_deriv ?_
  push_cast
  ring

theorem norm_turnFst {ζ γ : ℂ} {k : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ‖turnFst ζ γ k t‖ = ‖ζ‖ * (t * Real.exp (k t * γ.re)) := by
  rw [turnFst, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
    Complex.norm_exp, Complex.re_ofReal_mul]
  ring

/-- A slowly turned ray is met once at each distance from the origin. -/
theorem injOn_turnFst {ζ γ : ℂ} {k k' : ℝ → ℝ} (hζ : ζ ≠ 0) (hk : ∀ t, HasDerivAt k (k' t) t)
    (hslow : ∀ t, 0 ≤ t → |t * k' t| * ‖γ‖ < 1) : InjOn (turnFst ζ γ k) (Ici 0) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => t * Real.exp (k t * γ.re))
      (Real.exp (k t * γ.re) * (1 + t * k' t * γ.re)) t := fun t => by
    refine ((hasDerivAt_id t).fun_mul ((hk t).mul_const γ.re).exp).congr_deriv ?_
    simp only [id_eq]
    ring
  have hmono : StrictMonoOn (fun t => t * Real.exp (k t * γ.re)) (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      fun t ht => by
        refine mul_pos (Real.exp_pos _) ?_
        have h1 : |t * k' t * γ.re| < 1 := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm γ) (abs_nonneg _)).trans_lt
            (hslow t (interior_subset ht))
        linarith [(abs_lt.1 h1).1]
  intro t ht s hs e
  have h := congrArg (fun z : ℂ => ‖z‖) e
  simp only [norm_turnFst (show 0 ≤ t from ht), norm_turnFst (show 0 ≤ s from hs)] at h
  exact hmono.injOn ht hs (mul_left_cancel₀ (norm_ne_zero_iff.2 hζ) h)

/-- A slowly turned ray is immersed. -/
theorem turnFst_deriv_ne_zero {ζ γ : ℂ} {k : ℝ → ℝ} {k' t : ℝ} (hζ : ζ ≠ 0)
    (hslow : |t * k'| * ‖γ‖ < 1) :
    ζ * Complex.exp ((k t : ℂ) * γ) * (1 + ((t * k' : ℝ) : ℂ) * γ) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero hζ (Complex.exp_ne_zero _)) fun h => ?_
  have h1 : ‖((t * k' : ℝ) : ℂ) * γ‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  linarith

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {V : Set Sbar} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- **Turning a straight end and moving it along its line.**  The new parametrisation differs from
the old one in this arc only, and there only in the half of the rectangle at this end. -/
theorem exists_turn (h : IsLinkParam V c a) {χ : OpenPartialHomeomorph Sbar ℂ} (j : Fin m)
    (e : Bool) (hχ : IsEndChart V χ (endPoint (a j) e)) {δ : ℝ} {ζ : ℂ} {h₀ w : ℝ}
    (hst : IsStraightEnd χ (a j ∘ endFlip e) δ ζ h₀ w) (γ : ℂ) {h₁ w' : ℝ} (hw' : 0 < w')
    (hfree : ∀ y ∈ Icc (min (h₀ - w) (h₁ - w')) (max (h₀ + w) (h₁ + w')),
      (endPoint (a j) e, y) ∉ restSet c a j ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, a j (endFlip e (1, s)) ≠ (endPoint (a j) e, y)) :
    ∃ (A : ℝ × ℝ → Sbar × ℝ) (h' : IsLinkParam V c (Function.update a j A)),
      LinkClass.mk (linkOf h') = LinkClass.mk (linkOf h) ∧
      (∀ p ∈ bandRect, 1 / 2 ≤ (endFlip e p).1 → A p = a j p) ∧
      endPoint A e = endPoint (a j) e ∧
      ∃ δ' ∈ Ioc (0 : ℝ) (1 / 2), δ' ≤ δ ∧
        IsStraightEnd χ (A ∘ endFlip e) δ' (ζ * Complex.exp γ) h₁ w' := by
  set v := endPoint (a j) e
  set B := a j ∘ endFlip e
  have hB : IsArcParam V B := (h.isArcParam j).comp_endFlip e
  obtain ⟨hδ, hζ, hw, hstr⟩ := hst
  set δ₀ := min δ (1 / 2)
  have hδ₀ : δ₀ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨lt_min hδ.1 (by norm_num), min_le_right _ _⟩
  have hδ₀δ : endRect δ₀ ⊆ endRect δ := endRect_mono (min_le_left _ _)
  have hB1 : ∀ p ∈ endRect δ₀, (B p).1 ∈ χ.source ∧ χ (B p).1 = straightFst ζ p ∧
      (B p).2 = straightSnd h₀ w p := fun p hp => by
    obtain ⟨g1, g2⟩ := hstr p (hδ₀δ hp)
    rw [g2]
    exact ⟨χ.map_target g1, χ.right_inv g1, rfl⟩
  -- the box
  have hle : min (h₀ - w) (h₁ - w') ≤ max (h₀ + w) (h₁ + w') :=
    (min_le_left _ _).trans ((by linarith : h₀ - w ≤ h₀ + w).trans (le_max_left _ _))
  have hK := isCompact_restSet h j
  obtain ⟨r, ε, hr, hε, hout⟩ := exists_box hχ (A := fun _ => B)
    (hB.contMDiffOn.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2)
    (K := fun _ => restSet c a j) (isCompact_Icc.prod hK) (δ₁ := δ₀)
    (lo := fun _ => min (h₀ - w) (h₁ - w')) (hi := fun _ => max (h₀ + w) (h₁ + w'))
    continuousOn_const continuousOn_const (fun _ _ => hle) (fun _ _ y hy => by
    refine ⟨(hfree y hy).1, fun q hq hqt he => ?_⟩
    have hV : (B q).1 ∈ V := by
      rw [he]
      exact (hB.mem_iff (0, 0) (zero_mk_mem_endRect zero_le_one (by norm_num))).2 (Or.inl rfl)
    rcases (hB.mem_iff q hq).1 hV with h0 | h1
    · linarith [hδ₀.1]
    · obtain ⟨t, s⟩ := q
      change t = 1 at h1
      subst h1
      exact (hfree y hy).2 s hq.2 he)
  -- the cut-off
  have hnζ : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  obtain ⟨σ, hσ0, hσ1, hσr⟩ := ((eventually_lt_nhds hδ₀.1).and
    ((continuous_const.mul continuous_id).continuousAt.eventually_lt
      (continuousAt_const (y := r)) (by simpa using hr) :
      ∀ᶠ x in 𝓝 (0 : ℝ), (‖ζ‖ * Real.exp |γ.re|) * x < r)).exists_gt
  have hη : (0 : ℝ) < 1 / (2 * (‖γ‖ + 1)) := by positivity
  obtain ⟨δ₂, κ, hδ₂, hδ₂σ, hκ, hκI, hκ1, hκ0, hκd⟩ := exists_logCutoff hη hσ0
  let k : ℝ → ℝ → ℝ := fun u t => Real.smoothTransition u * κ t
  let F : ℝ → ℝ × ℝ → ℂ × ℝ := fun u p =>
    (turnFst ζ γ (k u) p.1, blend (k u) (straightSnd h₀ w) (straightSnd h₁ w') p)
  have hk : ∀ u t, HasDerivAt (k u) (Real.smoothTransition u * deriv κ t) t := fun u t =>
    (hκ.differentiable (by simp) t).hasDerivAt.const_mul _
  have hkI : ∀ u t, 0 ≤ k u t ∧ k u t ≤ 1 := fun u t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg u) (hκI t).1,
      mul_le_one₀ (Real.smoothTransition.le_one u) (hκI t).1 (hκI t).2⟩
  have hslow : ∀ u t, 0 ≤ t → |t * (Real.smoothTransition u * deriv κ t)| * ‖γ‖ < 1 := by
    intro u t ht
    have h1 : |t * deriv κ t| ≤ 1 / (2 * (‖γ‖ + 1)) :=
      abs_le.2 ⟨(hκd t ht).1, (hκd t ht).2.trans hη.le⟩
    have h2 : |t * (Real.smoothTransition u * deriv κ t)| ≤ 1 / (2 * (‖γ‖ + 1)) := by
      rw [mul_left_comm, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one u)).trans h1
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg γ)).trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith [norm_nonneg γ]
  have hZd : ∀ u p, HasFDerivAt (fun p : ℝ × ℝ => turnFst ζ γ (k u) p.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ζ * Complex.exp ((k u p.1 : ℂ) * γ) *
        (1 + ((p.1 * (Real.smoothTransition u * deriv κ p.1) : ℝ) : ℂ) * γ))) p := fun u p =>
    ((hasDerivAt_turnFst (hk u p.1)).hasFDerivAt.comp p hasFDerivAt_fst).congr_fderiv
      (by ext <;> simp)
  have hHs : ∀ u t, 0 < (1 - k u t) * w + k u t * w' := fun u t => by
    rcases (hkI u t).2.lt_or_eq with hlt | heq
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) hw)
        (mul_nonneg (hkI u t).1 hw'.le)
    · rw [heq]; linarith
  have hksm : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => k p.1 p.2.1 :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hκ.comp (contDiff_fst.comp contDiff_snd))
  obtain ⟨𝒜, hsm, harc, hfar, hnear⟩ := exists_family_of_coords (U := univ) (A := fun _ : ℝ => B)
    (fun _ _ => hB) (hB.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2) hχ
    (fun _ _ => rfl) hδ₀ hσ1 hσ0.le le_rfl
    (fun _ _ p hp => (hB1 p hp).1) (K := fun _ => restSet c a j)
    (fun _ _ => by
      rw [image_comp, image_endFlip]
      exact h.disjoint_image_restSet j) (F := F)
    ((((((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        contDiff_const).mul ((Complex.ofRealCLM.contDiff.comp hksm).mul contDiff_const).cexp)
      ).prodMk ((contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).add
        (hksm.smul ((contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).sub
          (contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))))).contDiffOn)
    (fun u _ p hp hpR => by
      rw [(hB1 p hpR).2.1, (hB1 p hpR).2.2]
      simp [F, turnFst, blend, k, straightFst, hκ0 _ hp, Complex.real_smul])
    (fun u _ p hp hpσ => by
      refine hout 0 (left_mem_Icc.2 zero_le_one) _ _ ?_ ?_
      · simp only [F]
        rw [norm_turnFst hp.1.1]
        refine lt_of_le_of_lt ?_ (show ‖ζ‖ * Real.exp |γ.re| * σ < r from hσr)
        rw [mul_assoc ‖ζ‖]
        refine mul_le_mul_of_nonneg_left ?_ hnζ.le
        rw [mul_comm (Real.exp _) σ]
        refine mul_le_mul hpσ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hσ0.le
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_nonneg (hkI u p.1).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hkI u p.1).2
      · refine add_smul_sub_mem_Ioo (hkI u p.1) ?_ ?_
        all_goals
          simp only [straightSnd, mem_Ioo]
          constructor <;>
            nlinarith [hp.2.1, hp.2.2, le_max_left (h₀ + w) (h₁ + w'),
              le_max_right (h₀ + w) (h₁ + w'), min_le_left (h₀ - w) (h₁ - w'),
              min_le_right (h₀ - w) (h₁ - w')])
    (fun u _ => by
      refine ⟨?_, fun p hp => ?_, fun p hp => ?_, ?_⟩
      · rintro ⟨t, s⟩ hp ⟨t', s'⟩ hp' he
        obtain rfl : t = t' := injOn_turnFst hζ (hk u) (hslow u) hp.1.1 hp'.1.1
          (congrArg Prod.fst he :)
        have e2 : blend (k u) (straightSnd h₀ w) (straightSnd h₁ w') (t, s) =
            blend (k u) (straightSnd h₀ w) (straightSnd h₁ w') (t, s') := congrArg Prod.snd he
        simp only [blend, straightSnd, smul_eq_mul] at e2
        have e3 : ((1 - k u t) * w + k u t * w') * (s - s') = 0 := by linear_combination e2
        rw [sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left (hHs u t).ne')]
      · have hH : HasFDerivWithinAt (blend (k u) (straightSnd h₀ w) (straightSnd h₁ w')) _
            (endRect δ₀) p := hasFDerivWithinAt_blend (S := endRect δ₀) (hk u p.1)
          (((hasFDerivAt_snd.const_mul w).const_add h₀).hasFDerivWithinAt)
          (((hasFDerivAt_snd.const_mul w').const_add h₁).hasFDerivWithinAt)
        rw [((hZd u p).hasFDerivWithinAt.prodMk hH).fderivWithin
          (uniqueDiffOn_endRect hδ₀.1 p hp), injective_iff_map_eq_zero]
        rintro ⟨x, y⟩ hxy
        obtain rfl : x = 0 := by
          have h1 := congrArg Prod.fst hxy
          simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.coe_fst', Prod.fst_zero, smul_eq_zero] at h1
          exact h1.resolve_right (turnFst_deriv_ne_zero hζ (hslow u p.1 hp.1.1))
        have h2 := congrArg Prod.snd hxy
        simp at h2
        have e3 : ((1 - k u p.1) * w + k u p.1 * w') * y = 0 := by linear_combination h2
        exact Prod.ext rfl ((mul_eq_zero.1 e3).resolve_left (hHs u p.1).ne')
      · simp [F, turnFst, hζ]
      · intro s _ s' _ hlt
        simp only [F, blend, straightSnd, smul_eq_mul]
        nlinarith [hHs u 0])
  have hdis : ∀ u, Disjoint ((𝒜 u ∘ endFlip e) '' bandRect) (restSet c a j) := fun u => by
    rw [image_comp, image_endFlip]
    exact (harc u trivial).2
  have h0 : EqOn (𝒜 0 ∘ endFlip e) (a j) bandRect := fun p hp => by
    have hp' := mapsTo_endFlip e hp
    have : B (endFlip e p) = a j p := congrArg (a j) (endFlip_endFlip e p)
    rw [Function.comp_apply, ← this]
    rcases lt_or_ge (endFlip e p).1 δ₀ with hlt | hge
    · have hR : endFlip e p ∈ endRect δ₀ := ⟨⟨hp'.1.1, hlt.le⟩, hp'.2⟩
      obtain ⟨g1, g2⟩ := hnear 0 trivial _ hp' hlt
      obtain ⟨g3, g4⟩ := hstr _ (hδ₀δ hR)
      rw [g2, g4]
      simp [F, turnFst, blend, k, straightFst, Real.smoothTransition.zero, Complex.real_smul]
    · exact hfar 0 _ hge
  have hmk := mk_eq_of_family h j (contMDiffOn_family_endFlip e hsm) h0
    (fun u => (harc u trivial).1.comp_endFlip e) hdis
  have hflip : (𝒜 1 ∘ endFlip e) ∘ endFlip e = 𝒜 1 := by
    funext p
    simp [endFlip_endFlip]
  have hnew : ∀ p ∈ endRect δ₂, straightFst (ζ * Complex.exp γ) p ∈ χ.target ∧
      𝒜 1 p = (χ.symm (straightFst (ζ * Complex.exp γ) p), straightSnd h₁ w' p) := by
    intro p hp
    have hlt : p.1 < δ₀ := hp.1.2.trans_lt (hδ₂σ.trans hσ1)
    obtain ⟨g1, g2⟩ := hnear 1 trivial p ⟨⟨hp.1.1, by linarith [hδ₀.2]⟩, hp.2⟩ hlt
    have e1 : F 1 p = (straightFst (ζ * Complex.exp γ) p, straightSnd h₁ w' p) := by
      simp [F, turnFst, blend, k, straightFst, Real.smoothTransition.one, hκ1 _ hp.1.2,
        Complex.real_smul, mul_assoc]
    rw [e1] at g1 g2
    exact ⟨g1, g2.trans rfl⟩
  refine ⟨𝒜 1 ∘ endFlip e, _, hmk, fun p hp hfl => ?_, ?_, δ₂, ⟨hδ₂, ?_⟩, ?_, ?_⟩
  · rw [Function.comp_apply, hfar 1 _ (hδ₀.2.trans hfl)]
    simp [B, endFlip_endFlip]
  · change (𝒜 1 (endFlip e (endFlip e (0, 0)))).1 = v
    rw [endFlip_endFlip, (hnew _ (zero_mk_mem_endRect hδ₂.le (by norm_num))).2]
    simp only [straightFst, zero_smul]
    rw [← hχ.map_self, χ.left_inv hχ.mem_source]
  · linarith [hδ₀.2]
  · linarith [min_le_left δ (1 / 2)]
  · rw [hflip]
    exact ⟨⟨hδ₂, by linarith [hδ₀.2]⟩, mul_ne_zero hζ (Complex.exp_ne_zero γ), hw', hnew⟩

end Skein.RogerYang.Straighten
