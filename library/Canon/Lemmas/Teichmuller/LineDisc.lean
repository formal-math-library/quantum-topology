/-
The disc cut off in the upper half-plane by a line from infinity to infinity.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.SchoenfliesTheorem
import Canon.Lemmas.Teichmuller.Moebius
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty

/-!
# The disc of a line from infinity to infinity

An injective curve in the upper half-plane both of whose ends rise to infinity bounds, together
with the point at infinity, a closed disc that stays above the lowest point of the curve. A
connected set that misses the curve and has a point no higher than this lowest point misses the
disc. In particular the disc misses its translates by transformations that move the curve off
itself and either keep heights or move infinity.

## Main definitions

* `Teichmuller.lineLoop`: the curve with its point at infinity, read through `z ↦ -1 / z`.
* `Teichmuller.lineDomain`: the open disc.

## Main statements

* `Teichmuller.disjoint_lineDomain`: connected sets with a low point miss the disc.
* `Teichmuller.disjoint_lineDomain_smul`: translates of the disc miss it.
* `Teichmuller.exists_disc_of_line`: the image of the closed disc under a map that is injective
  on it and extends to infinity.
-/

open UpperHalfPlane Filter Topology Set Jordan
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- The point of the plane of a point of the upper half-plane under `z ↦ -1 / z`. -/
def negInvCoe (z : ℍ) : ℂ :=
  -(z : ℂ)⁻¹

/-- The curve `l` with its point at infinity, read through `z ↦ -1 / z`. -/
def lineLoop (l : ℝ → ℍ) : Set ℂ :=
  insert 0 (range fun t => negInvCoe (l t))

/-- The open disc cut off by `l`. -/
def lineDomain (l : ℝ → ℍ) : Set ℍ :=
  negInvCoe ⁻¹' inside (lineLoop l)

theorem continuous_negInvCoe : Continuous negInvCoe :=
  (UpperHalfPlane.continuous_coe.inv₀ UpperHalfPlane.ne_zero).neg

theorem injective_negInvCoe : Function.Injective negInvCoe := fun _ _ h =>
  UpperHalfPlane.ext (inv_injective (neg_injective h))

theorem negInvCoe_ne_zero (z : ℍ) : negInvCoe z ≠ 0 :=
  neg_ne_zero.2 (inv_ne_zero z.ne_zero)

theorem im_negInvCoe_pos (z : ℍ) : 0 < (negInvCoe z).im := by
  rw [negInvCoe, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos z.im_pos (Complex.normSq_pos.2 z.ne_zero)

theorem tendsto_negInvCoe_atImInfty : Tendsto negInvCoe atImInfty (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_iff, atImInfty_mem]
  refine ⟨2 / ε, fun z hz => ?_⟩
  show dist (negInvCoe z) 0 < ε
  rw [dist_zero_right, negInvCoe, norm_neg, norm_inv]
  have h1 : z.im ≤ ‖(z : ℂ)‖ := (le_abs_self _).trans (Complex.abs_im_le_norm (z : ℂ))
  have h2 : (2 / ε)⁻¹ < ε := by rw [inv_div]; linarith
  exact (inv_anti₀ (by positivity) (hz.trans h1)).trans_lt h2

/-- A point of the upper half-plane read back from its image. -/
theorem negInvCoe_ofComplex {w : ℂ} (hw : 0 < w.im) :
    negInvCoe (ofComplex (-w⁻¹)) = w := by
  have h : 0 < (-w⁻¹).im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hw (Complex.normSq_pos.2 fun h => by simp [h] at hw)
  rw [ofComplex_apply_of_im_pos h, negInvCoe]
  simp [inv_neg]

/-- Reading back is continuous at the points above the real axis. -/
theorem continuousAt_ofComplex_neg_inv {w : ℂ} (hw : 0 < w.im) :
    ContinuousAt (fun w : ℂ => ofComplex (-w⁻¹)) w := by
  have h : 0 < (-w⁻¹).im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hw (Complex.normSq_pos.2 fun h => by simp [h] at hw)
  refine ContinuousAt.comp (g := ofComplex) (ofComplex.continuousAt ?_)
    (continuousAt_id.inv₀ fun e => by simp [show w = 0 from e] at hw).neg
  simp only [ofComplex, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact ⟨⟨_, h⟩, rfl⟩

variable {l : ℝ → ℍ}

/-- The curve with its point at infinity is a Jordan curve. -/
theorem isJordanCurve_lineLoop (hl : Continuous l) (hinj : Function.Injective l)
    (h₀ : Tendsto l atBot atImInfty) (h₁ : Tendsto l atTop atImInfty) :
    IsJordanCurve (lineLoop l) := by
  set f : ℝ → ℂ := fun θ => if θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) then
    negInvCoe (l (Real.tan θ)) else 0 with hf
  have hpi := Real.pi_pos
  have hsum : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
  have hin : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), f θ = negInvCoe (l (Real.tan θ)) :=
    fun θ hθ => if_pos hθ
  have hout : ∀ θ ∉ Ioo (-(Real.pi / 2)) (Real.pi / 2), f θ = 0 := fun θ hθ => if_neg hθ
  have hf0 : f (-(Real.pi / 2)) = 0 := hout _ fun h => lt_irrefl _ h.1
  have hf1 : f (Real.pi / 2) = 0 := hout _ fun h => lt_irrefl _ h.2
  have hfc : ContinuousOn f (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | h1
    · rw [continuousWithinAt_Icc_iff_Ici (by linarith), continuousWithinAt_Ioi_iff_Ici.symm,
        ContinuousWithinAt, hf0]
      refine ((tendsto_negInvCoe_atImInfty.comp h₀).comp
        Real.tendsto_tan_neg_pi_div_two).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show -(Real.pi / 2) < Real.pi / 2 by linarith)] with θ hθ
      exact (hin θ hθ).symm
    rcases eq_or_lt_of_le hθ.2 with rfl | h2
    · rw [continuousWithinAt_Icc_iff_Iic (by linarith), continuousWithinAt_Iio_iff_Iic.symm,
        ContinuousWithinAt, hf1]
      refine ((tendsto_negInvCoe_atImInfty.comp h₁).comp
        Real.tendsto_tan_pi_div_two).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show -(Real.pi / 2) < Real.pi / 2 by linarith)] with θ hθ
      exact (hin θ hθ).symm
    · have hc : ContinuousAt (fun θ => negInvCoe (l (Real.tan θ))) θ :=
        (continuous_negInvCoe.comp hl).continuousAt.comp
          ((Real.continuousOn_tan_Ioo).continuousAt (Ioo_mem_nhds h1 h2))
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds h1 h2] with θ hθ
      exact (hin θ hθ).symm
  have hfi : InjOn f (Ico (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro s hs t ht e
    rcases eq_or_lt_of_le hs.1 with rfl | hs1 <;> rcases eq_or_lt_of_le ht.1 with rfl | ht1
    · rfl
    · rw [hf0, hin t ⟨ht1, ht.2⟩] at e
      exact absurd e.symm (negInvCoe_ne_zero _)
    · rw [hf0, hin s ⟨hs1, hs.2⟩] at e
      exact absurd e (negInvCoe_ne_zero _)
    · rw [hin s ⟨hs1, hs.2⟩, hin t ⟨ht1, ht.2⟩] at e
      rw [← Real.arctan_tan hs1 hs.2, ← Real.arctan_tan ht1 ht.2,
        hinj (injective_negInvCoe e)]
  have : Fact ((0 : ℝ) < Real.pi) := ⟨hpi⟩
  set F : AddCircle Real.pi → ℂ := AddCircle.liftIco Real.pi (-(Real.pi / 2)) f with hF
  have hcoe : ∀ θ ∈ Ico (-(Real.pi / 2)) (-(Real.pi / 2) + Real.pi),
      F (θ : AddCircle Real.pi) = f θ := fun θ hθ => AddCircle.liftIco_coe_apply hθ
  have hsurj : ∀ x : AddCircle Real.pi,
      ∃ θ ∈ Ico (-(Real.pi / 2)) (-(Real.pi / 2) + Real.pi), (θ : AddCircle Real.pi) = x :=
    fun x => Set.eq_univ_iff_forall.1 (AddCircle.coe_image_Ico_eq Real.pi (-(Real.pi / 2))) x
  refine ⟨F ∘ (AddCircle.homeomorphCircle hpi.ne').symm, ?_, ?_, ?_⟩
  · exact (AddCircle.liftIco_continuous (by rw [hsum, hf0, hf1]) (by rwa [hsum])).comp
      (Homeomorph.continuous _)
  · refine Function.Injective.comp (fun x y e => ?_) (Homeomorph.injective _)
    obtain ⟨s, hs, rfl⟩ := hsurj x
    obtain ⟨t, ht, rfl⟩ := hsurj y
    rw [hcoe s hs, hcoe t ht] at e
    rw [hsum] at hs ht
    rw [hfi hs ht e]
  · rw [range_comp, (Homeomorph.surjective _).range_eq, image_univ]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨θ, hθ, rfl⟩ := hsurj x
      rw [hcoe θ hθ]
      by_cases h : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
      · rw [hin θ h]; exact Or.inr ⟨_, rfl⟩
      · rw [hout θ h]; exact Or.inl rfl
    · rintro w (rfl | ⟨t, rfl⟩)
      · exact ⟨_, (hcoe _ ⟨le_rfl, by linarith⟩).trans hf0⟩
      · refine ⟨(Real.arctan t : AddCircle Real.pi), ?_⟩
        have hm := Real.arctan_mem_Ioo t
        rw [hcoe _ ⟨hm.1.le, by rw [hsum]; exact hm.2⟩, hin _ hm, Real.tan_arctan]

/-- The inside of the loop lies in the upper half-plane. -/
theorem im_pos_of_mem_inside {w : ℂ} (hw : w ∈ inside (lineLoop l)) : 0 < w.im := by
  by_contra h
  rw [not_lt] at h
  have hw0 : w ≠ 0 := fun e => hw.1 (e ▸ Or.inl rfl)
  let C : Set ℂ := (fun r : ℝ => r • w) '' Ici 1
  have hC : C ⊆ (lineLoop l)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩ (e | ⟨t, e⟩)
    · exact smul_ne_zero (zero_lt_one.trans_le hr).ne' hw0 e
    · have := im_negInvCoe_pos (l t)
      rw [show negInvCoe (l t) = r • w from e, Complex.smul_im, smul_eq_mul] at this
      nlinarith [zero_lt_one.trans_le (show (1 : ℝ) ≤ r from hr)]
  have hsub : C ⊆ connectedComponentIn (lineLoop l)ᶜ w :=
    (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn
      ⟨1, self_mem_Ici, one_smul _ _⟩ hC
  obtain ⟨R, hR⟩ := (hw.2.subset hsub).exists_norm_le
  have h1 := hR _ ⟨max 1 ((R + 1) / ‖w‖), mem_Ici.2 (le_max_left _ _), rfl⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le (le_max_left _ _))] at h1
  have h2 : (R + 1) / ‖w‖ * ‖w‖ = R + 1 := div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw0)
  have h3 := mul_le_mul_of_nonneg_right (le_max_right 1 ((R + 1) / ‖w‖)) (norm_nonneg w)
  linarith

/-- The lowest point of the curve. -/
theorem exists_lowest (hl : Continuous l) (h₀ : Tendsto l atBot atImInfty)
    (h₁ : Tendsto l atTop atImInfty) : ∃ t₀, ∀ t, (l t₀).im ≤ (l t).im := by
  refine (UpperHalfPlane.continuous_im.comp hl).exists_forall_le ?_
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨tendsto_comap.comp h₀, tendsto_comap.comp h₁⟩

/-- A point under which the curve does not pass is not in the disc. -/
theorem notMem_lineDomain (hl : Continuous l) (h₀ : Tendsto l atBot atImInfty)
    (h₁ : Tendsto l atTop atImInfty) {u : ℍ}
    (hu : ∀ t, (l t).re = u.re → u.im < (l t).im) : u ∉ lineDomain l := fun hin => by
  obtain ⟨t₀, ht₀⟩ := exists_lowest hl h₀ h₁
  let C : Set ℂ := (fun r : ℝ × ℝ => -((r.1 : ℂ) + r.2 * Complex.I)⁻¹) ''
    (({u.re} : Set ℝ) ×ˢ Ioc 0 u.im ∪ univ ×ˢ Ioo 0 (l t₀).im)
  have hconn : IsPreconnected C := by
    obtain ⟨σ, hσ⟩ := exists_between (lt_min u.im_pos (l t₀).im_pos)
    refine (IsPreconnected.union (u.re, σ)
      (show (u.re, σ) ∈ ({u.re} : Set ℝ) ×ˢ Ioc 0 u.im from
        ⟨rfl, hσ.1, (hσ.2.trans_le (min_le_left _ _)).le⟩)
      (show (u.re, σ) ∈ (univ : Set ℝ) ×ˢ Ioo 0 (l t₀).im from
        ⟨mem_univ _, hσ.1, hσ.2.trans_le (min_le_right _ _)⟩)
      (isPreconnected_singleton.prod isPreconnected_Ioc)
      (isPreconnected_univ.prod isPreconnected_Ioo)).image _ ?_
    refine ((ContinuousOn.inv₀ (by fun_prop) fun r hr e => ?_).neg)
    have := congrArg Complex.im e
    simp at this
    rcases hr with hr | hr <;> linarith [hr.2.1]
  have hC : C ⊆ (lineLoop l)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩ hmem
    have hpos : 0 < r.2 := by rcases hr with hr | hr <;> exact hr.2.1
    have hne : (r.1 : ℂ) + r.2 * Complex.I ≠ 0 := fun e => by
      simpa [hpos.ne'] using congrArg Complex.im e
    rcases hmem with e | ⟨t, e⟩
    · exact hne (inv_eq_zero.1 (neg_eq_zero.1 e))
    · have e' : (l t : ℂ) = (r.1 : ℂ) + r.2 * Complex.I := inv_injective (neg_injective e)
      have hre : (l t).re = r.1 := by rw [← coe_re, e']; simp
      have him : (l t).im = r.2 := by rw [← coe_im, e']; simp
      rcases hr with hr | hr
      · linarith [hu t (hre.trans hr.1), hr.2.2]
      · linarith [ht₀ t, hr.2.2]
  have hmem : negInvCoe u ∈ C :=
    ⟨(u.re, u.im), Or.inl ⟨rfl, u.im_pos, le_rfl⟩, by
      simp [negInvCoe, ← coe_re, ← coe_im, Complex.re_add_im]⟩
  have hsub : C ⊆ inside (lineLoop l) :=
    (hconn.subset_connectedComponentIn hmem hC).trans (connectedComponentIn_subset_inside hin)
  obtain ⟨R, hR⟩ := (hin.2.subset (hconn.subset_connectedComponentIn hmem hC)).exists_norm_le
  obtain ⟨σ, hσ⟩ := exists_between
    (lt_min (l t₀).im_pos (inv_pos.2 (lt_max_of_lt_right one_pos : (0 : ℝ) < max (R + 1) 1)))
  have h := hR _ ⟨(0, σ), Or.inr ⟨mem_univ _, hσ.1, hσ.2.trans_le (min_le_left _ _)⟩, rfl⟩
  simp only [Complex.ofReal_zero, zero_add, norm_neg, norm_inv, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hσ.1] at h
  have h' := (inv_lt_inv₀ (inv_pos.2 (lt_max_of_lt_right one_pos)) hσ.1).2
    (hσ.2.trans_le (min_le_right _ _))
  rw [inv_inv] at h'
  linarith [le_max_left (R + 1) 1]

/-- The points of the disc lie above the lowest point of the curve. -/
theorem im_lt_of_mem_lineDomain (hl : Continuous l) (h₀ : Tendsto l atBot atImInfty)
    (h₁ : Tendsto l atTop atImInfty) {t₀ : ℝ} (ht₀ : ∀ t, (l t₀).im ≤ (l t).im) {u : ℍ}
    (hu : u ∈ lineDomain l) : (l t₀).im < u.im := by
  by_contra h
  rw [not_lt] at h
  refine notMem_lineDomain hl h₀ h₁ (fun t hre => ?_) hu
  refine (h.trans (ht₀ t)).lt_of_ne fun e => hu.1 (Or.inr ⟨t, congrArg negInvCoe ?_⟩)
  exact UpperHalfPlane.ext (Complex.ext hre (e.symm))

/-- Below a given height the closed disc is bounded. -/
theorem exists_re_le (hl : Continuous l) (h₀ : Tendsto l atBot atImInfty)
    (h₁ : Tendsto l atTop atImInfty) (Y : ℝ) :
    ∃ R, ∀ u ∈ lineDomain l ∪ range l, u.im ≤ Y → |u.re| ≤ R := by
  have hK : IsCompact {t | (l t).im ≤ Y} := by
    refine (Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_le
      (UpperHalfPlane.continuous_im.comp hl) continuous_const, ?_⟩)
    have hhigh : {z : ℍ | Y < z.im} ∈ atImInfty :=
      (atImInfty_mem _).2 ⟨Y + 1, fun z hz => (lt_add_one Y).trans_le hz⟩
    obtain ⟨a, ha⟩ := Filter.mem_atBot_sets.1 (h₀ hhigh)
    obtain ⟨b, hb⟩ := Filter.mem_atTop_sets.1 (h₁ hhigh)
    refine (Metric.isBounded_Icc a b).subset fun t (ht : (l t).im ≤ Y) => ⟨?_, ?_⟩
    · by_contra h
      exact absurd (ha t (not_le.1 h).le) ht.not_gt
    · by_contra h
      exact absurd (hb t (not_le.1 h).le) ht.not_gt
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (f := fun t => (l t).re) (UpperHalfPlane.continuous_re.comp hl).continuousOn
  refine ⟨R, ?_⟩
  rintro u (hu | ⟨t, rfl⟩) hY
  · by_contra h
    refine notMem_lineDomain hl h₀ h₁ (fun t hre => ?_) hu
    by_contra him
    exact h (hre ▸ hR t (show (l t).im ≤ Y from (not_lt.1 him).trans hY))
  · exact hR t hY

/-- A connected set that misses the curve and has a point no higher than its lowest point misses
the disc. -/
theorem disjoint_lineDomain (hl : Continuous l) (h₀ : Tendsto l atBot atImInfty)
    (h₁ : Tendsto l atTop atImInfty) {C : Set ℍ} (hC : IsPreconnected C)
    (hdisj : Disjoint C (range l)) {t₀ : ℝ} (ht₀ : ∀ t, (l t₀).im ≤ (l t).im) {u : ℍ}
    (hu : u ∈ C) (him : u.im ≤ (l t₀).im) : Disjoint C (lineDomain l) := by
  refine disjoint_left.2 fun v hv hvD => ?_
  have hC' : negInvCoe '' C ⊆ (lineLoop l)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (e | ⟨t, e⟩)
    · exact negInvCoe_ne_zero z e
    · exact disjoint_left.1 hdisj hz ⟨t, injective_negInvCoe e⟩
  have hsub := ((hC.image _ continuous_negInvCoe.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ hv) hC').trans (connectedComponentIn_subset_inside hvD)
  exact (im_lt_of_mem_lineDomain hl h₀ h₁ ht₀ (hsub (mem_image_of_mem _ hu))).not_ge him

/-- A transformation that moves infinity brings high points down. -/
theorem exists_forall_smul_im_le {N : SL(2, ℝ)} (hN : N 1 0 ≠ 0) {m : ℝ} (hm : 0 < m) :
    ∃ A, ∀ z : ℍ, A ≤ z.im → (N • z).im ≤ m := by
  refine ⟨max 1 (1 / (N 1 0 ^ 2 * m)), fun z hz => ?_⟩
  have hc : 0 < N 1 0 ^ 2 := by positivity
  have h1 : 1 / (N 1 0 ^ 2 * m) ≤ z.im := (le_max_right _ _).trans hz
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : N 1 0 ^ 2 * z.im ^ 2 ≤ (N 1 0 * z.re + N 1 1) ^ 2 + (N 1 0 * z.im) ^ 2 := by
    nlinarith [sq_nonneg (N 1 0 * z.re + N 1 1)]
  rw [sl2_smul_im, div_le_iff₀ (lt_of_lt_of_le (mul_pos hc (pow_pos z.im_pos 2)) h2)]
  nlinarith [z.im_pos]

section Domain

variable (hl : Continuous l) (hinj : Function.Injective l) (h₀ : Tendsto l atBot atImInfty)
  (h₁ : Tendsto l atTop atImInfty)

include hl hinj h₀ h₁

theorem isOpen_lineDomain : IsOpen (lineDomain l) :=
  (isJordanCurve_lineLoop hl hinj h₀ h₁).isOpen_inside.preimage continuous_negInvCoe

theorem isPreconnected_lineDomain : IsPreconnected (lineDomain l) := by
  have e : lineDomain l = (fun w => ofComplex (-w⁻¹)) '' inside (lineLoop l) := by
    refine Subset.antisymm (fun u hu => ⟨_, hu, ?_⟩) ?_
    · simp [negInvCoe, inv_neg, ofComplex_apply]
    · rintro _ ⟨w, hw, rfl⟩
      show negInvCoe _ ∈ inside (lineLoop l)
      rwa [negInvCoe_ofComplex (im_pos_of_mem_inside hw)]
  rw [e]
  refine (isJordanCurve_lineLoop hl hinj h₀ h₁).isConnected_inside.isPreconnected.image _ ?_
  exact fun w hw =>
    (continuousAt_ofComplex_neg_inv (im_pos_of_mem_inside hw)).continuousWithinAt

theorem range_subset_closure_lineDomain : range l ⊆ closure (lineDomain l) := by
  rintro _ ⟨t, rfl⟩
  rw [mem_closure_iff]
  intro o ho hto
  have hJ := isJordanCurve_lineLoop hl hinj h₀ h₁
  have hw : negInvCoe (l t) ∈ closure (inside (lineLoop l)) := by
    rw [hJ.closure_inside]
    exact Or.inr (Or.inr ⟨t, rfl⟩)
  have hopen : IsOpenMap negInvCoe := by
    intro s hs
    have hco : IsOpen ((fun z : ℍ => (z : ℂ)) '' s) :=
      isOpenEmbedding_coe.isOpenMap s hs
    have e : negInvCoe '' s = {w | 0 < w.im} ∩ (fun w : ℂ => -w⁻¹) ⁻¹' ((↑) '' s) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨im_negInvCoe_pos z, z, hz, by simp [negInvCoe, inv_neg]⟩
      · rintro ⟨hw, z, hz, e⟩
        exact ⟨z, hz, by rw [negInvCoe, show (z : ℂ) = -w⁻¹ from e]; simp [inv_neg]⟩
    rw [e]
    refine ContinuousOn.isOpen_inter_preimage ?_
      (isOpen_lt continuous_const Complex.continuous_im) hco
    exact (continuousOn_id.inv₀ fun w hw e => by simp [show w = 0 from e] at hw).neg
  obtain ⟨_, ⟨z, hz, rfl⟩, hzD⟩ :=
    (mem_closure_iff.1 hw) _ (hopen o ho) (mem_image_of_mem _ hto)
  exact ⟨z, hz, hzD⟩

/-- The closed disc is the disc and the curve. -/
theorem closure_lineDomain_subset : closure (lineDomain l) ⊆ lineDomain l ∪ range l := by
  intro u hu
  have hw : negInvCoe u ∈ closure (inside (lineLoop l)) :=
    map_mem_closure continuous_negInvCoe hu fun _ h => h
  rw [(isJordanCurve_lineLoop hl hinj h₀ h₁).closure_inside] at hw
  rcases hw with hw | hw | ⟨t, hw⟩
  · exact Or.inl hw
  · exact absurd hw (negInvCoe_ne_zero u)
  · exact Or.inr ⟨t, injective_negInvCoe hw⟩

/-- A connected set that misses the curve and meets the disc lies in it. -/
theorem subset_lineDomain {C : Set ℍ} (hC : IsPreconnected C) (hd : Disjoint C (range l))
    (hne : (C ∩ lineDomain l).Nonempty) : C ⊆ lineDomain l := by
  refine hC.subset_left_of_subset_union (isOpen_lineDomain hl hinj h₀ h₁)
    (isClosed_closure.isOpen_compl (s := closure (lineDomain l)))
    (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) hne
  by_cases h : z ∈ closure (lineDomain l)
  · exact Or.inl ((closure_lineDomain_subset hl hinj h₀ h₁ h).resolve_right
      (disjoint_left.1 hd hz))
  · exact Or.inr h

/-- The translate of the disc by a transformation that moves the curve off itself, and either
moves infinity or keeps heights, misses the closed disc. -/
theorem disjoint_lineDomain_smul (M : SL(2, ℝ)) (hdisj : Disjoint ((M • ·) '' range l) (range l))
    (hM : M 1 0 ≠ 0 ∨ ∀ z : ℍ, (M • z).im = z.im) :
    Disjoint ((M • ·) '' lineDomain l) (lineDomain l) ∧
      Disjoint ((M • ·) '' lineDomain l) (range l) := by
  obtain ⟨t₀, ht₀⟩ := exists_lowest hl h₀ h₁
  have hsym : Disjoint ((M⁻¹ • ·) '' range l) (range l) := disjoint_left.2 fun _ ⟨u, hu, e⟩ hv =>
    disjoint_left.1 hdisj ⟨_, hv, rfl⟩ (by rw [← e]; simpa using hu)
  -- both translates of the curve come down to the lowest height
  have low : ∀ N : SL(2, ℝ), (N 1 0 ≠ 0 ∨ ∀ z : ℍ, (N • z).im = z.im) →
      Disjoint ((N • ·) '' range l) (range l) →
        Disjoint ((N • ·) '' range l) (lineDomain l) := by
    intro N hN hd
    have hC : IsPreconnected ((N • ·) '' range l) :=
      (isPreconnected_range hl).image _ (continuous_const_smul N).continuousOn
    rcases hN with hN | hN
    · obtain ⟨A, hA⟩ := exists_forall_smul_im_le hN (l t₀).im_pos
      have hmem : {z : ℍ | A ≤ z.im} ∈ atImInfty := (atImInfty_mem _).2 ⟨A, fun _ h => h⟩
      obtain ⟨t, ht⟩ : ∃ t, A ≤ (l t).im := (h₁.eventually hmem).exists
      exact disjoint_lineDomain hl h₀ h₁ hC hd ht₀ ⟨_, ⟨t, rfl⟩, rfl⟩ (hA _ ht)
    · exact disjoint_lineDomain hl h₀ h₁ hC hd ht₀ ⟨_, ⟨t₀, rfl⟩, rfl⟩ (hN _).le
  have h2 := low M hM hdisj
  have h3 : Disjoint ((M⁻¹ • ·) '' range l) (lineDomain l) := low M⁻¹ (hM.imp
    (fun h => by simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using h)
    (fun h z => by simpa using (h (M⁻¹ • z)).symm)) hsym
  have h4 : Disjoint ((M • ·) '' lineDomain l) (range l) := disjoint_left.2 fun _ ⟨u, hu, e⟩ hv =>
    disjoint_left.1 h3 ⟨_, hv, rfl⟩ (by rw [← e]; simpa using hu)
  refine ⟨?_, h4⟩
  have hD := isPreconnected_lineDomain hl hinj h₀ h₁
  have key := fun C hC hd hne => subset_lineDomain hl hinj h₀ h₁ (C := C) hC hd hne
  by_contra hne
  rw [not_disjoint_iff] at hne
  obtain ⟨_, ⟨u, hu, rfl⟩, hMu⟩ := hne
  have hsub := key _ (hD.image _ (continuous_const_smul M).continuousOn) h4
    ⟨_, mem_image_of_mem _ hu, hMu⟩
  have hsub' := key _ (hD.image _ (continuous_const_smul M⁻¹).continuousOn)
    (disjoint_left.2 fun _ ⟨v, hv, e⟩ hl' =>
      disjoint_left.1 h2 ⟨_, hl', rfl⟩ (by rw [← e]; simpa using hv))
    ⟨_, mem_image_of_mem _ hMu, by simpa using hu⟩
  -- the disc is its translate, so the translate of the curve is in its closure
  have heq : (M • ·) '' lineDomain l = lineDomain l :=
    Subset.antisymm hsub fun v hv => ⟨_, hsub' ⟨v, hv, rfl⟩, smul_inv_smul M v⟩
  have hMl : (M • ·) '' range l ⊆ lineDomain l ∪ range l := by
    refine ((image_mono (range_subset_closure_lineDomain hl hinj h₀ h₁)).trans
      (image_closure_subset_closure_image (continuous_const_smul M))).trans ?_
    rw [heq]
    exact closure_lineDomain_subset hl hinj h₀ h₁
  rcases hMl ⟨_, ⟨0, rfl⟩, rfl⟩ with h | h
  · exact disjoint_left.1 h2 ⟨_, ⟨0, rfl⟩, rfl⟩ h
  · exact disjoint_left.1 hdisj ⟨_, ⟨0, rfl⟩, rfl⟩ h

/-- A map of the upper half-plane that tends to a point at infinity, does not take this value,
and is injective on the closed disc, carries it to an embedded disc. -/
theorem exists_disc_of_line {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℍ → X}
    (hf : Continuous f) {q : X} (hq : Tendsto f atImInfty (𝓝 q)) (hne : ∀ z, f z ≠ q)
    (hfi : InjOn f (lineDomain l ∪ range l)) :
    ∃ d : C(Metric.closedBall (0 : ℂ) 1, X), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = insert q (f '' range l) ∧
      d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range f := by
  classical
  have hJ := isJordanCurve_lineLoop hl hinj h₀ h₁
  set F : ℂ → X := fun w => if w = 0 then q else f (ofComplex (-w⁻¹)) with hF
  have hF0 : F 0 = q := if_pos rfl
  have hFz : ∀ z : ℍ, F (negInvCoe z) = f z := fun z => by
    rw [hF]
    dsimp only
    rw [if_neg (negInvCoe_ne_zero z)]
    simp [negInvCoe, inv_neg, ofComplex_apply]
  have hcell : ∀ w ∈ cell (lineLoop l), w = 0 ∨
      ∃ z ∈ lineDomain l ∪ range l, negInvCoe z = w := by
    rintro w (hw | hw | ⟨t, rfl⟩)
    · exact Or.inr ⟨ofComplex (-w⁻¹), Or.inl (by
        show negInvCoe _ ∈ inside (lineLoop l)
        rwa [negInvCoe_ofComplex (im_pos_of_mem_inside hw)]),
        negInvCoe_ofComplex (im_pos_of_mem_inside hw)⟩
    · exact Or.inl hw
    · exact Or.inr ⟨l t, Or.inr ⟨t, rfl⟩, rfl⟩
  have hFc : ContinuousOn F (cell (lineLoop l)) := by
    intro w hw
    rcases hcell w hw with rfl | ⟨z, -, rfl⟩
    · rw [ContinuousWithinAt, hF0]
      intro N hN
      rw [Filter.mem_map, Metric.mem_nhdsWithin_iff]
      obtain ⟨A, hA⟩ := (atImInfty_mem _).1 (hq hN)
      obtain ⟨R, hR⟩ := exists_re_le hl h₀ h₁ A
      refine ⟨1 / (|R| + |A| + 1), by positivity, fun w' ⟨hw', hw'c⟩ => ?_⟩
      show F w' ∈ N
      rcases hcell w' hw'c with rfl | ⟨z, hz, rfl⟩
      · rw [hF0]; exact mem_of_mem_nhds hN
      · rw [hFz]
        refine hA z ?_
        by_contra h
        have h1 := hR z hz (not_le.1 h).le
        rw [Metric.mem_ball, dist_zero_right, negInvCoe, norm_neg, norm_inv, one_div,
          inv_lt_inv₀ (norm_pos_iff.2 z.ne_zero) (by positivity)] at hw'
        have h2 := Complex.norm_le_abs_re_add_abs_im (z : ℂ)
        rw [coe_re, coe_im, abs_of_pos z.im_pos] at h2
        linarith [le_abs_self R, le_abs_self A, not_le.1 h]
    · have him := im_negInvCoe_pos z
      have hne0 := negInvCoe_ne_zero z
      have h1 : ContinuousAt (fun w => f (ofComplex (-w⁻¹))) (negInvCoe z) :=
        hf.continuousAt.comp (continuousAt_ofComplex_neg_inv him)
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [isOpen_ne.mem_nhds hne0] with w hw
      exact (if_neg hw).symm
  have hFi : InjOn F (cell (lineLoop l)) := by
    intro a ha b hb e
    rcases hcell a ha with rfl | ⟨z, hz, rfl⟩ <;> rcases hcell b hb with rfl | ⟨z', hz', rfl⟩
    · rfl
    · rw [hF0, hFz] at e; exact absurd e.symm (hne z')
    · rw [hF0, hFz] at e; exact absurd e (hne z)
    · rw [hFz, hFz] at e; rw [hfi hz hz' e]
  obtain ⟨γ, hγ, hγi, hγr⟩ := hJ
  obtain ⟨H, hHc, hHi, hHcell, hHγ⟩ := schoenflies (γ := fun ζ : Circle => (ζ : ℂ))
    continuous_subtype_val Subtype.coe_injective hγ hγi
  rw [range_coe_circle, hγr] at hHcell
  have hball : cell (Metric.sphere (0 : ℂ) 1) = Metric.closedBall 0 1 := by
    rw [cell, inside_sphere one_pos, Metric.ball_union_sphere]
  rw [range_coe_circle, hball] at hHc hHi
  rw [hball] at hHcell
  have hmaps : ∀ z : Metric.closedBall (0 : ℂ) 1, H z ∈ cell (lineLoop l) := fun z => by
    rw [← hHcell]; exact mem_image_of_mem H z.2
  let d : C(Metric.closedBall (0 : ℂ) 1, X) := ⟨fun z => F (H z), hFc.comp_continuous
    (hHc.comp_continuous continuous_subtype_val fun z => z.2) hmaps⟩
  have hdi : Function.Injective d := fun a b e =>
    Subtype.ext (hHi a.2 b.2 (hFi (hmaps a) (hmaps b) e))
  refine ⟨d, (d.continuous.isClosedEmbedding hdi).isEmbedding, ?_, ?_⟩
  · have hcirc : H '' Metric.sphere (0 : ℂ) 1 = lineLoop l := by
      rw [← range_coe_circle, ← range_comp, ← hγr]
      exact congrArg range (funext hHγ)
    have e : d '' {z | ‖(z : ℂ)‖ = 1} = F '' (H '' Metric.sphere (0 : ℂ) 1) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨⟨z, Metric.sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
    rw [e, hcirc, lineLoop, image_insert_eq, hF0, ← range_comp, ← range_comp]
    exact congrArg _ (congrArg range (funext fun t => hFz (l t)))
  · rintro _ ⟨z, hz, rfl⟩
    rcases hcell _ (hmaps z) with e | ⟨u, -, e⟩
    · exfalso
      obtain ⟨ζ, hζ⟩ := (hγr ▸ Or.inl rfl : (0 : ℂ) ∈ range γ)
      have := hHi z.2 (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le)
        (by rw [hHγ, hζ, e])
      rw [Set.mem_ofPred_eq, this, Circle.norm_coe] at hz
      exact lt_irrefl _ hz
    · exact ⟨u, (hFz u).symm.trans (congrArg F e)⟩

end Domain

end Teichmuller

end
