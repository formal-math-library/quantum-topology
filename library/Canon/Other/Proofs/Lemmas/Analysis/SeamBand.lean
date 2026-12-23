import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

/-!
# Thin bands round a segment of the axis

Smooth positive functions that are small together with their derivative, bands round the segment
`(-1, 1) × {0}` whose sections by lines parallel to either axis are intervals, and the smoothness
of the inverse of an injective local diffeomorphism.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology ContDiff Real

namespace Canon

/-- A continuous positive function bounds a smooth positive function and its derivative. -/
theorem exists_contDiff_le_deriv_le {η : ℝ → ℝ} (hη : Continuous η) (hη₀ : ∀ t, 0 < η t) :
    ∃ δ : ℝ → ℝ, ContDiff ℝ ∞ δ ∧ ∀ t, 0 < δ t ∧ δ t ≤ η t ∧ |deriv δ t| ≤ η t := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ ∞ (β : ℝ → ℝ) := β.contDiff
  obtain ⟨L, hL⟩ := (β.hasCompactSupport.deriv (𝕜 := ℝ)).exists_bound_of_continuous
    (hβ.continuous_deriv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hmin : ∀ n : ℤ, ∃ x ∈ Icc ((n : ℝ) - 4) (n + 4), IsMinOn η (Icc ((n : ℝ) - 4) (n + 4)) x :=
    fun n => isCompact_Icc.exists_isMinOn ⟨(n : ℝ), by constructor <;> linarith⟩ hη.continuousOn
  choose x hx hxmin using hmin
  let c : ℤ → ℝ := fun n => η (x n) / (10 * (1 + L))
  let S : ℝ → Finset ℤ := fun t => Finset.Icc (⌊t⌋ - 3) (⌊t⌋ + 3)
  let T : ℝ → Finset ℤ := fun t => Finset.Icc (⌊t⌋ - 4) (⌊t⌋ + 4)
  let δ : ℝ → ℝ := fun t => ∑ n ∈ S t, c n * β (t - n)
  have hzero : ∀ (t : ℝ) (n : ℤ), n ∉ S t → β (t - n) = 0 := fun t n hn => by
    refine β.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with h | h
    · have : (n : ℝ) + 1 ≤ ⌊t⌋ - 3 := by exact_mod_cast Int.add_one_le_iff.2 h
      show (2 : ℝ) ≤ |t - n|
      linarith [le_abs_self (t - n), Int.floor_le t]
    · have : (⌊t⌋ : ℝ) + 3 + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.2 h
      show (2 : ℝ) ≤ |t - n|
      linarith [neg_le_abs (t - n), Int.lt_floor_add_one t]
  have hloc : ∀ t, δ =ᶠ[𝓝 t] fun s => ∑ n ∈ T t, c n * β (s - n) := fun t => by
    filter_upwards [ball_mem_nhds t one_pos] with s hs
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    refine Finset.sum_subset (fun n hn => ?_) fun n _ hn => by simp [hzero s n hn]
    have h₁ : ⌊t⌋ - 1 ≤ ⌊s⌋ := Int.le_floor.2 (by push_cast; linarith [Int.floor_le t])
    have h₂ : ⌊s⌋ ≤ ⌊t⌋ + 1 := Int.lt_add_one_iff.1 (Int.floor_lt.2 (by
      push_cast; linarith [Int.lt_floor_add_one t]))
    simp only [S, T, Finset.mem_Icc] at hn ⊢
    omega
  have hc : ∀ n, 0 < c n := fun n => div_pos (hη₀ _) (by positivity)
  have hcle : ∀ t, ∀ n ∈ S t, c n * (1 + L) ≤ η t / 10 := fun t n hn => by
    have hxt : η (x n) ≤ η t := by
      simp only [S, Finset.mem_Icc] at hn
      have h₁ : (⌊t⌋ : ℝ) - 3 ≤ n := by exact_mod_cast hn.1
      have h₂ : (n : ℝ) ≤ ⌊t⌋ + 3 := by exact_mod_cast hn.2
      exact hxmin n ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
    calc c n * (1 + L) = η (x n) / 10 := by simp only [c]; field_simp
      _ ≤ η t / 10 := by linarith
  refine ⟨δ, contDiff_iff_contDiffAt.2 fun t => ContDiffAt.congr_of_eventuallyEq
    (ContDiff.contDiffAt (by fun_prop)) (hloc t), fun t => ⟨?_, ?_, ?_⟩⟩
  · refine Finset.sum_pos' (fun n _ => mul_nonneg (hc n).le β.nonneg)
      ⟨⌊t⌋, by simp [S], mul_pos (hc _) ?_⟩
    rw [β.one_of_mem_closedBall]
    · exact one_pos
    · rw [mem_closedBall, Real.dist_eq, sub_zero]
      exact abs_le.2 ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  · calc δ t ≤ ∑ _n ∈ S t, η t / 10 := Finset.sum_le_sum fun n hn => by
          nlinarith [hcle t n hn, hc n, β.le_one (x := t - n), β.nonneg (x := t - n)]
      _ ≤ η t := by
          rw [Finset.sum_const, Int.card_Icc, show (⌊t⌋ + 3 + 1 - (⌊t⌋ - 3)).toNat = 7 by omega,
            nsmul_eq_mul]
          linarith [hη₀ t]
  · have hd : HasDerivAt (fun s => ∑ n ∈ T t, c n * β (s - n))
        (∑ n ∈ T t, c n * deriv β (t - n)) t :=
      HasDerivAt.fun_sum fun n _ => by
        simpa using ((((hβ.differentiable (by simp)) _).hasDerivAt.comp t
          ((hasDerivAt_id t).sub_const (n : ℝ))).const_mul (c n))
    rw [(hd.congr_of_eventuallyEq (hloc t)).deriv]
    have hsub : S t ⊆ T t := fun n hn => by
      simp only [S, T, Finset.mem_Icc] at hn ⊢; omega
    have hz : ∀ n, n ∉ S t → deriv β (t - n) = 0 := fun n hn => by
      refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
      rw [hzero t n hn]
      exact β.nonneg
    rw [← Finset.sum_subset hsub fun n _ hn => by rw [hz n hn, mul_zero]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ S t, |c n * deriv β (t - n)| ≤ ∑ _n ∈ S t, η t / 10 :=
          Finset.sum_le_sum fun n hn => by
            rw [abs_mul, abs_of_pos (hc n)]
            have := hL (t - n)
            rw [Real.norm_eq_abs] at this
            nlinarith [hcle t n hn, hc n]
      _ ≤ η t := by
          rw [Finset.sum_const, Int.card_Icc, show (⌊t⌋ + 3 + 1 - (⌊t⌋ - 3)).toNat = 7 by omega,
            nsmul_eq_mul]
          linarith [hη₀ t]

/-- A continuous positive function on `(-1, 1)` bounds a smooth positive function there and its
derivative. -/
theorem exists_contDiffOn_le_deriv_le {η : ℝ → ℝ} (hη : ContinuousOn η (Ioo (-1) 1))
    (hη₀ : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < η t) :
    ∃ δ : ℝ → ℝ, ContDiffOn ℝ ∞ δ (Ioo (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < δ t ∧ δ t ≤ η t ∧ |deriv δ t| ≤ η t := by
  let p : ℝ → ℝ := fun s => 2 / π * Real.arctan s
  have hp : ∀ s, p s ∈ Ioo (-1 : ℝ) 1 := fun s => by
    have h₁ := Real.neg_pi_div_two_lt_arctan s
    have h₂ := Real.arctan_lt_pi_div_two s
    constructor <;> simp only [p] <;> field_simp <;> linarith
  let η' : ℝ → ℝ := fun s => η (p s) * (2 / π * (1 / (1 + s ^ 2)))
  have hη' : Continuous η' := by
    refine (hη.comp_continuous (by fun_prop) hp).mul ?_
    exact continuous_const.mul (continuous_const.div (by fun_prop) fun s => by positivity)
  obtain ⟨δ, hδ, hb⟩ := exists_contDiff_le_deriv_le hη' fun s =>
    mul_pos (hη₀ _ (hp s)) (by positivity)
  have hcos : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < Real.cos (π / 2 * t) := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  have hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun u => Real.tan (π / 2 * u))
      (π / 2 * (1 + Real.tan (π / 2 * t) ^ 2)) t := fun t ht => by
    have h : HasDerivAt (fun u => Real.tan (π / 2 * u))
      (1 / Real.cos (π / 2 * t) ^ 2 * (π / 2)) t :=
      (Real.hasDerivAt_tan (hcos t ht).ne').comp t (by
        simpa using (hasDerivAt_id t).const_mul (π / 2))
    refine h.congr_deriv ?_
    rw [mul_comm, one_div, ← Real.inv_one_add_tan_sq (hcos t ht).ne', inv_inv]
  refine ⟨fun u => δ (Real.tan (π / 2 * u)), fun t ht => ?_, fun t ht => ?_⟩
  · exact (hδ.contDiffAt.comp t ((Real.contDiffAt_tan.2 (hcos t ht).ne').comp t
      (by fun_prop))).contDiffWithinAt
  obtain ⟨h₀, h₁, h₂⟩ := hb (Real.tan (π / 2 * t))
  have hpt : p (Real.tan (π / 2 * t)) = t := by
    simp only [p]
    rw [Real.arctan_tan (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])]
    field_simp
  simp only [η', hpt] at h₁ h₂
  set T := Real.tan (π / 2 * t)
  refine ⟨h₀, h₁.trans ?_, ?_⟩
  · refine mul_le_of_le_one_right (hη₀ t ht).le ?_
    rw [div_mul_div_comm, div_le_one (by positivity)]
    nlinarith [Real.two_le_pi, sq_nonneg T]
  · rw [show deriv (fun u => δ (Real.tan (π / 2 * u))) t = deriv δ T * (π / 2 * (1 + T ^ 2)) from
      (((hδ.differentiable (by simp)) T).hasDerivAt.comp t (hd t ht)).deriv, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ π / 2 * (1 + T ^ 2) by positivity)]
    calc |deriv δ T| * (π / 2 * (1 + T ^ 2))
        ≤ η t * (2 / π * (1 / (1 + T ^ 2))) * (π / 2 * (1 + T ^ 2)) :=
          mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = η t := by field_simp

/-- The band of half-width `η` round the segment `(-1, 1) × {0}`. -/
def seamBand (η : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-1 : ℝ) 1 ∧ |p.2| < η p.1}

/-- A band of continuous width is open. -/
lemma isOpen_seamBand {η : ℝ → ℝ} (hη : Continuous η) : IsOpen (seamBand η) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) (hη.comp continuous_fst))

/-- Inside an open set round the segment there is a band of width at most `1 - |X|` whose width
has no local minimum. -/
theorem exists_seamBand_subset {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hseam : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O) :
    ∃ η : ℝ → ℝ, Continuous η ∧ (∀ X ∈ Ioo (-1 : ℝ) 1, 0 < η X ∧ η X ≤ 1 - |X|) ∧
      (∀ X₁ X X₂, X₁ ≤ X → X ≤ X₂ → min (η X₁) (η X₂) ≤ η X) ∧ seamBand η ⊆ O := by
  set F : Set (ℝ × ℝ) := (O ∩ (Prod.fst ⁻¹' Ioo (-1 : ℝ) 1))ᶜ with hF
  have hFc : IsClosed F := (hO.inter (isOpen_Ioo.preimage continuous_fst)).isClosed_compl
  let d : ℝ → ℝ := fun X => infDist (X, (0 : ℝ)) F
  have hd : Continuous d := (continuous_infDist_pt F).comp (by fun_prop)
  let η : ℝ → ℝ := fun X => sInf ((fun t => d (t * X)) '' Icc (0 : ℝ) 1)
  have hη : Continuous η := isCompact_Icc.continuous_sInf (f := fun X t => d (t * X)) (by fun_prop)
  have hne : ((fun t : ℝ => d (t * (0 : ℝ))) '' Icc (0 : ℝ) 1).Nonempty :=
    (nonempty_Icc.2 zero_le_one).image _
  have hle : ∀ X, ∀ t ∈ Icc (0 : ℝ) 1, η X ≤ d (t * X) := fun X t ht =>
    csInf_le ((isCompact_Icc.image (by fun_prop)).bddBelow) ⟨t, ht, rfl⟩
  have hatt : ∀ X, ∃ t ∈ Icc (0 : ℝ) 1, η X = d (t * X) := fun X => by
    obtain ⟨t, ht, e⟩ := (isCompact_Icc.image (f := fun t : ℝ => d (t * X)) (by fun_prop)).sInf_mem
      ((nonempty_Icc.2 zero_le_one).image _)
    exact ⟨t, ht, e.symm⟩
  refine ⟨η, hη, fun X hX => ?_, fun X₁ X X₂ h₁ h₂ => ?_, fun p hp => ?_⟩
  · obtain ⟨t, ht, e⟩ := hatt X
    refine ⟨e ▸ ?_, (hle X 1 ⟨zero_le_one, le_rfl⟩).trans ?_⟩
    · have hmem : t * X ∈ Ioo (-1 : ℝ) 1 := by
        constructor <;> nlinarith [ht.1, ht.2, hX.1, hX.2]
      exact (hFc.notMem_iff_infDist_pos ⟨(2, 0), fun h => absurd h.2.2 (by norm_num)⟩).1
        fun h => h ⟨hseam _ hmem, hmem⟩
    · rw [one_mul]
      rcases le_total 0 X with h | h
      · refine (infDist_le_dist_of_mem (s := F) (y := ((1 : ℝ), (0 : ℝ)))
        (fun h' => lt_irrefl _ h'.2.2)).trans ?_
        simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, abs_of_nonneg h,
          abs_of_nonpos (sub_nonpos.2 hX.2.le)]
        exact max_le (by linarith) (by linarith [hX.2])
      · refine (infDist_le_dist_of_mem (s := F) (y := ((-1 : ℝ), (0 : ℝ)))
        (fun h' => lt_irrefl _ h'.2.1)).trans ?_
        simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, abs_of_nonpos h, sub_neg_eq_add,
          abs_of_nonneg (show (0 : ℝ) ≤ X + 1 by linarith [hX.1])]
        exact max_le (by linarith) (by linarith [hX.1])
  · obtain ⟨t, ht, e⟩ := hatt X
    rw [e]
    rcases le_total 0 X with h | h
    · refine (min_le_right _ _).trans ?_
      rcases eq_or_lt_of_le (h.trans h₂) with h' | h'
      · exact (hle X₂ t ht).trans_eq (by rw [show X = X₂ by linarith])
      · exact (hle X₂ (t * X / X₂) ⟨by have := ht.1; positivity,
          (div_le_one h').2 (by nlinarith [ht.1, ht.2])⟩).trans_eq
            (by rw [div_mul_cancel₀ _ h'.ne'])
    · refine (min_le_left _ _).trans ?_
      rcases eq_or_lt_of_le (h₁.trans h) with h' | h'
      · exact (hle X₁ t ht).trans_eq (by rw [show X = X₁ by linarith])
      · exact (hle X₁ (t * X / X₁) ⟨div_nonneg_of_nonpos (by nlinarith [ht.1]) h'.le,
          (div_le_one_of_neg h').2 (by nlinarith [ht.1, ht.2])⟩).trans_eq
            (by rw [div_mul_cancel₀ _ h'.ne])
  · by_contra hpO
    have h₁ : η p.1 ≤ d p.1 := by simpa using hle p.1 1 ⟨zero_le_one, le_rfl⟩
    have h₂ : d p.1 ≤ |p.2| :=
      (infDist_le_dist_of_mem (s := F) (y := p) fun h => hpO h.1).trans_eq
        (by simp [Prod.dist_eq, Real.dist_eq])
    linarith [hp.2]

/-- The inverse of an injective local diffeomorphism is smooth on the image. -/
theorem contDiffAt_invFunOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E → E} {U : Set E} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hi : InjOn A U) {p : E} (hp : p ∈ U) (hd : (fderiv ℝ A p).det ≠ 0) :
    ContDiffAt ℝ ∞ (invFunOn A U) (A p) ∧ A '' U ∈ 𝓝 (A p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc : ContDiffAt ℝ ∞ A p := hA.contDiffAt (hU.mem_nhds hp)
  let f' : E ≃L[ℝ] E := (fderiv ℝ A p).toContinuousLinearEquivOfDetNeZero hd
  have hf' : HasFDerivAt A (f' : E →L[ℝ] E) p := by
    rw [show (f' : E →L[ℝ] E) = fderiv ℝ A p from ContinuousLinearMap.ext fun v => rfl]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  set e := hc.toOpenPartialHomeomorph A hf' (by simp)
  have he : (e : E → E) = A := hc.toOpenPartialHomeomorph_coe hf' (by simp)
  have hps : p ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hf' (by simp)
  have hAp : A p ∈ e.target := hc.image_mem_toOpenPartialHomeomorph_target hf' (by simp)
  have hsp : e.symm (A p) = p := by rw [← he]; exact e.left_inv hps
  have hev : ∀ᶠ q in 𝓝 (A p), q ∈ e.target ∧ e.symm q ∈ U :=
    (Filter.Eventually.and (e.open_target.mem_nhds hAp)
      ((e.continuousAt_symm hAp).eventually_mem (hsp.symm ▸ hU.mem_nhds hp)))
  have himg : ∀ᶠ q in 𝓝 (A p), q ∈ A '' U := hev.mono fun q hq =>
    ⟨e.symm q, hq.2, he ▸ e.right_inv hq.1⟩
  refine ⟨(e.contDiffAt_symm hAp (f₀' := f') (by rw [hsp, he]; exact hf')
    (by rw [hsp, he]; exact hc)).congr_of_eventuallyEq ?_, himg⟩
  filter_upwards [hev] with q hq
  have hq' : A (e.symm q) = q := he ▸ e.right_inv hq.1
  exact hi (invFunOn_mem ⟨e.symm q, hq.2, hq'⟩) hq.2
    ((invFunOn_eq ⟨e.symm q, hq.2, hq'⟩).trans hq'.symm)

end Canon
