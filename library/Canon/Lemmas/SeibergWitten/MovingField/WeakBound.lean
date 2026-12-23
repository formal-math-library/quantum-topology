/-
Functions of solutions that are bounded as distributions.
-/
import Canon.Lemmas.SeibergWitten.MovingField.VacuumBounds
import Canon.Lemmas.SeibergWitten.VortexPosition.WeakCurvature

/-!
# Functions of solutions that are bounded as distributions

We consider all solutions of the Seiberg-Witten equations on open subsets of `ℂ × ℂ` that have the
expected size, for a large field without zeros. The difference of the squares of the lengths of the
vacuum and the spinor is small, except near a surface, but its derivatives are not. We call a
function of the solution weakly bounded if it is a sum of a bounded function and of first and second
derivatives of such small functions, in the sense of distributions.

## Main definitions

* `SeibergWitten.MovingField.BoundedSolution`: the solutions.
* `SeibergWitten.MovingField.points`: the filter for bounds that hold for all solutions.
* `SeibergWitten.MovingField.IsMild`: functions that are bounded with their first derivatives.
* `SeibergWitten.MovingField.IsWeaklyBounded`: functions that are bounded as distributions.
-/

open Asymptotics Complex EmbeddedContact Filter MeasureTheory Set
open SeibergWitten.VortexPosition SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

/-- A solution of the expected size on an open set, for a vacuum with bounded derivatives. -/
structure BoundedSolution (D K : ℝ) where
  /-- The strength of the field. -/
  κ : ℝ
  /-- The open set. -/
  domain : Set (ℂ × ℂ)
  /-- The first part of the vacuum. -/
  s : ℂ × ℂ → ℂ
  /-- The second part of the vacuum. -/
  t : ℂ × ℂ → ℂ
  /-- The first part of the spinor. -/
  α : ℂ × ℂ → ℂ
  /-- The second part of the spinor. -/
  β : ℂ × ℂ → ℂ
  /-- The connection. -/
  A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ
  one_le : 1 ≤ κ
  isVacuumOn : IsVacuumOn D domain s t
  isSolutionOn : IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) domain
    A α β
  isBoundedAt (p : ℂ × ℂ) (hp : p ∈ domain) : IsBoundedAt s t α β A K κ p

variable {D K : ℝ}

namespace BoundedSolution

variable (S : BoundedSolution D K) {p : ℂ × ℂ}

/-- The difference of the squares of the lengths of the vacuum and the spinor, made positive. -/
def size (p : ℂ × ℂ) : ℝ := defect S.s S.t S.α S.β p + (K + 1) / S.κ

theorem nonneg (hp : p ∈ S.domain) : 0 ≤ K :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (S.isBoundedAt p hp).gradientSq_secondPart_le

theorem one_div_le_size (hp : p ∈ S.domain) : 1 / S.κ ≤ S.size p := by
  have h1 := (S.isBoundedAt p hp).defect_nonneg
  rw [size, add_div]
  linarith

theorem size_nonneg (hp : p ∈ S.domain) : 0 ≤ S.size p :=
  (one_div_nonneg.2 (zero_le_one.trans S.one_le)).trans (S.one_div_le_size hp)

theorem size_le (hp : p ∈ S.domain) : S.size p ≤ 2 * D ^ 2 + K + 1 := by
  have h0 := S.nonneg hp
  have h1 := S.isVacuumOn.norm_sq_le hp
  have h2 : (K + 1) / S.κ ≤ K + 1 := div_le_self (by linarith) S.one_le
  rw [size, defect]
  linarith [sq_nonneg ‖S.α p‖, sq_nonneg ‖S.β p‖]

theorem continuousOn_size : ContinuousOn S.size S.domain :=
  (S.isVacuumOn.contDiffOn_defect S.isSolutionOn).continuousOn.add continuousOn_const

/-- The function whose integral bounds a distribution at the test function `g`. -/
def bound (g : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℝ :=
  |g p| + (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) * S.size p

theorem integrable_add_mul {g m : ℂ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ S.domain) (hm : ContinuousOn m S.domain) :
    Integrable fun p => |g p| + (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) * m p := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have h2 : tsupport (fderiv ℝ g) ⊆ S.domain := (tsupport_fderiv_subset ℝ).trans hs
  have h3 := integrable_norm_mul_of_tsupport_subset (μ := volume) h1.continuous (hc.fderiv ℝ) h2 hm
  have h4 := integrable_norm_mul_of_tsupport_subset (μ := volume) (h1.continuous_fderiv (by simp))
    ((hc.fderiv ℝ).fderiv ℝ) ((tsupport_fderiv_subset ℝ).trans h2) hm
  refine (((hg.continuous.integrable_of_hasCompactSupport hc).abs).add (h3.add h4)).congr
    (.of_forall fun p => ?_)
  simp only [Pi.add_apply]
  ring

theorem integrable_bound {g : ℂ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ S.domain) : Integrable (S.bound g) :=
  S.integrable_add_mul hg hc hs S.continuousOn_size

theorem bound_nonneg {g : ℂ × ℂ → ℝ} (hs : tsupport g ⊆ S.domain) (p : ℂ × ℂ) :
    0 ≤ S.bound g p := by
  rw [bound]
  by_cases hp : p ∈ tsupport g
  · have h1 := S.size_nonneg (hs hp)
    positivity
  · have h1 : fderiv ℝ (fderiv ℝ g) p = 0 :=
      fderiv_of_notMem_tsupport ℝ fun h => hp (tsupport_fderiv_subset ℝ h)
    rw [h1, ContinuousLinearMap.opNorm_zero, fderiv_of_notMem_tsupport ℝ hp, norm_zero, add_zero,
      zero_mul, add_zero]
    exact abs_nonneg _

end BoundedSolution

variable (D K) in
/-- The points of the domains of all solutions. -/
def points : Filter (BoundedSolution D K × (ℂ × ℂ)) := 𝓟 {x | x.2 ∈ x.1.domain}

/-- Smooth functions that are bounded with their derivatives. -/
structure IsMild {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : BoundedSolution D K → ℂ × ℂ → E) : Prop where
  contDiffOn (S) : ContDiffOn ℝ ∞ (b S) S.domain
  isBigO : (fun x => b x.1 x.2) =O[points D K] fun _ => (1 : ℝ)
  isBigO_fderiv : (fun x => fderiv ℝ (b x.1) x.2) =O[points D K] fun _ => (1 : ℝ)

/-- The functions `F S` are bounded as distributions, up to first and second derivatives of small
functions. -/
def IsWeaklyBounded (F : BoundedSolution D K → ℂ × ℂ → ℝ) : Prop :=
  (∀ S, ContinuousOn (F S) S.domain) ∧ ∃ C, 0 ≤ C ∧ ∀ S (g : ℂ × ℂ → ℝ), ContDiff ℝ ∞ g →
    HasCompactSupport g → tsupport g ⊆ S.domain → |∫ p, g p * F S p| ≤ C * ∫ p, S.bound g p

theorem exists_abs_le {F : BoundedSolution D K → ℂ × ℂ → ℝ}
    (h : (fun x => F x.1 x.2) =O[points D K] fun x => x.1.size x.2) :
    ∃ C, ∀ S : BoundedSolution D K, ∀ p ∈ S.domain, |F S p| ≤ C * S.size p := by
  obtain ⟨C, h⟩ := isBigO_principal.1 h
  refine ⟨C, fun S p hp => ?_⟩
  simpa [abs_of_nonneg (S.size_nonneg hp)] using h (S, p) hp

namespace IsWeaklyBounded

variable {F G : BoundedSolution D K → ℂ × ℂ → ℝ}

theorem add (hF : IsWeaklyBounded F) (hG : IsWeaklyBounded G) :
    IsWeaklyBounded fun S p => F S p + G S p := by
  obtain ⟨hF, C, hC, h1⟩ := hF
  obtain ⟨hG, C', hC', h2⟩ := hG
  refine ⟨fun S => (hF S).add (hG S), C + C', add_nonneg hC hC', fun S g hg hc hs => ?_⟩
  simp only [mul_add]
  rw [integral_add (integrable_mul_of_tsupport_subset hg.continuous hc hs (hF S))
    (integrable_mul_of_tsupport_subset hg.continuous hc hs (hG S)), add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h1 S g hg hc hs) (h2 S g hg hc hs))

/-- Bounded functions. -/
theorem of_isBigO (hF : ∀ S, ContinuousOn (F S) S.domain)
    (h : (fun x => F x.1 x.2) =O[points D K] fun _ => (1 : ℝ)) : IsWeaklyBounded F := by
  obtain ⟨C, h⟩ := isBigO_principal.1 h
  replace h (S : BoundedSolution D K) (p : ℂ × ℂ) (hp : p ∈ S.domain) : |F S p| ≤ C := by
    simpa using h (S, p) hp
  refine ⟨hF, |C|, abs_nonneg C, fun S g hg hc hs => ?_⟩
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((S.integrable_bound hg hc hs).const_mul _)
    (.of_forall fun p => ?_)
  by_cases hp : g p = 0
  · rw [hp, zero_mul, norm_zero]
    exact mul_nonneg (abs_nonneg C) (S.bound_nonneg hs p)
  · have hp' := hs (subset_tsupport g hp)
    have h1 := S.size_nonneg hp'
    rw [norm_mul, mul_comm, BoundedSolution.bound]
    refine mul_le_mul ((h S p hp').trans (le_abs_self C)) (le_add_of_nonneg_right ?_)
      (norm_nonneg _) (abs_nonneg C)
    positivity

/-- Functions that differ by a bounded function. -/
theorem of_sub (hG : IsWeaklyBounded G) (hF : ∀ S, ContinuousOn (F S) S.domain)
    (h : (fun x => F x.1 x.2 - G x.1 x.2) =O[points D K] fun _ => (1 : ℝ)) : IsWeaklyBounded F := by
  simpa using hG.add (of_isBigO (F := fun S p => F S p - G S p) (fun S => (hF S).sub (hG.1 S)) h)

theorem const_mul (hF : IsWeaklyBounded F) (c : ℝ) : IsWeaklyBounded fun S p => c * F S p := by
  obtain ⟨hF, C, hC, h1⟩ := hF
  refine ⟨fun S => continuousOn_const.mul (hF S), |c| * C, by positivity, fun S g hg hc hs => ?_⟩
  simp only [mul_left_comm _ c]
  rw [integral_const_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 S g hg hc hs) (abs_nonneg c)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → BoundedSolution D K → ℂ × ℂ → ℝ}
    (hF : ∀ i ∈ s, IsWeaklyBounded (F i)) : IsWeaklyBounded fun S p => ∑ i ∈ s, F i S p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact of_isBigO (fun _ => continuousOn_const) (isBigO_zero _ _)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-- The Laplacian of small functions. -/
theorem flatLaplacian (hF : ∀ S, ContDiffOn ℝ ∞ (F S) S.domain)
    (h : (fun x => F x.1 x.2) =O[points D K] fun x => x.1.size x.2) :
    IsWeaklyBounded fun S => MovingField.flatLaplacian (F S) := by
  obtain ⟨C, h⟩ := exists_abs_le h
  have hd (S : BoundedSolution D K) (i : Fin 4) : ContDiffOn ℝ ∞
      (fun p => fderiv ℝ (F S) p (axis i)) S.domain :=
    ((hF S).fderiv_of_isOpen S.isVacuumOn.isOpen le_rfl).clm_apply contDiffOn_const
  have hd' (S : BoundedSolution D K) (i : Fin 4) : ContinuousOn
      (fun p => fderiv ℝ (fun p => fderiv ℝ (F S) p (axis i)) p (axis i)) S.domain :=
    ((hd S i).continuousOn_fderiv_of_isOpen S.isVacuumOn.isOpen (by simp)).clm_apply
      continuousOn_const
  have h1 (S : BoundedSolution D K) (p : ℂ × ℂ) (hp : p ∈ S.domain) :
      MovingField.flatLaplacian (F S) p =
        ∑ i, fderiv ℝ (fun p => fderiv ℝ (F S) p (axis i)) p (axis i) :=
    Finset.sum_congr rfl fun i _ => (fderiv_fderiv_apply (((hF S).contDiffAt
      (S.isVacuumOn.isOpen.mem_nhds hp)).of_le (WithTop.coe_le_coe.2 le_top)) _ _).symm
  refine ⟨fun S => (continuousOn_finsetSum _ fun i _ => hd' S i).congr (h1 S), 4 * |C|,
    by positivity, fun S g hg hc hs => ?_⟩
  have h2 : ∫ p, g p * MovingField.flatLaplacian (F S) p =
      ∑ i, ∫ p, g p * fderiv ℝ (fun p => fderiv ℝ (F S) p (axis i)) p (axis i) := by
    rw [← integral_finsetSum _ fun i _ => integrable_mul_of_tsupport_subset hg.continuous hc hs
      (hd' S i)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases hp : g p = 0
    · simp [hp]
    · exact (congrArg _ (h1 S p (hs (subset_tsupport g hp)))).trans (Finset.mul_sum ..)
  have hg' (i : Fin 4) : ContDiff ℝ ∞ fun p => fderiv ℝ g p (axis i) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hs' (i : Fin 4) : tsupport (fun p => fderiv ℝ g p (axis i)) ⊆ S.domain :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have hμ : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h3 (i : Fin 4) : |∫ p, g p * fderiv ℝ (fun p => fderiv ℝ (F S) p (axis i)) p (axis i)| ≤
      |C| * ∫ p, S.bound g p := by
    rw [integral_mul_fderiv_of_tsupport_subset (hg.of_le (by simp)) hc S.isVacuumOn.isOpen hs
      ((hd S i).of_le (by simp)), integral_mul_fderiv_of_tsupport_subset ((hg' i).of_le (by simp))
      (hc.fderiv_apply ℝ _) S.isVacuumOn.isOpen (hs' i) ((hF S).of_le (by simp)), neg_neg,
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((S.integrable_bound hg hc hs).const_mul _)
      (.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport g
    · have h5 := ((fderiv ℝ (fderiv ℝ g) p (axis i)).le_opNorm (axis i)).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) p).le_opNorm (axis i)) (norm_nonneg _))
      rw [norm_axis, mul_one, mul_one, ← fderiv_fderiv_apply (hg.contDiffAt.of_le
        (WithTop.coe_le_coe.2 le_top))] at h5
      have h6 := S.size_nonneg (hs hp)
      have h7 := (h S p (hs hp)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) h6)
      rw [norm_mul, BoundedSolution.bound]
      refine (mul_le_mul h5 h7 (abs_nonneg _) (norm_nonneg _)).trans ?_
      rw [mul_left_comm, add_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (abs_nonneg _)
        (le_add_of_nonneg_left (by positivity))) (abs_nonneg C)
    · rw [fderiv_of_notMem_tsupport ℝ fun h => hp (tsupport_fderiv_apply_subset ℝ _ h)]
      simpa using mul_nonneg (abs_nonneg C) (S.bound_nonneg hs p)
  rw [h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h3 i).trans ?_)
  simp [mul_assoc]

/-- The derivatives of small functions along vector fields. -/
theorem fderiv_apply (hF : ∀ S, ContDiffOn ℝ ∞ (F S) S.domain)
    (h : (fun x => F x.1 x.2) =O[points D K] fun x => x.1.size x.2)
    {Y : BoundedSolution D K → ℂ × ℂ → ℂ × ℂ} (hY : IsMild Y) :
    IsWeaklyBounded fun S p => fderiv ℝ (F S) p (Y S p) := by
  obtain ⟨C, h⟩ := exists_abs_le h
  obtain ⟨hY, h0, h1⟩ := hY
  obtain ⟨C₁, h0⟩ := isBigO_principal.1 h0
  obtain ⟨C₂, h1⟩ := isBigO_principal.1 h1
  let C' := max C₁ C₂
  have h' (S : BoundedSolution D K) (p : ℂ × ℂ) (hp : p ∈ S.domain) :
      ‖Y S p‖ ≤ C' ∧ ‖fderiv ℝ (Y S) p‖ ≤ C' :=
    ⟨(by simpa using h0 (S, p) hp : ‖Y S p‖ ≤ C₁).trans (le_max_left _ _),
      (by simpa using h1 (S, p) hp : ‖fderiv ℝ (Y S) p‖ ≤ C₂).trans (le_max_right _ _)⟩
  have hμ : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨C₀, hC₀, hI⟩ := exists_abs_integral_fderiv_apply_le (volume : Measure (ℂ × ℂ))
  refine ⟨fun S => ((hF S).continuousOn_fderiv_of_isOpen S.isVacuumOn.isOpen (by simp)).clm_apply
    (hY S).continuousOn, C₀ * (|C'| * |C| * (2 * D ^ 2 + |K| + 2)), by positivity,
    fun S g hg hc hs => ?_⟩
  have hO := S.isVacuumOn.isOpen
  have hV : ContDiff ℝ ∞ fun p => g p • Y S p := contDiff_smul_of_tsupport_subset hg hO hs (hY S)
  have h1 (p : ℂ × ℂ) : g p * fderiv ℝ (F S) p (Y S p) = fderiv ℝ (F S) p (g p • Y S p) := by
    rw [map_smul, smul_eq_mul]
  simp only [h1]
  refine (hI hO (hV.of_le (by simp)) hc.smul_right ((tsupport_smul_subset_left g _).trans hs)
    ((hF S).of_le (by simp))).trans ?_
  rw [mul_assoc C₀, ← integral_const_mul (|C'| * |C| * _)]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun p => by positivity)
    ((S.integrable_bound hg hc hs).const_mul _) (.of_forall fun p => ?_)) hC₀
  dsimp only
  by_cases hp : p ∈ tsupport g
  · obtain ⟨h2, h3⟩ := h' S p (hs hp)
    have h4 := S.size_nonneg (hs hp)
    have h5 := (h S p (hs hp)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) h4)
    have h6 := S.size_le (hs hp)
    have h7 : ‖fderiv ℝ (fun p => g p • Y S p) p‖ ≤ |C'| * (|g p| + ‖fderiv ℝ g p‖) := by
      rw [fderiv_fun_smul (hg.differentiable (by simp) p) (((hY S).contDiffAt
        (hO.mem_nhds (hs hp))).differentiableAt (by simp))]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, mul_add, mul_comm |C'|,
        mul_comm |C'|]
      exact add_le_add (mul_le_mul_of_nonneg_left (h3.trans (le_abs_self C')) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (h2.trans (le_abs_self C')) (norm_nonneg _))
    refine (mul_le_mul h7 h5 (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, mul_assoc (|C'| * |C|)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h8 : S.size p ≤ 2 * D ^ 2 + |K| + 2 := by linarith [le_abs_self K]
    have h9 : 1 ≤ 2 * D ^ 2 + |K| + 2 := by linarith [sq_nonneg D, abs_nonneg K]
    rw [BoundedSolution.bound, mul_add, add_mul, mul_comm |g p|]
    refine add_le_add (mul_le_mul_of_nonneg_right h8 (abs_nonneg _)) ?_
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h9)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h4
  · rw [fderiv_of_notMem_tsupport ℝ fun h => hp (tsupport_smul_subset_left g _ h), norm_zero,
      zero_mul]
    exact mul_nonneg (by positivity) (S.bound_nonneg hs p)

end IsWeaklyBounded

end SeibergWitten.MovingField
