/-
The differences of two metrics under changes of coordinates.
-/
import Canon.Lemmas.RicciFlow.Uniqueness.EnergyInequality
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Lemmas.Riemannian.CurvatureNaturality

/-!
# Differences of metrics, first derivatives and curvatures under changes of coordinates

The squared difference of two metrics, of their first derivatives and of their curvature tensors
in one chart is bounded, on a compact part of the overlap, by a constant times the same quantity
in another chart.  The constant depends only on the change of coordinates.

* `Riemannian.RicciFlowUniqueness.metricJet`, `curvComp`: the components that occur.
* `Riemannian.RicciFlowUniqueness.sqDiff`: the sum of the squares of their differences.
* `Riemannian.RicciFlowUniqueness.exists_sqDiff_le`: the bound.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace RicciFlowUniqueness

open Coord

variable {n : ℕ}

/-- The indices of the components of a metric and of its first derivatives. -/
abbrev JetIndex (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n)

/-- The indices of the components of the curvature tensor. -/
abbrev CurvIndex (n : ℕ) := Fin n × Fin n × Fin n × Fin n

/-- The components `g_ij` and `∂_a g_ij`. -/
def metricJet (m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) : JetIndex n → Space n → ℝ
  | .inl x => fun y => gram m y x.1 x.2
  | .inr x => fun y => pd x.1 (fun z => gram m z x.2.1 x.2.2) y

/-- The components `R_ijk^l`. -/
def curvComp (m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) : CurvIndex n → Space n → ℝ :=
  fun x => riem m x.1 x.2.1 x.2.2.1 x.2.2.2

variable (m₁ m₂ : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- The squared difference of two metrics with their first derivatives and curvatures. -/
def sqDiff (y : Space n) : ℝ :=
  (∑ i, (metricJet m₁ i y - metricJet m₂ i y) ^ 2) +
    ∑ j, (curvComp m₁ j y - curvComp m₂ j y) ^ 2

/-- The sum of the absolute values of the differences. -/
def absDiff (y : Space n) : ℝ :=
  (∑ i, |metricJet m₁ i y - metricJet m₂ i y|) + ∑ j, |curvComp m₁ j y - curvComp m₂ j y|

/-- The squared difference is nonnegative. -/
theorem sqDiff_nonneg (y : Space n) : 0 ≤ sqDiff m₁ m₂ y :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The sum of the absolute values is nonnegative. -/
theorem absDiff_nonneg (y : Space n) : 0 ≤ absDiff m₁ m₂ y :=
  add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

variable {m₁ m₂}

/-- The sum of the absolute values against the squared difference. -/
theorem absDiff_sq_le (y : Space n) :
    absDiff m₁ m₂ y ^ 2 ≤
      ((Fintype.card (JetIndex n) + Fintype.card (CurvIndex n) : ℕ) : ℝ) * sqDiff m₁ m₂ y := by
  have h := sq_sum_abs_le (Sum.elim (fun i => metricJet m₁ i y - metricJet m₂ i y)
    fun j => curvComp m₁ j y - curvComp m₂ j y)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.card_sum] at h
  simpa [absDiff, sqDiff] using h

/-- A coordinate is bounded by the norm. -/
theorem abs_apply_le (x : Space n) (a : Fin n) : |x a| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x a

/-- A linear function is bounded by its values on the standard basis. -/
theorem abs_linear_le (L : Space n →L[ℝ] ℝ) (x : Space n) :
    |L x| ≤ ‖x‖ * ∑ a, |L (vec a)| := by
  conv_lhs => rw [← sum_smul_vec x, map_sum]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_apply_le x a) (abs_nonneg _)

/-- A bilinear function is bounded by its values on the standard basis. -/
theorem abs_bilinear_le (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (x z : Space n) :
    |B x z| ≤ ‖x‖ * ‖z‖ * ∑ a, ∑ b, |B (vec a) (vec b)| := by
  have h := abs_linear_le (B.flip z) x
  simp only [ContinuousLinearMap.flip_apply] at h
  refine h.trans ?_
  rw [mul_assoc, Finset.mul_sum _ _ ‖z‖]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => abs_linear_le (B (vec a)) z)
    (norm_nonneg _)

/-- A trilinear function is bounded by its values on the standard basis. -/
theorem abs_trilinear_le (D : Space n →L[ℝ] Space n →L[ℝ] Space n →L[ℝ] ℝ) (w x z : Space n) :
    |D w x z| ≤ ‖w‖ * ‖x‖ * ‖z‖ * ∑ c, ∑ a, ∑ b, |D (vec c) (vec a) (vec b)| := by
  have h := abs_linear_le ((D.flip x).flip z) w
  simp only [ContinuousLinearMap.flip_apply] at h
  refine h.trans ?_
  rw [show ‖w‖ * ‖x‖ * ‖z‖ = ‖w‖ * (‖x‖ * ‖z‖) by ring, mul_assoc,
    Finset.mul_sum _ _ (‖x‖ * ‖z‖)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => abs_bilinear_le (D (vec c)) x z)
    (norm_nonneg _)

/-- A partial derivative of a component of the metric is a value of the derivative. -/
theorem pd_gram {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {y : Space n}
    (hm : DifferentiableAt ℝ m y) (c a b : Fin n) :
    pd c (fun z => gram m z a b) y = fderiv ℝ m y (vec c) (vec a) (vec b) :=
  congrArg (fun L : Space n →L[ℝ] ℝ => L (vec c))
    ((hm.hasFDerivAt.clm_apply (hasFDerivAt_const (vec a) y)).clm_apply
      (hasFDerivAt_const (vec b) y)).fderiv |>.trans (by simp)

/-- The values of the difference of two metrics on the basis are bounded by the difference. -/
theorem sum_gram_sub_le (y : Space n) :
    ∑ a, ∑ b, |(m₁ y - m₂ y) (vec a) (vec b)| ≤ absDiff m₁ m₂ y := by
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_)
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  simp [metricJet, gram]

/-- The values of the difference of the derivatives of two metrics on the basis are bounded by
the difference. -/
theorem sum_fderiv_sub_le {y : Space n} (h₁ : DifferentiableAt ℝ m₁ y)
    (h₂ : DifferentiableAt ℝ m₂ y) :
    ∑ c, ∑ a, ∑ b, |(fderiv ℝ m₁ y - fderiv ℝ m₂ y) (vec c) (vec a) (vec b)| ≤
      absDiff m₁ m₂ y := by
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  rw [Fintype.sum_sum_type]
  refine le_trans (le_of_eq ?_)
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  simp only [Fintype.sum_prod_type, metricJet, pd_gram h₁, pd_gram h₂]
  rfl

/-- The norm of the difference of two curvature tensors. -/
theorem norm_curvature_sub_le {U : Set (Space n)} {y : Space n} (h₁ : IsMetricOn m₁ U)
    (h₂ : IsMetricOn m₂ U) (hy : y ∈ U) (u v w : Space n) :
    ‖curvature m₁ y u v w - curvature m₂ y u v w‖ ≤
      ‖u‖ * ‖v‖ * ‖w‖ * absDiff m₁ m₂ y := by
  set L := curvatureLM h₁ hy - curvatureLM h₂ hy with hL
  have he : curvature m₁ y u v w - curvature m₂ y u v w =
      ∑ i, ∑ j, ∑ k, (u i * v j * w k) • L (vec i) (vec j) (vec k) := by
    have hexp : ∀ {W : Type} [AddCommGroup W] [Module ℝ W] (f : Space n →ₗ[ℝ] W) (x : Space n),
        f x = ∑ i, x i • f (vec i) := fun f x => by
      conv_lhs => rw [← sum_smul_vec x]
      simp
    have : curvature m₁ y u v w - curvature m₂ y u v w = L u v w := by simp [hL]
    rw [this, hexp L u]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hexp (L (vec i)) v]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hexp (L (vec i) (vec j)) w]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
  have hn : ∀ x : Space n, ‖x‖ ≤ ∑ l, |x l| := fun x => by
    conv_lhs => rw [← sum_smul_vec x]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_smul]
  rw [he]
  calc ‖∑ i, ∑ j, ∑ k, (u i * v j * w k) • L (vec i) (vec j) (vec k)‖
      ≤ ∑ i, ∑ j, ∑ k, ‖u‖ * ‖v‖ * ‖w‖ * ∑ l, |L (vec i) (vec j) (vec k) l| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)))
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
        gcongr
        exacts [abs_apply_le u i, abs_apply_le v j, abs_apply_le w k, hn _]
    _ ≤ ‖u‖ * ‖v‖ * ‖w‖ * absDiff m₁ m₂ y := by
        simp only [← Finset.mul_sum]
        gcongr
        refine le_trans (le_of_eq ?_)
          (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        simp [Fintype.sum_prod_type, curvComp, riem, hL]

variable {m m' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U U' : Set (Space n)}
  {τ : Space n → Space n} {y : Space n}

/-- The derivative of a metric that is pulled back. -/
theorem fderiv_pullback (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear m m' τ y) (w a b : Space n) :
    fderiv ℝ m y w a b =
      fderiv ℝ m' (τ y) (fderiv ℝ τ y w) (fderiv ℝ τ y a) (fderiv ℝ τ y b) +
        m' (τ y) (fderiv ℝ (fderiv ℝ τ) y w a) (fderiv ℝ τ y b) +
        m' (τ y) (fderiv ℝ τ y a) (fderiv ℝ (fderiv ℝ τ) y w b) := by
  have hτd : HasFDerivAt τ (fderiv ℝ τ y) y := (hτ.differentiableAt (by simp)).hasFDerivAt
  have hAd : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hmd : DifferentiableAt ℝ m y := (hm.contDiffAt hy).differentiableAt (by simp)
  have hm'd : HasFDerivAt m' (fderiv ℝ m' (τ y)) (τ y) :=
    ((hm'.contDiffAt hy').differentiableAt (by simp)).hasFDerivAt
  have h := ((hm'd.comp y hτd).clm_apply (hAd.clm_apply (hasFDerivAt_const a y))).clm_apply
    (hAd.clm_apply (hasFDerivAt_const b y))
  have e : fderiv ℝ (fun z => m z a b) y w = _ :=
    congrArg (fun L : Space n →L[ℝ] ℝ => L w)
      (h.congr_of_eventuallyEq (hp.mono fun z hz => hz a b)).fderiv
  rw [fderiv_bilin_apply hmd] at e
  simp at e
  linarith

/-- The inverse of an invertible derivative recovers a vector. -/
theorem inverse_fderiv_apply (hm : IsMetricOn m U) (hy : y ∈ U) (hp : PullsBackNear m m' τ y)
    (x : Space n) :
    ContinuousLinearMap.inverse (fderiv ℝ τ y) (fderiv ℝ τ y x) = x := by
  set e := (LinearEquiv.ofBijective (fderiv ℝ τ y).toLinearMap
    ⟨injective_fderiv_of_pullsBack hm hy hp,
      surjective_fderiv_of_pullsBack hm hy hp⟩).toContinuousLinearEquiv
  have he : (e : Space n →L[ℝ] Space n) = fderiv ℝ τ y := ContinuousLinearMap.ext fun z => rfl
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply x

/-- **The squared difference transforms by a bounded factor.** -/
theorem exists_sqDiff_le {L V : Set (Space n)} (hL : IsCompact L) (hV : IsOpen V) (hLV : L ⊆ V)
    (hτ : ContDiffOn ℝ ∞ τ V) (hinv : ∀ y ∈ L, (fderiv ℝ τ y).IsInvertible) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m₁ m₂ m₁' m₂' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
      (U U' : Set (Space n)), IsMetricOn m₁ U → IsMetricOn m₂ U → IsMetricOn m₁' U' →
      IsMetricOn m₂' U' → ∀ y ∈ L, y ∈ U → τ y ∈ U' → PullsBackNear m₁ m₁' τ y →
        PullsBackNear m₂ m₂' τ y → sqDiff m₁ m₂ y ≤ C * sqDiff m₁' m₂' (τ y) := by
  have h1 : ContinuousOn (fderiv ℝ τ) V := hτ.continuousOn_fderiv_of_isOpen hV (by simp)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ τ)) V :=
    (hτ.fderiv_of_isOpen (m := ∞) hV (by simp)).continuousOn_fderiv_of_isOpen hV (by simp)
  have h3 : ContinuousOn (fun y => ContinuousLinearMap.inverse (fderiv ℝ τ y)) L := fun y hy =>
    ((hinv y hy).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
      ((h1.mono hLV) y hy)
  obtain ⟨c₁, hc₁⟩ := hL.exists_bound_of_continuousOn (h1.mono hLV)
  obtain ⟨c₂, hc₂⟩ := hL.exists_bound_of_continuousOn (h2.mono hLV)
  obtain ⟨c₃, hc₃⟩ := hL.exists_bound_of_continuousOn h3
  set c : ℝ := max (max c₁ c₂) (max c₃ 1) with hc
  have hc1 : (1 : ℝ) ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  set N : ℝ := ((Fintype.card (JetIndex n) + Fintype.card (CurvIndex n) : ℕ) : ℝ) with hN
  refine ⟨N * ((3 * c ^ 4) ^ 2 * N), by positivity, ?_⟩
  intro m₁ m₂ m₁' m₂' U U' g₁ g₂ g₁' g₂' y hyL hy hy' p₁ p₂
  set A := fderiv ℝ τ y with hA
  set B := fderiv ℝ (fderiv ℝ τ) y with hB
  set S := absDiff m₁' m₂' (τ y) with hS
  have hS0 : 0 ≤ S := absDiff_nonneg _ _ _
  have hAn : ‖A‖ ≤ c := (hc₁ y hyL).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBn : ‖B‖ ≤ c := (hc₂ y hyL).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  have hIn : ‖ContinuousLinearMap.inverse A‖ ≤ c :=
    (hc₃ y hyL).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hvA : ∀ i, ‖A (vec i)‖ ≤ c := fun i =>
    (A.le_opNorm _).trans (by simpa using hAn)
  have hvB : ∀ i j, ‖B (vec i) (vec j)‖ ≤ c := fun i j =>
    (B.le_opNorm₂ _ _).trans (by simpa using hBn)
  have hτ2 : ContDiffAt ℝ 2 τ y :=
    (hτ.contDiffAt (hV.mem_nhds (hLV hyL))).of_le (WithTop.coe_le_coe.2 le_top)
  have hτ3 : ContDiffAt ℝ 3 τ y :=
    (hτ.contDiffAt (hV.mem_nhds (hLV hyL))).of_le (WithTop.coe_le_coe.2 le_top)
  have hd₁ : DifferentiableAt ℝ m₁ y := (g₁.contDiffAt hy).differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ m₂ y := (g₂.contDiffAt hy).differentiableAt (by simp)
  have hd₁' : DifferentiableAt ℝ m₁' (τ y) := (g₁'.contDiffAt hy').differentiableAt (by simp)
  have hd₂' : DifferentiableAt ℝ m₂' (τ y) := (g₂'.contDiffAt hy').differentiableAt (by simp)
  have hbil : ∀ x z : Space n, ‖x‖ ≤ c → ‖z‖ ≤ c →
      |m₁' (τ y) x z - m₂' (τ y) x z| ≤ c * c * S := fun x z hx hz => by
    have h : |(m₁' (τ y) - m₂' (τ y)) x z| ≤ ‖x‖ * ‖z‖ * S :=
      (abs_bilinear_le _ x z).trans
        (mul_le_mul_of_nonneg_left (sum_gram_sub_le (τ y)) (by positivity))
    rw [sub_apply, sub_apply] at h
    refine h.trans ?_
    gcongr
  have hcc : c * c * S ≤ c ^ 4 * S := by
    gcongr
    nlinarith [mul_le_mul hc1 hc1 zero_le_one (by linarith)]
  have hjet : ∀ i, |metricJet m₁ i y - metricJet m₂ i y| ≤ 3 * c ^ 4 * S := by
    rintro (⟨i, j⟩ | ⟨a, i, j⟩)
    · simp only [metricJet, gram, Matrix.of_apply, p₁.self_of_nhds, p₂.self_of_nhds]
      refine ((hbil _ _ (hvA i) (hvA j)).trans hcc).trans ?_
      nlinarith [pow_nonneg (zero_le_one.trans hc1) 4]
    · simp only [metricJet, pd_gram hd₁, pd_gram hd₂, fderiv_pullback g₁ g₁' hy hy' hτ2 p₁,
        fderiv_pullback g₂ g₂' hy hy' hτ2 p₂]
      have t1 : |fderiv ℝ m₁' (τ y) (A (vec a)) (A (vec i)) (A (vec j)) -
          fderiv ℝ m₂' (τ y) (A (vec a)) (A (vec i)) (A (vec j))| ≤ c ^ 4 * S := by
        have h := abs_trilinear_le (fderiv ℝ m₁' (τ y) - fderiv ℝ m₂' (τ y))
          (A (vec a)) (A (vec i)) (A (vec j))
        refine (by simpa using h : _ ≤ _).trans ?_
        calc _ ≤ c * c * c * S := by
              gcongr
              exacts [hvA a, hvA i, hvA j, by simpa using sum_fderiv_sub_le hd₁' hd₂']
          _ ≤ c * c * c * S * c := le_mul_of_one_le_right (by positivity) hc1
          _ = c ^ 4 * S := by ring
      have t2 := (hbil _ _ (hvB a i) (hvA j)).trans hcc
      have t3 := (hbil _ _ (hvA i) (hvB a j)).trans hcc
      rw [abs_le] at t1 t2 t3 ⊢
      constructor <;> linarith
  have hcurv : ∀ x, |curvComp m₁ x y - curvComp m₂ x y| ≤ 3 * c ^ 4 * S := by
    rintro ⟨i, j, k, l⟩
    have e₁ := inverse_fderiv_apply g₁ hy p₁ (curvature m₁ y (vec i) (vec j) (vec k))
    have e₂ := inverse_fderiv_apply g₂ hy p₂ (curvature m₂ y (vec i) (vec j) (vec k))
    rw [fderiv_curvature g₁ g₁' hy hy' hτ3 p₁] at e₁
    rw [fderiv_curvature g₂ g₂' hy hy' hτ3 p₂] at e₂
    simp only [curvComp, riem, ← e₁, ← e₂, ← PiLp.sub_apply, ← map_sub, ← hA]
    calc _ ≤ ‖ContinuousLinearMap.inverse A (curvature m₁' (τ y) (A (vec i)) (A (vec j))
            (A (vec k)) - curvature m₂' (τ y) (A (vec i)) (A (vec j)) (A (vec k)))‖ :=
          abs_apply_le _ l
      _ ≤ c * (‖A (vec i)‖ * ‖A (vec j)‖ * ‖A (vec k)‖ * S) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hIn (norm_curvature_sub_le g₁' g₂' hy' _ _ _) (norm_nonneg _)
              (by linarith))
      _ ≤ c * (c * c * c * S) := by
          gcongr
          exacts [hvA i, hvA j, hvA k]
      _ ≤ 3 * c ^ 4 * S := by nlinarith [pow_nonneg (zero_le_one.trans hc1) 4]
  have hsq : sqDiff m₁ m₂ y ≤ N * (3 * c ^ 4 * S) ^ 2 := by
    refine (add_le_add (Finset.sum_le_card_nsmul _ _ ((3 * c ^ 4 * S) ^ 2) fun i _ => ?_)
      (Finset.sum_le_card_nsmul _ _ ((3 * c ^ 4 * S) ^ 2) fun j _ => ?_)).trans (le_of_eq ?_)
    · exact sq_abs (metricJet m₁ i y - metricJet m₂ i y) ▸ pow_le_pow_left₀ (abs_nonneg _) (hjet i) 2
    · exact sq_abs (curvComp m₁ j y - curvComp m₂ j y) ▸ pow_le_pow_left₀ (abs_nonneg _) (hcurv j) 2
    · simp [hN]
      ring
  calc sqDiff m₁ m₂ y ≤ N * ((3 * c ^ 4) ^ 2 * S ^ 2) := hsq.trans (le_of_eq (by ring))
    _ ≤ N * ((3 * c ^ 4) ^ 2 * (N * sqDiff m₁' m₂' (τ y))) := by
        gcongr
        exact absDiff_sq_le (τ y)
    _ = _ := by ring

end RicciFlowUniqueness

end Riemannian
