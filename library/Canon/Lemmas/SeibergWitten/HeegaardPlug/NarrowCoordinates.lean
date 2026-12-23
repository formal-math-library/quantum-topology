/-
The coordinates of the pages in a narrower strip.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Guide
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The coordinates of a narrower strip

The pages of an aligned field are a narrower strip than the domain of a disc. We give the equation
of a holomorphic curve in a collar, and the mean squares of the difference of two curves, in the
coordinates of the narrower strip.

## Main results

* `SeibergWitten.HeegaardPlug.fderiv_comp_narrow`: derivatives.
* `SeibergWitten.HeegaardPlug.eq_mul_quarterTurn`: the equation of a holomorphic curve.
* `SeibergWitten.HeegaardPlug.integral_sq_add_comp_narrow_le`: mean squares.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The derivative of a function of the coordinates of a narrower strip. -/
theorem fderiv_comp_narrow {G : ℝ × ℝ → ℂ} {l μ : ℝ} {x : ℝ × ℝ}
    (hG : DifferentiableAt ℝ G (x.1 / l, (μ - x.2) / l)) :
    let D := fderiv ℝ (fun x : ℝ × ℝ => G (x.1 / l, (μ - x.2) / l)) x
    D (1, 0) = l⁻¹ • fderiv ℝ G (x.1 / l, (μ - x.2) / l) (1, 0) ∧
      D (0, 1) = -l⁻¹ • fderiv ℝ G (x.1 / l, (μ - x.2) / l) (0, 1) := by
  intro D
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => (x.1 / l, (μ - x.2) / l))
      ((l⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-l⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
    simp only [div_eq_inv_mul]
    refine (hasFDerivAt_fst.const_mul l⁻¹).prodMk
      ((((hasFDerivAt_snd (p := x)).const_sub μ).const_mul l⁻¹).congr_fderiv ?_)
    module
  have h2 : D = _ := (hG.hasFDerivAt.comp x h1).fderiv
  rw [h2, ← map_smul, ← map_smul]
  simp

/-- The equation of a holomorphic curve in a collar, solved for the other derivative. -/
theorem eq_mul_quarterTurn {n a b : ℂ} {σ l : ℝ} (hn : n.im ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (h : b = σ * quarterTurn n a) : l⁻¹ • a = σ * quarterTurn n (-l⁻¹ • b) := by
  rcases hσ with rfl | rfl <;>
  · subst h
    apply Complex.ext <;>
    · simp [quarterTurn]
      field_simp
      ring

/-- A change of the variables in a strip. -/
private theorem integral_comp_narrow {F : ℝ × ℝ → ℝ} {l μ r r' : ℝ} (hl : 0 < l)
    (hF : IntegrableOn F (univ ×ˢ Icc r r')) :
    IntegrableOn (fun x : ℝ × ℝ => F (x.1 / l, (μ - x.2) / l))
      (univ ×ˢ Icc (μ - l * r') (μ - l * r)) ∧
      ∫ x in univ ×ˢ Icc (μ - l * r') (μ - l * r), F (x.1 / l, (μ - x.2) / l) =
        l ^ 2 * ∫ x in univ ×ˢ Icc r r', F x := by
  have h1 (s s' : ℝ) : MeasurableSet (univ ×ˢ Icc s s' : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  set F₀ := (univ ×ˢ Icc r r').indicator F with hF₀
  have h2 : (univ ×ˢ Icc (μ - l * r') (μ - l * r)).indicator
      (fun x : ℝ × ℝ => F (x.1 / l, (μ - x.2) / l)) =
      fun x : ℝ × ℝ => F₀ (l⁻¹ • ((0, μ) + Prod.map id Neg.neg x)) := by
    ext x
    have h3 : l⁻¹ • ((0, μ) + Prod.map id Neg.neg x) = (x.1 / l, (μ - x.2) / l) := by
      ext <;> simp [div_eq_inv_mul, sub_eq_add_neg, mul_add]
    rw [h3, hF₀]
    simp only [indicator, mem_prod, mem_univ, true_and, mem_Icc, le_div_iff₀ hl, div_le_iff₀ hl]
    congr 1
    rw [eq_iff_iff]
    constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith
  have h3 : MeasurePreserving (Prod.map id Neg.neg : ℝ × ℝ → ℝ × ℝ) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have h4 : MeasurableEmbedding (Prod.map id Neg.neg : ℝ × ℝ → ℝ × ℝ) :=
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)).measurableEmbedding
  have h5 : Integrable F₀ := (integrable_indicator_iff (h1 _ _)).2 hF
  have h6 := (h5.comp_smul (inv_ne_zero hl.ne')).comp_add_left (0, μ)
  constructor
  · rw [← integrable_indicator_iff (h1 _ _), h2]
    exact (h3.integrable_comp_emb h4).2 h6
  · rw [← integral_indicator (h1 _ _), h2, ← integral_indicator (h1 _ _), ← hF₀,
      h3.integral_comp h4 (fun x => F₀ (l⁻¹ • ((0, μ) + x))),
      integral_add_left_eq_self (fun x => F₀ (l⁻¹ • x)), Measure.integral_comp_smul]
    simp [abs_of_pos hl]

/-- The difference of two curves, with its derivative, in the coordinates of a narrower strip. -/
theorem integral_sq_add_comp_narrow_le {Y f : ℝ × ℝ → ℂ} {l μ γ r r' t t' : ℝ} {I : Set ℝ}
    (hl : 1 / 2 ≤ l) (hI : IsOpen I) (hrI : Icc r r' ⊆ I) (hY : ContDiffOn ℝ ∞ Y (univ ×ˢ I))
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ I)) (ht : t' ≤ μ - l * r) (ht' : μ - l * r' ≤ t)
    (h : IntegrableOn (fun x : ℝ × ℝ => (‖Y x - f x‖ ^ 2 +
      ‖fderiv ℝ Y x (1, 0) - fderiv ℝ f x (1, 0)‖ ^ 2) / Real.cosh (γ * l * x.1) ^ 2)
        (univ ×ˢ Icc r r')) :
    let A (x : ℝ × ℝ) : ℝ × ℝ := (x.1 / l, (μ - x.2) / l)
    let F (x : ℝ × ℝ) : ℝ := (‖Y (A x) - f (A x)‖ ^ 2 +
      ‖fderiv ℝ (fun x => Y (A x)) x (1, 0) - fderiv ℝ (fun x => f (A x)) x (1, 0)‖ ^ 2) /
        Real.cosh (γ * x.1) ^ 2
    IntegrableOn F (univ ×ˢ Icc t t') ∧ ∫ x in univ ×ˢ Icc t t', F x ≤
      4 * l ^ 2 * ∫ x in univ ×ˢ Icc r r', (‖Y x - f x‖ ^ 2 +
        ‖fderiv ℝ Y x (1, 0) - fderiv ℝ f x (1, 0)‖ ^ 2) / Real.cosh (γ * l * x.1) ^ 2 := by
  intro A F
  have hl0 : 0 < l := by linarith
  set G : ℝ × ℝ → ℝ := fun x => (‖Y x - f x‖ ^ 2 +
    ‖fderiv ℝ Y x (1, 0) - fderiv ℝ f x (1, 0)‖ ^ 2) / Real.cosh (γ * l * x.1) ^ 2
  obtain ⟨h1, h2⟩ := integral_comp_narrow (μ := μ) hl0 h
  have h3 : (univ ×ˢ Icc t t' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Icc (μ - l * r') (μ - l * r) :=
    prod_mono_right (Icc_subset_Icc ht' ht)
  have h4 {s : ℝ} (hs : s ∈ Icc t t') : (μ - s) / l ∈ I := by
    refine hrI ⟨?_, ?_⟩
    · rw [le_div_iff₀' hl0]
      linarith [hs.2]
    · rw [div_le_iff₀' hl0]
      linarith [hs.1]
  have hd {g : ℝ × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (univ ×ˢ I)) {x : ℝ × ℝ}
      (hx : x ∈ univ ×ˢ Icc t t') : DifferentiableAt ℝ g (A x) :=
    (hg.contDiffAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, h4 hx.2⟩)).differentiableAt (by simp)
  have hm : MeasurableSet (univ ×ˢ Icc t t' : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hF (x) (hx : x ∈ univ ×ˢ Icc t t') : F x = (‖Y (A x) - f (A x)‖ ^ 2 + l⁻¹ ^ 2 *
      ‖fderiv ℝ Y (A x) (1, 0) - fderiv ℝ f (A x) (1, 0)‖ ^ 2) / Real.cosh (γ * x.1) ^ 2 := by
    simp only [F, A]
    rw [(fderiv_comp_narrow (hd hY hx)).1, (fderiv_comp_narrow (hd hf hx)).1, ← smul_sub, norm_smul,
      mul_pow, Real.norm_of_nonneg (inv_nonneg.2 hl0.le)]
  have h5 (x) (hx : x ∈ univ ×ˢ Icc t t') : F x ≤ 4 * G (A x) := by
    rw [hF x hx, ← mul_div_assoc]
    have h6 : γ * l * (A x).1 = γ * x.1 := by
      simp only [A]
      field_simp
    rw [h6]
    have h7 : l⁻¹ ^ 2 ≤ 4 := by
      rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    gcongr
    nlinarith [sq_nonneg ‖Y (A x) - f (A x)‖,
      sq_nonneg ‖fderiv ℝ Y (A x) (1, 0) - fderiv ℝ f (A x) (1, 0)‖]
  have h6 : ContinuousOn F (univ ×ˢ Icc t t') := by
    have hA : ContinuousOn A (univ ×ˢ Icc t t') := by fun_prop
    have hA' : MapsTo A (univ ×ˢ Icc t t') (univ ×ˢ I) := fun x hx => ⟨trivial, h4 hx.2⟩
    have h6 {g : ℝ × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (univ ×ˢ I)) :
        ContinuousOn (fun x => fderiv ℝ g (A x) (1, 0)) (univ ×ˢ Icc t t') :=
      ((hg.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hI) (by simp)).comp hA hA').clm_apply
        continuousOn_const
    refine ContinuousOn.congr ?_ hF
    exact ((((hY.continuousOn.comp hA hA').sub (hf.continuousOn.comp hA hA')).norm.pow 2).add
      (continuousOn_const.mul (((h6 hY).sub (h6 hf)).norm.pow 2))).div (by fun_prop)
        fun x _ => (pow_pos (Real.cosh_pos _) 2).ne'
  have h7 (x) : 0 ≤ G x := by positivity
  have h8 : IntegrableOn (fun x => 4 * G (A x)) (univ ×ˢ Icc t t') := (h1.mono_set h3).const_mul 4
  have h9 : IntegrableOn F (univ ×ˢ Icc t t') := by
    refine h8.mono' (h6.aestronglyMeasurable hm) ((ae_restrict_mem hm).mono fun x hx => ?_)
    exact (Real.norm_of_nonneg (by positivity)).trans_le (h5 x hx)
  refine ⟨h9, (setIntegral_mono_on h9 h8 hm h5).trans ?_⟩
  rw [integral_const_mul, mul_assoc, ← h2]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set h1 (.of_forall fun x => h7 _)
    h3.eventuallyLE) (by norm_num)

end SeibergWitten.HeegaardPlug
