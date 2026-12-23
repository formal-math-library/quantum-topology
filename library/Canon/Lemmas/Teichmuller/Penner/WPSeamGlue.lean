/-
Targets of seams: what holds at one choice of lambda lengths holds at all.
-/
import Canon.Lemmas.Teichmuller.Penner.WPFootField

/-!
# Targets of seams at every point

For unlinked axes without common ends the sides on which the ends of one axis and their translates
lie cannot change with the lambda lengths.  So a deck element that is separated from an axis by no
other at one point is so at every point, and its foot is defined at every point.

## Main statements

* `Teichmuller.Penner.vecSide_endPlus_iff`, `vecSide_translate_iff`: the sides are constant.
* `Teichmuller.Penner.det_translate_ne_zero`: the feet are defined.
-/

namespace Teichmuller.Penner

open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing
open scoped ContDiff

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : FareySet.IdealTriangulation G p cusp ι}
  {B : BaseFace T} [Fintype ι] {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  (hdet : ∀ g y, (ρ g y).det = 1) (hsm : ∀ g i j, ContDiff ℝ ∞ fun y => ρ g y i j)
  (hsgn : ∀ g c, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • c) = s • (ρ g y *ᵥ logVec T B y c))
  {κ : Type*} {γ : κ → G} (hyp : ∀ j y, 2 < |ρ (γ j) y 0 0 + ρ (γ j) y 1 1|)
  (hun : ∀ i j y (b : C) (k : G ⧸ Subgroup.zpowers (γ i)),
    (i = j → k ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i))) →
    0 < axisForm (axisAt ρ (γ i) y k) (endPlus (axisMat (ρ (γ j) y)) (logVec T B y b)) *
      axisForm (axisAt ρ (γ i) y k) (endMinus (axisMat (ρ (γ j) y)) (logVec T B y b)))

include hdet hsm hsgn hyp hun

/-- The side of an end of one axis for another does not change with the point. -/
theorem vecSide_endPlus_iff {i j : κ} {k : G ⧸ Subgroup.zpowers (γ i)}
    (hk : i = j → k ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i))) (b : C) (y y' : ι → ℝ) :
    vecSide ρ (γ i) y k (endPlus (axisMat (ρ (γ j) y)) (logVec T B y b)) ↔
      vecSide ρ (γ i) y' k (endPlus (axisMat (ρ (γ j) y')) (logVec T B y' b)) := by
  set f : (ι → ℝ) → ℝ := fun y =>
    axisForm (axisAt ρ (γ i) y k) (endPlus (axisMat (ρ (γ j) y)) (logVec T B y b))
  have hf : Continuous f := by
    have hA := fun a c => (contDiff_axisAt hsm (hyp i) k a c).continuous
    have hM := fun a c => (contDiff_axisMat hdet hsm hsgn (hyp j) a c).continuous
    have hu := fun a => (contDiff_logVec (T := T) (B := B) b a).continuous
    simp only [f, axisForm, det_pair, mulVec_pair, endPlus, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    fun_prop
  have hne : ∀ y, f y ≠ 0 := fun y => left_ne_zero_of_mul (hun i j y b k hk).ne'
  have := mul_pos_of_forall_ne_zero hf hne y y'
  exact ⟨fun h => (pos_iff_pos_of_mul_pos this).1 h, fun h => (pos_iff_pos_of_mul_pos this).2 h⟩

/-- The side of a translated end does not change with the point. -/
theorem vecSide_translate_iff {i j : κ} {k : G ⧸ Subgroup.zpowers (γ i)} {h : G}
    (hk : i = j → k ≠ h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i))) (b : C) (y y' : ι → ℝ) :
    vecSide ρ (γ i) y k (ρ h y *ᵥ endPlus (axisMat (ρ (γ j) y)) (logVec T B y b)) ↔
      vecSide ρ (γ i) y' k (ρ h y' *ᵥ endPlus (axisMat (ρ (γ j) y')) (logVec T B y' b)) := by
  rw [← smul_inv_smul h k, vecSide_smul hdet hsgn y, vecSide_smul hdet hsgn y']
  exact vecSide_endPlus_iff hdet hsm hsgn hyp hun
    (fun e h' => hk e (by rw [← smul_inv_smul h k, h'])) b y y'

omit hsm [Fintype ι] in
/-- An element that moves the axis moves both of its ends. -/
theorem det_translate_ne_zero {j : κ} {h : G}
    (hne : h • ((1 : G) : G ⧸ Subgroup.zpowers (γ j)) ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ j)))
    (b : C) (y : ι → ℝ) :
    det (of ![ρ h y *ᵥ endMinus (axisMat (ρ (γ j) y)) (logVec T B y b),
        endMinus (axisMat (ρ (γ j) y)) (logVec T B y b)]) ≠ 0 ∧
      det (of ![endPlus (axisMat (ρ (γ j) y)) (logVec T B y b),
        ρ h y *ᵥ endPlus (axisMat (ρ (γ j) y)) (logVec T B y b)]) ≠ 0 := by
  set k₀ : G ⧸ Subgroup.zpowers (γ j) := ((1 : G) : G ⧸ Subgroup.zpowers (γ j))
  set A := axisMat (ρ (γ j) y)
  obtain ⟨-, -, -, -, -, -, -, hA2, -⟩ := exists_hyperbolic_decomp (hdet (γ j) y) (hyp j y)
  have hA := axisMat_trace (ρ (γ j) y)
  have hprod := hun j j y b (h • k₀) (fun _ => hne)
  obtain ⟨hp0, hm0⟩ := endPlus_ne_zero
    (axisForm_ne_zero hdet hsgn (hyp j) y b : axisForm A (logVec T B y b) ≠ 0)
  -- a parallel image puts the end on both axes
  have key : ∀ {e : Fin 2 → ℝ} {s : ℝ}, e ≠ 0 → A *ᵥ e = s • e →
      det (of ![e, ρ h y *ᵥ e]) = 0 → axisForm (axisAt ρ (γ j) y (h • k₀)) e = 0 := by
    intro e s he hAe hd
    obtain ⟨t, ht⟩ : ∃ t : ℝ, ρ h y *ᵥ e = t • e := by
      rw [det_pair] at hd
      generalize ρ h y *ᵥ e = w at hd ⊢
      by_cases h0 : e 0 = 0
      · have h1 : e 1 ≠ 0 := fun h1 => he (funext fun i => by fin_cases i <;> simp [h0, h1])
        refine ⟨w 1 / e 1, funext fun i => ?_⟩
        have ha : w 0 = 0 := by simpa [h0, h1] using hd
        fin_cases i <;> simp [ha, h0, h1]
      · refine ⟨w 0 / e 0, funext fun i => ?_⟩
        fin_cases i <;> simp <;> field_simp
        linear_combination hd
    have e1 := axisForm_conj (hdet h y) (axisAt ρ (γ j) y k₀) e (one_mul (1 : ℝ))
    rw [one_smul, ← axisAt_smul hdet hsgn y h k₀, ht, axisAt_one hdet hsgn] at e1
    have e2 : axisForm A e = 0 := by
      rw [axisForm, hAe]
      simp only [det_pair, Pi.smul_apply, smul_eq_mul]
      ring
    have ht0 : t ≠ 0 := fun h0 => he (by
      have := congrArg ((ρ h y).adjugate *ᵥ ·) ht
      simpa only [h0, zero_smul, mulVec_zero, mulVec_mulVec, Matrix.adjugate_mul, hdet, one_smul,
        one_mulVec] using this)
    have e3 : axisForm (axisAt ρ (γ j) y (h • k₀)) (t • e) =
        t * t * axisForm (axisAt ρ (γ j) y (h • k₀)) e := by
      simp only [axisForm, mulVec_smul, det_pair, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e2, e3] at e1
    exact (mul_eq_zero.1 e1).resolve_left (mul_ne_zero ht0 ht0)
  refine ⟨fun hd => hprod.ne' ?_, fun hd => hprod.ne' ?_⟩
  · rw [key hm0 (mulVec_endMinus hA hA2 _) ?_, mul_zero]
    rw [det_pair] at hd ⊢
    linarith
  · rw [key hp0 (mulVec_endPlus hA hA2 _) hd, zero_mul]

end Teichmuller.Penner
