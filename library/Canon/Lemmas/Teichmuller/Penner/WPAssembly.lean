/-
The two-form is the sum of dl wedge dtau, from the axes, the seams and the reflections.
-/
import Canon.Lemmas.Teichmuller.Penner.WPFootField
import Canon.Lemmas.Teichmuller.Penner.WPSlice

/-!
# The two-form in length and twist coordinates

For a family of hyperbolic deck elements with unlinked axes and, on either side of each axis, a
deck element whose feet are separated from the axis by no other axis, the difference of the two
feet is dual to the twist fields.  If moreover every point where these differences vanish is fixed
by one of countably many anti-invariant maps, then minus twice the form of the faces is
`∑ dℓ ∧ dτ`.

## Main statements

* `Teichmuller.Penner.neg_two_mul_sideForm_eq_sum_wedge`.
-/

namespace Teichmuller.Penner

open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing
open scoped ContDiff

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : FareySet.IdealTriangulation G p cusp ι}
  {B : BaseFace T}

/-- The twist read from two deck elements: the foot on the left minus the foot on the right. -/
noncomputable def twistCoord (T : FareySet.IdealTriangulation G p cusp ι) (B : BaseFace T)
    (ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (g : G) (b : C) (hl hr : G) (y : ι → ℝ) : ℝ :=
  footCoord T B ρ g b hl y - footCoord T B ρ g b hr y

variable [Fintype ι] {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  (hdet : ∀ g y, (ρ g y).det = 1) (hsm : ∀ g i j, ContDiff ℝ ∞ fun y => ρ g y i j)
  (hsgn : ∀ g c, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • c) = s • (ρ g y *ᵥ logVec T B y c))
  {κ : Type*} [Fintype κ] {g hl hr : κ → G}
  (hyp : ∀ j y, 2 < |ρ (g j) y 0 0 + ρ (g j) y 1 1|) {b : C}
  (hnd : ∀ j, ∀ h ∈ ({hl j, hr j} : Set G), ∀ y,
    det (of ![ρ h y *ᵥ endMinus (axisMat (ρ (g j) y)) (logVec T B y b),
        endMinus (axisMat (ρ (g j) y)) (logVec T B y b)]) ≠ 0 ∧
      det (of ![endPlus (axisMat (ρ (g j) y)) (logVec T B y b),
        ρ h y *ᵥ endPlus (axisMat (ρ (g j) y)) (logVec T B y b)]) ≠ 0)
  (hunOther : ∀ i j, i ≠ j → ∀ y (k : G ⧸ Subgroup.zpowers (g i)),
    0 < axisForm (axisAt ρ (g i) y k) (endPlus (axisMat (ρ (g j) y)) (logVec T B y b)) *
      axisForm (axisAt ρ (g i) y k) (endMinus (axisMat (ρ (g j) y)) (logVec T B y b)))
  (hunOwn : ∀ j y (k : G ⧸ Subgroup.zpowers (g j)),
    k ≠ ((1 : G) : G ⧸ Subgroup.zpowers (g j)) →
    0 < axisForm (axisAt ρ (g j) y k) (endPlus (axisMat (ρ (g j) y)) (logVec T B y b)) *
      axisForm (axisAt ρ (g j) y k) (endMinus (axisMat (ρ (g j) y)) (logVec T B y b)))
  (hsameOther : ∀ i j, i ≠ j → ∀ y, ∀ h ∈ ({hl j, hr j} : Set G),
    ∀ k : G ⧸ Subgroup.zpowers (g i),
    (vecSide ρ (g i) y k (endPlus (axisMat (ρ (g j) y)) (logVec T B y b)) ↔
      vecSide ρ (g i) y k (ρ h y *ᵥ endPlus (axisMat (ρ (g j) y)) (logVec T B y b))))
  (hsameOwn : ∀ j y, ∀ h ∈ ({hl j, hr j} : Set G), ∀ k : G ⧸ Subgroup.zpowers (g j),
    k ≠ ((1 : G) : G ⧸ Subgroup.zpowers (g j)) →
    k ≠ h • ((1 : G) : G ⧸ Subgroup.zpowers (g j)) →
    (vecSide ρ (g j) y k (endPlus (axisMat (ρ (g j) y)) (logVec T B y b)) ↔
      vecSide ρ (g j) y k (ρ h y *ᵥ endPlus (axisMat (ρ (g j) y)) (logVec T B y b))))
  (hne : ∀ j, ∀ h ∈ ({hl j, hr j} : Set G),
    h • ((1 : G) : G ⧸ Subgroup.zpowers (g j)) ≠ ((1 : G) : G ⧸ Subgroup.zpowers (g j)))
  (hleft : ∀ j y, vecSide ρ (g j) y ((1 : G) : G ⧸ Subgroup.zpowers (g j))
      (ρ (hl j) y *ᵥ endPlus (axisMat (ρ (g j) y)) (logVec T B y b)) ∧
    vecSide ρ (g j) y (hl j • ((1 : G) : G ⧸ Subgroup.zpowers (g j)))
      (endPlus (axisMat (ρ (g j) y)) (logVec T B y b)))
  (hright : ∀ j y, ¬vecSide ρ (g j) y ((1 : G) : G ⧸ Subgroup.zpowers (g j))
      (ρ (hr j) y *ᵥ endPlus (axisMat (ρ (g j) y)) (logVec T B y b)) ∧
    ¬vecSide ρ (g j) y (hr j • ((1 : G) : G ⧸ Subgroup.zpowers (g j)))
      (endPlus (axisMat (ρ (g j) y)) (logVec T B y b)))

include hdet hsm hsgn hyp hnd hunOther hunOwn hsameOther hsameOwn hne hleft hright

/-- **Minus twice the form of the faces is `∑ dℓ ∧ dτ`.** -/
theorem neg_two_mul_sideForm_eq_sum_wedge (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    {F : Type*} [Fintype F] {side : F → Fin 3 → ι} (hlo : LiesOver G T.label side)
    {I : Type*} [Countable I] (σ : I → (ι → ℝ) → ι → ℝ) (hσ : ∀ i, ContDiff ℝ ∞ (σ i))
    (hanti : ∀ i z u v, sideForm side (fderiv ℝ (σ i) z u) (fderiv ℝ (σ i) z v) =
      -sideForm side u v)
    (hcover : ∀ z, (∀ j, twistCoord T B ρ (g j) b (hl j) (hr j) z = 0) → ∃ i, σ i z = z)
    (y u v : ι → ℝ) :
    -2 * sideForm side u v =
      ∑ j, (fderiv ℝ (axisLength ρ (g j)) y u *
          fderiv ℝ (twistCoord T B ρ (g j) b (hl j) (hr j)) y v -
        fderiv ℝ (axisLength ρ (g j)) y v *
          fderiv ℝ (twistCoord T B ρ (g j) b (hl j) (hr j)) y u) := by
  classical
  choose X R hXc hXR hXv hXP using fun i =>
    exists_twistField hdet hsm hsgn (hyp i) hin hlo
  have hXd : ∀ i, ContDiff ℝ ∞ (X i) := fun i => contDiff_pi.2 (hXc i)
  have hτ : ∀ j, ContDiff ℝ ∞ (twistCoord T B ρ (g j) b (hl j) (hr j)) := fun j =>
    (contDiff_footCoord hdet hsm hsgn (hyp j) b (hnd j (hl j) (by simp))).sub
      (contDiff_footCoord hdet hsm hsgn (hyp j) b (hnd j (hr j) (by simp)))
  have hdual : ∀ j i y, fderiv ℝ (twistCoord T B ρ (g j) b (hl j) (hr j)) y (X i y) =
      if j = i then 1 else 0 := by
    intro j i y
    by_cases h : j = i
    · subst h
      rw [if_pos rfl]
      exact fderiv_footCoord_sub_own hdet hsm hsgn (hyp j) hin (hXv j y b) (hunOwn j y)
        (hnd j) (hsameOwn j y) (hne j) (hleft j y) (hright j y)
    · rw [if_neg h]
      refine fderiv_footCoord_sub_of_forall hdet hsm hsgn (hyp j) (hyp i) hin (hXv i y b)
        (Set.Finite.subset Set.finite_empty fun k hk => hk (hunOther i j (Ne.symm h) y k))
        (hnd j) (fun h' hh' k => hsameOther i j (Ne.symm h) y h' hh' k)
  have hconst : ∀ j i y, fderiv ℝ (axisLength ρ (g j)) y (X i y) = 0 := by
    intro j i y
    refine fderiv_axisLength_eq_zero hdet hsm hsgn (hyp i) hin (hyp j) (fun k => ?_) (hXv i y b)
    by_cases h : g j • k = k
    · exact Or.inl h
    right
    intro e e' he he' hAe hAe'
    obtain ⟨-, -, -, -, -, -, -, hA2, -⟩ := exists_hyperbolic_decomp (hdet (g j) y) (hyp j y)
    obtain ⟨α, -, hα, -⟩ := exists_endPlus_eq_smul (axisMat_trace (ρ (g j) y)) hA2
      (axisForm_ne_zero hdet hsgn (hyp j) y b) e
    obtain ⟨-, β, -, hβ⟩ := exists_endPlus_eq_smul (axisMat_trace (ρ (g j) y)) hA2
      (axisForm_ne_zero hdet hsgn (hyp j) y b) e'
    have e1 : endPlus (axisMat (ρ (g j) y)) e = e := by rw [endPlus, hAe]; module
    have e2 : endMinus (axisMat (ρ (g j) y)) e' = -e' := by rw [endMinus, hAe']; module
    rw [e1] at hα
    rw [e2] at hβ
    have hα0 : α ≠ 0 := fun h => he (by rw [hα, h, zero_smul])
    have hβ0 : β ≠ 0 := fun h => he' (neg_eq_zero.1 (by rw [hβ, h, zero_smul]))
    have hpos : 0 < axisForm (axisAt ρ (g i) y k)
        (endPlus (axisMat (ρ (g j) y)) (logVec T B y b)) *
        axisForm (axisAt ρ (g i) y k) (endMinus (axisMat (ρ (g j) y)) (logVec T B y b)) := by
      by_cases hij : i = j
      · subst hij
        refine hunOwn i y k fun hk => h ?_
        rw [hk]
        show ((g i * 1 : G) : G ⧸ Subgroup.zpowers (g i)) = ((1 : G) : G ⧸ Subgroup.zpowers (g i))
        rw [QuotientGroup.eq]
        simp [inv_mem_iff]
      · exact hunOther i j hij y k
    have hq : ∀ (t : ℝ) x, axisForm (axisAt ρ (g i) y k) (t • x) =
        t * t * axisForm (axisAt ρ (g i) y k) x := fun t x => by
      simp only [axisForm, mulVec_smul, det_pair, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hα, show e' = (-β) • endMinus (axisMat (ρ (g j) y)) (logVec T B y b) by
      rw [neg_smul, ← hβ, neg_neg], hq, hq, mul_mul_mul_comm]
    exact mul_pos (mul_pos (mul_self_pos.2 hα0) (mul_self_pos.2 (neg_ne_zero.2 hβ0))) hpos
  let pr : ι → (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  let P : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ := (-2 : ℝ) • ∑ f, ∑ k : Fin 3,
    ((pr (side f k)).smulRight (pr (side f (k + 1))) -
      (pr (side f (k + 1))).smulRight (pr (side f k)))
  have hP : ∀ u v, P u v = -2 * sideForm side u v := fun u v => by
    simp only [P, sideForm, pr, _root_.smul_apply, _root_.sum_apply, _root_.sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hskew : ∀ u v, P u v = -P v u := fun u v => by
    simp only [hP, sideForm, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hpair : ∀ i y v, P (X i y) v = -fderiv ℝ (axisLength ρ (g i)) y v := fun i y v => by
    rw [hP, hXP i y v]
    ring
  have hR : ∀ i y, ‖X i y‖ ≤ ∑ i, |R i| := fun i y =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun e => by
      rw [Real.norm_eq_abs]
      exact (hXR i y e).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (R i)) (Finset.mem_univ i)))
  rw [← hP]
  refine eq_sum_wedge (fun j => contDiff_axisLength hsm (hyp j)) hτ hXd hskew hpair hdual hconst
    hR (fun z hz u v hu hv => ?_) y u v
  exact apply_eq_zero_of_countable_antiInvariant hτ (fun i => (hXd i).continuous) hdual σ hσ
    (fun i z u v => by rw [hP, hP, hanti, mul_neg]) hcover hz hu hv

end Teichmuller.Penner
