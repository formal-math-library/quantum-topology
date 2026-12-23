/-
The normal vectors of the bent side along a family of characters.
-/
import Canon.Lemmas.Walker.Sweep.LeftInverse
import Canon.Lemmas.Walker.Sweep.Family
import Canon.Lemmas.Walker.Sweep.Normal

/-!
# Normal vectors of the bent side

At an abelian representation of the bent side the normal vectors are a product of null lines, one
for each handle.  The line on the bent handle is given by the coefficients of `A` in the two
elements that arise from `A` by bending.

## Main definition

* `ComparisonTheorems.Walker.Sweep.bendCoefficient δ e s A`: the coefficient of `A` in `bendBy δ e s A`.

## Main result

* `ComparisonTheorems.Walker.Sweep.normalVectors_bentSide`
-/

open Complex Matrix SU2Rep Set Function
open scoped ContDiff Topology ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

namespace Sweep

variable {Γ G : Type*} [Group Γ] [Group G] {g : ℕ} {a b : Fin g → Γ} {i : Fin g}
  {x : Fin g → G}

variable {δ e s : ℝ} {A : specialUnitaryGroup (Fin 2) ℂ}

/-- The determinant in the formula for bending is positive. -/
theorem slideDet_bendTime_pos (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s : ℝ)
    (A : specialUnitaryGroup (Fin 2) ℂ) :
    0 < slideDet (-(e * bendTime δ s (e * halfTrace A))) A := by
  have h0 := bendTime_nonneg hδ.le hδ' s (e * halfTrace A)
  rcases lt_or_ge (-1 / 2) (e * halfTrace A) with h | h
  · refine slideDet_pos ?_ A
    rw [abs_neg, abs_mul, he, one_mul, abs_of_nonneg h0]
    exact bendTime_lt_one hδ hδ' s h
  · unfold slideDet
    nlinarith [sq_nonneg (e * bendTime δ s (e * halfTrace A))]

/-- The coefficient of `A` in `bendBy δ e s A`. -/
def bendCoefficient (δ e s : ℝ) (A : specialUnitaryGroup (Fin 2) ℂ) : ℝ :=
  (1 - (-(e * bendTime δ s (e * halfTrace A))) ^ 2) /
    slideDet (-(e * bendTime δ s (e * halfTrace A))) A

/-- The coefficient is continuous in the time and in `A`. -/
theorem continuous_bendCoefficient (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) :
    Continuous fun z : ℝ × specialUnitaryGroup (Fin 2) ℂ => bendCoefficient δ e z.1 z.2 := by
  have h1 : Continuous fun z : ℝ × specialUnitaryGroup (Fin 2) ℂ => halfTrace z.2 :=
    Complex.continuous_re.comp ((continuous_subtype_val.comp continuous_snd).matrix_elem 0 0)
  have h2 : Continuous fun z : ℝ × specialUnitaryGroup (Fin 2) ℂ =>
      -(e * bendTime δ z.1 (e * halfTrace z.2)) :=
    (continuous_const.mul ((Real.smoothTransition.continuous.comp continuous_fst).mul
      ((contDiff_bend δ).continuous.comp (continuous_const.mul h1)))).neg
  refine Continuous.div (by fun_prop) ?_ fun z => (slideDet_bendTime_pos hδ hδ' he z.1 z.2).ne'
  unfold slideDet
  fun_prop

/-- The coefficient of `A` in `bendBy δ e s A`. -/
theorem hasCoefficient_bendBy (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s : ℝ) :
    HasCoefficient (bendBy δ e s) (bendCoefficient δ e s) := by
  refine ⟨?_, fun A => ?_⟩
  · have h := (continuous_bendCoefficient hδ hδ' he).comp
      (Continuous.prodMk_right (Y := specialUnitaryGroup (Fin 2) ℂ) s)
    exact h
  · exact ⟨_, coe_slide (slideDet_bendTime_pos hδ hδ' he s A).ne'⟩

/-- The coefficient is not negative. -/
theorem bendCoefficient_nonneg (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s : ℝ)
    (A : specialUnitaryGroup (Fin 2) ℂ) : 0 ≤ bendCoefficient δ e s A := by
  refine div_nonneg (sub_nonneg.2 ?_) (slideDet_bendTime_pos hδ hδ' he s A).le
  rw [sq_le_one_iff_abs_le_one, abs_neg, abs_mul, he, one_mul,
    abs_of_nonneg (bendTime_nonneg hδ.le hδ' s _)]
  exact bendTime_le_one hδ.le hδ' s _

/-- The coefficient is positive where `Re (e A) > -1 / 2`. -/
theorem bendCoefficient_pos (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s : ℝ)
    (h : -1 / 2 < e * halfTrace A) : 0 < bendCoefficient δ e s A := by
  refine div_pos (sub_pos.2 ?_) (slideDet_bendTime_pos hδ hδ' he s A)
  rw [sq_lt_one_iff_abs_lt_one, abs_neg, abs_mul, he, one_mul,
    abs_of_nonneg (bendTime_nonneg hδ.le hδ' s _)]
  exact bendTime_lt_one hδ hδ' s h

/-- At time `0` the coefficient is `1`. -/
@[simp] theorem bendCoefficient_zero (δ e : ℝ) (A : specialUnitaryGroup (Fin 2) ℂ) :
    bendCoefficient δ e 0 A = 1 := by
  simp [bendCoefficient, bendTime, slideDet]

/-- At time `1` the coefficient is `0` where `Re (e A) ≤ -1 / 2`. -/
theorem bendCoefficient_one_of_le (he : |e| = 1) (h : e * halfTrace A ≤ -1 / 2) :
    bendCoefficient δ e 1 A = 0 := by
  rw [bendCoefficient, bendTime_one, bend_of_le h, mul_one, neg_sq, ← sq_abs, he, one_pow, sub_self,
    zero_div]

section Bent

variable (hab : IsStandardGenerators a b) (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1)
  (x : FreeGroupBasis (Fin g) G) {F : Type*} [Group F] (B : FreeGroupBasis (Fin g ⊕ Fin g) F)
  {p : F →* Γ} (hp : Surjective p) (ha : ∀ k, p (B (.inl k)) = a k)
  (hb : ∀ k, p (B (.inr k)) = b k)
include hab hδ hδ' he hp ha hb

/-- **The normal vectors of the bent side** at an abelian representation are a product of lines. -/
theorem normalVectors_bentSide {s : ℝ} {η : G →* Circle} {χ : Γ →* Circle}
    (hχ : sideRep hab i (bendBy δ e s) (fun A => (bendBy δ (-e) s A)⁻¹) (abelianRep η ∘ x) =
      abelianRep χ) {v : Additive F →+ ℝ} (hv : χ.comp p = character v) :
    normalVectors ((fun ρ => ρ.comp p) '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ =>
      sideRep hab i (bendBy δ e s) (fun A => (bendBy δ (-e) s A)⁻¹) (σ ∘ x)) (character v) =
      angleSide (fun k => B (.inl k)) (fun k => B (.inr k)) v
        (update 1 i (bendCoefficient δ e s (abelianRep η (x i))))
        (update 0 i (-bendCoefficient δ (-e) s (abelianRep η (x i)))) :=
  normalVectors_sideRep_comp hab i x (fun s => isCommutingPair_bendBy hδ hδ' he s)
    (fun s => hasCoefficient_bendBy hδ hδ' he s)
    (fun s => (hasCoefficient_bendBy hδ hδ' (by rwa [abs_neg]) s).inv)
    (exists_contDiff_bentSide hab hδ hδ' he)
    (fun s => exists_contDiff_leftInverse_sideRep hab i hδ hδ' he s x) B hp ha hb hχ hv

end Bent

end Sweep

end ComparisonTheorems.Walker
