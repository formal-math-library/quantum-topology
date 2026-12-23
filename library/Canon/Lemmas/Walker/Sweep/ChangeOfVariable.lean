/-
Sliding the value of one free generator is a diffeomorphism of the space of classes.
-/
import Canon.Lemmas.SU2Rep.LocusDimension
import Canon.Lemmas.Walker.Perturbation.Curve
import Canon.Lemmas.Walker.Sweep.ClassDiffeomorph
import Canon.Lemmas.Walker.Sweep.Side
import Canon.Lemmas.Walker.Sweep.SmoothSlide
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sliding the value of one generator

Let `x` be a basis of the free group `G`.  Sliding the value of a representation of `G` in `SU(2)`
on one basis element is a bijection of the representations; on the manifold of irreducible classes
it is an orientation preserving diffeomorphism.

## Main definition

* `ComparisonTheorems.Walker.Sweep.slideRep x i t σ`

## Main result

* `ComparisonTheorems.Walker.Sweep.exists_slideDiffeomorph`
-/

open Matrix SU2Rep Function
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {G : Type*} [Group G] {g : ℕ} {t : ℝ}

/-- The representation `σ` of a free group with the value on the basis element `x i` slid by `t`. -/
def slideRep (x : FreeGroupBasis (Fin g) G) (i : Fin g) (t : ℝ)
    (σ : G →* specialUnitaryGroup (Fin 2) ℂ) : G →* specialUnitaryGroup (Fin 2) ℂ :=
  x.lift (update (σ ∘ x) i (slide t (σ (x i))))

variable (x : FreeGroupBasis (Fin g) G) (i : Fin g)

/-- The values on the basis. -/
theorem slideRep_comp (t : ℝ) (σ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    slideRep x i t σ ∘ x = update (σ ∘ x) i (slide t (σ (x i))) :=
  funext fun k => by simp [slideRep]

/-- The value on the basis element that slides. -/
theorem slideRep_self (t : ℝ) (σ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    slideRep x i t σ (x i) = slide t (σ (x i)) := by
  simpa using congrFun (slideRep_comp x i t σ) i

/-- Sliding back. -/
theorem slideRep_neg_slideRep (ht : |t| < 1) (σ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    slideRep x i (-t) (slideRep x i t σ) = σ := by
  refine x.ext_hom _ _ fun k => ?_
  refine (congrFun (slideRep_comp x i (-t) (slideRep x i t σ)) k).trans ?_
  rw [slideRep_self, slide_neg_slide ht, slideRep_comp, update_idem]
  rcases eq_or_ne k i with rfl | hk
  · simp
  · simp [hk]

/-- Sliding commutes with conjugation. -/
theorem slideRep_conj (t : ℝ) (B : specialUnitaryGroup (Fin 2) ℂ)
    (σ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    slideRep x i t (SU2Rep.conj B σ) = SU2Rep.conj B (slideRep x i t σ) := by
  refine x.ext_hom _ _ fun k => ?_
  have h := congrFun (slideRep_comp x i t (SU2Rep.conj B σ)) k
  have h' := congrFun (slideRep_comp x i t σ) k
  have e : SU2Rep.conj B (slideRep x i t σ) (x k) = B * (slideRep x i t σ ∘ x) k * B⁻¹ := rfl
  rw [show slideRep x i t (SU2Rep.conj B σ) (x k) = _ from h, e, h']
  rcases eq_or_ne k i with rfl | hk
  · simp only [update_self]
    exact slide_conj t B _
  · simp only [update_of_ne hk]
    rfl

/-- A slid irreducible representation is irreducible. -/
theorem isIrreducible_slideRep (ht : |t| < 1) {σ : G →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ : IsIrreducible σ) : IsIrreducible (slideRep x i t σ) := by
  refine isIrreducible_of_commute (x := x) (FreeGroup.lift_surjective_iff_closure_range_eq_top.2
    (closure_range_freeGroupBasis x)) (fun B hB k => ?_) hσ
  have h := hB (x k)
  rw [show slideRep x i t σ (x k) = _ from congrFun (slideRep_comp x i t σ) k] at h
  rcases eq_or_ne k i with rfl | hk
  · rw [update_self] at h
    exact commute_of_commute_slide ht h
  · rwa [update_of_ne hk] at h

/-- Sliding by a smooth function of the time is a smooth family. -/
theorem exists_contDiff_slideRep {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hT1 : ∀ s, |T s| < 1) (γ : G) :
    ∃ (k : ℕ) (δ : Fin k → G) (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ s σ, F (s, fun i p q => (σ (δ i)).1 p q) =
        fun p q => (slideRep x i (T s) σ γ).1 p q := by
  obtain ⟨w, rfl⟩ := FreeGroup.lift_surjective_iff_closure_range_eq_top.2
    (closure_range_freeGroupBasis x) γ
  obtain ⟨W, hW, hWu⟩ := exists_contDiff_lift w
  obtain ⟨P, hP, hPA⟩ := exists_contDiff_slide (E := ℝ × (Fin g → Fin 2 → Fin 2 → ℂ))
    (T := fun z => T z.1) (e := fun z => z.2 i) (hT.comp contDiff_fst)
    ((contDiff_apply ℝ _ i).comp contDiff_snd) fun z hz =>
      absurd hz ((sq_lt_one_iff_abs_lt_one _).2 (hT1 z.1)).ne
  refine ⟨g, x, fun z => W (update z.2 i (P z)), hW.comp (contDiff_pi.2 fun k => ?_), fun s σ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hP
    · simp only [update_of_ne hk]
      exact (contDiff_apply ℝ _ k).comp contDiff_snd
  · have h1 : P (s, fun k p q => (σ (x k)).1 p q) = fun p q => (slide (T s) (σ (x i))).1 p q :=
      hPA _ _ rfl
    have h2 : FreeGroup.lift (slideRep x i (T s) σ ∘ x) w =
        slideRep x i (T s) σ (FreeGroup.lift x w) :=
      DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift (slideRep x i (T s) σ ∘ x))
        ((slideRep x i (T s) σ).comp (FreeGroup.lift x)) fun k => by simp) w
    rw [← h2, ← hWu, slideRep_comp]
    refine congrArg W (funext fun k => ?_)
    rcases eq_or_ne k i with rfl | hk
    · simpa using h1
    · simp [hk]

/-- **Sliding the value on a basis element** is an orientation preserving diffeomorphism of the
manifold of irreducible classes. -/
theorem exists_slideDiffeomorph {n : ℕ} [HasTraceCharts G n] (hG : HasTangentCharts G n)
    (ht : |t| < 1) (o : Manifold.Orientation (𝓡 n) (irreducibleLocus G)) :
    ∃ φ : irreducibleLocus G ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus G, o.Preserves o φ ∧
      ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G),
        (φ ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (slideRep x i t σ) := by
  let T : ℝ → ℝ := fun s => t * Real.smoothTransition s
  have hT : ContDiff ℝ ∞ T := contDiff_const.mul Real.smoothTransition.contDiff
  have hT1 : ∀ s, |T s| < 1 := fun s => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
    exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg t) ht (Real.smoothTransition.le_one s)
  obtain ⟨ψ, hψ, h⟩ := exists_classDiffeomorph (f := fun s => slideRep x i (T s))
    (f' := fun s => slideRep x i (-T s)) hG (exists_contDiff_slideRep x i hT hT1)
    (exists_contDiff_slideRep x i hT.neg fun s => by rw [abs_neg]; exact hT1 s)
    (fun s => slideRep_conj x i (T s)) (fun s σ => isIrreducible_slideRep x i (hT1 s))
    (fun s σ => isIrreducible_slideRep x i (by rw [abs_neg]; exact hT1 s))
    (fun s => slideRep_neg_slideRep x i (hT1 s)) fun s σ => by
      simpa using slideRep_neg_slideRep x i (t := -T s) (by rw [abs_neg]; exact hT1 s) σ
  refine ⟨ψ 1, preserves_of_classDiffeomorph hψ h (fun σ => x.ext_hom _ _ fun k => ?_) o 1,
    fun σ hσ => ?_⟩
  · refine (congrFun (slideRep_comp x i (T 0) σ) k).trans ?_
    rcases eq_or_ne k i with rfl | hk
    · simp [T]
    · simp [hk]
  · rw [h]
    simp [T]

end ComparisonTheorems.Walker.Sweep
