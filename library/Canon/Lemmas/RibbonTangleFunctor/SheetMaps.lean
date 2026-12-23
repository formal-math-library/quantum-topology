/-
Images and changes of parameters of bands and annuli in space.
-/
import Canon.Lemmas.RibbonTangleFunctor.Thickening

/-!
# Images and changes of parameters of bands and annuli

Disjoint embedded bands and annuli stay so under an injective immersion of space, and when the
parameters along their edges are changed.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.IsSheets.image`
* `ComparisonTheorems.RibbonTangleFunctor.IsSheets.reparam`
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor.IsSheets

variable {ι : Type*} {P : ι → ℝ} {M : ι → ℝ × ℝ → ℝ × ℝ × ℝ}

/-- An injective immersion of space carries disjoint bands and annuli to such. -/
theorem image (hM : IsSheets P M) {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    (hi : Injective F) (hd : ∀ p, Injective (fderiv ℝ F p)) :
    IsSheets P fun i x => F (M i x) where
  contDiff i := hF.comp (hM.contDiff i)
  periodic i t s := by rw [hM.periodic]
  immersed i x hx := by
    have h1 := fderiv_comp x (hF.differentiable (by simp) (M i x))
      ((hM.contDiff i).differentiable (by simp) x)
    rw [show (fun x => F (M i x)) = F ∘ M i from rfl, h1]
    exact (hd _).comp (hM.immersed i x hx)
  injective i j x hx y hy h := hM.injective i j x hx y hy (hi h)

/-- The maps of bands and annuli are periodic with respect to the multiples of the periods. -/
theorem apply_add_int (hM : IsSheets P M) (i : ι) (k : ℤ) (x : ℝ × ℝ) :
    M i (x + (k * P i, 0)) = M i x := by
  have h1 : Periodic (fun t => M i (t, x.2)) (P i) := fun t => hM.periodic i t x.2
  have h2 := h1.int_mul k x.1
  exact (congrArg (M i) (by ext <;> simp)).trans h2

/-- The differentials of the maps of bands and annuli are periodic. -/
theorem fderiv_add_int (hM : IsSheets P M) (i : ι) (k : ℤ) (x : ℝ × ℝ) :
    fderiv ℝ (M i) (x + (k * P i, 0)) = fderiv ℝ (M i) x := by
  rw [← fderiv_comp_add_right]
  exact congrArg (fderiv ℝ · x) (funext fun y => hM.apply_add_int i k y)

/-- **Changes of parameters.**  The parameter of the band or annulus `e i` along its edge is changed
by the increasing map `r i`, which respects the ends of the bands and the periods of the annuli. -/
theorem reparam (hM : IsSheets P M) (hP : ∀ i, P i = 0 ∨ P i = 1) {κ : Type*} {e : κ → ι}
    (he : Injective e) {r : κ → ℝ → ℝ} (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (hr' : ∀ i t, 0 < deriv (r i) t)
    (hr0 : ∀ i, P (e i) = 0 → MapsTo (r i) (Icc 0 1) (Icc 0 1))
    (hr1 : ∀ i, P (e i) = 1 → ∀ t, r i (t + 1) = r i t + 1) :
    IsSheets (fun i => P (e i)) fun i x => M (e i) (r i x.1, x.2) := by
  have hmono : ∀ i, StrictMono (r i) := fun i => strictMono_of_deriv_pos (hr' i)
  have hsq : ∀ i, ∀ x ∈ square, ∃ k : ℤ, (r i x.1, x.2) + (k * P (e i), 0) ∈ square := by
    intro i x hx
    rcases hP (e i) with h | h
    · exact ⟨0, by simpa using ⟨hr0 i h hx.1, hx.2⟩⟩
    · refine ⟨-⌊r i x.1⌋, ?_, ?_⟩
      · have h1 := Int.fract_nonneg (r i x.1)
        have h2 := (Int.fract_lt_one (r i x.1)).le
        rw [Int.fract] at h1 h2
        simpa [h, ← sub_eq_add_neg] using And.intro h1 h2
      · simpa using hx.2
  refine ⟨fun i => (hM.contDiff (e i)).comp (((hr i).comp contDiff_fst).prodMk contDiff_snd),
    fun i t s => ?_, fun i x hx => ?_, fun i j x hx y hy h => ?_⟩
  · rcases hP (e i) with h | h
    · simp [h]
    · simp only [h, hr1 i h]
      simpa [h] using hM.periodic (e i) (r i t) s
  · obtain ⟨k, hk⟩ := hsq i x hx
    have h1 : HasFDerivAt (fun y : ℝ × ℝ => (r i y.1, y.2)) _ x :=
      (((hr i).differentiable (by simp) x.1).hasDerivAt.comp_hasFDerivAt x
        (hasFDerivAt_fst (𝕜 := ℝ))).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => M (e i) (r i x.1, x.2)) _ x :=
      ((hM.contDiff (e i)).differentiable (by simp) (r i x.1, x.2)).hasFDerivAt.comp x h1
    rw [h2.fderiv, ← hM.fderiv_add_int (e i) k]
    refine (hM.immersed _ _ hk).comp ((injective_iff_map_eq_zero _).2 ?_)
    rintro ⟨a, b⟩ hab
    simpa [(hr' i x.1).ne'] using hab
  · obtain ⟨k, hk⟩ := hsq i x hx
    obtain ⟨l, hl⟩ := hsq j y hy
    rw [← hM.apply_add_int (e i) k (r i x.1, x.2), ← hM.apply_add_int (e j) l (r j y.1, y.2)] at h
    obtain ⟨hij, m, hm⟩ := hM.injective _ _ _ hk _ hl h
    obtain rfl := he hij
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at hm
    obtain ⟨h1, h2⟩ := hm
    refine ⟨rfl, k + m - l, Prod.ext ((hmono i).injective ?_) h2⟩
    rcases hP (e i) with h3 | h3
    · simpa [h3] using h1
    · have h4 : Periodic (fun t => r i t - t) 1 := fun t => by
        simp only [hr1 i h3]
        ring
      have h5 := h4.int_mul (k + m - l) x.1
      simp only [h3, mul_one] at h1 h5 ⊢
      push_cast at h5 ⊢
      linarith

end ComparisonTheorems.RibbonTangleFunctor.IsSheets

end
