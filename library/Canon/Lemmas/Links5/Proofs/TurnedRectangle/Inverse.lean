/-
Every right-hand side of a rectangle is a turned one.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledRep
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Limits

/-!
# The turn of right-hand sides is onto

The inverse of the turn is three turns, and the inverse of the factor of right-hand sides has limits
at the four ends too.

## Main results

* `Links5.turnPoint_four`: **four turns** are the identity.
* `Links5.exists_turnTarget_eq`: every right-hand side is a turned one.
-/

open Set Complex FloerTheory.RectangleSigns
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding rectangleStrip
open FloerAnalysis.Orientation (EndLimit)
open FloerAnalysis.Punctured (puncturedStrip)
open FarFloer.Signs (endLimit_inv_halfPlanePoint scaleBy_mul_scaleBy)
open FarFloer.ContactIndependence (halfPlanePoint scaleBy)
open Published5 (rectangleStrip rectangleTargets)
open scoped Real ContDiff ComplexConjugate

noncomputable section

namespace Links5

variable {d : ℕ} {k : ℝ} {p : ℝ × ℝ}

/-- The half plane point of a turned point. -/
theorem halfPlanePoint_turnPoint (hp : p ∈ rectangleStrip k) :
    halfPlanePoint (turnPoint k p) = 1 - (Real.exp (-(π * k)) : ℂ) / halfPlanePoint p := by
  rw [rectangleStrip_eq_puncturedStrip] at hp
  rw [← FarFloer.Signs.cornerExp_zero, ← FarFloer.Signs.cornerExp_zero, turnPoint,
    cornerExp_zero_holoMap_turnStrip hp]

/-- **Four turns** are the identity. -/
theorem turnPoint_four (hk : 0 < k) (hp : p ∈ rectangleStrip k) :
    turnPoint (dualHeight k) (turnPoint k (turnPoint (dualHeight k) (turnPoint k p))) = p := by
  have hk' := dualHeight_pos hk
  have h1 := mapsTo_turnPoint hk hp
  have h2 := mapsTo_turnPoint hk' h1
  rw [dualHeight_dualHeight hk] at h2
  have h3 := mapsTo_turnPoint hk h2
  have h4 := mapsTo_turnPoint hk' h3
  refine FarFloer.Signs.eq_of_halfPlanePoint_eq ?_ ?_
  · have e1 := halfPlanePoint_turnPoint hp
    have e2 := halfPlanePoint_turnPoint h1
    have e3 := halfPlanePoint_turnPoint h2
    rw [halfPlanePoint_turnPoint h3]
    rw [exp_neg_dualHeight hk] at e2 ⊢
    have n0 : halfPlanePoint p ≠ 0 := Complex.exp_ne_zero _
    have n1 : halfPlanePoint (turnPoint k p) ≠ 0 := Complex.exp_ne_zero _
    have n2 : halfPlanePoint (turnPoint (dualHeight k) (turnPoint k p)) ≠ 0 :=
      Complex.exp_ne_zero _
    have n3 : halfPlanePoint (turnPoint k (turnPoint (dualHeight k) (turnPoint k p))) ≠ 0 :=
      Complex.exp_ne_zero _
    have ha : (Real.exp (-(π * k)) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_ne_zero _)
    push_cast at e1 e2 e3 ha ⊢
    generalize halfPlanePoint (turnPoint k (turnPoint (dualHeight k) (turnPoint k p))) = w₃ at *
    generalize halfPlanePoint (turnPoint (dualHeight k) (turnPoint k p)) = w₂ at *
    generalize halfPlanePoint (turnPoint k p) = w₁ at *
    generalize halfPlanePoint p = w at *
    generalize cexp (-(π * k)) = a at *
    field_simp at e1 e2 e3 ⊢
    refine mul_left_cancel₀ ha ?_
    linear_combination (w₃ - 1) * (-w₂ * e1 + w * e2 + e1) - (w - a) * e3
  · rw [abs_lt]
    constructor <;> linarith [h4.1.1.1, h4.1.1.2, hp.1.1.1, hp.1.1.2]

/-- The factor of right-hand sides is not zero. -/
theorem turnFactor_ne_zero (hk : 0 < k) (hp : p ∈ rectangleStrip k) : turnFactor k p ≠ 0 := by
  have hw := isStripScale_rectangleScale hk
  have hw' := isStripScale_rectangleScale (dualHeight_pos hk)
  have hm := mapsTo_turnPoint hk hp
  rw [rectangleStrip_eq_puncturedStrip] at hp hm
  rw [turnFactor, turnDeriv_eq_inv (cornerExp_ne_one_of_mem hp (by simp))]
  refine mul_ne_zero (ofReal_ne_zero.2 (div_pos (hw.pos p hp) (hw'.pos _ hm)).ne') ?_
  exact (map_ne_zero _).2 (inv_ne_zero (sub_ne_zero.2 (cornerExp_ne_one_of_mem hp (by simp))))

/-- The inverse of the turn, as three turns. -/
def turnPointBack (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  turnPoint (dualHeight k) (turnPoint k (turnPoint (dualHeight k) p))

/-- The inverse of the turn carries the rectangle of the dual height back. -/
theorem mapsTo_turnPointBack (hk : 0 < k) :
    MapsTo (turnPointBack k) (rectangleStrip (dualHeight k)) (rectangleStrip k) := by
  have h' := mapsTo_turnPoint (dualHeight_pos hk)
  rw [dualHeight_dualHeight hk] at h'
  exact h'.comp ((mapsTo_turnPoint hk).comp h')

/-- The inverse of the turn is smooth. -/
theorem contDiffOn_turnPointBack (hk : 0 < k) :
    ContDiffOn ℝ ∞ (turnPointBack k) (rectangleStrip (dualHeight k)) := by
  have h' := mapsTo_turnPoint (dualHeight_pos hk)
  rw [dualHeight_dualHeight hk] at h'
  exact (contDiffOn_turnPoint _).comp ((contDiffOn_turnPoint k).comp (contDiffOn_turnPoint _) h')
    ((mapsTo_turnPoint hk).comp h')

/-- A function with a limit at an end has it, read at the points turned back, at the next one. -/
theorem endLimit_comp_turnPointBack (hk : 0 < k) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ × ℝ → F} {l : ℝ → F} {j : Fin 4}
    (hf : EndLimit (f ∘ endPoint k (j + 1 + 1 + 1)) l (-1)) :
    EndLimit ((f ∘ turnPointBack k) ∘ endPoint (dualHeight k) j) l (-1) := by
  have hk' := dualHeight_pos hk
  have h1 := endLimit_comp_turnPoint hk' (f := f) (j := j + 1 + 1) (by
    rwa [dualHeight_dualHeight hk])
  have h2 := endLimit_comp_turnPoint hk h1
  exact endLimit_comp_turnPoint hk' (f := (f ∘ turnPoint (dualHeight k)) ∘ turnPoint k) (by
    rwa [dualHeight_dualHeight hk])

/-- **Every right-hand side is a turned one.** -/
theorem exists_turnTarget_eq (hk : 0 < k) {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContDiffOn ℝ ∞ A (rectangleStrip (dualHeight k)))
    (hAe : ∀ j, ∃ a, EndLimit (A ∘ endPoint (dualHeight k) j) a (-1))
    (hsq : ∀ p ∈ rectangleStrip (dualHeight k), A p * A p = -1) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ rectangleTargets d k) :
    ∃ g ∈ rectangleTargets d (dualHeight k), turnTarget A k g = f := by
  have hm := mapsTo_turnPointBack hk
  have hs := contDiffOn_turnPointBack hk
  have hf' := mem_rectangleTargets_iff_endPoint.1 hf
  refine ⟨(rectangleStrip (dualHeight k)).indicator fun p =>
    scaleBy (turnFactor k (turnPointBack k p))⁻¹ (A p) (f (turnPointBack k p)),
    mem_rectangleTargets_iff_endPoint.2 ⟨fun p hp => indicator_of_notMem hp _, ?_, fun j => ?_⟩,
    funext fun p => ?_⟩
  · exact (contDiff_scaleBy.comp_contDiffOn (((((contDiffOn_turnFactor hk).inv
      fun p hp => turnFactor_ne_zero hk hp).comp hs hm).prodMk hA).prodMk
        (hf'.2.1.comp hs hm))).congr fun p hp => indicator_of_mem hp _
  · obtain ⟨l, hl⟩ := exists_endLimit_inv_turnFactor hk (j + 1 + 1 + 1)
    obtain ⟨a, ha⟩ := hAe j
    obtain ⟨T, -, hT⟩ := exists_endPoint_mem (dualHeight k) j
    refine ((((endLimit_comp_turnPointBack hk hl).prodMk ha).prodMk (endLimit_comp_turnPointBack hk
      (hf'.2.2 (j + 1 + 1 + 1)))).comp_contDiff contDiff_scaleBy).congr (T₀ := T)
        (fun q hq ht => ?_) |>.congr_limit fun s _ => by simp
    have hp := hT q hq (by simpa using neg_le_neg ht)
    rw [← rectangleStrip_eq_puncturedStrip] at hp
    exact indicator_of_mem hp _
  · by_cases hp : p ∈ rectangleStrip k
    · have hp' := mapsTo_turnPoint hk hp
      have e : turnPointBack k (turnPoint k p) = p := turnPoint_four hk hp
      have h := DFunLike.congr_fun (scaleBy_mul_scaleBy (hsq _ hp') (turnFactor k p)
        (turnFactor k p)⁻¹) (f p)
      rw [mul_inv_cancel₀ (turnFactor_ne_zero hk hp)] at h
      rw [turnTarget, indicator_of_mem hp, indicator_of_mem hp', e]
      exact h.trans (by simp [scaleBy])
    · rw [turnTarget, indicator_of_notMem hp, hf'.1 p hp]

end Links5

end
