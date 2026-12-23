/-
The frames at the common points of two tori when the tori change their order.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.CrossingFrames
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.TurnedCorner

/-!
# Two tori in the other order

At a common point of two tori the standard frames depend on the order of the tori.  The paths that
lead to them join the frames for the one order to those for the other, and the angles to the
opposite ones.  So the frames turn at the common point, and this turn has a sign.

## Main definitions

* `RefinedNotions.SignedNaturality.frameTurn`: the paths between the frames.

## Main results

* `RefinedNotions.SignedNaturality.IsCornerMove.sign_eq_one_or`: the sign of a turn.
* `RefinedNotions.SignedNaturality.exists_isCornerMove_frameTurn`: the frames turn.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov FloerAnalysis
open FloerAnalysis.Orientation FarFloer.Signs
open scoped ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The sign of a change of frame at a corner is one or minus one. -/
theorem IsCornerMove.sign_eq_one_or {d : ℕ} {E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ}
    {j : ℤ} {φ φ' : Fin d → ℝ} {q q' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hE : IsCornerMove E R j φ φ' q q') {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    (hs : IsSignSystem s) (hφ : IsGeneric φ) (hφ' : IsGeneric φ') :
    s φ (shiftEnd j φ') (gaugedPotential E fun _ => diagI φ) (noBorder d) = 1 ∨
      s φ (shiftEnd j φ') (gaugedPotential E fun _ => diagI φ) (noBorder d) = -1 := by
  obtain ⟨P, hP, -, hPE⟩ := hE.isEndMove.exists_static hE.nonneg
  have hn := hE.isEndMove.isModelFraming hφ hPE
  have hj := isGeneric_shiftEnd j hφ'
  have hm := hs.isModelSign _ _ hφ hj
  rw [hm.congr hφ hj hP hPE hn]
  exact hm.eq_one_or _ _ hP hn

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The path that turns the frame at `x` of the torus of `a`, for `m = 0`, or of `b` from the frame
for the order `a`, `b` to the one for the order `b`, `a`. -/
def frameTurn (a b : Fin d → Circle → S) (x : SymmetricProductSpace S d) (m : Fin 2) (u : ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ofMatrix ((((crossingFrame a b x).2 m u)⁻¹ * (crossingFrame b a x).2 m.rev u).map
    fun t : ℝ => (t : ℂ))

/-- **The frames turn at each common point.** -/
theorem exists_isCornerMove_frameTurn {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) (hba : Crosses b a) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    ∃ E R j, IsCornerMove E R j (crossingFrame a b x).1 (-(crossingFrame b a x).1)
      (frameTurn a b x 0) (frameTurn a b x 1) := by
  have h := isCrossingFrame ha hb hab hx
  have h' := isCrossingFrame hb ha hba hx.symm
  have hs : ∀ m, ContDiff ℝ ∞ (frameTurn a b x m) := fun m => contDiff_ofMatrix fun i j =>
    Complex.ofRealCLM.contDiff.comp (contDiff_mul_entries
      (CR.contDiff_matrix_inv (h.contDiff m) (h.det_ne_zero m)) (h'.contDiff m.rev) i j)
  have hr : ∀ m u, IsRealMap (frameTurn a b x m u) := fun m u => isRealMap_ofMatrix (by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero (h.det_ne_zero m u)) (h'.det_ne_zero m.rev u))
  have h0 : ∀ m, frameTurn a b x m 0 = 1 := fun m => by
    rw [frameTurn, h.start, h'.start, inv_one, mul_one,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, ofMatrix_one]
  have he : ∀ {c : Fin d → Circle → S} {σ : Fin d → Circle} {A B : Matrix (Fin d) (Fin d) ℝ},
      A.det ≠ 0 → ∀ w, torusFrame c σ A (ofMatrix ((A⁻¹ * B).map fun t : ℝ => (t : ℂ)) w) =
        torusFrame c σ B w := fun {c σ A B} hA w => by
    have e : (A⁻¹ * B).map (fun t : ℝ => (t : ℂ)) = (A⁻¹).map (fun t : ℝ => (t : ℂ)) *
        B.map fun t : ℝ => (t : ℂ) := Matrix.map_mul (f := Complex.ofRealHom)
    have e' : A.map (fun t : ℝ => (t : ℂ)) * (A⁻¹).map (fun t : ℝ => (t : ℂ)) = 1 := by
      rw [← Matrix.map_one (fun t : ℝ => (t : ℂ)) Complex.ofReal_zero Complex.ofReal_one,
        ← Matrix.mul_nonsing_inv A hA.isUnit]
      exact (Matrix.map_mul (f := Complex.ofRealHom)).symm
    rw [torusFrame_apply, torusFrame_apply, ofMatrix_apply, Matrix.mulVec_mulVec, e,
      ← Matrix.mul_assoc, e', Matrix.one_mul]
  refine exists_isCornerMove (hs 0) (hs 1) (hr 0) (hr 1) (h0 0) (h0 1)
    (ContinuousLinearMap.ext fun w => ?_)
  refine (bijective_torusFrame hb (torusParam b x) (h.det_ne_zero 1 1)).1 ?_
  have hw : TR.endRotation (crossingFrame b a x).1 1
      (TR.endRotation (-(crossingFrame b a x).1) 1 w) = w := by
    rw [← mul_apply_eq_comp, ← endRotation_add, add_neg_cancel]
    ext i
    simp
  exact (((h.rotation _).symm.trans (he (h.det_ne_zero 0 1) w)).trans
    ((congrArg _ hw).symm.trans (h'.rotation _).symm)).trans (he (h.det_ne_zero 1 1) _).symm

end RefinedNotions.SignedNaturality

end
