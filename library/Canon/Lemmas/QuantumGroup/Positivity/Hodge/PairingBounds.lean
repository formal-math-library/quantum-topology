/-
The coefficients of forms as points of a Euclidean space.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Calculus
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Stokes
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean coefficients and parts of one degree

* `HodgeRiemann.Form.toEuclid`: the coefficients as a point of a Euclidean space.
* `HodgeRiemann.Form.gradeCLM`, `HodgeRiemann.Form.gradeForm`: the part of a given degree.
-/

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d n : ℕ}

/-- The coefficients of a form as a point of a Euclidean space. -/
def toEuclid (d : ℕ) : Form d ≃L[ℝ] EuclideanSpace ℝ (Finset (Coord d)) :=
  (LinearEquiv.refl ℝ (Finset (Coord d) → ℝ) : Form d ≃ₗ[ℝ] (Finset (Coord d) → ℝ))
    |>.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Finset (Coord d)) ℝ).symm

/-- The part of degree `n` of a form. -/
def gradeCLM (d n : ℕ) : Form d →L[ℝ] Form d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => (fun s => if s.card = n then f s else 0 : Finset (Coord d) → ℝ)
      map_add' := fun f g => Form.ext fun s => by
        change (if s.card = n then f s + g s else 0) =
          (if s.card = n then f s else 0) + (if s.card = n then g s else 0)
        split_ifs <;> simp
      map_smul' := fun r f => Form.ext fun s => by
        change (if s.card = n then r * f s else 0) = r * (if s.card = n then f s else 0)
        split_ifs <;> simp }

theorem gradeCLM_apply (f : Form d) (s : Finset (Coord d)) :
    gradeCLM d n f s = if s.card = n then f s else 0 := rfl

theorem gradeCLM_mem_gr (f : Form d) : gradeCLM d n f ∈ gr d n := fun s hs => by
  rw [gradeCLM_apply, if_neg hs]

theorem gradeCLM_of_mem {f : Form d} (hf : f ∈ gr d n) : gradeCLM d n f = f := Form.ext fun s => by
  rw [gradeCLM_apply]
  split_ifs with h
  · rfl
  · exact (hf s h).symm

/-- The part of degree `n` of a point of the Euclidean space, as a form. -/
def gradeForm (d n : ℕ) : EuclideanSpace ℝ (Finset (Coord d)) →L[ℝ] Form d :=
  (gradeCLM d n).comp (toEuclid d).symm.toContinuousLinearMap

theorem gradeForm_mem_gr (x : EuclideanSpace ℝ (Finset (Coord d))) : gradeForm d n x ∈ gr d n :=
  gradeCLM_mem_gr _

theorem gradeForm_apply (x : EuclideanSpace ℝ (Finset (Coord d))) (s : Finset (Coord d)) :
    gradeForm d n x s = if s.card = n then x.ofLp s else 0 :=
  gradeCLM_apply _ s

theorem gradeForm_toEuclid {f : Form d} (hf : f ∈ gr d n) : gradeForm d n (toEuclid d f) = f := by
  simp [gradeForm, gradeCLM_of_mem hf]

end Form

end HodgeRiemann
