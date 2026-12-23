import Canon.Lemmas.CliffordAlgebra.Line
import Canon.Lemmas.Supergeometry.Line.FockModule
import Canon.Lemmas.Supergeometry.Line.IntervalAndCircle

/-!
# The Fock module of the disjoint union of an interval and a circle

The harmonic spinors on the circle have dimension one, so that the vacua of the Fock module
anticommute with the harmonic spinors on the interval.

## Main results

* `Supermanifold.exists_isFockModule_intervalAndCircle`: the Fock module is the Clifford algebra, on
  which the incoming end acts from the right after a change of sign.
* `Supermanifold.not_isFockModule_intervalAndCircle`: without the change of sign it is not.
-/

open Module TopologicalSpace
open CliffordAlgebra (ι involute)

noncomputable section

namespace Supermanifold

/-- Let the spinors of an object be the multiples of a vector of square one, and let this vector be
the value of a harmonic spinor on a bordism at both ends.  If the closed components have harmonic
spinors of odd dimension, the Clifford algebra with multiplication from both sides is not the Fock
module. -/
theorem LineBordism.not_isFockModule_mul {S : Supermanifold.{0}} {Y : LineObject S}
    {B : LineBordism Y Y} {k : ℕ} (hk : Odd k) {Q : QuadraticForm ℝ Y.Spinor} {m : Y.Spinor}
    (hm : ∀ s, ∃ t : ℝ, t • m = s) (hQ : Q m = 1) (hB : B.IsBoundaryValue m m)
    {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] CliffordAlgebra Q} :
    ¬ B.IsFockModule (.mul ℝ (CliffordAlgebra Q)) 1 (ι Q) (.mul ℝ (CliffordAlgebra Q)) 1 (ι Q)
      (.mul ℝ _) (.mul ℝ _) v := by
  rintro ⟨-, -, -, hb, hv, h⟩
  have hv₀ d : v d = 0 := CliffordAlgebra.eq_zero_of_anticommute hm (hQ.trans_ne one_ne_zero) (by
    have h : ι Q m * v d = (-1 : ℤ) ^ k • (v d * ι Q m) := hv d _ _ hB
    rwa [hk.neg_one_pow, neg_one_smul] at h)
  have e := (h _ _ hb v hv).unique (y₁ := .id) (y₂ := 0)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    ⟨fun a _ => (mul_zero a).symm, fun _ a => (zero_mul a).symm, fun d => (hv₀ d).symm⟩
  exact one_ne_zero (LinearMap.congr_fun e 1)

variable {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 < r)

theorem isBoundaryValue_intervalAndCircle_iff {a₁ a₀ : pointObject.Spinor} :
    (intervalAndCircle hℓ hr).IsBoundaryValue a₁ a₀ ↔ a₁ = a₀ := by
  obtain ⟨_, hS, ⟨_⟩⟩ := isPoint_superDomain
  exact (LineBordism.isBoundaryValue_addClosed_iff _ _ hS).trans
    ((isBoundaryValue_pointInterval_iff hℓ 1).trans (by simp))

/-- The Fock module of the disjoint union of an interval and a circle with the periodic spin
structure is the Clifford algebra, on which the incoming end acts from the right after a change of
sign. -/
theorem exists_isFockModule_intervalAndCircle :
    let A := CliffordAlgebra pointGreenForm
    ∃ v, (intervalAndCircle hℓ hr).IsFockModule (k := 1) (.mul ℝ A) 1 (ι _) (.mul ℝ A) 1 (ι _)
      (.mul ℝ A) ((LinearMap.mul ℝ A).compl₂ involute.toLinearMap) v := by
  have hQ : pointObject.IsGreenForm pointGreenForm := isGreenForm_pointObject_iff.2 rfl
  have hk := rank_closedSpinors_intervalAndCircle hℓ hr
  have h := finrank_alternatingMap (finrank_eq_of_rank_eq hk)
  have := Module.finite_of_finrank_pos (one_pos.trans_eq h.symm)
  exact ⟨_, LineBordism.isFockModule_of_algHom hk (.ofFinrankEq _ ℝ (h.trans (finrank_self ℝ).symm))
    hQ hQ (σ := id) (fun _ _ => isBoundaryValue_intervalAndCircle_iff hℓ hr) involute fun a => by
      simp⟩

/-- The Clifford algebra with multiplication from both sides is not the Fock module of the disjoint
union of an interval and a circle with the periodic spin structure. -/
theorem not_isFockModule_intervalAndCircle (v) :
    let A := CliffordAlgebra pointGreenForm
    ¬ (intervalAndCircle hℓ hr).IsFockModule (k := 1) (.mul ℝ A) 1 (ι _) (.mul ℝ A) 1 (ι _)
      (.mul ℝ A) (.mul ℝ A) v := by
  have hm (s : pointObject.Spinor) : ∃ t : ℝ, t • pointSpinor 1 = s := by
    obtain ⟨t, rfl⟩ := pointSpinor.surjective s
    exact ⟨t, (pointSpinor.map_smul t 1).symm.trans (congrArg pointSpinor (mul_one t))⟩
  exact LineBordism.not_isFockModule_mul odd_one hm ((pointGreenForm_pointSpinor 1).trans
    (one_pow 2)) ((isBoundaryValue_intervalAndCircle_iff hℓ hr).2 rfl)

end Supermanifold

end
