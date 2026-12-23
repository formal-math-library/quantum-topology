/-
First properties of the germs of arcs in barycentric coordinates.
-/
import Canon.Lemmas.QuantumTrace.Unique.BaryGerm
import Canon.Lemmas.QuantumTrace.Unique.CollarJunction
import Canon.Lemmas.Skein.Wall.EndOrder
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Germs of arcs in barycentric coordinates: the common tools

The tools shared by the stages of the collar normal form (`Skein.exists_isCollared`): the
differential of a map of the plane in terms of its two partial derivatives, the sides on which
the germs of `Skein.IsBaryGerm` end, the distance of a parameter from an end, and a cut-off
function near an end.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface

/-! ### The differential of a map of the plane -/

section Deriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V} {p : ℝ × ℝ}

/-- The derivative along the first variable is the value of the differential at `(1, 0)`. -/
theorem deriv_fst_eq_fderiv (hf : DifferentiableAt ℝ f p) :
    deriv (fun t => f (t, p.2)) p.1 = fderiv ℝ f p (1, 0) := by
  obtain ⟨t, s⟩ := p
  have h : HasDerivAt (fun t' : ℝ => (t', s)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  exact (hf.hasFDerivAt.comp_hasDerivAt t h).deriv

/-- The derivative along the second variable is the value of the differential at `(0, 1)`. -/
theorem deriv_snd_eq_fderiv (hf : DifferentiableAt ℝ f p) :
    deriv (fun s => f (p.1, s)) p.2 = fderiv ℝ f p (0, 1) := by
  obtain ⟨t, s⟩ := p
  have h : HasDerivAt (fun s' : ℝ => (t, s')) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  exact (hf.hasFDerivAt.comp_hasDerivAt s h).deriv

/-- The differential of a map of the plane in terms of its two partial derivatives. -/
theorem fderiv_prod_apply (hf : DifferentiableAt ℝ f p) (a b : ℝ) :
    fderiv ℝ f p (a, b) =
      a • deriv (fun t => f (t, p.2)) p.1 + b • deriv (fun s => f (p.1, s)) p.2 := by
  rw [deriv_fst_eq_fderiv hf, deriv_snd_eq_fderiv hf, ← map_smul, ← map_smul, ← map_add]
  simp

end Deriv

/-! ### The ends -/

/-- At the end `false`, the end `t = 0` of the parameter interval, the sign `endSign` is `1`. -/
@[simp]
theorem endSign_false : endSign false = 1 :=
  rfl

/-- At the end `true`, the end `t = 1` of the parameter interval, the sign `endSign` is `-1`. -/
@[simp]
theorem endSign_true : endSign true = -1 :=
  rfl

/-- On `[0, 1]` the distance of a parameter from the end `b` is the signed distance in the
direction of the arc. -/
theorem abs_sub_endParam {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (b : Bool) :
    |t - endParam b| = endSign b * (t - endParam b) := by
  cases b
  · simp [abs_of_nonneg ht.1]
  · simp only [endParam_true, endSign_true]
    rw [abs_of_nonpos (by linarith [ht.2])]
    ring

variable {m : ℕ} {Z : Set ((Fin 3 → ℝ) × ℝ)} {β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ}

namespace IsBaryGerm

/-- The barycentric coordinates of the points of the transversals are nonnegative. -/
theorem nonneg (hβ : IsBaryGerm Z β) (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (i : Fin 3) : 0 ≤ (β j (t, s)).1 i :=
  idealTriangle_nonneg (hβ.mem j t ht s) i

/-- Every end point lies on a side of the triangle. -/
theorem exists_side (hβ : IsBaryGerm Z β) (j : Fin m) (b : Bool) :
    ∃ k : Fin 3, (β j (endParam b, 0)).1 (k + 2) = 0 := by
  have h := (hβ.pos_iff j (endParam b) (endParam_mem_Icc b) 0).not.2 (by
    cases b <;> simp)
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact exists_side_of_eq_zero (le_antisymm hi (hβ.nonneg j (endParam_mem_Icc b) 0 i))

end IsBaryGerm

/-! ### A cut-off function near an end -/

/-- A smooth cut-off function near the end `b` of the parameter interval: it is `1` at the
parameters of `[0, 1]` within `η` of the end and `0` at those at a distance at least `2 η`. -/
def endCutoff (η : ℝ) (b : Bool) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - endSign b * (t - endParam b) / η)

/-- The cut-off function `endCutoff η b` is smooth. -/
theorem contDiff_endCutoff (η : ℝ) (b : Bool) : ContDiff ℝ ∞ (endCutoff η b) := by
  unfold endCutoff
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The cut-off function `endCutoff η b` takes its values in `[0, 1]`. -/
theorem endCutoff_mem_Icc (η : ℝ) (b : Bool) (t : ℝ) : endCutoff η b t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off is `1` within `η` of the end. -/
theorem endCutoff_of_le {η : ℝ} (hη : 0 < η) {b : Bool} {t : ℝ}
    (h : endSign b * (t - endParam b) ≤ η) : endCutoff η b t = 1 := by
  unfold endCutoff
  refine Real.smoothTransition.one_of_one_le ?_
  have : endSign b * (t - endParam b) / η ≤ 1 := (div_le_one hη).2 h
  linarith

/-- The cut-off is `0` at a distance at least `2 η` from the end. -/
theorem endCutoff_of_ge {η : ℝ} (hη : 0 < η) {b : Bool} {t : ℝ}
    (h : 2 * η ≤ endSign b * (t - endParam b)) : endCutoff η b t = 0 := by
  unfold endCutoff
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ endSign b * (t - endParam b) / η := (le_div_iff₀ hη).2 h
  linarith

end Skein
