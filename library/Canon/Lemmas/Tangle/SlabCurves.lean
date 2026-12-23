/-
Curves for examples of tangles in the slab `ℝ² × [0, 1]`.  Nothing here depends on the definition
of a tangle.
-/
import Canon.Lemmas.Tangle.HopfLinking

/-!
# Curves in the slab

* `SlabCurve.graph u v`: the arc `t ↦ (u t, v t, t)`.
* `SlabCurve.hopf`, `SlabCurve.split`: the pairs of circles of `Canon.Lemmas.Tangle.HopfCurves`
  shrunk by the factor `1/2`, so that their heights lie in `(0, 1)` and their first coordinates
  below `3/2`.
-/

open Set
open scoped ContDiff

namespace SlabCurve

open TangleB GaussLinking

/-- The arc `t ↦ (u t, v t, t)`. -/
def graph (u v : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ := (u t, v t, t)

theorem contDiff_graph {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (graph u v) := hu.prodMk (hv.prodMk contDiff_id)

theorem deriv_graph_ne_zero {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (t : ℝ) :
    deriv (graph u v) t ≠ 0 := by
  have h : HasDerivAt (graph u v) (deriv u t, deriv v t, (1 : ℝ)) t :=
    ((hu.differentiable (by simp)) t).hasDerivAt.prodMk
      (((hv.differentiable (by simp)) t).hasDerivAt.prodMk (hasDerivAt_id t))
  rw [h.deriv]
  intro e
  exact one_ne_zero (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e)

theorem graph_injective (u v : ℝ → ℝ) : Function.Injective (graph u v) := fun _ _ e =>
  congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e

/-- A periodic pair of circles shrunk by the factor `1/2`. -/
noncomputable def half (γ : Fin 2 → ℝ → ℝ × ℝ × ℝ) (j : Fin 2) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 : ℝ) • γ j t

/-- The shrunk Hopf link. -/
noncomputable def hopf : Fin 2 → ℝ → ℝ × ℝ × ℝ := half hopfCircle

/-- The shrunk circles lying side by side. -/
noncomputable def split : Fin 2 → ℝ → ℝ × ℝ × ℝ := half splitCircle

theorem contDiff_half {γ : Fin 2 → ℝ → ℝ × ℝ × ℝ} (h : ∀ j, ContDiff ℝ ∞ (γ j)) (j : Fin 2) :
    ContDiff ℝ ∞ (half γ j) := (h j).const_smul (1 / 2 : ℝ)

theorem half_periodic {γ : Fin 2 → ℝ → ℝ × ℝ × ℝ} (h : ∀ j, Function.Periodic (γ j) 1)
    (j : Fin 2) : Function.Periodic (half γ j) 1 := fun t => by simp only [half, h j t]

theorem deriv_half_ne_zero {γ : Fin 2 → ℝ → ℝ × ℝ × ℝ} (h : ∀ j, ContDiff ℝ ∞ (γ j))
    (hd : ∀ j t, deriv (γ j) t ≠ 0) (j : Fin 2) (t : ℝ) : deriv (half γ j) t ≠ 0 := by
  have e : HasDerivAt (half γ j) ((1 / 2 : ℝ) • deriv (γ j) t) t :=
    ((h j).differentiable (by simp) t).hasDerivAt.const_smul (1 / 2 : ℝ)
  rw [e.deriv]
  exact smul_ne_zero (by norm_num) (hd j t)

theorem half_injective {γ : Fin 2 → ℝ → ℝ × ℝ × ℝ}
    (h : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, γ j t = γ j' t' → j = j' ∧ t = t') :
    ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      half γ j t = half γ j' t' → j = j' ∧ t = t' := fun j j' t ht t' ht' e =>
  h j j' t ht t' ht' (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) e)

theorem half_height_mem {γ : Fin 2 → ℝ → ℝ × ℝ × ℝ}
    (h : ∀ j t, 0 < (γ j t).2.2 ∧ (γ j t).2.2 < 2) (j : Fin 2) (t : ℝ) :
    (half γ j t).2.2 ∈ Ioo (0 : ℝ) 1 := by
  show 1 / 2 * (γ j t).2.2 ∈ Ioo (0 : ℝ) 1
  constructor <;> linarith [(h j t).1, (h j t).2]

theorem half_ne_graph {γ : Fin 2 → ℝ → ℝ × ℝ × ℝ} (h : ∀ j t, (γ j t).1 < 3) (j : Fin 2)
    (s t : ℝ) : graph (fun _ => 3) (fun _ => 0) s ≠ half γ j t := fun e => by
  have e1 : (3 : ℝ) = 1 / 2 * (γ j t).1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) e
  linarith [h j t]

theorem gaussLinking_hopf_neg : gaussLinking 1 (hopf 0) (hopf 1) < 0 := by
  show gaussLinking 1 (fun t => (1 / 2 : ℝ) • hopfCircle 0 t)
    (fun t => (1 / 2 : ℝ) • hopfCircle 1 t) < 0
  rw [gaussLinking_const_smul (by norm_num : (0 : ℝ) < 1 / 2)]
  exact gaussLinking_hopfCircle_neg

theorem gaussLinking_split (j k : Fin 2) : gaussLinking 1 (split j) (split k) = 0 := by
  show gaussLinking 1 (fun t => (1 / 2 : ℝ) • splitCircle j t)
    (fun t => (1 / 2 : ℝ) • splitCircle k t) = 0
  rw [gaussLinking_const_smul (by norm_num : (0 : ℝ) < 1 / 2)]
  exact gaussLinking_splitCircle j k

end SlabCurve
