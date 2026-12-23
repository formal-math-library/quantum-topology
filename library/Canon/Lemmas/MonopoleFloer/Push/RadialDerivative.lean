/-
Derivatives of the gradient of a function of the norm of the spinor.
-/
import Canon.Lemmas.MonopoleFloer.FieldDerivative
import Canon.Lemmas.MonopoleFloer.Push.Basic
import Canon.Lemmas.MonopoleFloer.Push.SpinorCurve

/-!
# Derivatives of radial terms

The gradient of a function of the norm of the spinor multiplies the spinor by a function of its
norm.  So the derivatives of all orders are products of spinors with derivatives of this function.

## Main results

* `MonopoleFloer.isSmoothMap_radialTerm`: smooth families go to smooth families.
* `MonopoleFloer.fieldDerivative_radialTerm`: the derivatives.
-/

open scoped Manifold ContDiff Quaternion
open MeasureTheory Set Manifold FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {κ : ℝ → ℝ}

/-- The term is a multiple of the spinor. -/
theorem radialTerm_eq (z : smoothPaths Y) (t : ℝ) :
    radialTerm e κ (z.1 t) = (0, κ (‖spinorAt he t z‖ ^ 2) • (z.1 t).2) := by
  rw [norm_spinorAt_sq, radialTerm]

include he in
/-- The term is a smooth map of fields. -/
theorem isSmoothMap_radialTerm (hκ : ContDiff ℝ ∞ κ) : IsSmoothMap (radialTerm e κ) := by
  intro n z hz
  let w (p : Fin n → ℝ) : smoothPaths Y :=
    ⟨fun _ => z p, isSmoothFamily_const (isSmoothField_slice hz p)⟩
  have h1 : ContDiff ℝ ∞ fun p => κ (‖spinorAt he 0 (w p)‖ ^ 2) :=
    hκ.comp ((contDiff_spinorAt_family he (isSmoothFamily_comp hz contDiff_fst)
      contDiff_const).norm_sq ℝ)
  have h2 (p : Fin n → ℝ) : radialTerm e κ (z p) = _ := radialTerm_eq he (w p) 0
  simp only [h2]
  exact ⟨contMDiff_const, (h1.contMDiff.comp contMDiff_fst).smul hz.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of a function along a line. -/
theorem hasDerivAt_iteratedFDeriv_line {G : E → ℝ} (hG : ContDiff ℝ ∞ G) {m : ℕ} (v w : E)
    (a : Fin m → E) : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ m G (v + s • w) a)
      (iteratedFDeriv ℝ (m + 1) G v (Fin.cons w a)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have h2 := (hG.differentiable_iteratedFDeriv (m := m) (by exact_mod_cast WithTop.coe_lt_top _)
    v).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  refine ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℝ
    a).hasFDerivAt.comp_hasDerivAt 0 h2).congr_deriv ?_
  rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  rfl

/-- **The derivatives of the term.** -/
theorem fieldDerivative_radialTerm (hκ : ContDiff ℝ ∞ κ) {m : ℕ} (h : Fin (m + 1) → smoothPaths Y)
    (z : smoothPaths Y) (t : ℝ) :
    fieldDerivative (radialTerm e κ) (fun i => (h i).1 t) (z.1 t) =
      (0, ∑ i, (iteratedFDeriv ℝ m (fun v => κ (‖v‖ ^ 2)) (spinorAt he t z) fun l =>
          spinorAt he t (h (i.succAbove l))) • ((h i).1 t).2 +
        (iteratedFDeriv ℝ (m + 1) (fun v => κ (‖v‖ ^ 2)) (spinorAt he t z) fun i =>
          spinorAt he t (h i)) • (z.1 t).2) := by
  set G : FrameFields he ℍ[ℝ] → ℝ := fun v => κ (‖v‖ ^ 2)
  have hG : ContDiff ℝ ∞ G := hκ.comp (contDiff_norm_sq ℝ)
  have hv (z w : smoothPaths Y) (s : ℝ) :
      spinorAt he t (z + s • w) = spinorAt he t z + s • spinorAt he t w := by
    rw [map_add, map_smul]
  have hz (z w : smoothPaths Y) (y : Y) :
      HasDerivAt (fun s : ℝ => ((z + s • w).1 t).2 y) ((w.1 t).2 y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((w.1 t).2 y)).const_add ((z.1 t).2 y)
  induction m generalizing z with
  | zero =>
    rw [fieldDerivative_succ]
    have h0 (s : ℝ) : radialTerm e κ (z.1 t + s • (h 0).1 t) = _ := radialTerm_eq he (z + s • h 0) t
    simp only [fieldDerivative_zero, h0, hv]
    refine Prod.ext (funext fun y => by simp) (funext fun y => ?_)
    have h1 := ((hasDerivAt_iteratedFDeriv_line hG (spinorAt he t z) (spinorAt he t (h 0))
      (Fin.elim0 : Fin 0 → FrameFields he ℍ[ℝ])).smul (hz z (h 0) y)).deriv
    simp only [iteratedFDeriv_zero_apply] at h1
    exact h1.trans (by simp)
  | succ m ih =>
    have h1 (s : ℝ) : fieldDerivative (radialTerm e κ) (Fin.tail fun i => (h i).1 t)
      (z.1 t + s • (h 0).1 t) = _ := ih (Fin.tail h) (z + s • h 0)
    rw [fieldDerivative_succ]
    simp only [h1, hv]
    refine Prod.ext (funext fun y => by simp) (funext fun y => ?_)
    have h2 := (HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin (m + 1)) _ =>
      (hasDerivAt_iteratedFDeriv_line hG (spinorAt he t z) (spinorAt he t (h 0)) fun l =>
        spinorAt he t (Fin.tail h (i.succAbove l))).smul_const (((Fin.tail h i).1 t).2 y)).add
      ((hasDerivAt_iteratedFDeriv_line hG (spinorAt he t z) (spinorAt he t (h 0)) fun l =>
        spinorAt he t (Fin.tail h l)).smul (hz z (h 0) y))
    refine Eq.trans (congrArg (deriv · 0) (funext fun s => ?_)) (h2.deriv.trans ?_)
    · simp [Finset.sum_apply]
    · have h3 (i : Fin (m + 1)) : (Fin.cons (spinorAt he t (h 0)) fun l =>
          spinorAt he t (Fin.tail h (i.succAbove l)) : Fin (m + 1) → FrameFields he ℍ[ℝ]) =
            fun l => spinorAt he t (h (i.succ.succAbove l)) :=
        funext fun l => by cases l using Fin.cases <;> simp [Fin.tail]
      have h4 : (Fin.cons (spinorAt he t (h 0)) fun l => spinorAt he t (Fin.tail h l) :
          Fin (m + 2) → FrameFields he ℍ[ℝ]) = fun l => spinorAt he t (h l) :=
        funext fun l => by cases l using Fin.cases <;> simp [Fin.tail]
      simp only [h3, h4, zero_smul, add_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      rw [Fin.sum_univ_succ (n := m + 1), ← add_assoc, add_comm (∑ _, _)]
      simp only [Fin.succAbove_zero]
      rfl

end MonopoleFloer
