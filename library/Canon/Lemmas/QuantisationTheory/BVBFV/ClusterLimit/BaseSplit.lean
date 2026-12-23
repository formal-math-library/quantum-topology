/-
Products next to a frame of the relative positions, after a shear of the positions by the base.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Contraction
import Canon.Lemmas.Manifold.AngularForm.Algebra

/-!
# Shears of the positions by the base

A product of top degree does not see a shear of the relative positions by the base.  So next to
a frame of the positions motions may be shifted by positions.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.wedgeValue_append_shift`

This file contains lemmas and auxiliary definitions only.
-/

open Module Function BVBFV Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {W Y P : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {p d q : ℕ}

/-- The shear of the positions by the base. -/
def shear (Γ : W →L[ℝ] Y) : W × Y →L[ℝ] W × Y :=
  (ContinuousLinearMap.fst ℝ W Y).prod
    (ContinuousLinearMap.snd ℝ W Y + Γ.comp (ContinuousLinearMap.fst ℝ W Y))

/-- A product of top degree does not see a shear. -/
theorem wedgeValue_shear (bW : Basis (Fin p) ℝ W) (b : Basis (Fin d) ℝ Y) (Γ : W →L[ℝ] Y)
    (l : List (HomForm (W × Y))) :
    wedgeValue l (shear Γ ∘ Fin.append (fun i => ((bW i, 0) : W × Y)) fun j => (0, b j)) =
      wedgeValue l (Fin.append (fun i => ((bW i, 0) : W × Y)) fun j => (0, b j)) := by
  let e : Basis (Fin (p + d)) ℝ (W × Y) := (bW.prod b).reindex finSumFinEquiv
  have he : ⇑e = Fin.append (fun i => ((bW i, 0) : W × Y)) fun j => (0, b j) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [e, Basis.prod_apply]
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue l (p + d)
  have hdet : LinearMap.det (shear Γ).toLinearMap = 1 := by
    have h := AngularForm.det_prodBlock (X := W) (Y := Y) 0 Γ.toLinearMap LinearMap.id
    rw [show (shear Γ).toLinearMap = ((LinearMap.fst ℝ W Y + 0 ∘ₗ LinearMap.snd ℝ W Y).prod
        (Γ.toLinearMap ∘ₗ LinearMap.fst ℝ W Y + LinearMap.id ∘ₗ LinearMap.snd ℝ W Y)) from
      LinearMap.ext fun z => by simp [shear, add_comm], h]
    simp
  rw [← he, ← hΩ, ← hΩ, Ω.eq_smul_basis_det e]
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  rw [show ⇑(shear Γ) ∘ ⇑e = (shear Γ).toLinearMap ∘ e from rfl, Basis.det_comp, hdet, one_mul]

/-- Next to a frame of the positions, motions may be shifted by positions. -/
theorem wedgeValue_append_shift (b : Basis (Fin d) ℝ Y) (l : List (HomForm (P × Y)))
    (c : Fin q → P) (y : Fin q → Y) :
    wedgeValue l (Fin.append (fun i => ((c i, y i) : P × Y)) fun j => (0, b j)) =
      wedgeValue l (Fin.append (fun i => ((c i, 0) : P × Y)) fun j => (0, b j)) := by
  set bq := Pi.basisFun ℝ (Fin q)
  set Lc : (Fin q → ℝ) →L[ℝ] P := LinearMap.toContinuousLinearMap (bq.constr ℝ c)
  set Ly : (Fin q → ℝ) →L[ℝ] Y := LinearMap.toContinuousLinearMap (bq.constr ℝ y)
  set Φ := Lc.prodMap (ContinuousLinearMap.id ℝ Y)
  have h := wedgeValue_shear bq b Ly (l.map (·.comp Φ))
  rw [wedgeValue_map_comp, wedgeValue_map_comp] at h
  convert h using 2
  · funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [Φ, Lc, Ly, shear]
  · funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [Φ, Lc]

end QuantisationTheory.BVBFV.ClusterLimit

end
