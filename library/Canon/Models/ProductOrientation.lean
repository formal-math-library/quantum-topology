import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Real.Basic

noncomputable section

namespace ProductOrientation

open Module

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {a b : ℕ}

/-- The product basis `(e, f)` of `V × W`, indexed by `Fin (a + b)`. -/
def prodB (e : Basis (Fin a) ℝ V) (f : Basis (Fin b) ℝ W) : Basis (Fin (a + b)) ℝ (V × W) :=
  (e.prod f).reindex finSumFinEquiv

/-- The product basis `(e', f')` is the image of `(e, f)` under the block-diagonal change of
basis. -/
theorem prodB_eq_map (e e' : Basis (Fin a) ℝ V) (f f' : Basis (Fin b) ℝ W) :
    prodB e' f' = (prodB e f).map
      ((e.equiv e' (Equiv.refl _)).prodCongr (f.equiv f' (Equiv.refl _))) := by
  refine Basis.eq_of_apply_eq fun i => ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  rw [Basis.map_apply, prodB, prodB, Basis.reindex_apply, Basis.reindex_apply,
    Equiv.symm_apply_apply]
  rcases s with j | j <;> ext <;>
    simp [Basis.equiv_apply]

/-- A basis mapped by an automorphism keeps its orientation iff the determinant is positive. -/
theorem orientation_map_eq_iff {U : Type*} [AddCommGroup U] [Module ℝ U] {k : ℕ}
    (c : Basis (Fin k) ℝ U) (χ : U ≃ₗ[ℝ] U) :
    (c.map χ).orientation = c.orientation ↔ 0 < LinearMap.det (χ : U →ₗ[ℝ] U) := by
  have := Module.Finite.of_basis c
  rw [Basis.orientation_map, Orientation.map_eq_iff_det_pos _ _
    (by rw [Fintype.card_fin, Module.finrank_eq_card_basis c, Fintype.card_fin])]

/-- Product bases have the same orientation iff the factors agree in orientation or disagree in
both. -/
theorem orientation_prodB_eq_iff (e e' : Basis (Fin a) ℝ V) (f f' : Basis (Fin b) ℝ W) :
    (prodB e' f').orientation = (prodB e f).orientation ↔
      (e'.orientation = e.orientation ↔ f'.orientation = f.orientation) := by
  have := Module.Finite.of_basis e
  have := Module.Finite.of_basis f
  set φ := e.equiv e' (Equiv.refl _)
  set ψ := f.equiv f' (Equiv.refl _)
  have he : e' = e.map φ := Basis.eq_of_apply_eq fun i => by simp [φ]
  have hf : f' = f.map ψ := Basis.eq_of_apply_eq fun i => by simp [ψ]
  have hdet : LinearMap.det (φ.prodCongr ψ).toLinearMap =
      LinearMap.det (φ : V →ₗ[ℝ] V) * LinearMap.det (ψ : W →ₗ[ℝ] W) := by
    rw [← LinearMap.det_prodMap]
    rfl
  have ke : e'.orientation = e.orientation ↔ 0 < LinearMap.det (φ : V →ₗ[ℝ] V) := by
    rw [he]; exact orientation_map_eq_iff e φ
  have kf : f'.orientation = f.orientation ↔ 0 < LinearMap.det (ψ : W →ₗ[ℝ] W) := by
    rw [hf]; exact orientation_map_eq_iff f ψ
  rw [prodB_eq_map e e' f f', orientation_map_eq_iff, ke, kf]
  change 0 < LinearMap.det (φ.prodCongr ψ).toLinearMap ↔ _
  rw [hdet]
  have h1 := (LinearEquiv.isUnit_det' φ).ne_zero
  have h2 := (LinearEquiv.isUnit_det' ψ).ne_zero
  rcases lt_or_gt_of_ne h1 with x1 | x1 <;> rcases lt_or_gt_of_ne h2 with x2 | x2
  · exact iff_of_true (mul_pos_of_neg_of_neg x1 x2) (iff_of_false (not_lt.2 x1.le)
      (not_lt.2 x2.le))
  · exact iff_of_false (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg x1.le x2.le))
      (fun h => absurd (h.2 x2) (not_lt.2 x1.le))
  · exact iff_of_false (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos x1.le x2.le))
      (fun h => absurd (h.1 x1) (not_lt.2 x2.le))
  · exact iff_of_true (mul_pos x1 x2) (iff_of_true x1 x2)

/-- The coordinate `castAdd j` of a product basis is `(e j, 0)`. -/
theorem prodB_castAdd (e : Basis (Fin a) ℝ V) (f : Basis (Fin b) ℝ W) (j : Fin a) :
    prodB e f (Fin.castAdd b j) = (e j, 0) := by
  rw [prodB, Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd]
  ext <;> simp

/-- The coordinate `natAdd a j` of a product basis is `(0, f j)`. -/
theorem prodB_natAdd (e : Basis (Fin a) ℝ V) (f : Basis (Fin b) ℝ W) (j : Fin b) :
    prodB e f (Fin.natAdd a j) = (0, f j) := by
  rw [prodB, Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd]
  ext <;> simp

/-- Among orientations of a space of dimension `k`, `x = y` iff `x` and `y` agree with `z`
together. -/
theorem eq_iff_eq_iff_eq {U : Type*} [AddCommGroup U] [Module ℝ U] {k : ℕ}
    (c : Basis (Fin k) ℝ U) (x y z : Orientation ℝ U (Fin k)) : x = y ↔ (x = z ↔ y = z) := by
  have := Module.Finite.of_basis c
  have hk : Fintype.card (Fin k) = Module.finrank ℝ U := by
    rw [Fintype.card_fin, Module.finrank_eq_card_basis c, Fintype.card_fin]
  have h1 := Module.Ray.ne_neg_self z
  rcases Orientation.eq_or_eq_neg x z hk with hx | hx <;>
    rcases Orientation.eq_or_eq_neg y z hk with hy | hy <;> rw [hx, hy] <;>
    simp [h1, h1.symm]

/-- Among orientations of a space of dimension `k`, `x = -y` iff `x ≠ y`. -/
theorem eq_neg_iff_ne {U : Type*} [AddCommGroup U] [Module ℝ U] {k : ℕ}
    (c : Basis (Fin k) ℝ U) (x y : Orientation ℝ U (Fin k)) : x = -y ↔ x ≠ y := by
  have := Module.Finite.of_basis c
  have hk : Fintype.card (Fin k) = Module.finrank ℝ U := by
    rw [Fintype.card_fin, Module.finrank_eq_card_basis c, Fintype.card_fin]
  have h1 := Module.Ray.ne_neg_self y
  rcases Orientation.eq_or_eq_neg x y hk with hx | hx <;> rw [hx] <;> simp [h1, h1.symm]

end ProductOrientation
