import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Units
import Canon.Lemmas.Manifold.CylinderMaps.Affine

/-!
# Affine maps of a cylinder preserve its orientation

The cylinder `Y × [0, 1]` over a closed oriented manifold `Y` carries the product orientation
`BordismConstruction.cylOr_orient Y`. An increasing affine map `(y, t) ↦ (y, a + c t)` of the
cylinder preserves it.
-/

open Set Topology Manifold ClosedOrientedManifold IntervalOverPoint
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.Cylinder

universe u

attribute [local instance] BordismConstruction.cyl_fact

/-- A linear isomorphism between the tangent spaces of the cylinder at two points of a line
`{y} × [0, 1]` that is the identity along `Y` and a multiplication by `k` along the interval
carries the product orientation to the product orientation, when `k` is positive once the signs
of the preferred charts of the interval at the two points are taken out. -/
private theorem map_cylOr_or {n : ℕ} (Y : ClosedOrientedManifold.{u} n) (y : Y)
    (s s' : Icc (0 : ℝ) 1) {k : ℝ} (hk : 0 < k * chartSign s * chartSign s')
    (L : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) ((y, s) : Y × Icc (0 : ℝ) 1) ≃ₗ[ℝ]
      TangentSpace ((𝓡 n).prod (𝓡∂ 1)) ((y, s') : Y × Icc (0 : ℝ) 1))
    (hL : ∀ v : TangentSpace (𝓡 n) y × TangentSpace (𝓡∂ 1) s,
      L v = ((v.1, k • v.2) : TangentSpace (𝓡 n) y × TangentSpace (𝓡∂ 1) s')) :
    Orientation.map (Fin (n + 1)) L (BordismConstruction.cylOr_or Y (y, s)) =
      BordismConstruction.cylOr_or Y (y, s') := by
  set e := BordismConstruction.cylOr_bstd y with he
  have key : Orientation.map (Fin (n + 1)) L (BordismConstruction.cylOr_P s e).orientation =
      (BordismConstruction.cylOr_P s' e).orientation := by
    rw [← Module.Basis.orientation_map, eq_comm, Module.Basis.orientation_eq_iff_det_pos]
    have hc' : ∀ i : Fin n, ((BordismConstruction.cylOr_P s e).map L) i.castSucc =
        BordismConstruction.cylOr_P s' e i.castSucc := fun i => by
      rw [Module.Basis.map_apply, BordismConstruction.cylOr_P_castSucc,
        BordismConstruction.cylOr_P_castSucc, hL]
      exact Prod.ext rfl (smul_zero (A := EuclideanSpace ℝ (Fin 1)) k)
    have hd := BordismConstruction.cylOr_det_P s' e ((BordismConstruction.cylOr_P s e).map L) hc'
    rw [Module.Basis.map_apply, BordismConstruction.cylOr_P_last, hL] at hd
    have h1 : BordismConstruction.cylOr_last ((y, s') : Y × Icc (0 : ℝ) 1)
        (((0 : TangentSpace (𝓡 n) y), k • (1 : TangentSpace (𝓡∂ 1) s)) :
          TangentSpace (𝓡 n) y × TangentSpace (𝓡∂ 1) s') = k * chartSign s := by
      rw [← one_tangent_coord s]
      rfl
    have h3 : (BordismConstruction.cylOr_P s' e).det ((BordismConstruction.cylOr_P s e).map L) *
        chartSign s' = k * chartSign s := by
      rw [← one_tangent_coord s', ← h1]
      exact hd
    have h5 := congrArg (fun r => r * chartSign s') h3
    simp only [mul_assoc, chartSign_mul_self, mul_one] at h5
    rw [h5, ← mul_assoc]
    exact hk
  unfold BordismConstruction.cylOr_or
  split_ifs with hy
  · exact key
  · rw [Orientation.map_neg, key]

/-- An increasing affine map of the cylinder over a closed oriented manifold preserves the
product orientation. -/
theorem isPreservedBy_affine {n : ℕ} (Y : ClosedOrientedManifold.{u} n) {a c : ℝ} (hc : 0 < c)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) :
    (BordismConstruction.cylOr_orient Y).IsPreservedBy (BordismConstruction.cylOr_orient Y)
      (affine (M := Y) a c) := by
  rintro ⟨y, s⟩
  change BordismConstruction.cyl_PresAt _ _ _ (y, s)
  set s' : Icc (0 : ℝ) 1 := (affine (M := Y) a c (y, s)).2 with hs'
  set k : ℝ := c * (chartSign s * chartSign s') with hk
  have hk0 : k ≠ 0 :=
    mul_ne_zero hc.ne' (mul_ne_zero (chartSign_ne_zero s) (chartSign_ne_zero s'))
  have hkpos : 0 < k * chartSign s * chartSign s' := by
    have h1 : k * chartSign s * chartSign s' =
        c * ((chartSign s * chartSign s) * (chartSign s' * chartSign s')) := by
      rw [hk]; ring
    rw [h1, chartSign_mul_self, chartSign_mul_self, mul_one, mul_one]
    exact hc
  let L : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) ((y, s) : Y × Icc (0 : ℝ) 1) ≃ₗ[ℝ]
      TangentSpace ((𝓡 n).prod (𝓡∂ 1)) ((y, s') : Y × Icc (0 : ℝ) 1) :=
    (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).prodCongr
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) k hk0)
  have hL : ∀ v, L v = mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) (affine (M := Y) a c)
      (y, s) v := fun v => (mfderiv_affine h (y, s) v).symm
  rw [BordismConstruction.cyl_presAt_iff _ _ _ _ L hL]
  exact map_cylOr_or Y y s s' hkpos L fun _ => rfl

end Manifold.Cylinder
