/-
Dilating the coordinates of a pointed curve along a path.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ConnectionOperator
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.DilationPath
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal

/-!
# Paths that dilate coordinates

Along the path which multiplies the coordinate at each point by `exp (a t)` covariant constancy
forces the value on a tensor of eigenvectors of `L 0`, with eigenvalues `δ`, to be multiplied by
`exp (-(∑ a δ) t)`, whatever the projective connection.

## Main results

* `FarTopology.ConformalBlocks.IsHorizontal.apply_dilation`: the law of a horizontal family.
-/

open BordismB CFT HahnSeries Set Filter
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {m : ℕ}

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ}

/-- The operator of the field `z s d/ds` is `-z L 0`. -/
theorem fieldOperator_single_one (w : Weight N K) (z : ℂ) :
    fieldOperator hN w (single 1 z) = -(z • sugawaraOperator hN w 0) := by
  have h : single (-1 : ℤ) (1 : ℂ) * single 1 z = z • single 0 (1 : ℂ) := by
    rw [single_mul_single]
    ext k
    by_cases hk : k = 0 <;> simp [coeff_single_of_ne, hk]
  rw [fieldOperator, h, map_smul, LaurentSeries.seriesOperator_single]

variable {hN} {l : S.points → Weight N K}

/-- The connection operator of the series `a s` on a tensor of eigenvectors of `L 0`. -/
theorem connectionOperator_single_one_tprod (a : PointIndex S m → ℂ)
    (σ : PointIndex S m → LaurentSeries ℂ) (hσ : ∀ i, ∀ k < 0, (σ i).coeff k = 0)
    {u : ∀ i, slModule hN (pointWeight hN l i)} {δ : PointIndex S m → ℂ}
    (hu : ∀ i, sugawaraOperator hN (pointWeight hN l i) 0 (u i) = δ i • u i) :
    connectionOperator hN l (fun i => single 1 (a i)) σ (PiTensorProduct.tprod ℂ u) =
      (-∑ i, a i * δ i) • PiTensorProduct.tprod ℂ u := by
  let := Classical.decEq (PointIndex S m)
  have hres : ∀ i, (σ i * single 1 (a i)).coeff (-1) = 0 := fun i => by
    rw [show (-1 : ℤ) = -2 + 1 by norm_num, coeff_mul_single_add, hσ i _ (by norm_num), zero_mul]
  rw [connectionOperator, LinearMap.add_apply, motionOperator, LinearMap.sum_apply,
    ← Finset.sum_neg_distrib, Finset.sum_smul]
  simp only [hres, Finset.sum_const_zero, mul_zero, zero_smul, LinearMap.zero_apply, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiTensorProduct.map_tprod]
  have e : (fun j => (Function.update (fun _ => LinearMap.id) i (fieldOperator hN
      (pointWeight hN l i) (single 1 (a i))) :
        ∀ j, Module.End ℂ (slModule hN (pointWeight hN l j))) j (u j)) =
      Function.update u i ((-(a i * δ i)) • u i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [fieldOperator_single_one, hu, smul_smul]
    · simp [hj]
  refine (congrArg (PiTensorProduct.tprod ℂ) e).trans ?_
  rw [MultilinearMap.map_update_smul, Function.update_eq_self]

/-- **A horizontal family along a path with the series `a s`** multiplies the value on a tensor
of eigenvectors of `L 0` by the exponential of minus the sum of the products of rates and
eigenvalues. -/
theorem IsHorizontal.apply_single_one {c : ℝ → PointedCurve S m} (a : PointIndex S m → ℂ)
    (hV : ∀ t, ∃ V, PointedCurve.IsMotion c t V fun i => single 1 (a i))
    {Φ : ℝ → Module.Dual ℂ (StateSpace hN l m)} (hc : PointedCurve.IsSmoothPath c)
    (h : IsHorizontal hN c l Φ) (hσ : ∀ t, ∃ σ, IsNormalisedConnectionAt (c t) σ)
    {u : ∀ i, slModule hN (pointWeight hN l i)} {δ : PointIndex S m → ℂ}
    (hu : ∀ i, sugawaraOperator hN (pointWeight hN l i) 0 (u i) = δ i • u i) (t : ℝ) :
    Φ t (PiTensorProduct.tprod ℂ u) =
      Complex.exp (-(∑ i, a i * δ i) * t) * Φ 0 (PiTensorProduct.tprod ℂ u) := by
  set k : ℂ := -∑ i, a i * δ i
  set T := PiTensorProduct.tprod ℂ u
  have hd : ∀ τ, HasDerivAt (fun r : ℝ => Complex.exp (-k * r) * Φ r T) 0 τ := fun τ => by
    obtain ⟨σ, hσ⟩ := hσ τ
    obtain ⟨V, hV⟩ := hV τ
    have hneg : ∀ i, ∀ n < 0, (σ i).coeff n = 0 := fun i => by
      obtain ⟨-, η, e, -, h₂, -⟩ := hσ i
      exact h₂
    have h' := (isHorizontal_iff hc S.isIntegralLagrangian).1 h τ V _ σ hV hσ T
    rw [connectionOperator_single_one_tprod a σ hneg hu, map_smul, smul_eq_mul] at h'
    have he : HasDerivAt (fun r : ℝ => Complex.exp (-k * r)) (Complex.exp (-k * τ) * -k) τ := by
      have h1 : HasDerivAt (fun r : ℝ => -k * (r : ℂ)) (-k) τ := by
        simpa using (((hasDerivAt_id τ).ofReal_comp).const_mul (-k))
      exact h1.cexp
    exact (he.mul h').congr_deriv (by ring)
  have he := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ =>
      (hd τ).deriv) t 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at he
  rw [← he, ← mul_assoc, ← Complex.exp_add]
  simp

/-- **A horizontal family along a dilation** multiplies the value on a tensor of eigenvectors of
`L 0` by the exponential of minus the sum of the products of rates and eigenvalues. -/
theorem IsHorizontal.apply_dilation (c : PointedCurve S m) (a : PointIndex S m → ℝ)
    {Φ : ℝ → Module.Dual ℂ (StateSpace hN l m)} (h : IsHorizontal hN (c.dilation a) l Φ)
    (hσ : ∀ t, ∃ σ, IsNormalisedConnectionAt (c.dilation a t) σ)
    {u : ∀ i, slModule hN (pointWeight hN l i)} {δ : PointIndex S m → ℂ}
    (hu : ∀ i, sugawaraOperator hN (pointWeight hN l i) 0 (u i) = δ i • u i) (t : ℝ) :
    Φ t (PiTensorProduct.tprod ℂ u) =
      Complex.exp (-(∑ i, (a i : ℂ) * δ i) * t) * Φ 0 (PiTensorProduct.tprod ℂ u) :=
  h.apply_single_one (fun i => (a i : ℂ)) (fun t => ⟨_, c.isMotion_dilation a t⟩)
    (c.isSmoothPath_dilation a) hσ hu t

/-- A covariantly constant section at dilated curves. -/
theorem apply_dilation_of_mem_flatSections {Φ : FormFamily hN l} (hΦ : Φ ∈ flatSections hN l)
    (c : PointedCurve S m) (a : PointIndex S m → ℝ)
    (hσ : ∀ t, ∃ σ, IsNormalisedConnectionAt (c.dilation a t) σ)
    {u : ∀ i, slModule hN (pointWeight hN l i)} {δ : PointIndex S m → ℂ}
    (hu : ∀ i, sugawaraOperator hN (pointWeight hN l i) 0 (u i) = δ i • u i) (t : ℝ) :
    Φ m (c.dilation a t) (PiTensorProduct.tprod ℂ u) =
      Complex.exp (-(∑ i, (a i : ℂ) * δ i) * t) *
        Φ m (c.dilation a 0) (PiTensorProduct.tprod ℂ u) :=
  (hΦ.2.2 m _ (c.isSmoothPath_dilation a)).apply_dilation c a hσ hu t

end FarTopology.ConformalBlocks

end
