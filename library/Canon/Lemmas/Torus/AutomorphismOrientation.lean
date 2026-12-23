/-
Linear automorphisms of the torus preserve orientation.
-/
import Canon.Lemmas.Torus.Automorphism
import Canon.Lemmas.Torus.Covering
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Mathlib.LinearAlgebra.Determinant

/-!
# Linear automorphisms of the torus preserve orientation

The endomorphism `Torus.linMap a b c d` of the torus `Circle × Circle` attached to an integer
matrix is covered, along `SmoothCover.torus : ℝ × ℝ → Circle × Circle`, by the linear map
`Torus.linLift a b c d` of the plane with the same matrix.  When the determinant `a * d - b * c`
is `1` this linear map has positive determinant, so it preserves every constant orientation of
the plane; since the covering is a local diffeomorphism of a connected space, it follows that
`Torus.linMap a b c d` preserves every orientation of the torus.

## Main results

* `Torus.linLift`: the linear map of the plane with a given integer matrix;
  `Torus.linMap_torus`: it covers `Torus.linMap`.
* `Torus.linLift_preservesAt`: for determinant `1` it preserves every constant orientation.
* `Torus.linMap_preserves`: for determinant `1`, `Torus.linMap a b c d` preserves every
  orientation of the torus.
-/

open scoped Manifold ContDiff
open Module

namespace Torus

/-- The linear map of the plane with integer matrix rows `(a, b)` and `(c, d)`:
`(y₁, y₂) ↦ (a y₁ + b y₂, c y₁ + d y₂)`. -/
noncomputable def linLift (a b c d : ℤ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((a : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (b : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((c : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The formula for `Torus.linLift`. -/
theorem linLift_apply (a b c d : ℤ) (y : ℝ × ℝ) :
    linLift a b c d y = (a * y.1 + b * y.2, c * y.1 + d * y.2) := by
  simp [linLift]

/-- The linear map `Torus.linLift a b c d` of the plane covers the endomorphism
`Torus.linMap a b c d` of the torus. -/
theorem linMap_torus (a b c d : ℤ) (y : ℝ × ℝ) :
    linMap a b c d (SmoothCover.torus y) = SmoothCover.torus (linLift a b c d y) := by
  simp only [linMap, SmoothCover.torus_apply, linLift_apply, Circle.exp_add,
    Circle.exp_intCast_mul]

/-- The determinant of `Torus.linLift a b c d` is `a * d - b * c`. -/
theorem det_linLift (a b c d : ℤ) :
    LinearMap.det (linLift a b c d : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = (a * d - b * c : ℝ) := by
  have hb : (Basis.finTwoProd ℝ).det
      (fun i => (linLift a b c d : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (Basis.finTwoProd ℝ i)) =
        (a * d - b * c : ℝ) := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, linLift_apply]
  rw [← hb, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Basis.det_apply]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply]

/-- The linear automorphism of the plane underlying `Torus.linLift a b c d` for a matrix of
determinant `1`. -/
noncomputable def linLiftEquiv {a b c d : ℤ} (h : a * d - b * c = 1) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  LinearEquiv.ofIsUnitDet (f := (linLift a b c d : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) (v := Basis.finTwoProd ℝ)
    (v' := Basis.finTwoProd ℝ) (by
      rw [LinearMap.det_toMatrix, det_linLift]
      have : (a * d - b * c : ℝ) = 1 := by exact_mod_cast h
      rw [this]
      exact isUnit_one)

/-- `Torus.linLiftEquiv` has the same values as `Torus.linLift`. -/
theorem linLiftEquiv_apply {a b c d : ℤ} (h : a * d - b * c = 1) (v : ℝ × ℝ) :
    linLiftEquiv h v = linLift a b c d v := rfl

/-- A linear map of the plane with an integer matrix of determinant `1` preserves every constant
orientation of the plane, at every point. -/
theorem linLift_preservesAt (ori : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))))
    {a b c d : ℤ} (h : a * d - b * c = 1) (y : ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) ori).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) ori) (linLift a b c d) y := by
  refine ⟨linLiftEquiv h, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  · have hdet : LinearMap.det
        ((linLiftEquiv h : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 1 := by
      have h1 : ((linLiftEquiv h : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
          (linLift a b c d : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
        ext <;> rfl
      rw [h1, det_linLift]
      exact_mod_cast h
    have key : _root_.Orientation.map (Fin (finrank ℝ (ℝ × ℝ))) (linLiftEquiv h) ori = ori := by
      rw [_root_.Orientation.map_eq_iff_det_pos _ _ (by simp), hdet]
      exact one_pos
    change _root_.Orientation.reindex ℝ _ (finCongr _)
      (_root_.Orientation.map (Fin (finrank ℝ (ℝ × ℝ))) (linLiftEquiv h) ori) = ori
    rw [key, finCongr_refl, _root_.Orientation.reindex_refl]
    rfl

/-- The covering of the torus by the plane is smooth when the plane carries its structure of
normed space (rather than of product manifold). -/
theorem contMDiff_torus : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ SmoothCover.torus := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact SmoothCover.contMDiff_torus

/-- The differential of the covering of the torus by the plane is bijective at every point, the
plane carrying its structure of normed space. -/
theorem mfderiv_torus_bijective (y : ℝ × ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus y) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact SmoothCover.mfderiv_torus_bijective y

/-- If the covering of the torus by the plane carries a constant orientation of the plane to the
orientation `o` of the torus, then the endomorphism of the torus attached to an integer matrix of
determinant `1` preserves `o`. -/
theorem linMap_preserves_of_cover {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    {ori : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))}
    (hcov : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) ori).Preserves o SmoothCover.torus)
    {a b c d : ℤ} (h : a * d - b * c = 1) : o.Preserves o (linMap a b c d) := by
  intro x
  obtain ⟨y, rfl⟩ := (SmoothCover.hasSmoothSections_torus (n := ∞)).surjective x
  have hcovd : ∀ y, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus y :=
    fun y => (contMDiff_torus y).mdifferentiableAt (by simp)
  have hlin : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (linLift a b c d) y :=
    (linLift a b c d).differentiableAt.mdifferentiableAt
  have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) ori).PreservesAt o
      (linMap a b c d ∘ SmoothCover.torus) y := by
    have e : linMap a b c d ∘ SmoothCover.torus = SmoothCover.torus ∘ linLift a b c d :=
      funext (linMap_torus a b c d)
    rw [e]
    exact Manifold.Orientation.PreservesAt.comp (hcov _) (linLift_preservesAt ori h y) (hcovd _)
      hlin
  exact Manifold.Orientation.PreservesAt.of_comp_right (hcov y) h1
    (((contMDiff_linMap a b c d) (SmoothCover.torus y)).mdifferentiableAt (by simp)) (hcovd y)

/-- Transporting orientations along a linear equivalence and reindexing them is compatible with
reversal: an equation between reversed orientations gives the equation between the orientations
themselves. -/
theorem reindex_map_eq_of_neg {ι ι' V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (A : V₁ ≃ₗ[ℝ] V₂) (e : ι ≃ ι')
    {x : _root_.Orientation ℝ V₁ ι} {y : _root_.Orientation ℝ V₂ ι'}
    (h : _root_.Orientation.reindex ℝ V₂ e (_root_.Orientation.map ι A (-x)) = -y) :
    _root_.Orientation.reindex ℝ V₂ e (_root_.Orientation.map ι A x) = y := by
  rw [_root_.Orientation.map_neg, _root_.Orientation.reindex_neg] at h
  exact neg_injective h

/-- A map of the torus that preserves the reversed orientations at a point preserves the
orientations themselves at that point. -/
theorem preservesAt_of_neg_neg
    {o o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    {f : Circle × Circle → Circle × Circle} {x : Circle × Circle}
    (hf : (-o).PreservesAt (-o') f x) : o.PreservesAt o' f x := by
  obtain ⟨A, hA, hAo⟩ := hf
  exact ⟨A, hA, reindex_map_eq_of_neg A _ hAo⟩

/-- The endomorphism `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus attached to an integer
matrix of determinant `1` preserves every orientation of the torus. -/
theorem linMap_preserves (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    {a b c d : ℤ} (h : a * d - b * c = 1) : o.Preserves o (linMap a b c d) := by
  set ori : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))) :=
    (Module.finBasis ℝ (ℝ × ℝ)).orientation
  have hprop : ∀ o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) ori).PreservesAt o' SmoothCover.torus 0 →
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) ori).Preserves o' SmoothCover.torus :=
    fun o' h0 x =>
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
        isPreconnected_univ ((contMDiff_torus.of_le (by simp)).contMDiffOn)
        (fun y _ => mfderiv_torus_bijective y) (Set.mem_univ 0) h0 (Set.mem_univ x)
  rcases Manifold.Orientation.preservesAt_or_neg
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) ori) o (mfderiv_torus_bijective 0) with h0 | h0
  · exact linMap_preserves_of_cover (hprop o h0) h
  · exact fun x => preservesAt_of_neg_neg (linMap_preserves_of_cover (hprop (-o) h0) h x)

end Torus
