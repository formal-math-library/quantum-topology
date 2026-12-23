/-
Frame independence of the direction in which a band leaves its core, read in a thickening.
-/
import Canon.Lemmas.Skein.RelTwist.Basic
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Directions read in two thickenings of a band

A thickening of a band `b` at a parameter `s` of its core (`Skein.IsThickeningAt`) gives
coordinates of the tangent space at the point `b (s, 0)`: the first two are those of the band,
the third is transverse to it, on the side fixed by the orientation.  A direction transverse to
the core is read in these coordinates as a direction of the plane of the last two coordinates, up
to a multiple of the direction of the core.

Two thickenings of one band at one parameter read the same direction differently, but never as
opposite directions: the differentials of the two thickenings agree on the plane of the band,
and the change of coordinates between them has positive determinant.

## Main results

* `Manifold.Orientation.PreservesAt.exists_linearEquiv_det_pos`: two maps which preserve
  orientation at a point and have the same value there have differentials which differ by a
  linear automorphism of positive determinant.
* `Skein.IsThickeningAt.mfderiv_planeIncl`: on the plane of the first two coordinates the
  differential of a thickening is the differential of the band.
* `Skein.RelTwist.not_exists_neg_of_linearEquiv`: a linear automorphism of `ℝ³` of positive
  determinant which fixes the plane of the first two coordinates pointwise does not reverse, up
  to a multiple of the first axis, any direction which leaves that axis.
* `Skein.IsThickeningAt.not_exists_neg_of_mfderiv_eq`: a direction read as the angle `θ` in one
  thickening of a band is not read as the opposite of the angle `θ` in another.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Two maps which preserve orientation at a point `x` and have the same value there have
differentials at `x` which differ by a linear automorphism of positive determinant of the model
space: the differential of `f` after the automorphism is the differential of `g`. -/
theorem Orientation.PreservesAt.exists_linearEquiv_det_pos {o : Orientation I M}
    {o' : Orientation I' M'} {f g : M → M'} {x : M} (hf : o.PreservesAt o' f x)
    (hg : o.PreservesAt o' g x) (hfg : f x = g x) :
    ∃ C : E ≃ₗ[ℝ] E, (∀ v : E, (mfderiv I I' f x (C v) : E') = mfderiv I I' g x v) ∧
      0 < LinearMap.det (C : E →ₗ[ℝ] E) := by
  obtain ⟨A, hA, hAo⟩ := hf
  obtain ⟨B, hB, hBo⟩ := hg
  have key : ∀ (y y' : M') (_ : y = y') (A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' y)
      (B : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' y'),
      _root_.Orientation.reindex ℝ (TangentSpace I' y) (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x)) = o'.toFun y →
      _root_.Orientation.reindex ℝ (TangentSpace I' y') (finCongr B.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) B (o.toFun x)) = o'.toFun y' →
      ∃ C : E ≃ₗ[ℝ] E, (∀ v : E, (A (C v) : E') = B v) ∧
        0 < LinearMap.det (C : E →ₗ[ℝ] E) := by
    rintro y _ rfl A B hAo hBo
    have h1 : _root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x) =
        _root_.Orientation.map (Fin (finrank ℝ E)) B (o.toFun x) :=
      (_root_.Orientation.reindex ℝ (TangentSpace I' y) (finCongr A.finrank_eq)).injective
        (hAo.trans hBo.symm)
    refine ⟨B.trans A.symm, fun v => LinearEquiv.apply_symm_apply A (B v), ?_⟩
    have h2 : _root_.Orientation.map (Fin (finrank ℝ E)) (B.trans A.symm) (o.toFun x) =
        o.toFun x := by
      rw [Orientation.map_trans_apply, ← h1, ← Orientation.map_trans_apply]
      have hAA : A.trans A.symm = LinearEquiv.refl ℝ (TangentSpace I x) := by
        ext v
        simp
      rw [hAA, _root_.Orientation.map_refl]
      rfl
    have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
    exact (_root_.Orientation.map_eq_iff_det_pos (o.toFun x) (B.trans A.symm)
      ((Fintype.card_fin _).trans rfl)).1 h2
  obtain ⟨C, hC, hdet⟩ := key (f x) (g x) hfg A B hAo hBo
  exact ⟨C, fun v => (hA (C v)).symm.trans ((hC v).trans (hB v)), hdet⟩

end Manifold

namespace Skein

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The value of a thickening of a band at the point `(s, 0, 0)` is the point of the core of
the band. -/
theorem IsThickeningAt.apply_axis {o : Manifold.Orientation I M} {b : ℝ × ℝ → M} {N : E3 → M}
    {s : ℝ} (hN : IsThickeningAt o b N s) : N !₂[s, 0, 0] = b (s, 0) :=
  hN.2.1.self_of_nhds

/-- **The differential of a thickening on the plane of the band.**  On the plane of the first
two coordinates the differential of a thickening of a band `b` at the parameter `s` is the
differential of the band at the point `(s, 0)`. -/
theorem IsThickeningAt.mfderiv_planeIncl {o : Manifold.Orientation I M} {b : ℝ × ℝ → M}
    {N : E3 → M} {s : ℝ} (hN : IsThickeningAt o b N s) (v : ℝ × ℝ) :
    (mfderiv (𝓡 3) I N !₂[s, 0, 0] (planeIncl v) : E) = mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0) v := by
  have hp := RelTwist.planeIncl_mk s 0
  have heq : (N ∘ planeIncl) =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] b := by
    filter_upwards [hN.2.1] with q hq
    rw [← hq, ← RelTwist.planeIncl_mk]
    rfl
  have hNd : MDifferentiableAt (𝓡 3) I N (planeIncl (s, 0)) := by
    rw [hp]
    exact hN.1.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) (I'' := I) ((s, 0) : ℝ × ℝ)
    (g := N) (f := planeIncl) hNd planeIncl.differentiableAt.mdifferentiableAt
  rw [← heq.mfderiv_eq, hcomp, mfderiv_eq_fderiv, planeIncl.fderiv, hp]
  rfl

namespace RelTwist

/-- The determinant of a linear map of `ℝ³` which fixes the first two vectors of the standard
basis is the third coordinate of the image of the third. -/
theorem det_eq_apply_two_of_fix {C : E3 →ₗ[ℝ] E3}
    (h0 : C (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1)
    (h1 : C (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1) :
    LinearMap.det C = C (EuclideanSpace.single 2 1) 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis C,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    h0, h1]
  simp

/-- **Directions in two frames along one plane.**  Let `C` be a linear automorphism of `ℝ³` of
positive determinant which fixes the plane of the first two coordinates pointwise.  If `C` maps
the vector `(a, r cos θ, r sin θ)`, `r > 0`, to the vector `(a', x, y)`, then `(x, y)` is not a
negative multiple of `(cos θ, sin θ)`. -/
theorem not_exists_neg_of_linearEquiv {C : E3 ≃ₗ[ℝ] E3}
    (hfix : ∀ w : ℝ × ℝ, C (planeIncl w) = planeIncl w)
    (hdet : 0 < LinearMap.det (C : E3 →ₗ[ℝ] E3)) {a a' r θ x y : ℝ} (hr : 0 < r)
    (h : C !₂[a, r * Real.cos θ, r * Real.sin θ] = !₂[a', x, y]) :
    ¬ ∃ t : ℝ, 0 < t ∧ x = -(t * Real.cos θ) ∧ y = -(t * Real.sin θ) := by
  rintro ⟨t, ht, hx, hy⟩
  have e0 : planeIncl ((1, 0) : ℝ × ℝ) = EuclideanSpace.single 0 1 := by
    ext j
    fin_cases j <;> simp
  have e1 : planeIncl ((0, 1) : ℝ × ℝ) = EuclideanSpace.single 1 1 := by
    ext j
    fin_cases j <;> simp
  have h0 : (C : E3 →ₗ[ℝ] E3) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    rw [← e0]
    exact hfix _
  have h1 : (C : E3 →ₗ[ℝ] E3) (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
    rw [← e1]
    exact hfix _
  rw [det_eq_apply_two_of_fix h0 h1] at hdet
  set w : E3 := C (EuclideanSpace.single 2 1) with hw
  have hdec : (!₂[a, r * Real.cos θ, r * Real.sin θ] : E3) =
      planeIncl (a, r * Real.cos θ) + (r * Real.sin θ) • EuclideanSpace.single 2 1 := by
    ext j
    fin_cases j <;> simp
  rw [hdec, map_add, map_smul, hfix, ← hw] at h
  have hc1 := congrFun (congrArg (fun u : E3 => (u : Fin 3 → ℝ)) h) 1
  have hc2 := congrFun (congrArg (fun u : E3 => (u : Fin 3 → ℝ)) h) 2
  simp at hc1 hc2
  have hw2 : (0 : ℝ) < w 2 := hdet
  -- the third coordinates force `sin θ = 0`, the second ones then `cos θ = 0`
  have hsin : Real.sin θ = 0 := by
    have h3 : Real.sin θ * (r * w 2 + t) = 0 := by
      rw [hy] at hc2
      linear_combination hc2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (by positivity)
  have hcos : Real.cos θ = 0 := by
    have h3 : Real.cos θ * (r + t) = 0 := by
      rw [hx, hsin] at hc1
      linear_combination hc1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (by positivity)
  have := Real.sin_sq_add_cos_sq θ
  rw [hsin, hcos] at this
  norm_num at this

end RelTwist

/-- **Frame independence of the direction of a band.**  Let `N` and `N'` be thickenings of the
band `b` at the parameter `s`.  If a tangent vector at the point `b (s, 0)` is the image of
`(a, r cos θ, r sin θ)`, `r > 0`, under the differential of `N'`, and the image of `(a', x, y)`
under the differential of `N`, then `(x, y)` is not a negative multiple of `(cos θ, sin θ)`:
the two thickenings never read a direction transverse to the core as opposite directions. -/
theorem IsThickeningAt.not_exists_neg_of_mfderiv_eq {o : Manifold.Orientation I M}
    {b : ℝ × ℝ → M} {N N' : E3 → M} {s : ℝ} (hN : IsThickeningAt o b N s)
    (hN' : IsThickeningAt o b N' s) {a a' r θ x y : ℝ} (hr : 0 < r)
    (h : (mfderiv (𝓡 3) I N' !₂[s, 0, 0]
        (!₂[a, r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 3)) : E) =
      mfderiv (𝓡 3) I N !₂[s, 0, 0] (!₂[a', x, y] : EuclideanSpace ℝ (Fin 3))) :
    ¬ ∃ t : ℝ, 0 < t ∧ x = -(t * Real.cos θ) ∧ y = -(t * Real.sin θ) := by
  have hval : N !₂[s, 0, 0] = N' !₂[s, 0, 0] := hN.apply_axis.trans hN'.apply_axis.symm
  obtain ⟨C, hC, hdet⟩ := hN.2.2.exists_linearEquiv_det_pos hN'.2.2 hval
  have hinj : Injective (mfderiv (𝓡 3) I N !₂[s, 0, 0] : E3 → E) := by
    obtain ⟨A, hA, -⟩ := hN.2.2
    intro u v huv
    exact A.injective ((hA u).trans (huv.trans (hA v).symm))
  have hfix : ∀ w : ℝ × ℝ, C (planeIncl w) = planeIncl w := fun w => hinj <| by
    rw [hC, hN'.mfderiv_planeIncl, hN.mfderiv_planeIncl]
  have hCv : C !₂[a, r * Real.cos θ, r * Real.sin θ] = !₂[a', x, y] := hinj <| by
    rw [hC, h]
  exact RelTwist.not_exists_neg_of_linearEquiv hfix hdet hr hCv

end Skein
