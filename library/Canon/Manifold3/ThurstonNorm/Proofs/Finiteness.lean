/-
Finiteness of the Thurston norm.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold.CircleClassRealisation
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Manifold3.ThurstonNorm.Proofs.RegularLevel

/-!
# Every class has a dual surface

A class of a compact oriented 3-manifold is induced by a smooth map to the circle.  By Sard's
theorem on the manifold and on its boundary some fibre is regular, boundary included, so it is a
compact oriented surface dual to the class, and the norm is finite.

## Main results

* `Circle.exists_regular_value_boundary`
* `Manifold3.exists_smooth_regular_inducing`
* `Manifold3.thurstonNormOfHom_ne_top_of_compact`
-/

open scoped Topology Manifold ContDiff
open Set MeasureTheory

namespace Circle

variable {m : ℕ} {W : Type*} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]

omit [T2Space W] [CompactSpace W] [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- The angular speed times the cosine is the derivative of the sine. -/
theorem re_mul_angularSpeed {g : W → Circle}
    (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (x : W)
    (X : EuclideanSpace ℝ (Fin (m + 1))) :
    (g x : ℂ).re * angularSpeed (𝓡∂ (m + 1)) g x X =
      realDifferential (𝓡∂ (m + 1)) (fun y => (g y : ℂ).im) x X := by
  have hre := ((contMDiff_re hg) x).mdifferentiableAt (by simp)
  have him := ((contMDiff_im hg) x).mdifferentiableAt (by simp)
  have h := ((hre.hasMFDerivAt.mul hre.hasMFDerivAt).add (him.hasMFDerivAt.mul him.hasMFDerivAt))
  have hone : ((fun y => (g y : ℂ).re) * (fun y => (g y : ℂ).re) +
      (fun y => (g y : ℂ).im) * fun y => (g y : ℂ).im) = fun _ => (1 : ℝ) := funext fun y => by
    simp only [Pi.add_apply, Pi.mul_apply, ← Complex.normSq_apply, normSq_coe]
  rw [hone] at h
  have h0 := DFunLike.congr_fun (h.mfderiv.symm.trans mfderiv_const) X
  have hn : (g x : ℂ).re * (g x : ℂ).re + (g x : ℂ).im * (g x : ℂ).im = 1 := by
    rw [← Complex.normSq_apply]; exact normSq_coe _
  set p := realDifferential (𝓡∂ (m + 1)) (fun y => (g y : ℂ).re) x X with hp
  set q := realDifferential (𝓡∂ (m + 1)) (fun y => (g y : ℂ).im) x X with hq
  have h1 : (g x : ℂ).re * p + (g x : ℂ).re * p + ((g x : ℂ).im * q + (g x : ℂ).im * q) = 0 := h0
  show (g x : ℂ).re * ((g x : ℂ).re * q - (g x : ℂ).im * p) = q
  linear_combination q * hn - (g x : ℂ).im / 2 * h1

omit [T2Space W] in
/-- A smooth map to the circle of a compact manifold with boundary has a value with a vector
tangent to the boundary of non-zero angular speed at every point of its fibre. -/
theorem exists_regular_value_boundary {g : W → Circle}
    (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) :
    ∃ b : Circle, ∀ x, g x = b → ∃ X : EuclideanSpace ℝ (Fin (m + 1)),
      ((𝓡∂ (m + 1)).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ (m + 1)) g x X ≠ 0 := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace (m + 1) W
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace (m + 1) W
  have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary W) :=
    Manifold.BoundaryChart.isManifold_boundary (m + 1) W
  have : CompactSpace ((𝓡∂ (m + 1)).boundary W) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := W) (n := ∞) (by simp)).isCompact
  have hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ (Subtype.val : (𝓡∂ (m + 1)).boundary W → W) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := m + 1) cs hcs
  have him : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ fun y => (g y : ℂ).im := contMDiff_im hg
  have hint : ∀ z : (𝓡∂ (m + 1)).boundary W, (𝓡 m).IsInteriorPoint z := fun z =>
    BoundarylessManifold.isInteriorPoint (I := 𝓡 m)
  have h1 := Manifold.volume_image_setOf_isInteriorPoint_mfderiv_eq_zero him
  have h2 := Manifold.volume_image_setOf_mfderiv_eq_zero hint (him.comp hj)
  obtain ⟨c, hc, hc1, hc2⟩ : ∃ c ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      c ∉ (fun y => (g y : ℂ).im) '' {x | (𝓡∂ (m + 1)).IsInteriorPoint x ∧
        mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun y => (g y : ℂ).im) x = 0} ∧
      c ∉ ((fun y => (g y : ℂ).im) ∘ Subtype.val) ''
        {z : (𝓡∂ (m + 1)).boundary W |
          mfderiv (𝓡 m) 𝓘(ℝ, ℝ) ((fun y => (g y : ℂ).im) ∘ Subtype.val) z = 0} := by
    by_contra! h
    have h3 := measure_mono_null (fun c hc => (em _).imp id (h c hc)) (measure_union_null h1 h2)
      (s := Ioo (-(1 / 2) : ℝ) (1 / 2))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
    linarith
  refine ⟨Circle.exp (Real.arcsin c), fun x hx => ?_⟩
  have hsin : Real.sin (Real.arcsin c) = c :=
    Real.sin_arcsin (by linarith [hc.1]) (by linarith [hc.2])
  have hxc : (g x : ℂ).im = c := by rw [hx, coe_exp, Complex.exp_ofReal_mul_I_im, hsin]
  have key : ∀ X, realDifferential (𝓡∂ (m + 1)) (fun y => (g y : ℂ).im) x X ≠ 0 →
      angularSpeed (𝓡∂ (m + 1)) g x X ≠ 0 := fun X hX h => by
    rw [← re_mul_angularSpeed hg x X, h, mul_zero] at hX
    exact hX rfl
  by_cases hxb : (𝓡∂ (m + 1)).IsBoundaryPoint x
  · let z : (𝓡∂ (m + 1)).boundary W := ⟨x, hxb⟩
    obtain ⟨u, hu⟩ : ∃ u, mfderiv (𝓡 m) 𝓘(ℝ, ℝ)
        ((fun y => (g y : ℂ).im) ∘ Subtype.val) z u ≠ (0 : ℝ) := by
      by_contra! h
      exact hc2 ⟨z, ContinuousLinearMap.ext h, hxc⟩
    refine ⟨mfderiv (𝓡 m) (𝓡∂ (m + 1)) Subtype.val z u, fun _ =>
      Manifold.mfderiv_apply_zero_eq_zero ((hj z).mdifferentiableAt (by simp)) (hint z) hxb u,
      key _ ?_⟩
    rw [mfderiv_comp z ((him _).mdifferentiableAt (by simp))
      ((hj z).mdifferentiableAt (by simp))] at hu
    exact hu
  · obtain ⟨X, hX⟩ : ∃ X, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun y => (g y : ℂ).im) x X ≠ (0 : ℝ) := by
      by_contra! h
      exact hc1 ⟨x, ⟨(ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hxb,
        ContinuousLinearMap.ext h⟩, hxc⟩
    exact ⟨X, fun h => absurd h hxb, key X hX⟩

end Circle

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- Every class is induced by a smooth map to the circle with a regular fibre, boundary
included. -/
theorem exists_smooth_regular_inducing (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    ∃ (g : C(N, Circle)) (b : Circle), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (g y : ℂ)) ∧
      (∀ x, g x = b → ∃ X : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) g x X ≠ 0) ∧
      ∀ γ : FundamentalGroup N x₀,
        Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ := by
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨g, hg, hφ⟩ := Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq (I := 𝓡∂ 3)
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) N) φ
  obtain ⟨b, hb⟩ := Circle.exists_regular_value_boundary (m := 2) hg
  exact ⟨g, b, hg, hb, fun γ =>
    (Circle.ofAdd_round_monodromy_exp (g x₀) _).trans (hφ γ)⟩

/-- **The norm is finite.**  Every class of a compact connected oriented smooth 3-manifold has a
dual compact orientable surface. -/
theorem thurstonNormOfHom_ne_top_of_compact (o : Manifold.Orientation (𝓡∂ 3) N)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) : thurstonNormOfHom φ ≠ ⊤ := by
  obtain ⟨g, b, hg, hb, hφ⟩ := exists_smooth_regular_inducing φ
  obtain ⟨c, -, hle⟩ := exists_thurstonNormOfHom_le_of_regular o hg b hb hφ
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top c) hle

end Manifold3
