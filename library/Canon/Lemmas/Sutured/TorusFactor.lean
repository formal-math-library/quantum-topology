import Canon.Lemmas.CircleFibration.FundamentalGroup
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.FurtherNotions.CrossedCircles
import Canon.Lemmas.Surface.StandardCut
import Canon.Manifold3.OrientedSurgery

/-!
# Knots that bound no surface
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Set

namespace Supplements

/-- The winding number of a loop with a lift. -/
theorem windingNumber_eq_one {z : Circle} {γ : Path z z} {Γ : C(I, ℝ)}
    (hΓ : ∀ t, Circle.exp (Γ t) = γ t)
    (h : Circle.windingNumber z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1) :
    Γ 1 = Γ 0 := by
  have h1 := (Topology.CircleBundle.windingNumber_eq_one_iff _).1 h
  have h2 := Circle.monodromy_exp_mk_eq γ Γ hΓ
  have h3 : Γ 1 + (Complex.arg z - Γ 0) = Complex.arg z := h2.symm.trans h1
  linarith

/-- **A knot along which a map to the circle turns bounds no surface.** -/
theorem not_isSeifertSurface {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} {θ : M → Circle}
    (hθ : Continuous θ) {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, θ (K 0 t) = Circle.exp (f t))
    (hne : f (2 * Real.pi) ≠ f 0) (F : Set M) : ¬ Knot.IsSeifertSurface K F := by
  rintro ⟨⟨g, hg⟩, -, hK⟩
  have hmem (t : ℝ) : K 0 t ∈ K.carrier := mem_iUnion.2 ⟨0, t, rfl⟩
  have hF (t : ℝ) : K 0 t ∈ F := by
    obtain ⟨φ, -, hp, h1, h2⟩ := hK _ (hmem t)
    have h3 : φ (K 0 t) ∈ φ '' (φ.source ∩ K.carrier) := mem_image_of_mem _ ⟨hp, hmem t⟩
    rw [h2] at h3
    have h4 : φ (K 0 t) ∈ φ '' (φ.source ∩ F) := h1 ▸ ⟨h3.1, h3.2.1, h3.2.2.ge⟩
    obtain ⟨q, hq, h5⟩ := h4
    exact φ.injOn hq.1 hp h5 ▸ hq.2
  have hc : Continuous (K 0) := (K.contMDiff 0).continuous
  let ℓ : Path (⟨K 0 0, hF 0⟩ : F) ⟨K 0 0, hF 0⟩ :=
    { toFun := fun t => ⟨K 0 (2 * Real.pi * t), hF _⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := Subtype.ext (by simpa using K.periodic 0 0) }
  have h1 := hg.abelianization_eq_one_of_forall_not_isPlanarAt ℓ fun t =>
    (hK _ (hmem _)).not_isPlanarAt (hmem _)
  let u : C(F, Circle) := ⟨fun p => θ p, by fun_prop⟩
  have h2 := congrArg (Abelianization.lift ((Circle.windingNumber _).comp
    (FundamentalGroup.map u ⟨K 0 0, hF 0⟩))) h1
  rw [Abelianization.lift_apply_of, map_one] at h2
  have h3 := windingNumber_eq_one (γ := ℓ.map u.continuous)
    (Γ := ⟨fun t => f (2 * Real.pi * t), by fun_prop⟩) (fun t => (h _).symm) h2
  exact hne (by simpa using h3)

open FurtherNotions.CurveCrossing (torusCircle axisCurve)
open Manifold (FlatTorus)

/-- **A circle factor of the three-torus bounds no surface.** -/
theorem not_isSeifertSurface_torusCircle (F : Set (FlatTorus 3)) :
    ¬ Knot.IsSeifertSurface torusCircle F := by
  refine not_isSeifertSurface (θ := fun q => AddCircle.toCircle (q 2)) ?_ continuous_id
    (fun t => ?_) (by simp [Real.pi_ne_zero]) F
  · exact AddCircle.continuous_toCircle.comp (continuous_apply 2)
  · show AddCircle.toCircle ((axisCurve t 2 : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.toCircle_apply_mk]
    congr 1
    simp [axisCurve]
    field_simp

/-- It has a tube that preserves the orientation. -/
theorem exists_tube_torusCircle (o : Manifold.Orientation (𝓡 3) (FlatTorus 3)) :
    ∃ T : Knot.Tube torusCircle, T.PreservesOrientation o := by
  obtain ⟨T, hT⟩ := Knot.Link.exists_tube_of_compactSpace torusCircle o
  exact ⟨T, hT⟩

end Supplements
