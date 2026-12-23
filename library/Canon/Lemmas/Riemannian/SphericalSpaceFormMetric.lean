/-
The metric of curvature one of a spherical space form.
-/
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Riemannian.SphericalSpaceForm

/-!
# The metric of a spherical space form

The round metric of `Sⁿ` is invariant under orthogonal maps, so it descends to every quotient by a
finite group of them that acts freely.

* `Riemannian.IsSphericalSpaceForm.exists_hasConstantCurvature_one`: a spherical space form has a
  metric of constant curvature one.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Bundle Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

variable {n : ℕ}

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The round metric at a point and at its image under the restriction of an orthogonal map
correspond under the derivative of this restriction. -/
theorem sphereRoundMetric_inner_mfderiv (γ : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n + 1)))) {f : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hf : ∀ p, (f p : EuclideanSpace ℝ (Fin (n + 1))) = γ p) (hs : ContMDiff (𝓡 n) (𝓡 n) ∞ f) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v w : TangentSpace (𝓡 n) p) :
    (sphereRoundMetric n).inner (f p) (mfderiv (𝓡 n) (𝓡 n) f p v) (mfderiv (𝓡 n) (𝓡 n) f p w) =
      (sphereRoundMetric n).inner p v w := by
  let ι : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → (EuclideanSpace ℝ (Fin (n + 1))) := Subtype.val
  have hι : ∀ q, MDifferentiableAt (𝓡 n) 𝓘(ℝ, (EuclideanSpace ℝ (Fin (n + 1)))) ι q := fun q =>
    ((contMDiff_coe_sphere (m := 1)) q).mdifferentiableAt one_ne_zero
  let D : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin (n + 1))) := fun q => mfderiv (𝓡 n) 𝓘(ℝ, (EuclideanSpace ℝ (Fin (n + 1)))) ι q
  let df : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) := mfderiv (𝓡 n) (𝓡 n) f p
  let c : (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] (EuclideanSpace ℝ (Fin (n + 1))) := γ.toContinuousLinearEquiv.toContinuousLinearMap
  have hc : HasMFDerivAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin (n + 1)))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin (n + 1)))) c (ι p) c := c.hasFDerivAt.hasMFDerivAt
  have hcomp : mfderiv (𝓡 n) 𝓘(ℝ, (EuclideanSpace ℝ (Fin (n + 1)))) (ι ∘ f) p = (D (f p)).comp df :=
    mfderiv_comp p (hι (f p)) ((hs p).mdifferentiableAt (by simp))
  have hcomp' : mfderiv (𝓡 n) 𝓘(ℝ, (EuclideanSpace ℝ (Fin (n + 1)))) (c ∘ ι) p = c.comp (D p) :=
    (hc.comp p (hι p).hasMFDerivAt).mfderiv
  have key : (D (f p)).comp df = c.comp (D p) := by
    rw [← hcomp, ← hcomp', show ι ∘ f = c ∘ ι from funext hf]
  rw [sphereRoundMetric_inner, sphereRoundMetric_inner]
  change ⟪(D (f p)).comp df v, (D (f p)).comp df w⟫ = ⟪D p v, D p w⟫
  rw [key]
  exact γ.inner_map_map _ _

/-- A spherical space form has a Riemannian metric of constant sectional curvature one, the one
induced by the round metric of the sphere. -/
theorem IsSphericalSpaceForm.exists_hasConstantCurvature_one {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (h : IsSphericalSpaceForm n M) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x),
      HasConstantCurvature g 1 := by
  obtain ⟨Γ, -, -, q, hq, hd, hfib⟩ := h
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨g, hg⟩ := exists_metric_of_surjective (sphereRoundMetric n) hd hq
    fun a b hab v w v' w' hv hw => by
      obtain ⟨γ, hγ, hγab⟩ := (hfib a b).1 hab
      have hmem : ∀ p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), γ p ∈ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := fun p => by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
          mem_sphere_zero_iff_norm.1 p.2]
      let f : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := Set.codRestrict (fun p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) => γ p) _ hmem
      have hs : ContMDiff (𝓡 n) (𝓡 n) ∞ f :=
        (γ.toContinuousLinearEquiv.contDiff.contMDiff.comp
          contMDiff_coe_sphere).codRestrict_sphere hmem
      obtain rfl : f a = b := Subtype.ext hγab
      have hqf : q ∘ f = q := funext fun p => ((hfib p (f p)).2 ⟨γ, hγ, rfl⟩).symm
      let Db : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) := mfderiv (𝓡 n) (𝓡 n) q (f a)
      let df : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) := mfderiv (𝓡 n) (𝓡 n) f a
      have hcomp : mfderiv (𝓡 n) (𝓡 n) q a = Db.comp df := by
        conv_lhs => rw [← hqf]
        exact mfderiv_comp a ((hd _).mdifferentiableAt hn) ((hs a).mdifferentiableAt hn)
      have hinj : Injective Db := (hd.mfderivToContinuousLinearEquiv hn (f a)).injective
      obtain rfl : df v = v' := hinj <|
        (congrArg (fun L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) => L v) hcomp).symm.trans hv
      obtain rfl : df w = w' := hinj <|
        (congrArg (fun L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) => L w) hcomp).symm.trans hw
      exact (sphereRoundMetric_inner_mfderiv γ (fun _ => rfl) hs a v w).symm
  exact ⟨g, (hasConstantCurvature_sphereRoundMetric n).of_comap_surjective hd.contMDiff hq
    fun a v w => (hg a v w).symm⟩

end Riemannian
