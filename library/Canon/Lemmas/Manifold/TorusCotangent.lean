/-
The cotangent bundle of the flat torus.
-/
import Canon.Lemmas.Manifold.CanonicalForm
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The cotangent bundle of the flat torus

The changes of coordinates of the flat torus are translations.  So its cotangent bundle is the
product of the torus and the dual of `ℝᵈ`, and that of the circle is a cylinder.  In these
coordinates the canonical form at `(q, φ)` sends a velocity with base `v` to `φ v`.

## Main definitions

* `Manifold.FlatTorus.cotangentDiffeomorph`: the cotangent bundle of the torus as a product.
* `Manifold.FlatTorus.cotangentCircle`: the cotangent bundle of the circle as a cylinder.

## Main result

* `Manifold.FlatTorus.canonicalForm_cotangentCircle`: the canonical form of the cylinder.
-/

open Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- Near a point of the torus a covector is its own coordinate. -/
theorem eventually_inCoordinates_eq (q₀ : FlatTorus d) :
    ∀ᶠ q in 𝓝 q₀, ∀ φ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      ContinuousLinearMap.inCoordinates (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) ℝ
        (Bundle.Trivial (FlatTorus d) ℝ) q₀ q q₀ q φ = φ := by
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 d) q₀] with q hq φ
  have h := tangentCoordChange_eq_id (x := q₀) (y := q) (z := q) hq (mem_extChartAt_source q)
  rw [extChartAt_source] at hq
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_trivializationAt_eq_core hq,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization]
  exact congrArg φ (DFunLike.congr_fun h v)

/-- **The cotangent bundle of the torus** is the product of the torus and the dual of `ℝᵈ`. -/
def cotangentDiffeomorph (d : ℕ) :
    CotangentBundle (𝓡 d) (FlatTorus d)
      ≃ₘ^∞⟮(𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        (𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)⟯
      FlatTorus d × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) where
  toFun p := (p.proj, p.2)
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun p₀ := by
    refine (Bundle.contMDiffAt_proj _).prodMk ?_
    have h := ((contMDiffAt_hom_bundle (F₁ := EuclideanSpace ℝ (Fin d))
      (E₁ := (TangentSpace (𝓡 d) : FlatTorus d → Type _)) (F₂ := ℝ)
      (E₂ := Bundle.Trivial (FlatTorus d) ℝ)
      (IM := (𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) (IB := 𝓡 d) (n := ∞) (x₀ := p₀)
      (id : CotangentBundle (𝓡 d) (FlatTorus d) → CotangentBundle (𝓡 d) (FlatTorus d))).1
        contMDiffAt_id).2
    refine h.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun p : CotangentBundle (𝓡 d) (FlatTorus d) => p.proj) p₀ :=
      (FiberBundle.continuous_proj _ _).continuousAt
    exact (hc.eventually (eventually_inCoordinates_eq p₀.proj)).mono fun p hp => (hp p.2).symm
  contMDiff_invFun z₀ := by
    refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_fst, ?_⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    exact (continuousAt_fst.eventually (eventually_inCoordinates_eq z₀.1)).mono fun z hz => hz z.2

/-- A linear form on the line of one coordinate is given by its value at the unit vector. -/
theorem smul_proj_eq (φ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :
    φ (EuclideanSpace.single 0 1) •
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) = φ := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext i
    fin_cases i
    simp
  conv_rhs => rw [hv, map_smul]
  exact mul_comm _ _

/-- **The cotangent bundle of the circle** is the cylinder: a covector is given by its base point
and its value at the unit vector. -/
def cotangentCircle :
    CotangentBundle (𝓡 1) (FlatTorus 1)
      ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯
      FlatTorus 1 × ℝ where
  toFun p := (p.proj, (p.2 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (EuclideanSpace.single 0 1))
  invFun z := ⟨z.1, z.2 • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)⟩
  left_inv p := Bundle.TotalSpace.ext rfl (heq_of_eq (smul_proj_eq p.2))
  right_inv z := Prod.ext rfl (mul_one z.2)
  contMDiff_toFun :=
    (contMDiff_fst.comp (cotangentDiffeomorph 1).contMDiff).prodMk
      ((contMDiff_snd.comp (cotangentDiffeomorph 1).contMDiff).clm_apply contMDiff_const)
  contMDiff_invFun :=
    (cotangentDiffeomorph 1).symm.contMDiff.comp
      (contMDiff_fst.prodMk (contMDiff_snd.smul contMDiff_const))

/-- **The canonical form of the cylinder** at `(q, t)` sends a velocity `(v, s)` to `t v`. -/
theorem canonicalForm_cotangentCircle (z : FlatTorus 1 × ℝ)
    (w : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) z) :
    canonicalForm (𝓡 1) (cotangentCircle.symm z) (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ))
      ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) cotangentCircle.symm z w) =
      z.2 * (w.1 : EuclideanSpace ℝ (Fin 1)) 0 := by
  refine (canonicalForm_mfderiv (𝓡 1)
    (cotangentCircle.symm.contMDiff.mdifferentiableAt (by simp)) w).trans ?_
  have h : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) (fun y => (cotangentCircle.symm y).proj) z =
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ := mfderiv_fst
  rw [h]
  rfl

end Manifold.FlatTorus

end
