/-
The quaternion framing of the three-sphere is smooth.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.QuaternionFrame
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Smoothness of the quaternion framing of the three-sphere

* `Manifold.isLocalFrameOn_quatFrame`: the fields `p ↦ p i`, `p j`, `p k` are a smooth global
  frame of the three-sphere.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module

noncomputable section

namespace Manifold

/-- Multiplication by a fixed imaginary quaternion is smooth. -/
theorem contDiff_quatMul_left (a : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => quatMul x a := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ∀ j, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
  fin_cases i <;> simp only [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two,
    quatMul_apply_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop

/-- The field `p ↦ p (a₀ i + a₁ j + a₂ k)` of the three-sphere is smooth. -/
theorem contMDiff_quatFrame (a : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (⟨p, quatFrame p a⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  intro p₀
  rw [Bundle.contMDiffAt_section]
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (ne_zero_of_mem_unit_sphere (-p₀))).repr
  let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) := fun x =>
    U (stereoToFun ((-p₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) x)
  let Ω : Set (EuclideanSpace ℝ (Fin 4)) :=
    {x | innerSL ℝ
      ((-p₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) x ≠ 1}
  have hΩ : IsOpen Ω := isOpen_ne_fun (by fun_prop) continuous_const
  have hg : ContDiffOn ℝ ∞ g Ω :=
    U.toContinuousLinearEquiv.contDiff.comp_contDiffOn contDiffOn_stereoToFun
  have hchart : ⇑(extChartAt (𝓡 3) p₀) = g ∘
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) :=
    funext fun _ => rfl
  have hsrc : ∀ q ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p₀).source,
      (q : EuclideanSpace ℝ (Fin 4)) ∈ Ω := by
    intro q hq h
    have h1 : (chartAt (EuclideanSpace ℝ (Fin 3)) p₀).source = {-p₀}ᶜ :=
      stereographic'_source (-p₀)
    rw [h1] at hq
    have h2 : inner ℝ ((-p₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
        (q : EuclideanSpace ℝ (Fin 4)) = 1 := h
    rw [inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)] at h2
    exact hq (Subtype.ext h2).symm
  have hS : (chartAt (EuclideanSpace ℝ (Fin 3)) p₀).source ∈ 𝓝 p₀ :=
    (chartAt (EuclideanSpace ℝ (Fin 3)) p₀).open_source.mem_nhds (mem_chart_source _ p₀)
  have hd : ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 4) => fderiv ℝ g x (quatMul x a)) Ω :=
    (hg.fderiv_of_isOpen hΩ (by simp)).clm_apply (contDiff_quatMul_left a).contDiffOn
  refine ((hd.contDiffAt (hΩ.mem_nhds (hsrc p₀ (mem_chart_source _ p₀)))).contMDiffAt.comp p₀
    (contMDiff_coe_sphere p₀)).congr_of_eventuallyEq ?_
  filter_upwards [hS] with q hq
  set e := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p₀
  have h2 : (e (⟨q, quatFrame q a⟩ :
      TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).2 =
      e.continuousLinearMapAt ℝ q (quatFrame q a) := by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hq]
  refine h2.trans ?_
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) hq, hchart]
  have hgd : DifferentiableAt ℝ g (q : EuclideanSpace ℝ (Fin 4)) :=
    (hg.contDiffAt (hΩ.mem_nhds (hsrc q hq))).differentiableAt (by simp)
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) q :=
    (contMDiff_coe_sphere q).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp q hgd.mdifferentiableAt hι, mfderiv_eq_fderiv]
  exact congrArg (fderiv ℝ g (q : EuclideanSpace ℝ (Fin 4))) (mvfderiv_coe_quatFrame q a)

/-- The three fields `p ↦ p i`, `p j`, `p k` are a smooth global frame of the three-sphere. -/
theorem isLocalFrameOn_quatFrame :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
        quatFrame p (EuclideanSpace.single i 1)) univ where
  linearIndependent {p} _ := by
    have h : LinearIndependent ℝ fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ) := by
      rw [show (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) =
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis : Fin 3 → _) from funext fun i => by simp]
      exact Basis.linearIndependent _
    exact h.map' (quatFrame p).toLinearMap (quatFrame p).ker
  generating {p} _ := by
    refine le_of_eq ?_
    rw [show (fun i => quatFrame p (EuclideanSpace.single i 1)) =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (quatFrame p) : Fin 3 → _) from
        funext fun i => by simp]
    exact (Basis.span_eq _).symm
  contMDiffOn _ := (contMDiff_quatFrame _).contMDiffOn

end Manifold

end
