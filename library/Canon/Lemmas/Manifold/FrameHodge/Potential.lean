/-
The Laplacian with a potential on the functions of a closed three-manifold with a frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.SeibergWitten.Generic.Coefficients

/-!
# The Laplacian with a potential

On a closed three-manifold with a frame the equation `d* df + m f = g` for functions has a smooth
solution for all smooth `g` if it has only one for `g = 0`.  It is part of a symmetric system of
Dirac type for the pair of `f` and a one-form.

## Main result

* `Manifold.FrameHodge.exists_codifferential_add_mul_eq`: the solution.
-/

open Set MeasureTheory Quaternion
open FarTopology.InstantonClosed (FrameFields solvableOperator_of_diracType)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold.FrameHodge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {m g : M → ℝ}

/-- The function of a pair that solves the system solves the equation. -/
private theorem codifferential_reCoord (he : IsLocalFrameOn I E ∞ e univ) {q : M → ℍ[ℝ]}
    (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (h : ∀ x, signature he q x + mk ((m x + 1) * reCoord (q x)) 0 - q x = mk (g x) 0) (x : M) :
    codifferential he (fun i => frameDeriv e i fun y => reCoord (q y)) x + m x * reCoord (q x) =
      g x := by
  have hf : ContMDiff I 𝓘(ℝ) ∞ fun y => reCoord (q y) := reCoord.contMDiff.comp hq
  have hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => imCoords (q y) := imCoords.contMDiff.comp hq
  have h1 (k) (y) : imCoord k (q y) = frameDeriv e k (fun y => reCoord (q y)) y +
      frameCurl he (fun i y => imCoords (q y) i) k y := by
    have h2 := congrArg (imCoord k) (h y)
    simp only [map_sub, map_add, imCoord_mk, Pi.zero_apply, add_zero, sub_eq_zero,
      imCoord_signature he (hq.mdifferentiableAt (by simp))] at h2
    exact h2.symm
  have h2 := congrArg reCoord (h x)
  simp only [map_sub, map_add, reCoord_mk, reCoord_signature he (hq.mdifferentiableAt (by simp)),
    h1] at h2
  have h3 := codifferential_frameCurl he hb x
  have h4 (k : Fin 3) := frameDeriv_fun_add e k
    ((contMDiff_pi_space.1 (contMDiff_frameDeriv_pi he hf) k).mdifferentiableAt (x := x) (by simp))
    ((contMDiff_pi_space.1 (contMDiff_frameCurl_pi he hb) k).mdifferentiableAt (by simp))
  simp only [codifferential, h4, mul_add, Finset.sum_add_distrib] at h2 h3 ⊢
  linarith

/-- **The Laplacian with a potential** is onto the smooth functions if it is injective. -/
theorem exists_codifferential_add_mul_eq (he : IsLocalFrameOn I E ∞ e univ)
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (h0 : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      (∀ x, codifferential he (fun i => frameDeriv e i f) x + m x * f x = 0) → ∀ x, f x = 0) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      ∀ x, codifferential he (fun i => frameDeriv e i f) x + m x * f x = g x := by
  have hmk (a : ℝ) : mk a 0 = a • (1 : ℍ[ℝ]) := by
    ext <;> simp [mk, SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
      SeibergWitten.imQ_imK]
  have hd (q : FrameFields he ℍ[ℝ]) (x : M) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) q x :=
    q.contMDiff.mdifferentiableAt (by simp)
  let D : Module.End ℝ (FrameFields he ℍ[ℝ]) :=
    { toFun := fun q => .mk he (fun x => signature he q x + mk ((m x + 1) * reCoord (q x)) 0)
        ((contMDiff_signature he q.contMDiff).add (contMDiff_mk_zero
          ((hm.add contMDiff_const).mul (reCoord.contMDiff.comp q.contMDiff))))
      map_add' := fun p q => FrameFields.ext' (funext fun x => by
        simp only [FrameFields.coe_mk, FrameFields.coe_add, signature_add he (hd p x) (hd q x),
          Pi.add_apply, map_add, hmk]
        module)
      map_smul' := fun c q => FrameFields.ext' (funext fun x => by
        simp only [FrameFields.coe_mk, FrameFields.coe_smul, signature_smul he c (hd q x),
          Pi.smul_apply, map_smul, hmk, RingHom.id_apply, smul_eq_mul]
        module) }
  have hY : ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      fun x => zeroOrder he x + reCoord.smulRight (mk (m x + 1) 0) :=
    contMDiff_clm_of_apply fun v => ((contMDiff_zeroOrder he).1.clm_apply contMDiff_const).add
      ((contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ => reCoord v).smul
        (contMDiff_mk_zero (hm.add contMDiff_const)))
  have hD : SpectralFlow.SolvableOperator D := by
    refine solvableOperator_of_diracType (σ := unitMul) inner_unitMul unitMul_comp hY
      (fun q => funext fun x => ?_) fun p q => ?_
    · simp only [D, LinearMap.coe_mk, AddHom.coe_mk, FrameFields.coe_mk, signature,
        signatureAt_apply, FarTopology.InstantonClosed.systemApply, add_apply,
        ContinuousLinearMap.smulRight_apply, hmk, add_assoc]
      module
    · have hK (q : FrameFields he ℍ[ℝ]) : Continuous fun x => mk ((m x + 1) * reCoord (q x)) 0 :=
        (contMDiff_mk_zero ((hm.add contMDiff_const).mul
          (reCoord.contMDiff.comp q.contMDiff))).continuous
      have h1 := integral_inner_signature he p.contMDiff q.contMDiff
      have h2 := integral_add (integrable_inner_of_continuous he
        (contMDiff_signature he p.contMDiff).continuous q.contMDiff.continuous)
        (integrable_inner_of_continuous he (hK p) q.contMDiff.continuous)
      have h3 := integral_add (integrable_inner_of_continuous he p.contMDiff.continuous
        (contMDiff_signature he q.contMDiff).continuous)
        (integrable_inner_of_continuous he p.contMDiff.continuous (hK q))
      simp only [← inner_add_left, ← inner_add_right] at h2 h3
      refine h2.trans (Eq.trans (congrArg₂ (· + ·) h1.symm (integral_congr_ae
        (ae_of_all _ fun x => ?_))) h3.symm)
      simp [inner_eq_coord, mul_left_comm, mul_assoc]
  obtain ⟨q, hq, -⟩ := hD.exists_apply_sub_eq 1 (f := .mk he (fun x => mk (g x) 0)
    (contMDiff_mk_zero hg)) fun z hz => by
      have h1 := h0 _ (reCoord.contMDiff.comp z.contMDiff) (codifferential_reCoord (g := 0) he
        z.contMDiff fun x => by
          rw [one_smul] at hz
          rw [Pi.zero_apply, hmk 0, zero_smul, sub_eq_zero]
          exact DFunLike.congr_fun hz x)
      refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (integral_zero M ℝ)
      have h2 : reCoord (z x) = 0 := h1 x
      simp [inner_eq_coord, h2]
  refine ⟨_, reCoord.contMDiff.comp q.contMDiff, codifferential_reCoord he q.contMDiff fun x => ?_⟩
  rw [one_smul] at hq
  exact DFunLike.congr_fun hq x

end Manifold.FrameHodge
