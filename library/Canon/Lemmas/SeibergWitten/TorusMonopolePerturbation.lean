/-
On the flat three-torus a perturbation with a monopole has square integrable components.
-/
import Canon.Lemmas.SeibergWitten.TorusChernSimonsDirac

/-!
# The perturbation of a monopole of the flat three-torus is square integrable

On the flat three-torus with its coordinate frame and the spin-c structure of the third
coordinate field, let a configuration of Sobolev class `L²_1` solve the Seiberg-Witten equations
perturbed by a two-form `η`, almost everywhere.  The second equation expresses the components of
`η` in the frame through the curvature of the gauge field and the quadratic term of the spinor,
which are square integrable, the latter because `L²_1 ⊆ L⁴` in dimension three.  So the
components of `η` are square integrable
(`SeibergWitten.IsMonopole.memLp_perturbation_torusFrame`): for a two-form with a component that
is not square integrable the perturbed equations have no solution of class `L²_1`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Manifold.FlatTorus

namespace SeibergWitten

/-- On the flat three-torus, for the coordinate frame and the spin-c structure of the third
coordinate field, the components in the frame of a perturbation `η` for which some configuration
of class `L²_1` is a monopole are square integrable. -/
theorem IsMonopole.memLp_perturbation_torusFrame
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    {c : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (h : IsMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η c) (k : Fin 3) :
    MemLp (fun q => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) 2 (haar 3) := by
  have h0 : MemLp (fun q => (swTorus ((fun _ _ => 0 : FlatTorus 3 → Fin 3 → ℝ) q) (c.1 q)).2 k)
      2 (haar 3) := memLp_swTorus_snd c (fun _ => MemLp.zero') k
  have h1 : ∀ᵐ q ∂haar 3, seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η q
      (c.1 q) = 0 := by
    rw [← ae_frameVolume_torusFrame_eq_ae_haar]
    exact h
  refine h0.ae_eq ?_
  filter_upwards [h1] with q hq
  rw [seibergWittenAt_torusFrame_eq_swTorus] at hq
  have h2 := congrFun (congrArg Prod.snd hq) k
  simp only [swTorus, Prod.snd_zero, Pi.zero_apply] at h2 ⊢
  linarith

end SeibergWitten
