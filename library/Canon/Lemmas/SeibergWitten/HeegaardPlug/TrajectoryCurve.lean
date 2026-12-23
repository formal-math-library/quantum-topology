/-
Cylinders over the trajectories of an exact field are holomorphic curves.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSurface

/-!
# Cylinders over trajectories

A surface in the product of the line and a three-manifold that is the cylinder over a trajectory is
a holomorphic curve, also for a moving field that does not move near the trajectory.

## Main results

* `SeibergWitten.HeegaardPlug.isCurveAt_of_trajectory`: the cylinder is a holomorphic curve.
* `SeibergWitten.HeegaardPlug.dotProduct_self_of_hasMFDerivAt`: the length of the field.
-/

open Complex Filter Manifold SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N : ExactField o}

/-- The almost complex structure on the span of the field and the line. -/
theorem ExactField.leftMul_smul_vector (N : ExactField o) (x : M) (a b : ℝ) :
    leftMul N.isFrame N.field x (a, b • N.vector (N.field x) x) =
      (-(b * (N.field x ⬝ᵥ N.field x)), a • N.vector (N.field x) x) := by
  refine (N.leftMul_eq x _).trans (Prod.ext ?_ ?_)
  · change -(N.field x ⬝ᵥ N.coord x (b • N.vector (N.field x) x)) = _
    rw [map_smul, N.coord_vector, dotProduct_smul, smul_eq_mul]
  · change N.vector (a • N.field x + N.field x ⨯₃ N.coord x (b • N.vector (N.field x) x)) x =
      a • N.vector (N.field x) x
    rw [map_smul, N.coord_vector, map_smul, cross_self, smul_zero, add_zero,
      ← N.coord_symm_apply, ← N.coord_symm_apply, map_smul]

/-- **The cylinder over a trajectory** is a holomorphic curve. -/
theorem isCurveAt_of_trajectory {G : ℝ → ExactField o} {S : Set (ℝ × M)} {γ : ℝ → M} {x : ℝ × ℝ}
    {r : ℝ} (hr : 0 < r) (hγ : ∀ᶠ t in 𝓝 x.2, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ t)
    (hx : (G x.1).field (γ x.2) ≠ 0) (hG : ∀ᶠ y in 𝓝 x, ∃ k : ℝ, k ≠ 0 ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ y.2 (1 : ℝ) = k • (G y.1).vector ((G y.1).field (γ y.2)) (γ y.2))
    (hS : ∀ s > 0, s ≤ r → ∀ᶠ q in 𝓝 (x.1, γ x.2), q ∈ S ↔ ∃ t, |t - x.2| < s ∧ γ t = q.2) :
    IsCurveAt G S (x.1, γ x.2) := by
  let y (z : ℂ) : ℝ × ℝ := (x.1 + z.re, x.2 + z.im)
  let f (z : ℂ) : ℝ × M := ((y z).1, γ (y z).2)
  have hy0 : y 0 = x := by simp [y]
  have hyc : ContDiff ℝ ∞ y :=
    (contDiff_const.add reCLM.contDiff).prodMk (contDiff_const.add imCLM.contDiff)
  have hev : Tendsto y (𝓝 0) (𝓝 x) := hy0 ▸ hyc.continuous.tendsto 0
  have hf0 : f 0 = (x.1, γ x.2) := by simp [f, hy0]
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ c : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z c =
      ((c.re, c.im • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (y z).2 (1 : ℝ)) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
    filter_upwards [(hev.snd_nhds).eventually hγ] with z hz c
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z _ :=
      (reCLM.hasFDerivAt.const_add x.1).hasMFDerivAt.prodMk
        ((hz.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
          (imCLM.hasFDerivAt.const_add x.2).hasMFDerivAt)
    let E : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (y z).2
    have h3 : E c.im = c.im • E 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    exact (congrArg (fun A => A c) h2.mfderiv : _ = (c.re, E c.im)).trans (Prod.ext rfl h3)
  rw [← hf0]
  refine isCurveAt_of_le hr ?_ ?_ ?_ fun s hs hsr => ?_
  · filter_upwards [(hev.snd_nhds).eventually hγ] with z hz
    exact (hyc.fst.contDiffAt.contMDiffAt).prodMk (ContMDiffAt.comp (g := γ)
      (f := fun z : ℂ => (y z).2) z hz hyc.snd.contDiffAt.contMDiffAt)
  · obtain ⟨k, hk, e2⟩ := hG.self_of_nhds
    have e3 : (G x.1).vector ((G x.1).field (γ x.2)) (γ x.2) ≠ 0 := fun h2 => hx <| by
      rw [← (G x.1).coord_vector (γ x.2) ((G x.1).field (γ x.2)), h2, map_zero]
    refine (injective_iff_map_eq_zero _).2 fun (c : ℂ) hc => ?_
    have h4 := (h1.self_of_nhds c).symm.trans hc
    rw [hy0, e2] at h4
    refine Complex.ext (congrArg Prod.fst h4) ?_
    have h5 := (smul_eq_zero.1 (congrArg Prod.snd h4)).resolve_right (smul_ne_zero hk e3)
    exact h5
  · filter_upwards [h1, hev.eventually hG] with z h2 ⟨k, hk, e2⟩ c
    refine ⟨⟨-(c.im * k * ((G (y z).1).field (γ (y z).2) ⬝ᵥ (G (y z).1).field (γ (y z).2))),
      c.re / k⟩, (h2 _).trans (Eq.trans ?_
        (congrArg (leftMul (G (y z).1).isFrame (G (y z).1).field (γ (y z).2)) (h2 c)).symm)⟩
    rw [e2, smul_smul, smul_smul, div_mul_cancel₀ _ hk]
    exact ((G (y z).1).leftMul_smul_vector _ c.re (c.im * k)).symm
  · have h2 : ∀ᶠ q : ℝ × M in 𝓝 (x.1, γ x.2), |q.1 - x.1| < s / 2 :=
      (((continuous_fst.sub continuous_const).abs).tendsto' (x.1, γ x.2) 0 (by simp)).eventually
        (eventually_lt_nhds (half_pos hs))
    rw [hf0]
    filter_upwards [hS s hs hsr, hS (s / 2) (half_pos hs) (by linarith), h2] with q h3 h4 h5
    refine ⟨fun hq => ?_, fun ⟨z, hz, hzq⟩ => h3.2 ⟨x.2 + z.im, ?_, congrArg Prod.snd hzq⟩⟩
    · obtain ⟨t, ht, htq⟩ := h4.1 hq
      refine ⟨⟨q.1 - x.1, t - x.2⟩, ?_, Prod.ext (by simp [f, y]) (by simp [f, y, htq])⟩
      exact (norm_le_abs_re_add_abs_im _).trans_lt ((add_lt_add h5 ht).trans_eq (add_halves s))
    · simpa using (abs_im_le_norm z).trans_lt hz

/-- A moving field has length one, to second order, where it rests and has length one, to second
order. -/
theorem dotProduct_self_of_hasMFDerivAt {G : ℝ → ExactField o} {p : ℝ × M}
    (hG : ∀ᶠ x in 𝓝 p.2, ∀ s, (G s).field x = N.field x) (hN : N.field p.2 ⬝ᵥ N.field p.2 = 1 ∧
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => N.field x ⬝ᵥ N.field x) p.2 0) :
    (G p.1).field p.2 ⬝ᵥ (G p.1).field p.2 = 1 ∧ mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) p = 0 := by
  have h1 : (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) =ᶠ[𝓝 p]
      fun q => N.field q.2 ⬝ᵥ N.field q.2 := by
    filter_upwards [(continuous_snd.tendsto p).eventually hG] with q h1
    rw [h1]
  refine ⟨h1.eq_of_nhds.trans hN.1, HasMFDerivAt.mfderiv (.congr_of_eventuallyEq ?_ h1)⟩
  exact HasMFDerivAt.comp (I' := 𝓡 3) p hN.2 (hasMFDerivAt_snd p)

/-- A moving field has length one, to second order, where it rests and has length one. -/
theorem dotProduct_self_of_eventually {G : ℝ → ExactField o} {p : ℝ × M}
    (hG : ∀ᶠ x in 𝓝 p.2, ∀ s, (G s).field x = N.field x)
    (hN : ∀ᶠ x in 𝓝 p.2, N.field x ⬝ᵥ N.field x = 1) :
    (G p.1).field p.2 ⬝ᵥ (G p.1).field p.2 = 1 ∧ mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) p = 0 :=
  dotProduct_self_of_hasMFDerivAt hG
    ⟨hN.self_of_nhds, (hasMFDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq hN⟩

end SeibergWitten.HeegaardPlug
