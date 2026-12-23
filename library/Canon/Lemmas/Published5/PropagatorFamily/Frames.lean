/-
The direction read in a smooth path of framings.
-/
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator

/-!
# The direction in a path of framings

For framings that depend smoothly on a real parameter and the point together, the direction read
in them depends smoothly on the parameter, the point and the vector.
-/

open Set Filter Manifold
open scoped ContDiff Topology

noncomputable section

namespace Published5

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

/-- The direction read in a framing inverts the framing read in the chart. -/
theorem exists_equiv_framedDirection (τ : (p : M) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    ∃ K : E ≃L[ℝ] E,
      (∀ v, K v = tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) x₀).symm z) x₀
        ((extChartAt (𝓡 3) x₀).symm z) (τ ((extChartAt (𝓡 3) x₀).symm z) v)) ∧
      ∀ u, K.symm u = framedDirection x₀ τ (z, u) := by
  have hs := (extChartAt (𝓡 3) x₀).map_target hz
  set p := (extChartAt (𝓡 3) x₀).symm z
  let T : E ≃ₗ[ℝ] E :=
    { toFun := tangentCoordChange (𝓡 3) p x₀ p
      invFun := tangentCoordChange (𝓡 3) x₀ p p
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun v => (tangentCoordChange_comp
          ⟨⟨mem_extChartAt_source p, hs⟩, mem_extChartAt_source p⟩).trans
            (tangentCoordChange_self (mem_extChartAt_source p))
      right_inv := fun v => (tangentCoordChange_comp
          ⟨⟨hs, mem_extChartAt_source p⟩, hs⟩).trans (tangentCoordChange_self hs) }
  exact ⟨((τ p).trans T).toContinuousLinearEquiv, fun _ => rfl, fun _ => rfl⟩

/-- The direction in a smooth path of framings is smooth in the parameter, the coordinates of the
point and the vector. -/
theorem contDiffAt_framedDirection_path [T1Space M] {a : M}
    {τ : ℝ → (p : M) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (h : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
      (fun q : ℝ × M => (⟨q.2, τ q.1 q.2 (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) M))
      {q | q.2 ≠ a})
    (x₀ : M) {q : ℝ × E × E} (hq : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (hqa : (extChartAt (𝓡 3) x₀).symm q.2.1 ≠ a) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E × E => framedDirection x₀ (τ q.1) q.2) q := by
  have hs := (extChartAt (𝓡 3) x₀).map_target hq
  let f : ℝ × E → ℝ × M := fun w => (w.1, (extChartAt (𝓡 3) x₀).symm w.2)
  let c : Fin 3 → ℝ × E → E := fun i w => tangentCoordChange (𝓡 3) (f w).2 x₀ (f w).2
    (τ w.1 (f w).2 (EuclideanSpace.single i 1))
  let L : ℝ × E → E →L[ℝ] E := fun w => ∑ i : Fin 3,
    (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (c i w)
  have hf : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f (q.1, q.2.1) :=
    contDiffAt_fst.contMDiffAt.prodMk
      (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hq)).comp (q.1, q.2.1) contDiffAt_snd.contMDiffAt)
  have hc : ∀ i, ContDiffAt ℝ ∞ (c i) (q.1, q.2.1) := fun i => by
    have h1 := ((h i).contMDiffAt ((isOpen_compl_singleton.preimage continuous_snd).mem_nhds
      (show f (q.1, q.2.1) ∈ Prod.snd ⁻¹' ({a}ᶜ : Set M) from hqa))).comp (q.1, q.2.1) hf
    exact contMDiffAt_iff_contDiffAt.1 ((Bundle.Trivialization.contMDiffAt_iff
      (e := trivializationAt E (TangentSpace (𝓡 3)) x₀)
      (by simpa [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet, f]
        using hs)).1 h1).2
  have hL : ContDiffAt ℝ ∞ L (q.1, q.2.1) := ContDiffAt.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ E E (EuclideanSpace.proj (𝕜 := ℝ) i)).contDiff.contDiffAt.comp
      (q.1, q.2.1) (hc i)
  have hLv : ∀ w v, L w v = tangentCoordChange (𝓡 3) (f w).2 x₀ (f w).2 (τ w.1 (f w).2 v) := by
    intro w v
    let A : E →ₗ[ℝ] E := (tangentCoordChange (𝓡 3) (f w).2 x₀ (f w).2).toLinearMap.comp
      (τ w.1 (f w).2).toLinearMap
    have hA : (L w : E →ₗ[ℝ] E) = A := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun j => by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      show L w (EuclideanSpace.single j 1) = c j w
      simp [L, PiLp.single_apply, ite_smul]
    exact LinearMap.congr_fun hA v
  have hLK : ∀ w : ℝ × E, w.2 ∈ (extChartAt (𝓡 3) x₀).target → ∃ K : E ≃L[ℝ] E,
      L w = K ∧ ∀ u, K.symm u = framedDirection x₀ (τ w.1) (w.2, u) := fun w hw => by
    obtain ⟨K, h1, h2⟩ := exists_equiv_framedDirection (τ w.1) x₀ hw
    exact ⟨K, ContinuousLinearMap.ext fun v => (hLv w v).trans (h1 v).symm, h2⟩
  have hinv : ContDiffAt ℝ ∞ (fun w => ContinuousLinearMap.inverse (L w)) (q.1, q.2.1) := by
    obtain ⟨K, h1, -⟩ := hLK (q.1, q.2.1) hq
    refine ContDiffAt.comp (g := (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E))
      (q.1, q.2.1) ?_ hL
    rw [h1]
    exact contDiffAt_map_inverse K
  refine ((hinv.comp q (contDiffAt_fst.prodMk (contDiffAt_fst.comp q contDiffAt_snd))).clm_apply
    (contDiffAt_snd.comp q contDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_fst.comp continuousAt_snd).preimage_mem_nhds
    ((isOpen_extChartAt_target x₀).mem_nhds hq)] with w hw
  obtain ⟨K, h1, h2⟩ := hLK (w.1, w.2.1) hw
  simp only [Function.comp_apply, h1, ContinuousLinearMap.inverse_equiv]
  exact (h2 w.2.2).symm

end Published5
