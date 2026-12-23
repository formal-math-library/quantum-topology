/-
The derivative of a conically smooth map along the cone-locus.
-/
import Canon.Lemmas.Topology.Conical.ContDiff
import Canon.Lemmas.Topology.Conical.Maps
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Conically smooth maps are differentiable on the strata

Whatever the links are, a map which is `C^1` along the cone-locus is differentiable there, as its
difference quotients converge jointly in the time, the point and the tangent vector. So a
conically smooth map is differentiable along the cone-loci of centred charts.

## Main results

* `Topology.ConicallyContDiffAlong.differentiableAt`: `C^1` along the cone-locus implies
  differentiable on it.
* `Topology.IsConicallySmoothMap.exists_hasFDerivAt`: in charts centred at a point and at its
  image, a conically smooth map is differentiable along the cone-loci.
* `Topology.injective_of_eventually_leftInverse`: a derivative with an inverse map is injective.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

theorem injective_of_eventually_leftInverse {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} {p : E}
    {D : E →L[ℝ] F} {D' : F →L[ℝ] E} (hf : HasFDerivAt f D p) (hg : HasFDerivAt g D' (f p))
    (h : ∀ᶠ x in 𝓝 p, g (f x) = x) : Function.Injective D := by
  have hid : D'.comp D = ContinuousLinearMap.id ℝ E :=
    (hg.comp p hf).unique ((hasFDerivAt_id p).congr_of_eventuallyEq h)
  exact Function.LeftInverse.injective (g := D') fun v => DFunLike.congr_fun hid v

/-- A map which is `C^1` along the cone-locus is differentiable on it. -/
theorem ConicallyContDiffAlong.differentiableAt {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (E × OpenCone Y)} {g : E × OpenCone Y → F × OpenCone Z}
    (hg : ConicallyContDiffAlong 1 E F U g) (hU : IsOpen U) {p : E}
    (hp : (p, OpenCone.apex) ∈ U) :
    DifferentiableAt ℝ (fun v => (g (v, OpenCone.apex)).1) p := by
  obtain ⟨-, -, Dg, hDc, hD⟩ := hg
  refine (hasFDerivAt_of_tendsto_quotient
    (f := fun v => (g (v, OpenCone.apex)).1) (hU.preimage (continuous_id.prodMk continuous_const)) hp
    (D := fun v => (Dg ((p, v), OpenCone.apex)).1.2)
    ((continuous_fst.snd).comp ((show ContinuousOn Dg _ from hDc).comp_continuous
      ((continuous_const.prodMk continuous_id).prodMk continuous_const) fun _ => hp)) fun v => ?_).elim
    fun L hL => hL.1.differentiableAt
  · refine (((continuous_fst.tendsto _).comp (hD ((p, v), OpenCone.apex) hp).2).comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ :
        Tendsto (fun q : ℝ≥0 × (E × E) => (q.1, (q.2, (OpenCone.apex : OpenCone Y)))) _ _)).congr
        fun q => ?_
    · exact ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto _).mono_left
        inf_le_left
    · refine eventually_nhdsWithin_of_forall fun q hq => ⟨hq.1, hq.2.1, ?_⟩
      simpa [coneRay] using hq.2.2
    · simp [coneQuotient, coneRay]

variable {X Y : ConicallySmoothStratifiedSpace}

/-- In charts centred at a point and at its image, a conically smooth map takes cone-locus to
cone-locus by a differentiable map. -/
theorem IsConicallySmoothMap.exists_hasFDerivAt {f : X.carrier → Y.carrier}
    (hf : IsConicallySmoothMap f) {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace}
    (hφ : φ ∈ X.charts) {ψ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}
    (hψ : ψ ∈ Y.charts) {p₀ : EuclideanSpace ℝ (Fin φ.dim)} {q₀ : EuclideanSpace ℝ (Fin ψ.dim)}
    (h₀ : f (φ.map (p₀, OpenCone.apex)) = ψ.map (q₀, OpenCone.apex)) :
    ∃ (h : EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin ψ.dim))
      (D : EuclideanSpace ℝ (Fin φ.dim) →L[ℝ] EuclideanSpace ℝ (Fin ψ.dim)),
      h p₀ = q₀ ∧ (∀ᶠ p in 𝓝 p₀, f (φ.map (p, OpenCone.apex)) = ψ.map (h p, OpenCone.apex)) ∧
        HasFDerivAt h D p₀ := by
  obtain ⟨F, hF⟩ := hf.1
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) := ⟨(q₀, OpenCone.apex)⟩
  let U := (f ∘ φ.map) ⁻¹' range ψ.map
  let g := Function.invFun ψ.map ∘ f ∘ φ.map
  have hU : IsOpen U := (Y.str.isOpenEmbedding_map hψ).isOpen_range.preimage
    ((hF ▸ F.toContinuousMap.continuous).comp (X.str.isOpenEmbedding_map hφ).continuous)
  have hp₀ : (p₀, OpenCone.apex) ∈ U := ⟨_, h₀.symm⟩
  have hg : EqOn (ψ.map ∘ g) (f ∘ φ.map) U := fun y hy => Function.invFun_eq hy
  have hlocus : ∀ p, (p, OpenCone.apex) ∈ U → (g (p, OpenCone.apex)).2 = OpenCone.apex := by
    intro p hp
    refine (Y.str.isStratifiedOpenEmbedding_map hψ).snd_eq_apex (p := q₀) ?_
    obtain ⟨-, T, hT, -⟩ := X.str.isStratifiedOpenEmbedding_map hφ
    rw [show ψ.map (g (p, OpenCone.apex)) = f (φ.map (p, OpenCone.apex)) from hg hp, ← h₀, ← hF]
    simp only [F.comm]
    refine congrArg _ ?_
    rw [← hT, T.comm, T.comm]
    rfl
  have hs := hf.smoothOn hφ hψ hg
  rw [ConicalLevel.SmoothOn.eq_1] at hs
  obtain ⟨W, hW, hpW, hA⟩ := hs.2.1 p₀ hp₀ (hlocus p₀ hp₀)
  obtain ⟨D, hD⟩ := (hA 1).differentiableAt (hU.inter hW) ⟨hp₀, hpW⟩
  refine ⟨fun p => (g (p, OpenCone.apex)).1, D, ?_, ?_, hD⟩
  · have := (Y.str.isOpenEmbedding_map hψ).injective ((hg hp₀).trans h₀)
    exact congrArg Prod.fst this
  · filter_upwards [(hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp₀] with p hp
    rw [← hlocus p hp]
    exact (hg hp).symm

end Topology
