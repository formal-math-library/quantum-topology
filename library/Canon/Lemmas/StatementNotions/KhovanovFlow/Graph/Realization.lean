/-
Realisations of the flow category of a diagram on the cube.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Exists
import Canon.Lemmas.StatementNotions.KhovanovFlow.Neat

/-!
# Realisations of the flow category of a diagram on the cube

The flow category of every diagram on the cube has a realisation: the cube flow category has a
framed neat embedding, and the flow category of the diagram has a cubical neat embedding over it.

## Main results

* `StatementNotions.KhovanovFlow.exists_isCubicalEmbedding`: there is a cubical neat embedding.
* `StatementNotions.KhovanovFlow.exists_isFlowRealization`: there is a realisation.
-/

universe u

open CategoryTheory Filter Finset Burnside
open scoped ContDiff Topology

namespace StatementNotions.KhovanovFlow

variable {n N b : ℕ} {d e : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- An immersion with a frame is a framed neat immersion. -/
theorem IsFrame.isNeatAt
    {ι : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d}
    {φ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (d i)) →
      FlowSpace d} (hι : IsImmersed b ι) (hφ : IsFrame b ι φ) {x y : FlowCategory F} (f : x ⟶ y) :
    FlowCategory.IsNeatAt (y.level b) (x.level b)
      (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))) (fderiv ℝ (ι f.1) f.2)
      (ι f.1 f.2) (φ f.1 f.2) := by
  have hp (τ : Fin n → ℝ) (hτ : τ ∈ vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))) :
      τ ∈ tangent (dropped x.vertex y.vertex) := vectorSpan_permutohedron _ ▸ hτ
  refine ⟨fun τ hτ => hι.eq_zero f τ (hp τ hτ), fun i h₁ h₂ h₀ => ?_, ?_⟩
  · obtain ⟨z, g, h, hz, hf⟩ := hι.exists_comp_eq f i h₁ h₂ h₀
    have h₃ : y.vertex.weight < z.vertex.weight := lt_of_add_lt_add_left (h₁.trans_eq hz.symm)
    have h₄ : z.vertex.weight < x.vertex.weight := lt_of_add_lt_add_left (hz.trans_lt h₂)
    obtain ⟨τ, hτ, h⟩ := hι.exists_eq_single g h i hz.symm h₃ h₄
    rw [hf] at h
    exact ⟨τ, vectorSpan_permutohedron _ ▸ hτ, h⟩
  · refine Fintype.linearIndependent_iff.2 fun c hc k => ?_
    simp only [← map_smul, ← map_sum] at hc
    obtain ⟨τ, hτ, h⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    have h := hφ.eq_zero_of_sum f (extendFrame c) τ (hp τ hτ)
      ((sum_extendFrame c _).trans h.symm) k k.2.1 k.2.2
    rwa [extendFrame, dif_pos k.2] at h

/-- An immersion with a frame is a constant family of framed neat immersions. -/
theorem IsFrame.isFramedFamily
    {ι : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d}
    {φ : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (d i)) →
      FlowSpace d} (hι : IsImmersed b ι) (hφ : IsFrame b ι φ) :
    FlowCategory.IsFramedFamily b (fun _ _ _ f => ι f.1 f.2) fun _ _ _ f => φ f.1 f.2 := by
  refine ⟨fun _ x y f => ⟨hι.isBetween f, hφ.isBetween f, hφ.eq_zero f, fun z h =>
    ⟨hι.comp f h, funext fun k => hφ.comp f h k⟩, hι.nonneg f, fun i h₁ h₂ =>
      ⟨hι.exists_comp_eq f i h₁ h₂, ?_⟩⟩, fun x y s => ?_⟩
  · rintro ⟨z, h, h', hz, rfl⟩
    have h₃ := (hι.isBetween h).1 i fun h => h.1.ne hz
    have h₄ := (hι.isBetween h').1 i fun h => h.2.ne' hz
    simp only [hι.comp, PiLp.add_apply, h₃, h₄, add_zero]
  · let U : Set (Fin n → ℝ) := {p | ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (ι s) q ∧
      ∀ k, ContDiffAt ℝ ∞ (fun q => φ s q k) q}
    refine ⟨Prod.snd ⁻¹' U, fun q => ι s q.2, fun k q => φ s q.2 k,
      isOpen_setOfPred_eventually_nhds.preimage continuous_snd,
      fun q hq => (hq.self_of_nhds.1.comp q contDiffAt_snd).contDiffWithinAt,
      fun k q hq => ((hq.self_of_nhds.2 k).comp q contDiffAt_snd).contDiffWithinAt, fun t p => ?_⟩
    let f : x ⟶ y := (s, p)
    exact ⟨(hι.eventually_contDiffAt f).and (eventually_all.2 (hφ.eventually_contDiffAt f)), rfl,
      fun _ => rfl, hφ.isNeatAt hι f⟩

/-- The numbers zero are flat. -/
theorem isFlat_zero {ι : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d} :
    IsFlat b ι (e := e) fun _ _ _ _ => 0 where
  eventually_contDiffAt _ _ _ := .of_forall fun _ => contDiffAt_const
  comp _ _ _ _ _ := (add_zero 0).symm
  eq_zero _ _ _ _ _ _ := rfl
  fderiv_eq_zero _ _ _ _ _ _ _ _ := by rw [fderiv_fun_const]; rfl

open FlowCategory in
/-- **The flow category of a diagram on the cube has a cubical neat embedding.** -/
theorem exists_isCubicalEmbedding (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n))
    FiniteSet.{u}) : ∃ (d : Fin n → ℕ) (ι₀ : PointMap (pointDiagram.{u} n) d)
      (φ₀ : FrameMap (pointDiagram.{u} n) d) (δ T : ℝ) (ι : PointMap F d) (φ : FrameMap F d),
      IsFramedFamily 0 (fun _ => ι₀) (fun _ => φ₀) ∧ IsThickening 0 ι₀ φ₀ δ T ∧
        IsFramedFamily 0 (fun _ => ι) (fun _ => φ) ∧ IsCubicalEmbedding 0 δ ι₀ φ₀ ι φ := by
  have hN : 0 + n ≤ n := (zero_add n).le
  have hJ := isImmersed_cubeEmbedding.{u} hN
  have hψ := isFrame_cubeEmbeddingFrame.{u} hN
  have hκ := isFlat_edgeNumber_pull (F := F) hN
  -- the embedding of the cube flow category
  have h₀ := (hψ.graph hJ (isFlat_zero (e := edgeCount F n 0)) 0).isFramedFamily
    (hJ.graph isFlat_zero 0)
  obtain ⟨δ, T, hδ⟩ := h₀.exists_isThickening hN fun x y x' y' f f' h₁ h₂ h₃ h =>
    isEmbedding_cubeEmbedding hN f f' h₁ h₂ h₃ (join_eq_join.1 h).1
  -- the embeddings of the flow category of the diagram
  have h (s : ℝ) := (hψ.pull.graph hJ.pull hκ s).isFramedFamily (hJ.pull.graph hκ s)
  obtain ⟨ε, C, hε, hC, h₁⟩ := (h 1).exists_isThickening hN (isEmbedding_graphPoint hN one_ne_zero)
  refine ⟨_, _, _, δ, T, _, _, h₀, hδ, h (δ / C), isEmbedding_graphPoint hN (div_pos hδ.1 hC).ne',
    fun x y f => ⟨rfl, both 0 ((δ / C) • edgeNumber F n 0 f.1 f.2), ?_, ?_⟩⟩
  · refine forall_coordinates.2 ⟨fun k => ?_, fun k => ?_⟩
    · exact (congrArg abs (congrFun (old_both _ _) k)).trans_lt (abs_zero.trans_lt hδ.1)
    refine (congrArg abs (congrFun (new_both _ _) k)).trans_lt ?_
    have hk : |edgeNumber F n 0 f.1 f.2 k| < C := by
      by_cases hk : 0 + y.vertex.weight ≤ k.1 ∧ k.1 < 0 + x.vertex.weight
      · have h₂ := (h₁ f 0 (hk.1.trans_lt hk.2) fun _ => abs_zero.trans_le hε.le).1
          (.inr ⟨k.1, Fin.natAdd _ k.2⟩)
        simpa [flowTube, graphPoint] using h₂
      · rwa [hκ.eq_zero _ _ _ hk, abs_zero]
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos hδ.1 hC), div_mul_comm]
    exact mul_lt_of_lt_one_left hδ.1 ((div_lt_one hC).2 hk)
  · have h₂ : (∑ k, ((δ / C) • edgeNumber F n 0 f.1 f.2) k •
        unit (0 + y.vertex.weight) (0 + x.vertex.weight) k) =
          (δ / C) • edgeNumber F n 0 f.1 f.2 := by
      refine (sum_smul_unit _ _ _).trans (funext fun k => ite_eq_left_iff.2 fun hk => ?_)
      rw [Pi.smul_apply, hκ.eq_zero _ _ _ hk, smul_zero]
    dsimp only [flowTube, graphPoint]
    rw [sum_graphFrame, old_both, new_both, smul_zero, ← join_add, zero_add]
    exact congrArg₂ join ((congrArg (_ + ·) (sum_eq_zero fun k _ => zero_smul ℝ _)).trans
      (add_zero _)).symm h₂.symm

/-- **The flow category of a diagram on the cube has a realisation.** -/
theorem exists_isFlowRealization (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n))
    FiniteSet.{u}) : ∃ X, IsFlowRealization F X := by
  obtain ⟨d, ι₀, φ₀, δ, T, ι, φ, h₀, hT, h, hι⟩ := exists_isCubicalEmbedding F
  obtain ⟨ε, R, hR⟩ := h.exists_isThickening (zero_add n).le hι.1
  exact ⟨_, n, 0, d, ι₀, φ₀, δ, T, _, _, ε, R, (zero_add n).le, h₀, hT, ⟨h, fun _ => hι.1⟩, hι, hR,
    rfl⟩

end StatementNotions.KhovanovFlow
