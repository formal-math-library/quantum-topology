/-
The glued linearised monopole operator is invertible with a bound independent of the neck.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedInverse.Piece
import Canon.Lemmas.SeibergWitten.Cylinder.EndFredholm
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.CompactResolvent

/-!
# The inverse of a glued operator

A framed three-manifold `M` with a long neck is split by two shared cut-offs with sum of squares
one into two models, such as the pieces with cylindrical ends and the neck.  If the linearised
operators of the models are bounded below, the cut-offs vary slowly and the configurations are
close where the cut-offs do not vanish, then the linearised operator of `M` is bounded below by a
constant which only depends on those of the models.  On a closed manifold it is then bijective.
On a manifold with a cylindrical end an injective operator is bounded below.

## Main results

* `SeibergWitten.Cylinder.norm_le_of_pieces`: the uniform bound from below.
* `SeibergWitten.Cylinder.bijective_linearization_of_pieces`: bijectivity on a closed manifold.
* `SeibergWitten.Cylinder.exists_norm_le_of_injective`: the bound of a model with an end.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H N₂] [IsManifold I ∞ N₂] [MeasurableSpace N₂]
  [BorelSpace N₂] [BoundarylessManifold I N₂] [T2Space N₂] [SigmaCompactSpace N₂]
  {e₁ : Fin 3 → (x : N) → TangentSpace I x} {e₂ : Fin 3 → (x : N₂) → TangentSpace I x}
  {he₁ : IsLocalFrameOn I E ∞ e₁ univ} {he₂ : IsLocalFrameOn I E ∞ e₂ univ}
  {u₁ : (x : N) → TangentSpace I x} {u₂ : (x : N₂) → TangentSpace I x}

/-- A model with a shared cut-off, bounded below by `a` where the cut-off is, with configuration
at distance at most `η` from that of `M`. -/
structure IsModelPiece {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he₁ : IsLocalFrameOn I E ∞ e₁ univ)
    (u : (x : M) → TangentSpace I x) (u₁ : (x : N) → TangentSpace I x)
    (j : OpenPartialHomeomorph N M) (δ : ℝ) (χ : N → ℝ) (χ' : M → ℝ) (c : M → C₇) (η a : ℝ) :
    Prop where
  identification : IsFrameIdentification e₁ e j
  cutoff : IsSharedCutoff e j δ χ χ'
  direction_eq : ∀ x ∈ j.source, direction he₁ u₁ x = direction he u (j x)
  exists_model : ∃ (c₁ : N → C₇)
    (T₁ : ↥(frameSobolevJets V₈ he₁) →L[ℝ] Lp TripleSpace 2 (frameVolume e₁)),
    (∀ J, T₁ J =ᵐ[frameVolume e₁]
      fun x => tripleEquiv (linearizationSymbol he₁ u₁ x (c₁ x).1 (c₁ x).2 (J.1 x))) ∧
    (∀ᵐ x ∂frameVolume e₁, χ x ≠ 0 → ‖c₁ x - c (j x)‖ ≤ η) ∧
    ∀ J ∈ supportedJets he₁ (tsupport χ), ‖J‖ ≤ a * ‖T₁ J‖

variable {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}
  {j₁ : OpenPartialHomeomorph N M} {j₂ : OpenPartialHomeomorph N₂ M}
  {δ η a₁ a₂ : ℝ} {χ₁ : N → ℝ} {χ₂ : N₂ → ℝ} {χ₁' χ₂' : M → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Squares with sum one have derivatives with sum zero. -/
private theorem frameDeriv_sq_add_sq (h₁ : ContMDiff I 𝓘(ℝ) ∞ χ₁')
    (h₂ : ContMDiff I 𝓘(ℝ) ∞ χ₂') (h : ∀ y, χ₁' y * χ₁' y + χ₂' y * χ₂' y = 1)
    (e : Fin 3 → (x : M) → TangentSpace I x) (i : Fin 3) (y : M) :
    frameDeriv e i (fun z => χ₁' z * χ₁' z) y + frameDeriv e i (fun z => χ₂' z * χ₂' z) y = 0 := by
  have h1 : MDifferentiableAt I 𝓘(ℝ) (fun z => χ₁' z * χ₁' z) y :=
    (h₁.mul h₁).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ) (fun z => χ₂' z * χ₂' z) y :=
    (h₂.mul h₂).mdifferentiableAt (by simp)
  rw [← frameDeriv_fun_add e i h1 h2, funext h]
  exact frameDeriv_fun_const e i (1 : ℝ) y

variable [SigmaCompactSpace M]

/-- **The operator of a split manifold is bounded below**: two pieces with models bounded below by
`a₁` and `a₂` bound it by `4 (a₁ + a₂)` when the errors are small. -/
theorem norm_le_of_pieces
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c : M → C₇} (hη : 0 ≤ η) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h₁ : IsModelPiece he he₁ u u₁ j₁ δ χ₁ χ₁' c η a₁)
    (h₂ : IsModelPiece he he₂ u u₂ j₂ δ χ₂ χ₂' c η a₂)
    (hsum : ∀ y, χ₁' y * χ₁' y + χ₂' y * χ₂' y = 1)
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hT : ∀ J, T J =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c y).1 (c y).2 (J.1 y)))
    (hδ : δ ≤ 1) (hsmall : 4 * (a₁ + a₂) *
      (cutConstant * (δ + η) * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖) ≤ 1)
    (J : ↥(frameSobolevJets V₈ he)) : ‖J‖ ≤ 4 * (a₁ + a₂) * ‖T J‖ := by
  obtain ⟨hj₁, hχ₁, hd₁, c₁, T₁, hT₁, hc₁, hb₁⟩ := h₁
  obtain ⟨hj₂, hχ₂, hd₂, c₂, T₂, hT₂, hc₂, hb₂⟩ := h₂
  obtain ⟨P₁, hP₁, hn₁⟩ := exists_norm_le_piece hχ₁ hj₁ hu hd₁ hη hc₁ hT hT₁ ha₁ hb₁
  obtain ⟨P₂, hP₂, hn₂⟩ := exists_norm_le_piece hχ₂ hj₂ hu hd₂ hη hc₂ hT hT₂ ha₂ hb₂
  have hJ : P₁ J + P₂ J = J := by
    refine Subtype.ext (Lp.ext ?_)
    rw [Submodule.coe_add]
    filter_upwards [hP₁ J, hP₂ J, Lp.coeFn_add (P₁ J).1 (P₂ J).1] with y h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2]
    refine Prod.ext ?_ (funext fun i => ?_)
    · show _ • (J.1 y).1 + _ • (J.1 y).1 = _
      rw [← add_smul, hsum, one_smul]
    · show _ • (J.1 y).2 i + _ • (J.1 y).1 + (_ • (J.1 y).2 i + _ • (J.1 y).1) = _
      rw [add_add_add_comm, ← add_smul, ← add_smul, hsum,
        frameDeriv_sq_add_sq hχ₁.contMDiff' hχ₂.contMDiff' hsum, one_smul, zero_smul, add_zero]
  set κ := cutConstant * (δ + η) * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖
  have hδ0 := hχ₁.nonneg
  have hincl : cutConstant * (δ + η) * ‖tripleIncl he J‖ ≤ κ * ‖J‖ := by
    rw [mul_assoc _ ‖_‖]
    exact mul_le_mul_of_nonneg_left (norm_tripleIncl_le J)
      (mul_nonneg cutConstant_nonneg (add_nonneg hδ0 hη))
  have hterm : ∀ {a : ℝ}, 0 ≤ a →
      (1 + δ) * a * (‖T J‖ + cutConstant * (δ + η) * ‖tripleIncl he J‖) ≤
        2 * a * (‖T J‖ + κ * ‖J‖) := fun {a} ha =>
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) ha) (add_le_add le_rfl hincl)
      (add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg cutConstant_nonneg (add_nonneg hδ0 hη))
        (norm_nonneg _))) (by positivity)
  have hle : ‖J‖ ≤ 2 * (a₁ + a₂) * (‖T J‖ + κ * ‖J‖) :=
    calc ‖J‖ = ‖P₁ J + P₂ J‖ := by rw [hJ]
      _ ≤ _ := (norm_add_le _ _).trans
        (add_le_add ((hn₁ J).trans (hterm ha₁)) ((hn₂ J).trans (hterm ha₂)))
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg J)]

variable [CompactSpace M]

/-- **On a closed manifold it is bijective**: the operator at a configuration of class `L⁴`. -/
theorem bijective_linearization_of_pieces (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Lp C₇ 4 (frameVolume e)) (hη : 0 ≤ η) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h₁ : IsModelPiece he he₁ u u₁ j₁ δ χ₁ χ₁' c η a₁)
    (h₂ : IsModelPiece he he₂ u u₂ j₂ δ χ₂ χ₂' c η a₂)
    (hsum : ∀ y, χ₁' y * χ₁' y + χ₂' y * χ₂' y = 1)
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hT : ∀ J, T J =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c y).1 (c y).2 (J.1 y)))
    (hδ : δ ≤ 1) (hsmall : 4 * (a₁ + a₂) *
      (cutConstant * (δ + η) * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖) ≤ 1) :
    Function.Bijective T ∧ ∀ J, ‖J‖ ≤ 4 * (a₁ + a₂) * ‖T J‖ := by
  have hb := norm_le_of_pieces hu hη ha₁ ha₂ h₁ h₂ hsum hT hδ hsmall
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun J hJ => by
    have := hb J
    rw [hJ, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  have hTL : T = linearizationL hE he hu c := ContinuousLinearMap.ext fun J =>
    Lp.ext ((hT J).trans (coeFn_linearizationL hE he hu c J).symm)
  have := completeSpace_frameSobolevJets (V := V₈) he
  have h := (compactResolvent_linearizationL hE he hu c).bijective_of_injective (c := 0)
    (by simpa [← hTL] using hinj)
  exact ⟨by simpa [← hTL] using h, hb⟩

omit [CompactSpace M] in
/-- **The bound of a model with an end**: an injective operator of a configuration tending to a
constant spinor on a cylindrical end is bounded below. -/
theorem exists_norm_le_of_injective {τ : M → ℝ} (h : IsCylindricalEnd he u τ) {s : ℝ} (hs : s ≠ 0)
    {c : M → C₇} (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hinj : Function.Injective (boundedLinearization he u c hc)) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ J, ‖J‖ ≤ a * ‖boundedLinearization he u c hc J‖ := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨K, hK⟩ := ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range _ hinj
    (semiFredholm_boundedLinearization h hs hc hlim).2
  exact ⟨K, K.coe_nonneg, fun J => by simpa using hK.le_mul_dist J 0⟩

end SeibergWitten.Cylinder
