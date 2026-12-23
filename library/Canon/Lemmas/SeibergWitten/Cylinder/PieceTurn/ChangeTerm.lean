/-
A change of the term of order zero at the start of a segment on a piece.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Segment

/-!
# A change of the start of a segment on a piece

On a piece the parities of the segments to one configuration from one start with two terms of
order zero, both symmetric and zero far out, multiply to that of the change of the term at the
start.

## Main results

* `SeibergWitten.Cylinder.exists_pieceParity_mul_pieceParity`: the parity of the change.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory Filter AffineMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- An affine combination of two bounded fields. -/
private theorem memLp_affine {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F G : X → V →L[ℝ] W} (hF : MemLp F ∞ μ) (hG : MemLp G ∞ μ) (a b : ℝ) :
    MemLp (fun x => a • F x + b • G x) ∞ μ :=
  (MemLp.const_smul (F := V →L[ℝ] W) hF a).add (MemLp.const_smul (F := V →L[ℝ] W) hG b)

/-- Multiplication by an affine combination of two fields. -/
private theorem fieldMulL_affine {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F G : X → V →L[ℝ] W} (hF : MemLp F ∞ μ) (hG : MemLp G ∞ μ) (a b : ℝ) :
    fieldMulL μ (fun x => a • F x + b • G x) (memLp_affine hF hG a b) =
      a • fieldMulL μ F hF + b • fieldMulL μ G hG := by
  refine ContinuousLinearMap.ext fun J => Lp.ext ?_
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply]
  filter_upwards [coeFn_fieldMulL (memLp_affine hF hG a b) J, coeFn_fieldMulL hF J,
    coeFn_fieldMulL hG J, Lp.coeFn_add (a • fieldMulL μ F hF J) (b • fieldMulL μ G hG J),
    Lp.coeFn_smul a (fieldMulL μ F hF J),
    Lp.coeFn_smul b (fieldMulL μ G hG J)] with x h1 h2 h3 h4 h5 h6
  rw [h4, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply, h1, h2, h3]
  simp

/-- An affine combination of two symmetric maps is symmetric. -/
private theorem inner_affine {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A B : W →L[ℝ] W} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫)
    (a b : ℝ) (v w : W) : ⟪(a • A + b • B) v, w⟫ = ⟪v, (a • A + b • B) w⟫ := by
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hA, hB]

/-- An affine combination of maps which vanish vanishes. -/
private theorem affine_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : W →L[ℝ] W} (hA : A = 0) (hB : B = 0) (a b : ℝ) : a • A + b • B = 0 := by
  rw [hA, hB, smul_zero, smul_zero, add_zero]

/-- The combination of two starts and an end. -/
private theorem combine_eq {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : X →L[ℝ] Y) (A B : Y →L[ℝ] Z) (S T : X →L[ℝ] Z) (a b : ℝ) :
    (1 - b) • S + b • T + ((1 - a - b) • A + a • B) ∘L j =
      (S + A ∘L j) + a • ((S + B ∘L j) - (S + A ∘L j)) + b • (T - (S + A ∘L j)) := by
  ext v
  simp
  module

/-- The triangle of parameters. -/
private def triangle : Set (ℝ × ℝ) := convexHull ℝ {(0, 0), (1, 0), (0, 1)}

/-- In a triangle of operators with a gap the parities of two sides multiply to that of the
third. -/
private theorem exists_negOnePow_mul_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {j S₀ S₁ S₂ : X →L[ℝ] 𝓗}
    (hgap : ∃ g > 0, ∀ p ∈ triangle,
      SpectralFlow.GapResolvent j (S₀ + p.1 • (S₁ - S₀) + p.2 • (S₂ - S₀)) g) :
    ∃ g > 0, (∀ t ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent j (lineMap S₀ S₁ t) g) ∧
      (SpectralFlow.segmentFlow j (lineMap S₀ S₂) (0 : ℝ) 1).negOnePow *
          (SpectralFlow.segmentFlow j (lineMap S₁ S₂) (0 : ℝ) 1).negOnePow =
        (SpectralFlow.segmentFlow j (lineMap S₀ S₁) (0 : ℝ) 1).negOnePow := by
  obtain ⟨g, hg, hgap⟩ := hgap
  have hC : Convex ℝ triangle := convex_convexHull ℝ _
  have hv₀ : ((0 : ℝ), (0 : ℝ)) ∈ triangle := subset_convexHull ℝ _ (by simp)
  have hv₁ : ((1 : ℝ), (0 : ℝ)) ∈ triangle := subset_convexHull ℝ _ (by simp)
  have hv₂ : ((0 : ℝ), (1 : ℝ)) ∈ triangle := subset_convexHull ℝ _ (by simp)
  set S : ℝ × ℝ → X →L[ℝ] 𝓗 := fun p => S₀ + p.1 • (S₁ - S₀) + p.2 • (S₂ - S₀) with hS
  have hSc : Continuous S := by fun_prop
  have e₁ : ∀ t : ℝ, S (t, 0) = lineMap S₀ S₁ t := fun t => by
    simp only [hS, lineMap_apply_module]
    module
  have e₂ : ∀ t : ℝ, S (0, t) = lineMap S₀ S₂ t := fun t => by
    simp only [hS, lineMap_apply_module]
    module
  have e₃ : ∀ t : ℝ, S (1 - t, t) = lineMap S₁ S₂ t := fun t => by
    simp only [hS, lineMap_apply_module]
    module
  refine ⟨g, hg, fun t ht => e₁ t ▸ hgap (t, 0) ?_, ?_⟩
  · have := hC.lineMap_mem hv₀ hv₁ ht
    simpa [lineMap_apply_module] using this
  have f₁ : SpectralFlow.segmentFlow j S (0, 0) (1, 0) =
      SpectralFlow.segmentFlow j (lineMap S₀ S₁) (0 : ℝ) 1 :=
    SpectralFlow.segmentFlow_congr _ fun t => by
      rw [show lineMap ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) t = (t, (0 : ℝ)) by
        simp [lineMap_apply_module], e₁]
      simp [lineMap_apply_ring']
  have f₂ : SpectralFlow.segmentFlow j S (0, 0) (0, 1) =
      SpectralFlow.segmentFlow j (lineMap S₀ S₂) (0 : ℝ) 1 :=
    SpectralFlow.segmentFlow_congr _ fun t => by
      rw [show lineMap ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) t = ((0 : ℝ), t) by
        simp [lineMap_apply_module], e₂]
      simp [lineMap_apply_ring']
  have f₃ : SpectralFlow.segmentFlow j S (1, 0) (0, 1) =
      SpectralFlow.segmentFlow j (lineMap S₁ S₂) (0 : ℝ) 1 :=
    SpectralFlow.segmentFlow_congr _ fun t => by
      rw [show lineMap ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) t = (1 - t, t) by
        simp [lineMap_apply_module], e₃]
      simp [lineMap_apply_ring']
  rw [← f₁, ← f₂, ← f₃, ← SpectralFlow.GapResolvent.segmentFlow_add hC hSc.continuousOn hg
    hgap hv₀ hv₁ hv₂, Int.negOnePow_add, mul_assoc, Int.units_mul_self, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {ρ f : M → C₇}
  {A B : M → TripleSpace →L[ℝ] TripleSpace}

omit [T2Space M] [SigmaCompactSpace M] in
/-- The operator at a point of a segment of configurations. -/
private theorem boundedLinearization_segment
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e)) (s : ℝ) :
    boundedLinearization he u (fun x => (1 - s) • ρ x + s • f x)
        (memLp_linearizationField_segment hρ hf s) =
      (1 - s) • boundedLinearization he u ρ hρ + s • boundedLinearization he u f hf := by
  refine ContinuousLinearMap.ext fun J => Lp.ext ?_
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply]
  filter_upwards [coeFn_boundedLinearization_eq (memLp_linearizationField_segment hρ hf s) J,
    coeFn_boundedLinearization_eq hρ J, coeFn_boundedLinearization_eq hf J,
    Lp.coeFn_add ((1 - s) • boundedLinearization he u ρ hρ J)
      (s • boundedLinearization he u f hf J),
    Lp.coeFn_smul (1 - s) (boundedLinearization he u ρ hρ J),
    Lp.coeFn_smul s (boundedLinearization he u f hf J)] with x h1 h2 h3 h4 h5 h6
  rw [h4, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply, h1, h2, h3,
    congrFun (linearizationField_segment s) x]
  simp only [_root_.add_apply, _root_.smul_apply]
  module

omit [T2Space M] [SigmaCompactSpace M] in
/-- The operators over the parameters of two starts and an end. -/
private theorem operator_eq (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hA : MemLp A ∞ (frameVolume e)) (hB : MemLp B ∞ (frameVolume e)) (p : ℝ × ℝ) :
    boundedLinearization he u (fun x => (1 - p.2) • ρ x + p.2 • f x)
        (memLp_linearizationField_segment hρ hf p.2) +
      fieldMulL (frameVolume e) (fun x => (1 - p.1 - p.2) • A x + p.1 • B x)
        (memLp_affine hA hB _ _) ∘L tripleIncl he =
      (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he) +
        p.1 • ((boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) B hB ∘L tripleIncl he) -
          (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he)) +
        p.2 • (boundedLinearization he u f hf -
          (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he)) := by
  rw [boundedLinearization_segment hρ hf,
    fieldMulL_affine (V := TripleSpace) (W := TripleSpace) hA hB]
  exact combine_eq _ _ _ _ _ p.1 p.2

/-- The gap over the triangle. -/
private theorem exists_gap_triangle (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hA : MemLp A ∞ (frameVolume e)) (hB : MemLp B ∞ (frameVolume e))
    (hAs : ∀ x v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) (hBs : ∀ x v w, ⟪B x v, w⟫ = ⟪v, B x w⟫)
    {R : ℝ} (hAR : ∀ x, R < τ x → A x = 0) (hBR : ∀ x, R < τ x → B x = 0)
    (hρl : Tendsto ρ (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hfl : Tendsto f (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0))) :
    ∃ g > 0, ∀ p ∈ triangle, SpectralFlow.GapResolvent (tripleIncl he)
      ((boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he) +
        p.1 • ((boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) B hB ∘L tripleIncl he) -
          (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he)) +
        p.2 • (boundedLinearization he u f hf -
          (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he))) g := by
  obtain ⟨g, hg, hgap⟩ := exists_forall_gapResolvent_perturbed h hu
    (S := triangle) (Set.Finite.isCompact_convexHull ℝ
      (by simp : ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)).Finite))
    (fun p : ℝ × ℝ => memLp_linearizationField_segment hρ hf p.2) (σ := fun _ => σ) (fun _ _ => hσ)
    (fun p _ => by
      have hl := (hρl.const_smul (1 - p.2)).add (hfl.const_smul p.2)
      rwa [← add_smul, sub_add_cancel, one_smul] at hl)
    (fun p : ℝ × ℝ => memLp_affine hA hB (1 - p.1 - p.2) p.1)
    (fun p _ x v w => inner_affine (hAs x) (hBs x) _ _ v w)
    (fun p _ => ⟨R, fun x hx => affine_eq_zero (hAR x hx) (hBR x hx) _ _⟩)
    (Continuous.continuousOn (by simp only [operator_eq hρ hf hA hB]; fun_prop))
  exact ⟨g, hg, fun p hp => operator_eq hρ hf hA hB p ▸ hgap p hp⟩

/-- **Two terms at one start**: the parities to one configuration multiply to that of the change
of the term at the start, along which the operators keep a gap. -/
theorem exists_pieceParity_mul_pieceParity (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hA : MemLp A ∞ (frameVolume e)) (hB : MemLp B ∞ (frameVolume e))
    (hAs : ∀ x v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) (hBs : ∀ x v w, ⟪B x v, w⟫ = ⟪v, B x w⟫)
    {R : ℝ} (hAR : ∀ x, R < τ x → A x = 0) (hBR : ∀ x, R < τ x → B x = 0)
    (hρl : Tendsto ρ (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hfl : Tendsto f (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0))) :
    ∃ g > 0,
      (∀ t ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl he)
        (lineMap (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he)
          (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) B hB ∘L tripleIncl he) t) g) ∧
      pieceParity he u A ρ f * pieceParity he u B ρ f =
        (SpectralFlow.segmentFlow (tripleIncl he)
          (lineMap (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he)
            (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) B hB ∘L tripleIncl he))
          (0 : ℝ) 1).negOnePow := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨g', hg', hgap', heq⟩ := exists_negOnePow_mul_eq
    (S₀ := boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he)
    (S₁ := boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) B hB ∘L tripleIncl he)
    (S₂ := boundedLinearization he u f hf)
    (exists_gap_triangle h hu hσ hρ hf hA hB hAs hBs hAR hBR hρl hfl)
  refine ⟨g', hg', hgap', ?_⟩
  rw [← heq]
  exact congrArg₂ (· * ·) (pieceParity_eq hρ hf hA) (pieceParity_eq hρ hf hB)

end SeibergWitten.Cylinder

end
