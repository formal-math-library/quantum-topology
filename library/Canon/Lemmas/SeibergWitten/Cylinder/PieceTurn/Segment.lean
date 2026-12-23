/-
The parity of the segment from a turned configuration with defect on a manifold with ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.PieceSign
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Flow

/-!
# The parity of a configuration on a piece against a turned one

On a piece the parity of the flow from a turned configuration with the whole defect to a
configuration without defect does not depend on the turned configuration, as long as all tend to
one constant spinor along the ends.

## Main definitions and results

* `SeibergWitten.Cylinder.pieceParity`: the parity of the segment.
* `SeibergWitten.Cylinder.inner_defectTerm`: the defect is symmetric.
* `SeibergWitten.Cylinder.pieceParity_eq_of_turned`: it does not depend on the turned start.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory Filter AffineMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Multiplication by an affine combination of three fields. -/
private theorem fieldMulL_combination {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F₀ F₁ F₂ G : X → V →L[ℝ] W} (h₀ : MemLp F₀ ∞ μ) (h₁ : MemLp F₁ ∞ μ) (h₂ : MemLp F₂ ∞ μ)
    (a b : ℝ) (hG : MemLp G ∞ μ)
    (hGeq : ∀ x, G x = (1 - a - b) • F₀ x + a • F₁ x + b • F₂ x) :
    fieldMulL μ G hG = (1 - a - b) • fieldMulL μ F₀ h₀ + a • fieldMulL μ F₁ h₁ +
      b • fieldMulL μ F₂ h₂ := by
  refine ContinuousLinearMap.ext fun J => Lp.ext ?_
  simp only [_root_.add_apply, _root_.smul_apply]
  filter_upwards [coeFn_fieldMulL hG J, coeFn_fieldMulL h₀ J, coeFn_fieldMulL h₁ J,
    coeFn_fieldMulL h₂ J,
    Lp.coeFn_add ((1 - a - b) • fieldMulL μ F₀ h₀ J + a • fieldMulL μ F₁ h₁ J)
      (b • fieldMulL μ F₂ h₂ J),
    Lp.coeFn_add ((1 - a - b) • fieldMulL μ F₀ h₀ J) (a • fieldMulL μ F₁ h₁ J),
    Lp.coeFn_smul (1 - a - b) (fieldMulL μ F₀ h₀ J), Lp.coeFn_smul a (fieldMulL μ F₁ h₁ J),
    Lp.coeFn_smul b (fieldMulL μ F₂ h₂ J)] with x h k0 k1 k2 s1 s2 m0 m1 m2
  rw [s1, Pi.add_apply, s2, Pi.add_apply, m0, m1, m2, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    h, k0, k1, k2, hGeq]
  rfl

/-- Affine combinations of essentially bounded fields are bounded. -/
private theorem memLp_combination {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F₀ F₁ F₂ G : X → V →L[ℝ] W} (h₀ : MemLp F₀ ∞ μ) (h₁ : MemLp F₁ ∞ μ) (h₂ : MemLp F₂ ∞ μ)
    {a b : ℝ} (hG : G = fun x => (1 - a - b) • F₀ x + a • F₁ x + b • F₂ x) : MemLp G ∞ μ :=
  hG ▸ ((MemLp.const_smul (F := V →L[ℝ] W) h₀ (1 - a - b)).add
    (MemLp.const_smul (F := V →L[ℝ] W) h₁ a)).add (MemLp.const_smul (F := V →L[ℝ] W) h₂ b)

/-- A scaled field acts by the scaled map. -/
private theorem fieldMulL_smul {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : X → V →L[ℝ] W} (hF : MemLp F ∞ μ) (s : ℝ) (h : MemLp (fun x => s • F x) ∞ μ) :
    fieldMulL μ (fun x => s • F x) h = s • fieldMulL μ F hF := by
  refine ContinuousLinearMap.ext fun J => Lp.ext ?_
  rw [_root_.smul_apply]
  filter_upwards [coeFn_fieldMulL h J, coeFn_fieldMulL hF J,
    Lp.coeFn_smul s (fieldMulL μ F hF J)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]
  rfl

/-- A scaled bounded field is bounded. -/
private theorem memLp_smul {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : X → V →L[ℝ] W} (hF : MemLp F ∞ μ) (s : ℝ) : MemLp (fun x => s • F x) ∞ μ :=
  MemLp.const_smul (F := V →L[ℝ] W) hF s

/-- An affine combination of sums of a common part and parts of order zero. -/
private theorem sum_combination {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (ι : X →L[ℝ] Y) (S₀ S₁ S₂ : Y →L[ℝ] Z) (a b : ℝ) :
    P + ((1 - a - b) • S₀ + a • S₁ + b • S₂) ∘L ι =
      (1 - a - b) • (P + S₀ ∘L ι) + a • (P + S₁ ∘L ι) + b • (P + S₂ ∘L ι) := by
  ext v
  simp
  module

/-- An affine combination of three operators, the first two with a term of order zero. -/
private theorem combination_eq {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B B₀ B₁ B₂ : X →L[ℝ] Z} {ι : X →L[ℝ] Y} {D : Y →L[ℝ] Z} {a b : ℝ}
    (hB : B = (1 - a - b) • B₀ + a • B₁ + b • B₂) :
    B + ((1 - b) • D) ∘L ι =
      (B₀ + D ∘L ι) + a • ((B₁ + D ∘L ι) - (B₀ + D ∘L ι)) + b • (B₂ - (B₀ + D ∘L ι)) := by
  subst hB
  ext v
  simp
  module

/-- The combination on the two sides from a corner to the last is the segment. -/
private theorem combination_side {W : Type*} [AddCommGroup W] [Module ℝ W] (T₀ T₁ T₂ : W) (t : ℝ) :
    T₀ + (0 : ℝ) • (T₁ - T₀) + t • (T₂ - T₀) = lineMap T₀ T₂ t ∧
      T₀ + (1 - t) • (T₁ - T₀) + t • (T₂ - T₀) = lineMap T₁ T₂ t := by
  simp only [lineMap_apply_module]
  exact ⟨by module, by module⟩

/-- The combination on the first side keeps the term of order zero. -/
private theorem combination_edge {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B B₀ B₁ B₂ : X →L[ℝ] Z} {ι : X →L[ℝ] Y} {D : Y →L[ℝ] Z} {s : ℝ}
    (hB : B = (1 - s - 0) • B₀ + s • B₁ + (0 : ℝ) • B₂) :
    (B₀ + D ∘L ι) + s • ((B₁ + D ∘L ι) - (B₀ + D ∘L ι)) + (0 : ℝ) • (B₂ - (B₀ + D ∘L ι)) =
      B + D ∘L ι := by
  subst hB
  module

/-- A scaled symmetric map is symmetric. -/
private theorem inner_smul_symm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : W →L[ℝ] W} (h : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (s : ℝ) (v w : W) :
    ⟪(s • A) v, w⟫ = ⟪v, (s • A) w⟫ := by
  simp [inner_smul_left, inner_smul_right, h]

/-- A scaled vanishing map vanishes. -/
private theorem smul_eq_zero_of_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : W →L[ℝ] W} (h : A = 0) (s : ℝ) : s • A = 0 := by
  rw [h, smul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {q : M → Fin 3 → ℝ} {τ : M → ℝ}

open Classical in
/-- **The parity on a piece**: that of the flow from the operator at `ρ` with the term `A` of order
zero to the operator at `f`; `1` unless all three are bounded. -/
def pieceParity (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (A : M → TripleSpace →L[ℝ] TripleSpace) (ρ f : M → C₇) : ℤˣ :=
  if h : MemLp (linearizationField he u ρ) ∞ (frameVolume e) ∧
      MemLp (linearizationField he u f) ∞ (frameVolume e) ∧ MemLp A ∞ (frameVolume e) then
    (SpectralFlow.segmentFlow (tripleIncl he) (perturbedSegment h.1 h.2.1 h.2.2) 0 1).negOnePow
  else 1

/-- The parity of bounded data. -/
theorem pieceParity_eq {A : M → TripleSpace →L[ℝ] TripleSpace} {ρ f : M → C₇}
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hA : MemLp A ∞ (frameVolume e)) :
    pieceParity he u A ρ f =
      (SpectralFlow.segmentFlow (tripleIncl he) (perturbedSegment hρ hf hA) 0 1).negOnePow :=
  dif_pos ⟨hρ, hf, hA⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- The defect of a unit field is symmetric. -/
theorem inner_defectTerm (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1)
    (x : M) (v w : TripleSpace) :
    ⟪defectTerm he q x v, w⟫ = ⟪v, defectTerm he q x w⟫ := by
  obtain ⟨a, rfl⟩ := tripleEquiv.surjective v
  obtain ⟨b, rfl⟩ := tripleEquiv.surjective w
  have hs : ∀ a b : V₈, ⟪tripleEquiv (scaleFunction 2 a), tripleEquiv b⟫ =
      ⟪tripleEquiv a, tripleEquiv (scaleFunction 2 b)⟫ := fun a b => by
    simp [inner_tripleEquiv 0]
    ring
  simp only [defectTerm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [hs, inner_turnDefect he (hq1 x) (dotProduct_frameDeriv_of_unit hq hq1 · x), hs]

variable [T2Space M] [SigmaCompactSpace M] {ρ ρ' f : M → C₇}

omit [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- The part of order zero at a combination of three configurations. -/
private theorem linearizationField_combination (a b : ℝ) :
    linearizationField he u (fun x => (1 - a - b) • ρ x + a • ρ' x + b • f x) =
      fun x => (1 - a - b) • linearizationField he u ρ x + a • linearizationField he u ρ' x +
        b • linearizationField he u f x := by
  funext x
  simp only [linearizationField, map_add, map_smul]
  module

/-- The triangle of the parameters of three configurations. -/
private def triangle : Set (ℝ × ℝ) := convexHull ℝ {(0, 0), (1, 0), (0, 1)}

/-- The parity does not change along a turned edge of a triangle of operators with a gap. -/
private theorem negOnePow_eq_of_triangle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {j : X →L[ℝ] 𝓗} {S : ℝ × ℝ → X →L[ℝ] 𝓗} {g : ℝ} (hg : 0 < g)
    (hS : ContinuousOn S triangle) (hgap : ∀ p ∈ triangle, SpectralFlow.GapResolvent j (S p) g)
    (heven : Even (SpectralFlow.segmentFlow j S (0, 0) (1, 0))) :
    (SpectralFlow.segmentFlow j S (0, 0) (0, 1)).negOnePow =
      (SpectralFlow.segmentFlow j S (1, 0) (0, 1)).negOnePow := by
  rw [← SpectralFlow.GapResolvent.segmentFlow_add (convex_convexHull ℝ _) hS hg hgap
    (subset_convexHull ℝ _ (by simp)) (y := ((1 : ℝ), (0 : ℝ))) (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp)), Int.negOnePow_add, Int.negOnePow_even _ heven, one_mul]

omit [SigmaCompactSpace M] in
/-- The edge of turned configurations. -/
private theorem even_edge
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i q x‖ ≤ B) (hD : MemLp (defectTerm he q) ∞ (frameVolume e))
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hρ' : MemLp (linearizationField he u ρ') ∞ (frameVolume e))
    (ht : IsTurnedPiece he u q ρ) (ht' : IsTurnedPiece he u q ρ')
    {S : ℝ × ℝ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hS : ∀ s : ℝ, S (s, 0) = boundedLinearization he u (fun x => (1 - s) • ρ x + s • ρ' x)
        (memLp_linearizationField_segment hρ hρ' s) +
      fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he)
    (hSc : Continuous S) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ p ∈ triangle, SpectralFlow.GapResolvent (tripleIncl he) (S p) g) :
    Even (SpectralFlow.segmentFlow (tripleIncl he) S (0, 0) (1, 0)) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ((s, 0) : ℝ × ℝ) ∈ triangle := fun s hs => by
    have h := (convex_convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ))).lineMap_mem
      (subset_convexHull ℝ _ (by simp : ((0 : ℝ), (0 : ℝ)) ∈ _))
      (subset_convexHull ℝ _ (by simp : ((1 : ℝ), (0 : ℝ)) ∈ _)) hs
    simpa [lineMap_apply_module, triangle] using h
  have h1 : SpectralFlow.segmentFlow (tripleIncl he) S (0, 0) (1, 0) =
      SpectralFlow.segmentFlow (tripleIncl he) (fun s : ℝ => boundedLinearization he u
        (fun x => (1 - s) • ρ x + s • ρ' x) (memLp_linearizationField_segment hρ hρ' s) +
        fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he) 0 1 :=
    SpectralFlow.segmentFlow_congr _ fun t => by
      rw [show lineMap ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) t = (t, (0 : ℝ)) by
        simp [lineMap_apply_module], hS, lineMap_apply_ring', sub_zero, mul_one, add_zero]
  rw [h1]
  exact even_segmentFlow_turned hu hq hq1 hdn hdq hD (convex_Icc 0 1)
    (fun s => memLp_linearizationField_segment hρ hρ' s)
    (fun s _ => ht.combination ht' (1 - s) s)
    ((hSc.comp (continuous_id.prodMk continuous_const)).continuousOn.congr fun s _ => (hS s).symm)
    hg (fun s hs => hS s ▸ hgap _ (hmem s hs)) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The operator depends only on the configuration. -/
private theorem boundedLinearization_congr {c c' : M → C₇} (h : c = c')
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hc' : MemLp (linearizationField he u c') ∞ (frameVolume e)) :
    boundedLinearization he u c hc = boundedLinearization he u c' hc' := by
  subst h
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
/-- The operator at an affine combination of three configurations. -/
private theorem boundedLinearization_combination
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hρ' : MemLp (linearizationField he u ρ') ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e)) (a b : ℝ)
    (hm : MemLp (linearizationField he u fun x => (1 - a - b) • ρ x + a • ρ' x + b • f x) ∞
      (frameVolume e)) :
    boundedLinearization he u (fun x => (1 - a - b) • ρ x + a • ρ' x + b • f x) hm =
      (1 - a - b) • boundedLinearization he u ρ hρ + a • boundedLinearization he u ρ' hρ' +
        b • boundedLinearization he u f hf := by
  unfold boundedLinearization
  rw [fieldMulL_combination (V := V₈) (W := TripleSpace) hρ hρ' hf a b hm
    (congrFun (linearizationField_combination a b))]
  exact sum_combination _ _ _ _ _ a b

omit [T2Space M] [SigmaCompactSpace M] in
/-- The operators over the parameters of three configurations, with the faded defect. -/
private theorem operator_combination (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hρ' : MemLp (linearizationField he u ρ') ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    {A : M → TripleSpace →L[ℝ] TripleSpace} (hA : MemLp A ∞ (frameVolume e)) (a b : ℝ)
    (hm : MemLp (linearizationField he u fun x => (1 - a - b) • ρ x + a • ρ' x + b • f x) ∞
      (frameVolume e)) :
    boundedLinearization he u (fun x => (1 - a - b) • ρ x + a • ρ' x + b • f x) hm +
        fieldMulL (frameVolume e) (fun x => (1 - b) • A x) (memLp_smul hA (1 - b)) ∘L
          tripleIncl he =
      (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he) +
        a • ((boundedLinearization he u ρ' hρ' + fieldMulL (frameVolume e) A hA ∘L tripleIncl he) -
          (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he)) +
        b • (boundedLinearization he u f hf -
          (boundedLinearization he u ρ hρ + fieldMulL (frameVolume e) A hA ∘L tripleIncl he)) := by
  rw [fieldMulL_smul (V := TripleSpace) (W := TripleSpace) hA (1 - b)]
  exact combination_eq (boundedLinearization_combination hρ hρ' hf a b hm)

/-- **The parity does not depend on the turned start.** -/
theorem pieceParity_eq_of_turned (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq1 : ∀ x, q x ⬝ᵥ q x = 1) {B : ℝ}
    (hdn : ∀ i x, ‖frameDeriv e i (direction he u) x‖ ≤ B)
    (hdq : ∀ i x, ‖frameDeriv e i q x‖ ≤ B) (hD : MemLp (defectTerm he q) ∞ (frameVolume e))
    {R : ℝ} (hR : ∀ x, R < τ x → defectTerm he q x = 0) {σ : ℝ} (hσ : σ ≠ 0)
    (hρ : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hρ' : MemLp (linearizationField he u ρ') ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hρl : Tendsto ρ (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hρ'l : Tendsto ρ' (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (hfl : Tendsto f (comap τ atTop) (𝓝 ((σ : ℍ[ℝ]), 0)))
    (ht : IsTurnedPiece he u q ρ) (ht' : IsTurnedPiece he u q ρ') :
    pieceParity he u (defectTerm he q) ρ f = pieceParity he u (defectTerm he q) ρ' f := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have hm : ∀ p : ℝ × ℝ, MemLp (linearizationField he u fun x =>
      (1 - p.1 - p.2) • ρ x + p.1 • ρ' x + p.2 • f x) ∞ (frameVolume e) := fun p =>
    memLp_combination (V := V₈) (W := TripleSpace) hρ hρ' hf (linearizationField_combination _ _)
  have hAs : ∀ p : ℝ × ℝ, MemLp (fun x => (1 - p.2) • defectTerm he q x) ∞ (frameVolume e) :=
    fun p => memLp_smul hD (1 - p.2)
  set S : ℝ × ℝ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) := fun p =>
    boundedLinearization he u (fun x => (1 - p.1 - p.2) • ρ x + p.1 • ρ' x + p.2 • f x) (hm p) +
      fieldMulL (frameVolume e) (fun x => (1 - p.2) • defectTerm he q x) (hAs p) ∘L tripleIncl he
    with hSdef
  have hSeq := fun p : ℝ × ℝ => operator_combination hρ hρ' hf hD p.1 p.2 (hm p)
  have hSc : Continuous S := by
    simp only [hSdef, hSeq]
    fun_prop
  obtain ⟨g, hg, hgap⟩ := exists_forall_gapResolvent_perturbed h hu
    (Set.Finite.isCompact_convexHull ℝ (by simp : ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)).Finite))
    hm (σ := fun _ => σ) (fun _ _ => hσ) (fun p _ => by
      have hl := ((hρl.const_smul (1 - p.1 - p.2)).add (hρ'l.const_smul p.1)).add
        (hfl.const_smul p.2)
      rwa [← add_smul, ← add_smul, show 1 - p.1 - p.2 + p.1 + p.2 = 1 by ring, one_smul] at hl)
    hAs (fun p _ x v w => inner_smul_symm (inner_defectTerm hq hq1 x) (1 - p.2) v w)
    (fun p _ => ⟨R, fun x hx => smul_eq_zero_of_eq (hR x hx) (1 - p.2)⟩) hSc.continuousOn
  have hkey := negOnePow_eq_of_triangle hg hSc.continuousOn hgap
    (even_edge hu hq hq1 hdn hdq hD hρ hρ' ht ht' (fun s => ?_) hSc hg hgap)
  swap
  · exact (hSeq (s, 0)).trans (combination_edge
      ((boundedLinearization_congr (funext fun x => by simp) _ (hm (s, 0))).trans
        (boundedLinearization_combination hρ hρ' hf s 0 (hm (s, 0)))))
  rw [pieceParity_eq hρ hf hD, pieceParity_eq hρ' hf hD]
  refine (congrArg Int.negOnePow ?_).trans (hkey.trans (congrArg Int.negOnePow ?_))
  · refine SpectralFlow.segmentFlow_congr _ fun t => ?_
    rw [show lineMap (0 : ℝ) 1 t = t by simp [lineMap_apply_ring'],
      show lineMap ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) t = ((0 : ℝ), t) by
        simp [lineMap_apply_module]]
    exact ((hSeq (0, t)).trans (combination_side _ _ _ t).1).symm
  · refine SpectralFlow.segmentFlow_congr _ fun t => ?_
    rw [show lineMap (0 : ℝ) 1 t = t by simp [lineMap_apply_ring'],
      show lineMap ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) t = (1 - t, t) by
        simp [lineMap_apply_module]]
    exact (hSeq (1 - t, t)).trans (combination_side _ _ _ t).2

end SeibergWitten.Cylinder

end
