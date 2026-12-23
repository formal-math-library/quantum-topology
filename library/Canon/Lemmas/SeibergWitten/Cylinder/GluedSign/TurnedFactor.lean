/-
The sign of a glued configuration on a closed manifold: the turn parity times the pieces.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedSign.EndPieces
import Canon.Lemmas.SeibergWitten.TurnDefect.Parity

/-!
# The glued factor

On closed manifolds with longer and longer necks the segment from a turned configuration with the
whole turn defect to a configuration without defect is compared with such segments on the pieces.
So for long necks the sign of the configuration is the turn parity times the product of the
parities of the pieces.

## Main definitions and results

* `SeibergWitten.Cylinder.defectTerm`: the turn defect as a field of order zero.
* `SeibergWitten.Cylinder.perturbedSegment`: segments of perturbed operators.
* `SeibergWitten.Cylinder.eventually_negOnePow_segmentFlow_glued_segment`: their sign rule.
* `SeibergWitten.Cylinder.mul_norm_tripleIncl_le_perturbedSegment`: the bound on necks.
* `SeibergWitten.Cylinder.eventually_monopoleSign_glued_turned`: the rule.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion RealInnerProductSpace Matrix
open Set Filter Manifold Quaternion MeasureTheory Module AffineMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

attribute [local instance] holderTriple_four fact_one_le_four

/-- An essentially bounded segment of fields of linear maps. -/
private theorem memLp_segment {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F G : X → V →L[ℝ] W} (hF : MemLp F ∞ μ) (hG : MemLp G ∞ μ) (s : ℝ) :
    MemLp (fun x => (1 - s) • F x + s • G x) ∞ μ :=
  MemLp.add (MemLp.const_smul (F := V →L[ℝ] W) hF (1 - s))
    (MemLp.const_smul (F := V →L[ℝ] W) hG s)

/-- A scaled essentially bounded field of linear maps. -/
private theorem memLp_scaled {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : X → V →L[ℝ] W} (hF : MemLp F ∞ μ) (s : ℝ) : MemLp (fun x => s • F x) ∞ μ :=
  MemLp.const_smul (F := V →L[ℝ] W) hF s

/-- A continuous field of linear maps on a compact space is bounded. -/
private theorem memLp_continuous {X V W : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [SecondCountableTopologyEither X (V →L[ℝ] W)] {F : X → V →L[ℝ] W} (hF : Continuous F) :
    MemLp F ∞ μ :=
  hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Segments of near points are near. -/
private theorem norm_segment_sub_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a a' b b' : W} {r : ℝ} (ha : ‖a' - a‖ ≤ r) (hb : ‖b' - b‖ ≤ r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖((1 - s) • a' + s • b') - ((1 - s) • a + s • b)‖ ≤ r := by
  calc ‖((1 - s) • a' + s • b') - ((1 - s) • a + s • b)‖
      = ‖(1 - s) • (a' - a) + s • (b' - b)‖ := by
        congr 1
        module
    _ ≤ (1 - s) * r + s * r := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1]
        exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hs.2))
          (mul_le_mul_of_nonneg_left hb hs.1)
    _ = r := by ring

/-- Multiplication by a segment of fields. -/
private theorem fieldMulL_segment {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F G : X → V →L[ℝ] W} (hF : MemLp F ∞ μ) (hG : MemLp G ∞ μ) (s : ℝ)
    (h : MemLp (fun x => (1 - s) • F x + s • G x) ∞ μ) :
    fieldMulL μ (fun x => (1 - s) • F x + s • G x) h =
      (1 - s) • fieldMulL μ F hF + s • fieldMulL μ G hG := by
  refine ContinuousLinearMap.ext fun J => Lp.ext ?_
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply]
  filter_upwards [coeFn_fieldMulL h J, coeFn_fieldMulL hF J, coeFn_fieldMulL hG J,
    Lp.coeFn_add ((1 - s) • fieldMulL μ F hF J) (s • fieldMulL μ G hG J),
    Lp.coeFn_smul (1 - s) (fieldMulL μ F hF J),
    Lp.coeFn_smul s (fieldMulL μ G hG J)] with x h1 h2 h3 h4 h5 h6
  rw [h4, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply, h1, h2, h3]
  simp

/-- Multiplication by a scaled field. -/
private theorem fieldMulL_scaled {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : X → V →L[ℝ] W} (hF : MemLp F ∞ μ) (s : ℝ) (h : MemLp (fun x => s • F x) ∞ μ) :
    fieldMulL μ (fun x => s • F x) h = s • fieldMulL μ F hF := by
  refine ContinuousLinearMap.ext fun J => Lp.ext ?_
  rw [_root_.smul_apply]
  filter_upwards [coeFn_fieldMulL h J, coeFn_fieldMulL hF J,
    Lp.coeFn_smul s (fieldMulL μ F hF J)] with x h1 h2 h3
  simp [h1, h2, h3]

/-- A segment in a product with the line. -/
private theorem lineMap_one_zero {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (a b : Y) (s : ℝ) :
    lineMap (a, (1 : ℝ)) (b, (0 : ℝ)) s = ((1 - s) • a + s • b, 1 - s) := by
  simp [lineMap_apply_module]

/-- Segments of sums of a fixed part and two parts of order zero. -/
private theorem sum_lineMap {X Y Y' Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (P : X →L[ℝ] Z) (a : X →L[ℝ] Y) (b : X →L[ℝ] Y')
    (S T : Y →L[ℝ] Z) (R : Y' →L[ℝ] Z) (s : ℝ) :
    P + ((1 - s) • S + s • T) ∘L a + ((1 - s) • R) ∘L b =
      lineMap (P + S ∘L a + R ∘L b) (P + T ∘L a) s := by
  ext v
  simp [lineMap_apply_module]
  module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Segment

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {f f' : M → C₇} {A : M → TripleSpace →L[ℝ] TripleSpace}

/-- The turn defect of `q` as a field of order zero on Euclidean triples. -/
def defectTerm (he : IsLocalFrameOn I E ∞ e univ) (q : M → Fin 3 → ℝ) (x : M) :
    TripleSpace →L[ℝ] TripleSpace :=
  (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L scaleFunction 2 ∘L turnDefect he q x ∘L
    scaleFunction 2 ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- The part of order zero is affine in the configuration. -/
theorem linearizationField_segment (s : ℝ) :
    linearizationField he u (fun x => (1 - s) • f x + s • f' x) =
      fun x => (1 - s) • linearizationField he u f x + s • linearizationField he u f' x := by
  funext x
  simp only [linearizationField, map_add, map_smul]
  module

omit [BoundarylessManifold I M] in
/-- A segment of bounded configurations is bounded. -/
theorem memLp_linearizationField_segment (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hf' : MemLp (linearizationField he u f') ∞ (frameVolume e)) (s : ℝ) :
    MemLp (linearizationField he u fun x => (1 - s) • f x + s • f' x) ∞ (frameVolume e) := by
  rw [linearizationField_segment]
  exact memLp_segment hf hf' s

/-- The segment from the operator of `f` perturbed by the field `A` to that of `f'`. -/
def perturbedSegment (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hf' : MemLp (linearizationField he u f') ∞ (frameVolume e))
    (hA : MemLp A ∞ (frameVolume e)) :
    ℝ → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  lineMap (boundedLinearization he u f hf + fieldMulL (frameVolume e) A hA ∘L tripleIncl he)
    (boundedLinearization he u f' hf')

omit [BoundarylessManifold I M] in
/-- The part of order zero of a segment. -/
private theorem fieldMulL_linearizationField_segment
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hf' : MemLp (linearizationField he u f') ∞ (frameVolume e)) (s : ℝ) :
    fieldMulL (frameVolume e) (linearizationField he u fun x => (1 - s) • f x + s • f' x)
      (memLp_linearizationField_segment hf hf' s) =
      (1 - s) • fieldMulL (frameVolume e) (linearizationField he u f) hf +
        s • fieldMulL (frameVolume e) (linearizationField he u f') hf' := by
  simp only [linearizationField_segment]
  exact fieldMulL_segment (V := V₈) (W := TripleSpace) hf hf' s _

/-- **The segment from a perturbed operator** to an unperturbed one, in the configurations. -/
theorem perturbed_lineMap (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hf' : MemLp (linearizationField he u f') ∞ (frameVolume e))
    (hA : MemLp A ∞ (frameVolume e)) (s : ℝ) :
    boundedLinearization he u (fun x => (1 - s) • f x + s • f' x)
        (memLp_linearizationField_segment hf hf' s) +
      fieldMulL (frameVolume e) (fun x => (1 - s) • A x) (memLp_scaled hA (1 - s)) ∘L
        tripleIncl he =
      perturbedSegment hf hf' hA s := by
  unfold boundedLinearization
  rw [fieldMulL_linearizationField_segment hf hf' s,
    fieldMulL_scaled (V := TripleSpace) (W := TripleSpace) hA (1 - s)]
  exact sum_lineMap _ _ _ _ _ _ s

/-- The operator of an `L⁴` configuration with a bounded representative. -/
theorem linearizationL_eq_boundedLinearization [T2Space M] [CompactSpace M] (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {p : Lp C₇ 4 (frameVolume e)} (hp : p =ᵐ[frameVolume e] f)
    (hfm : MemLp (linearizationField he u f) ∞ (frameVolume e)) :
    linearizationL hE he hu p = boundedLinearization he u f hfm := by
  refine ContinuousLinearMap.ext fun J => Lp.ext ?_
  filter_upwards [coeFn_linearizationL hE he hu p J, coeFn_boundedLinearization hfm J, hp]
    with x h1 h2 h3
  rw [h1, h2, h3]

/-- The defect acts through its field of order zero. -/
theorem defectL_eq_fieldMulL [T2Space M] [CompactSpace M] (hE : finrank ℝ E = 3)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    (hD : MemLp (defectTerm he q) ∞ (frameVolume e)) :
    defectL hE he hq = fieldMulL (frameVolume e) (defectTerm he q) hD ∘L tripleIncl he := by
  refine ContinuousLinearMap.ext fun J => Lp.ext ?_
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_defectL hE he hq J, coeFn_fieldMulL hD (tripleIncl he J),
    coeFn_tripleIncl he J] with x h1 h2 h3
  rw [h1, h2, h3]
  simp [defectTerm]

/-- The segment of operators with defect is the segment of perturbed operators. -/
theorem defectFamily_lineMap [T2Space M] [CompactSpace M]
    (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {q : M → Fin 3 → ℝ} (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    {p : Lp C₇ 4 (frameVolume e)} {c : Configuration he} {ρ : M → C₇}
    (hρ : p =ᵐ[frameVolume e] ρ) (hf : jetValueFour hE he C₇ c =ᵐ[frameVolume e] f)
    (hρm : MemLp (linearizationField he u ρ) ∞ (frameVolume e))
    (hfm : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hD : MemLp (defectTerm he q) ∞ (frameVolume e)) (s : ℝ) :
    defectFamily hE he hu hq (lineMap (p, (1 : ℝ)) (jetValueFour hE he C₇ c, (0 : ℝ)) s) =
      perturbedSegment hρm hfm hD s := by
  have h : ((1 - s) • p + s • jetValueFour hE he C₇ c : Lp C₇ 4 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => (1 - s) • ρ x + s • f x := by
    filter_upwards [Lp.coeFn_add ((1 - s) • p) (s • jetValueFour hE he C₇ c),
      Lp.coeFn_smul (1 - s) p, Lp.coeFn_smul s (jetValueFour hE he C₇ c), hρ, hf]
      with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5]
  refine Eq.trans ?_ (perturbed_lineMap hρm hfm hD s)
  rw [lineMap_one_zero, defectFamily,
    linearizationL_eq_boundedLinearization hE hu h (memLp_linearizationField_segment hρm hfm s),
    defectL_eq_fieldMulL hE hq hD, fieldMulL_scaled (V := TripleSpace) (W := TripleSpace) hD]
  rfl

/-- **The segment is bounded below on a neck** of parallel direction where both configurations
are near one constant spinor and the term of order zero vanishes. -/
theorem mul_norm_tripleIncl_le_perturbedSegment [T2Space M] [SigmaCompactSpace M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {U K : Set M} (hU : IsParallelRegion he u U) (hK : IsCompact K) (hKU : K ⊆ U) {r η : ℝ}
    (hr : MemLp (linearizationField he u fun _ => ((r : ℍ[ℝ]), 0)) ∞ (frameVolume e))
    (hf : MemLp (linearizationField he u f) ∞ (frameVolume e))
    (hf' : MemLp (linearizationField he u f') ∞ (frameVolume e))
    (hA : MemLp A ∞ (frameVolume e))
    (hclose : ∀ᵐ x ∂frameVolume e, x ∈ K →
      ‖f x - ((r : ℍ[ℝ]), 0)‖ ≤ η ∧ ‖f' x - ((r : ℍ[ℝ]), 0)‖ ≤ η ∧ A x = 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {J : ↥(frameSobolevJets V₈ he)}
    (hJ : J ∈ supportedJets he K) :
    (|r| / 2 - cutConstant * η) * ‖tripleIncl he J‖ ≤ ‖perturbedSegment hf hf' hA s J‖ := by
  rw [← perturbed_lineMap hf hf' hA s]
  refine mul_norm_tripleIncl_le_perturbed hu hU hK hKU hr _ (hclose.mono fun x hx hxK => ?_) _
    (hclose.mono fun x hx hxK => by
      rw [(hx hxK).2.2]
      exact ContinuousLinearMap.ext fun v => by simp) hJ
  obtain ⟨e1, e2, -⟩ := hx hxK
  have h := norm_segment_sub_le e1 e2 hs
  rwa [← add_smul, sub_add_cancel, one_smul] at h

end Segment

variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : α → Fin 3 → (x : M) → TangentSpace I x} {u : α → (x : M) → TangentSpace I x}
  {q : α → M → Fin 3 → ℝ}
  {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, TopologicalSpace (N i)]
  [∀ i, ChartedSpace H (N i)] [∀ i, IsManifold I ∞ (N i)] [∀ i, MeasurableSpace (N i)]
  [∀ i, BorelSpace (N i)] [∀ i, BoundarylessManifold I (N i)] [∀ i, SigmaCompactSpace (N i)]
  [∀ i, T2Space (N i)]
  {e' : ∀ i, Fin 3 → (x : N i) → TangentSpace I x}
  {he' : ∀ i, IsLocalFrameOn I E ∞ (e' i) univ} {u' : ∀ i, (x : N i) → TangentSpace I x}
  {q' : ∀ i, N i → Fin 3 → ℝ}
  {j : α → ∀ i, OpenPartialHomeomorph (N i) M} {d η : α → ℝ}
  {χ φ : α → ∀ i, N i → ℝ} {χ' φ' : α → ι → M → ℝ} {U : α → Set M} {ψ : α → M → ℝ}

/-- **The flow along glued segments** of perturbed operators on long necks. -/
theorem eventually_negOnePow_segmentFlow_glued_segment
    {he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ}
    (hu : ∀ n, ContMDiff I I.tangent ∞ (fun x => (⟨x, u n x⟩ : TangentBundle I M)) ∧
      ∀ x, u n x ≠ 0)
    (hu' : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, u' i x⟩ : TangentBundle I (N i))) ∧
      ∀ x, u' i x ≠ 0)
    (hj : ∀ n i, IsFrameIdentification (e' i) (e n) (j n i))
    (hdir : ∀ n i, ∀ x ∈ (j n i).source,
      direction (he' i) (u' i) x = direction (he n) (u n) (j n i x))
    (hU : ∀ n, IsOpen (U n))
    (hψ : ∀ n, IsSharedCutoff (e n) (OpenPartialHomeomorph.ofSet (U n) (hU n)) (d n) (ψ n) (ψ n))
    (hχ : ∀ n i, IsSharedCutoff (e n) (j n i) (d n) (χ n i) (χ' n i))
    (hsum : ∀ n y, (∑ i, χ' n i y ^ 2) + ψ n y ^ 2 = 1)
    (hφ : ∀ n i, IsSharedCutoff (e n) (j n i) (d n) (φ n i) (φ' n i))
    (hdisj : ∀ n i k, i ≠ k → ∀ y, φ' n i y * φ' n k y = 0)
    (hφlim : ∀ i, ∀ᵐ x ∂frameVolume (e' i), Tendsto (fun n => φ n i x) l (𝓝 1))
    (hd0 : ∀ n, 0 ≤ d n) (hη0 : ∀ n, 0 ≤ η n) (hd : Tendsto d l (𝓝 0)) (hη : Tendsto η l (𝓝 0))
    {ρ f : α → M → C₇} {A : α → M → TripleSpace →L[ℝ] TripleSpace}
    (hρ : ∀ n, MemLp (linearizationField (he n) (u n) (ρ n)) ∞ (frameVolume (e n)))
    (hf : ∀ n, MemLp (linearizationField (he n) (u n) (f n)) ∞ (frameVolume (e n)))
    (hA : ∀ n, MemLp (A n) ∞ (frameVolume (e n)))
    {ρ' f' : ∀ i, N i → C₇} {A' : ∀ i, N i → TripleSpace →L[ℝ] TripleSpace}
    (hρ' : ∀ i, MemLp (linearizationField (he' i) (u' i) (ρ' i)) ∞ (frameVolume (e' i)))
    (hf' : ∀ i, MemLp (linearizationField (he' i) (u' i) (f' i)) ∞ (frameVolume (e' i)))
    (hA' : ∀ i, MemLp (A' i) ∞ (frameVolume (e' i)))
    (hclose : ∀ᶠ n in l, ∀ i, ∀ᵐ y ∂frameVolume (e n),
      y ∈ (j n i).target → (χ' n i y ≠ 0 ∨ φ' n i y ≠ 0) →
        ‖ρ' i ((j n i).symm y) - ρ n y‖ ≤ η n ∧ ‖f' i ((j n i).symm y) - f n y‖ ≤ η n ∧
          A' i ((j n i).symm y) = A n y)
    {g : ℝ} (hg : 0 < g)
    (hneck : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ J : ↥(frameSobolevJets V₈ (he n)),
      (∀ᵐ y ∂frameVolume (e n), y ∉ tsupport (ψ n) → J.1 y = 0) →
        g * ‖tripleIncl (he n) J‖ ≤ ‖perturbedSegment (hρ n) (hf n) (hA n) s J‖)
    (hcr : ∀ n, ∃ g' > 0, ∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl (he n))
      (perturbedSegment (hρ n) (hf n) (hA n) s) g')
    (htr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, SpectralFlow.GapResolvent (tripleIncl (he' i))
      (perturbedSegment (hρ' i) (hf' i) (hA' i) s) g)
    (ht0 : ∀ i, Function.Injective (perturbedSegment (hρ' i) (hf' i) (hA' i) 0))
    (ht1 : ∀ i, Function.Injective (perturbedSegment (hρ' i) (hf' i) (hA' i) 1)) :
    ∀ᶠ n in l, (SpectralFlow.segmentFlow (tripleIncl (he n))
        (perturbedSegment (hρ n) (hf n) (hA n)) 0 1).negOnePow =
      ∏ i, (SpectralFlow.segmentFlow (tripleIncl (he' i))
        (perturbedSegment (hρ' i) (hf' i) (hA' i)) 0 1).negOnePow := by
  have hL := fun n s => perturbed_lineMap (hρ n) (hf n) (hA n) s
  have hL' := fun i s => perturbed_lineMap (hρ' i) (hf' i) (hA' i) s
  have hev := eventually_negOnePow_segmentFlow_glued_endPieces (he := he)
    (c := fun n s x => (1 - s) • ρ n x + s • f n x)
    (c' := fun s i x => (1 - s) • ρ' i x + s • f' i x)
    (A := fun n s x => (1 - s) • A n x) (A' := fun s i x => (1 - s) • A' i x)
    hu hu' hj hdir hU hψ hχ hsum hφ hdisj hφlim hd0 hη0 hd hη
    (fun n s => memLp_linearizationField_segment (hρ n) (hf n) s)
    (fun s i => memLp_linearizationField_segment (hρ' i) (hf' i) s)
    (fun n s => memLp_scaled (hA n) (1 - s)) (fun s i => memLp_scaled (hA' i) (1 - s))
    (hclose.mono fun n hn s hs i => (hn i).mono fun y hy h1 h2 =>
      norm_segment_sub_le (hy h1 h2).1 (hy h1 h2).2.1 hs)
    (hclose.mono fun n hn s _ i => (hn i).mono fun y hy h1 h2 => by rw [(hy h1 h2).2.2])
    hg
    (hneck.mono fun n hn s hs J hJ => by
      rw [hL]
      exact hn s hs J hJ)
    (fun n => (hcr n).imp fun g' h => ⟨h.1, fun s hs => (hL n s).symm ▸ h.2 s hs⟩)
    (fun n => lineMap_continuous.continuousOn.congr fun s _ => hL n s)
    (fun i => lineMap_continuous.continuousOn.congr fun s _ => hL' i s)
    (fun s hs i => (hL' i s).symm ▸ htr s hs i)
    (fun i => by rw [hL']; exact ht0 i)
    (fun i => by rw [hL']; exact ht1 i)
  refine hev.mono fun n hn => ?_
  simp only [hL, hL'] at hn
  exact hn

/-- **The sign of a glued configuration** on long necks is the turn parity times the signs of the
pieces. -/
theorem eventually_monopoleSign_glued_turned (hE : finrank ℝ E = 3)
    (he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ)
    (hu : ∀ n, ContMDiff I I.tangent ∞ (fun x => (⟨x, u n x⟩ : TangentBundle I M)) ∧
      ∀ x, u n x ≠ 0)
    (hq : ∀ n, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (q n)) (hq1 : ∀ n x, q n x ⬝ᵥ q n x = 1)
    (hu' : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, u' i x⟩ : TangentBundle I (N i))) ∧
      ∀ x, u' i x ≠ 0)
    (hj : ∀ n i, IsFrameIdentification (e' i) (e n) (j n i))
    (hdir : ∀ n i, ∀ x ∈ (j n i).source,
      direction (he' i) (u' i) x = direction (he n) (u n) (j n i x))
    (hU : ∀ n, IsOpen (U n))
    (hψ : ∀ n, IsSharedCutoff (e n) (OpenPartialHomeomorph.ofSet (U n) (hU n)) (d n) (ψ n) (ψ n))
    (hχ : ∀ n i, IsSharedCutoff (e n) (j n i) (d n) (χ n i) (χ' n i))
    (hsum : ∀ n y, (∑ i, χ' n i y ^ 2) + ψ n y ^ 2 = 1)
    (hφ : ∀ n i, IsSharedCutoff (e n) (j n i) (d n) (φ n i) (φ' n i))
    (hdisj : ∀ n i k, i ≠ k → ∀ y, φ' n i y * φ' n k y = 0)
    (hφlim : ∀ i, ∀ᵐ x ∂frameVolume (e' i), Tendsto (fun n => φ n i x) l (𝓝 1))
    (hd0 : ∀ n, 0 ≤ d n) (hη0 : ∀ n, 0 ≤ η n) (hd : Tendsto d l (𝓝 0)) (hη : Tendsto η l (𝓝 0))
    {p : ∀ n, Lp C₇ 4 (frameVolume (e n))} (hp : ∀ n, IsTurned (he n) (u n) (q n) (p n))
    {c : ∀ n, Configuration (he n)} {ρ f : α → M → C₇}
    (hρ : ∀ n, p n =ᵐ[frameVolume (e n)] ρ n)
    (hf : ∀ n, jetValueFour hE (he n) C₇ (c n) =ᵐ[frameVolume (e n)] f n)
    (hρc : ∀ n, Continuous (ρ n)) (hfc : ∀ n, Continuous (f n))
    {ρ' f' : ∀ i, N i → C₇}
    (hρ' : ∀ i, MemLp (linearizationField (he' i) (u' i) (ρ' i)) ∞ (frameVolume (e' i)))
    (hf' : ∀ i, MemLp (linearizationField (he' i) (u' i) (f' i)) ∞ (frameVolume (e' i)))
    (hD' : ∀ i, MemLp (defectTerm (he' i) (q' i)) ∞ (frameVolume (e' i)))
    (hclose : ∀ᶠ n in l, ∀ i, ∀ᵐ y ∂frameVolume (e n),
      y ∈ (j n i).target → (χ' n i y ≠ 0 ∨ φ' n i y ≠ 0) →
        ‖ρ' i ((j n i).symm y) - ρ n y‖ ≤ η n ∧ ‖f' i ((j n i).symm y) - f n y‖ ≤ η n ∧
          defectTerm (he' i) (q' i) ((j n i).symm y) = defectTerm (he n) (q n) y)
    {g : ℝ} (hg : 0 < g)
    (hneck : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ J : ↥(frameSobolevJets V₈ (he n)),
      (∀ᵐ y ∂frameVolume (e n), y ∉ tsupport (ψ n) → J.1 y = 0) →
        g * ‖tripleIncl (he n) J‖ ≤ ‖defectFamily hE (he n) (hu n) (hq n)
          (lineMap (p n, (1 : ℝ)) (jetValueFour hE (he n) C₇ (c n), (0 : ℝ)) s) J‖)
    (htr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, SpectralFlow.GapResolvent (tripleIncl (he' i))
      (perturbedSegment (hρ' i) (hf' i) (hD' i) s) g)
    (ht0 : ∀ i, Function.Injective (perturbedSegment (hρ' i) (hf' i) (hD' i) 0))
    (ht1 : ∀ i, Function.Injective (perturbedSegment (hρ' i) (hf' i) (hD' i) 1)) :
    ∀ᶠ n in l, monopoleSign (he n) (u n) (c n) =
      ((turnParity hE (he n) (hu n) (hq n) * ∏ i, (SpectralFlow.segmentFlow (tripleIncl (he' i))
        (perturbedSegment (hρ' i) (hf' i) (hD' i)) 0 1).negOnePow : ℤˣ) : ℤ) := by
  have hfin : ∀ n, IsFiniteMeasure (frameVolume (e n)) :=
    fun n => isFiniteMeasure_frameVolume (he n)
  have hD : ∀ n, MemLp (defectTerm (he n) (q n)) ∞ (frameVolume (e n)) := fun n => by
    have hc : Continuous (defectTerm (he n) (q n)) :=
      continuous_const.clm_comp (continuous_const.clm_comp
        ((continuous_turnDefect (he n) (hq n)).clm_comp continuous_const))
    exact memLp_continuous hc
  have hmem : ∀ n (F : M → C₇), Continuous F →
      MemLp (linearizationField (he n) (u n) F) ∞ (frameVolume (e n)) := fun n F hF =>
    memLp_continuous (continuous_linearizationField (hu n) hF)
  have hfam := fun n => defectFamily_lineMap hE (hu n) (hq n) (hρ n) (hf n) (hmem n _ (hρc n))
    (hmem n _ (hfc n)) (hD n)
  filter_upwards [eventually_negOnePow_segmentFlow_glued_segment hu hu' hj hdir hU hψ hχ hsum hφ
    hdisj hφlim hd0 hη0 hd hη (fun n => hmem n _ (hρc n)) (fun n => hmem n _ (hfc n)) hD hρ' hf'
    hD' hclose hg
    (hneck.mono fun n hn s hs J hJ => by
      rw [← hfam n s]
      exact hn s hs J hJ)
    (fun n => ⟨g, hg, fun s _ => by
      have := completeSpace_frameSobolevJets (V := V₈) (he n)
      rw [← hfam n s]
      exact (compactResolvent_defectFamily hE (he n) (hu n) (hq n) (hq1 n) _).gapResolvent g⟩)
    htr ht0 ht1] with n hn
  have hseg : SpectralFlow.segmentFlow (tripleIncl (he n)) (defectFamily hE (he n) (hu n) (hq n))
      (p n, 1) (jetValueFour hE (he n) C₇ (c n), 0) = SpectralFlow.segmentFlow (tripleIncl (he n))
        (perturbedSegment (hmem n _ (hρc n)) (hmem n _ (hfc n)) (hD n)) 0 1 :=
    SpectralFlow.segmentFlow_congr _ fun t => by
      rw [hfam n t, lineMap_apply_ring', sub_zero, mul_one, add_zero]
  rw [monopoleSign_eq_turnParity_mul hE (he n) (hu n) (hq n) (hq1 n) (hp n), hseg, hn]

end SeibergWitten.Cylinder
