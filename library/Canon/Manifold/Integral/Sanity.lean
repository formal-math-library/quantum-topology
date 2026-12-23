/-
Tests for the integral of a differential form over an oriented manifold.
-/
import Canon.Manifold.Integral
import Canon.Lemmas.Manifold.Integral.ModelSpace
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.Circle
import Canon.Lemmas.Manifold.Integral.RealLine
import Canon.Lemmas.Manifold.Integral.PreservesPullback
import Canon.Lemmas.Manifold.Integral.SumBoundary
import Canon.Lemmas.FieldTheory.BVBFV.PointIntegral

/-!
# Tests for `Manifold.integral`

* Conventions and algebra: a form of the wrong degree has integral zero; the integral changes
  sign with the orientation; it is homogeneous, and additive on forms which are continuous in
  charts and vanish outside a compact set.
* The choices are harmless: for such forms the integral is given by the same sum of chart
  integrals for every partition of unity subordinate to chart domains and every basis of the
  model space, and by one integral through any parametrization of almost all of the manifold.
* Positivity and densities: a real form which is nonnegative on the bases that define the
  orientation has the integral of its density, which is nonnegative; for a real form `α` which
  does not change sign, `∫ |α| = |∫ α|`; through a parametrization of almost all of the manifold
  the integral of such a form is the integral of the absolute value of its coefficient.
* Values: on a vector space the integral of `f dx₁ ∧ ⋯ ∧ dxₙ` is the Lebesgue integral of `f`;
  the form `max 0 (1 - |x|) dx` on the real line has integral `1`, and `-1` for the other
  orientation; on the unit circle the integral of `f dθ` is `∫ t in -π..π, f (exp (i t))`, so
  that of `dθ` is `2π`.
* A manifold with boundary: on a closed half-space the integral is the Lebesgue integral over
  the open half-space; on the closed half-line `max 0 (1 - |x|) dx` has integral `1 / 2`.
* A closed manifold: on the flat torus `ℝᵐ / ℤᵐ` the integral is the Lebesgue integral over the
  unit cube of the pull-back; the torus has volume one; the integral of an exterior derivative
  is zero (Stokes' formula).
* Maps and sums: an orientation-preserving diffeomorphism carries the integral of a form to the
  integral of its pull-back; integrals over disjoint unions add up.
* Dimension zero: over two points with the signs `+` and `-` the integral of a function is the
  difference of its values.
* The helpers: signs of frames, coordinate frames, continuity in charts.
-/

namespace Manifold

open scoped Manifold ContDiff Topology Real
open Module MeasureTheory Set Function

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convention: the integral of a form whose degree is not the dimension of the manifold is
zero. -/
theorem integral_of_degree_ne (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k ≠ finrank ℝ E) :
    integral I o α = 0 :=
  dif_neg h

/-- Reversing the orientation changes the sign of the integral. -/
theorem integral_neg_orientation (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) :
    integral I (-o) α = -integral I o α := by
  by_cases h : k = finrank ℝ E
  · unfold integral
    rw [dif_pos h, dif_pos h]
    exact chartSum_neg_orientation I o α h (finBasis ℝ E) (finBasis ℝ E).addHaar
      (fun c => ⇑((chartPartition I M).1 c)) id
  · rw [integral_of_degree_ne I _ α h, integral_of_degree_ne I o α h, neg_zero]

/-- The integral is homogeneous. -/
theorem integral_smul (o : Orientation I M) {k : ℕ} (r : ℝ)
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) :
    integral I o (fun x => r • α x) = r • integral I o α := by
  by_cases h : k = finrank ℝ E
  · unfold integral
    rw [dif_pos h, dif_pos h]
    exact chartSum_smul I o r α h (finBasis ℝ E) (finBasis ℝ E).addHaar
      (fun c => ⇑((chartPartition I M).1 c)) id
  · rw [integral_of_degree_ne I o _ h, integral_of_degree_ne I o α h, smul_zero]

/-- The integral of the zero form is zero. -/
theorem integral_zero (o : Orientation I M) (k : ℕ) :
    integral I o (fun x => (0 : TangentSpace I x [⋀^Fin k]→L[ℝ] F)) = 0 := by
  have h := integral_smul I o (0 : ℝ) (fun x => (0 : TangentSpace I x [⋀^Fin k]→L[ℝ] F))
  simp only [zero_smul] at h
  exact h

/-- The integral is additive on forms which are continuous in charts and vanish outside a
compact set. -/
theorem integral_add (o : Orientation I M) {k : ℕ}
    {α β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (hαc : IsCompact (closure {x | α x ≠ 0})) (hβ : ContinuousInCharts I β)
    (hβc : IsCompact (closure {x | β x ≠ 0})) :
    integral I o (fun x => α x + β x) = integral I o α + integral I o β := by
  by_cases h : k = finrank ℝ E
  · unfold integral
    rw [dif_pos h, dif_pos h, dif_pos h]
    exact chartSum_add I o hα hαc hβ hβc h (finBasis ℝ E) (chartPartition I M).1.toPartitionOfUnity
      id (chartPartition_isSubordinate I)
  · rw [integral_of_degree_ne I o _ h, integral_of_degree_ne I o α h,
      integral_of_degree_ne I o β h, add_zero]

/-- **The choices are harmless.**  For a form of top degree which is continuous in charts and
vanishes outside a compact set, the integral is the sum of chart integrals written with any
partition of unity `ρ` whose functions have their supports in chart domains, any choice `c` of
these charts, and any basis `b` of the model space, with the Lebesgue measure of `b`. -/
theorem integral_eq_finsum_chart (o : Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (hαc : IsCompact (closure {x | α x ≠ 0})) (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) {ι : Type*} (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source) :
    integral I o α = ∑ᶠ i, ∫ y in (extChartAt I (c i)).target,
      (ρ i ((extChartAt I (c i)).symm y) *
          frameSign (o.toFun ((extChartAt I (c i)).symm y)) (fun j =>
            tangentCoordChange I (c i) ((extChartAt I (c i)).symm y)
              ((extChartAt I (c i)).symm y) (b j))) •
        α ((extChartAt I (c i)).symm y) (fun j =>
          tangentCoordChange I (c i) ((extChartAt I (c i)).symm y)
            ((extChartAt I (c i)).symm y) (b (Fin.cast h j))) ∂b.addHaar := by
  unfold integral
  rw [dif_pos h]
  have h1 := chartSum_eq_of_partition I o hα hαc h (finBasis ℝ E)
    (chartPartition I M).1.toPartitionOfUnity id (chartPartition_isSubordinate I) ρ c hρ
  have h2 := chartSum_basis I o α h b (finBasis ℝ E) (fun i => ⇑(ρ i)) c
  exact h1.trans h2

/-- **Integration through a parametrization.**  Let `g` be a map from the model vector space to
the manifold which is differentiable and injective on a measurable set `U`, and whose image
`g '' U` fills the manifold up to a set which is negligible in every chart.  Then the integral
of a form `α` of top degree, continuous in charts and vanishing outside a compact set, is the
integral over `U` of the coefficient of the pull-back of `α` on a basis `b`, with the sign of
the image of `b` under the derivative of `g` for the orientation. -/
theorem integral_eq_setIntegral_of_parametrization (o : Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (hαc : IsCompact (closure {x | α x ≠ 0})) (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) {g : E → M} {U : Set E} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U)
    (hnull : ∀ x : M,
      b.addHaar ((extChartAt I x).target \ (extChartAt I x).symm ⁻¹' (g '' U)) = 0) :
    integral I o α = ∫ z in U,
      frameSign (o.toFun (g z)) (fun i => mfderiv 𝓘(ℝ, E) I g z (b i)) •
        α (g z) (fun i => mfderiv 𝓘(ℝ, E) I g z (b (Fin.cast h i))) ∂b.addHaar := by
  unfold integral
  rw [dif_pos h]
  have h1 := chartSum_basis I o α h b (finBasis ℝ E)
    (fun c => ⇑((chartPartition I M).1 c)) id
  have h2 := chartSum_eq_setIntegral_of_parametrization I o hα hαc h b
    (chartPartition I M).1.toPartitionOfUnity id (chartPartition_isSubordinate I) hU hg hinj hnull
  exact h1.trans h2

/-- On a compact manifold the integral is additive on smooth forms. -/
theorem integral_add_of_isSmoothForm [CompactSpace M] (o : Orientation I M) {k : ℕ}
    {α β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : IsSmoothForm I α)
    (hβ : IsSmoothForm I β) :
    integral I o (fun x => α x + β x) = integral I o α + integral I o β :=
  integral_add I o hα.continuousInCharts isClosed_closure.isCompact hβ.continuousInCharts
    isClosed_closure.isCompact

/-- **The integral over a compact manifold is well defined.**  On a compact manifold, possibly
with boundary, the integral of a form of top degree which is continuous in charts is the sum of
chart integrals written with any partition of unity whose functions have their supports in
chart domains, any choice of these charts, and any basis of the model space. -/
theorem integral_eq_finsum_chart_of_compactSpace [CompactSpace M] (o : Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (h : k = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E) {ι : Type*}
    (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source) :
    integral I o α = ∑ᶠ i, ∫ y in (extChartAt I (c i)).target,
      (ρ i ((extChartAt I (c i)).symm y) *
          frameSign (o.toFun ((extChartAt I (c i)).symm y)) (fun j =>
            tangentCoordChange I (c i) ((extChartAt I (c i)).symm y)
              ((extChartAt I (c i)).symm y) (b j))) •
        α ((extChartAt I (c i)).symm y) (fun j =>
          tangentCoordChange I (c i) ((extChartAt I (c i)).symm y)
            ((extChartAt I (c i)).symm y) (b (Fin.cast h j))) ∂b.addHaar :=
  integral_eq_finsum_chart I o hα isClosed_closure.isCompact h b ρ c hρ

/-- **The integral of a positive form is the integral of its density.**  On a manifold of
positive dimension, let `α` be a real form of top degree which is nonnegative on the bases of
the tangent spaces that define the orientation.  Then the integral of `α` is the sum, over the
partition of unity, of the integrals of the absolute values of its coefficients on the
coordinate frames: the integral of the density `|α|`, in which the orientation no longer
appears. -/
theorem integral_eq_finsum_abs (o : Orientation I M) (hE : 0 < finrank ℝ E) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (h : k = finrank ℝ E)
    (hα : ∀ (x : M) (v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
      v.orientation = o.toFun x → 0 ≤ α x (fun i => v (Fin.cast h i))) :
    integral I o α = ∑ᶠ c : M, ∫ y in (extChartAt I c).target,
      (chartPartition I M).1 c ((extChartAt I c).symm y) *
        |α ((extChartAt I c).symm y)
          (fun i => chartFrame I c ((extChartAt I c).symm y) (Fin.cast h i))|
      ∂(finBasis ℝ E).addHaar := by
  unfold integral
  rw [dif_pos h]
  exact chartSum_eq_finsum_abs I o hE α h hα (finBasis ℝ E) (finBasis ℝ E).addHaar
    (fun c => ⇑((chartPartition I M).1 c)) id

/-- **Positivity.**  On a manifold of positive dimension, a real form of top degree which is
nonnegative on the bases of the tangent spaces that define the orientation has a nonnegative
integral; for the opposite orientation its integral is nonpositive. -/
theorem integral_nonneg (o : Orientation I M) (hE : 0 < finrank ℝ E) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (h : k = finrank ℝ E)
    (hα : ∀ (x : M) (v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
      v.orientation = o.toFun x → 0 ≤ α x (fun i => v (Fin.cast h i))) :
    0 ≤ integral I o α ∧ integral I (-o) α ≤ 0 := by
  have h0 : 0 ≤ integral I o α := by
    unfold integral
    rw [dif_pos h]
    exact chartSum_nonneg I o hE α h hα (finBasis ℝ E) (finBasis ℝ E).addHaar
      (fun c => ⇑((chartPartition I M).1 c)) (fun c x => (chartPartition I M).1.nonneg c x) id
  refine ⟨h0, ?_⟩
  rw [integral_neg_orientation]
  linarith

/-- **Densities.**  On an oriented manifold of positive dimension, let `α` be a real form of
top degree which does not change sign: it is nonnegative on all the bases of the tangent spaces
that define the orientation, or nonpositive on all of them.  The integral of the density `|α|`
is the sum, over the partition of unity, of the integrals of the absolute values of the
coefficients of `α` on the coordinate frames; no orientation appears in it.  It is the absolute
value of the integral of `α`: `∫_M |α| = |∫_M α|`. -/
theorem finsum_abs_eq_abs_integral (o : Orientation I M) (hE : 0 < finrank ℝ E) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (h : k = finrank ℝ E)
    (hα : (∀ (x : M) (v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
        v.orientation = o.toFun x → 0 ≤ α x (fun i => v (Fin.cast h i))) ∨
      ∀ (x : M) (v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
        v.orientation = o.toFun x → α x (fun i => v (Fin.cast h i)) ≤ 0) :
    ∑ᶠ c : M, ∫ y in (extChartAt I c).target,
      (chartPartition I M).1 c ((extChartAt I c).symm y) *
        |α ((extChartAt I c).symm y)
          (fun i => chartFrame I c ((extChartAt I c).symm y) (Fin.cast h i))|
      ∂(finBasis ℝ E).addHaar = |integral I o α| := by
  rcases hα with hα | hα
  · rw [← integral_eq_finsum_abs I o hE α h hα, abs_of_nonneg (integral_nonneg I o hE α h hα).1]
  · have hneg : ∀ (x : M) (v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
        v.orientation = o.toFun x → 0 ≤ ((-1 : ℝ) • α x) (fun i => v (Fin.cast h i)) := by
      intro x v hv
      have := hα x v hv
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      linarith
    have h1 := integral_eq_finsum_abs I o hE (fun x => (-1 : ℝ) • α x) h hneg
    have h2 := (integral_nonneg I o hE (fun x => (-1 : ℝ) • α x) h hneg).1
    rw [integral_smul] at h1 h2
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_mul, one_mul, abs_neg]
      at h1 h2
    rw [← h1, abs_of_nonpos (by linarith)]

/-- **A positive form through a parametrization.**  Let `α` be a real form of top degree on a
manifold of positive dimension, continuous in charts, zero outside a compact set and nonnegative
on the bases that define the orientation, and let `g` parametrize almost all of the manifold.
Then the integral of `α` is the Lebesgue integral of the absolute value of the coefficient of the
pull-back of `α` by `g`, in which the orientation no longer appears: the integral of a volume
form is computed as a volume. -/
theorem integral_eq_setIntegral_abs_of_parametrization (o : Orientation I M)
    (hE : 0 < finrank ℝ E) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hα : ContinuousInCharts I α)
    (hαc : IsCompact (closure {x | α x ≠ 0})) (h : k = finrank ℝ E)
    (hpos : ∀ (x : M) (v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
      v.orientation = o.toFun x → 0 ≤ α x (fun i => v (Fin.cast h i)))
    (b : Basis (Fin (finrank ℝ E)) ℝ E) {g : E → M} {U : Set E} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U)
    (hnull : ∀ x : M,
      b.addHaar ((extChartAt I x).target \ (extChartAt I x).symm ⁻¹' (g '' U)) = 0) :
    integral I o α = ∫ z in U,
      |α (g z) (fun i => mfderiv 𝓘(ℝ, E) I g z (b (Fin.cast h i)))| ∂b.addHaar := by
  rw [integral_eq_setIntegral_of_parametrization I o hα hαc h b hU hg hinj hnull]
  refine setIntegral_congr_fun hU fun z _ => ?_
  have hfin : FiniteDimensional ℝ (TangentSpace I (g z)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  exact @frameSign_mul_eq_abs (TangentSpace I (g z)) _ _ hfin (finrank ℝ E) hE rfl
    (o.toFun (g z)) ((α (g z)).toAlternatingMap.domDomCongr (finCongr h))
    (fun v hv => hpos (g z) v hv) (fun j => mfderiv 𝓘(ℝ, E) I g z (b j))

end General

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The integral on a vector space is the Lebesgue integral.**  On a finite-dimensional real
vector space `E`, oriented by a basis `b`, the integral of a continuous form `α` of top degree
with compact support is the Lebesgue integral of its coefficient on `b`:
`∫ f dx₁ ∧ ⋯ ∧ dxₙ = ∫ f dx₁ ⋯ dxₙ`. -/
theorem integral_modelSpace (b : Basis (Fin (finrank ℝ E)) ℝ E) {k : ℕ}
    {α : E → E [⋀^Fin k]→L[ℝ] F} (hα : Continuous α) (hc : HasCompactSupport α)
    (h : k = finrank ℝ E) :
    integral 𝓘(ℝ, E) (Orientation.ofModel 𝓘(ℝ, E) b.orientation) α =
      ∫ z, α z (fun i => b (Fin.cast h i)) ∂b.addHaar := by
  unfold integral
  rw [dif_pos h]
  have h1 := chartSum_modelSpace (Orientation.ofModel 𝓘(ℝ, E) b.orientation) hα hc h b
    (finBasis ℝ E) (chartPartition 𝓘(ℝ, E) E).1.toPartitionOfUnity id
  refine h1.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
  show frameSign b.orientation b • _ = _
  rw [frameSign_basis_of_eq rfl, one_smul]

/-- On a vector space with the orientation opposite to that of the basis `b`, the integral is
minus the Lebesgue integral of the coefficient on `b`. -/
theorem integral_modelSpace_neg (b : Basis (Fin (finrank ℝ E)) ℝ E) {k : ℕ}
    {α : E → E [⋀^Fin k]→L[ℝ] F} (hα : Continuous α) (hc : HasCompactSupport α)
    (h : k = finrank ℝ E) :
    integral 𝓘(ℝ, E) (-Orientation.ofModel 𝓘(ℝ, E) b.orientation) α =
      -∫ z, α z (fun i => b (Fin.cast h i)) ∂b.addHaar := by
  have h1 := integral_neg_orientation 𝓘(ℝ, E) (M := E)
    (Orientation.ofModel 𝓘(ℝ, E) b.orientation) α
  rw [integral_modelSpace b hα hc h] at h1
  exact h1

end ModelSpace

section RealLine

/-- Value: the one-form `max 0 (1 - |x|) dx` on the real line, oriented by the basis `1`, has
integral `1`, the area under its graph. -/
theorem integral_tentForm_eq_one :
    integral 𝓘(ℝ, ℝ) (Orientation.ofModel 𝓘(ℝ, ℝ) realBasis.orientation) tentForm = 1 := by
  rw [integral_modelSpace realBasis continuous_tentForm hasCompactSupport_tentForm
    (finrank_self ℝ).symm]
  exact integral_tentForm_realBasis _

/-- Value: with the real line oriented by the basis `-1`, the same form has integral `-1`. -/
theorem integral_tentForm_eq_neg_one :
    integral 𝓘(ℝ, ℝ) (Orientation.ofModel 𝓘(ℝ, ℝ) realBasisNeg.orientation) tentForm = -1 := by
  rw [integral_modelSpace realBasisNeg continuous_tentForm hasCompactSupport_tentForm
    (finrank_self ℝ).symm]
  exact integral_tentForm_realBasisNeg _

/-- The integral is not identically zero, and it depends on the orientation. -/
theorem integral_tentForm_ne :
    integral 𝓘(ℝ, ℝ) (Orientation.ofModel 𝓘(ℝ, ℝ) realBasis.orientation) tentForm ≠
      integral 𝓘(ℝ, ℝ) (Orientation.ofModel 𝓘(ℝ, ℝ) realBasisNeg.orientation) tentForm := by
  rw [integral_tentForm_eq_one, integral_tentForm_eq_neg_one]
  norm_num

end RealLine

section Boundary

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A manifold with boundary.**  On the closed half-space `x₀ ≥ 0` of `ℝᵐ`, oriented by the
standard basis, the integral of a continuous form `α` of top degree with compact support is the
Lebesgue integral of its coefficient on the standard basis over the open half-space `x₀ > 0`:
the points of the boundary are points of the manifold, and they do not contribute. -/
theorem integral_halfSpace (m : ℕ) [NeZero m]
    {α : EuclideanHalfSpace m → EuclideanSpace ℝ (Fin m) [⋀^Fin m]→L[ℝ] F}
    (hα : Continuous α) (hc : HasCompactSupport α) :
    integral (𝓡∂ m) (Orientation.ofModel (𝓡∂ m) ((Orientation.euclidean m).toFun 0)) α =
      ∫ y in {y : EuclideanSpace ℝ (Fin m) | 0 < y 0},
        α ((𝓡∂ m).symm y) (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  unfold integral
  rw [dif_pos finrank_euclideanSpace_fin.symm]
  exact chartSum_halfSpace m hα hc (finBasis ℝ (EuclideanSpace ℝ (Fin m)))
    (chartPartition (𝓡∂ m) (EuclideanHalfSpace m)).1.toPartitionOfUnity id

/-- **The half-line.**  On the closed half-line `x ≥ 0`, a manifold with boundary, oriented by
the direction of increasing `x`, the integral of the one-form `f dx`, for a continuous function
`f` with compact support, is the integral of `f` over the half-line. -/
theorem integral_halfLine {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {α : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ∀ (x : EuclideanHalfSpace 1) (v : EuclideanSpace ℝ (Fin 1)),
      α x ![v] = f (x.1 0) * v 0) :
    integral (𝓡∂ 1) (Orientation.ofModel (𝓡∂ 1) ((Orientation.euclidean 1).toFun 0)) α =
      ∫ t in Ioi (0 : ℝ), f t := by
  unfold integral
  rw [dif_pos finrank_euclideanSpace_fin.symm]
  exact chartSum_halfLine hf hc hα (finBasis ℝ (EuclideanSpace ℝ (Fin 1)))
    (chartPartition (𝓡∂ 1) (EuclideanHalfSpace 1)).1.toPartitionOfUnity id

/-- Value: on the closed half-line the one-form `max 0 (1 - |x|) dx` has integral `1 / 2`, half
of its integral over the real line. -/
theorem integral_halfLine_tent
    {α : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ∀ (x : EuclideanHalfSpace 1) (v : EuclideanSpace ℝ (Fin 1)),
      α x ![v] = max 0 (1 - |x.1 0|) * v 0) :
    integral (𝓡∂ 1) (Orientation.ofModel (𝓡∂ 1) ((Orientation.euclidean 1).toFun 0)) α =
      1 / 2 := by
  have hf : Continuous fun x : ℝ => max 0 (1 - |x|) :=
    continuous_const.max (continuous_const.sub continuous_abs)
  have hc : HasCompactSupport fun x : ℝ => max 0 (1 - |x|) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun x hx => ?_
    by_contra hx'
    apply hx
    have h : 1 - |x| ≤ 0 := by
      by_contra h
      push Not at h
      have := abs_lt.1 (by linarith : |x| < 1)
      exact hx' ⟨this.1.le, this.2.le⟩
    exact max_eq_left h
  rw [integral_halfLine hf hc hα, integral_tent_Ioi]

end Boundary

section Torus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A closed manifold: the flat torus.**  On the torus `ℝᵐ / ℤᵐ` with its standard
orientation, the integral of a form `α` of top degree whose pull-back to `ℝᵐ` is continuous is
the Lebesgue integral over the unit cube `[0, 1)ᵐ` of the coefficient of the pull-back on the
standard basis. -/
theorem integral_flatTorus (m : ℕ)
    {α : (q : FlatTorus m) → TangentSpace (𝓡 m) q [⋀^Fin m]→L[ℝ] F}
    (hα : Continuous (FlatTorus.pullback α)) :
    integral (𝓡 m) (FlatTorus.orientation m) α =
      ∫ z in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
        FlatTorus.pullback α z (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  unfold integral
  rw [dif_pos finrank_euclideanSpace_fin.symm]
  exact chartSum_flatTorus m hα (finBasis ℝ (EuclideanSpace ℝ (Fin m)))
    (chartPartition (𝓡 m) (FlatTorus m)).1.toPartitionOfUnity id
    (chartPartition_isSubordinate (𝓡 m))

/-- Value: the flat torus has volume one: the integral of a constant form of top degree is its
value on the standard basis. -/
theorem integral_flatTorus_const [CompleteSpace F] (m : ℕ)
    (c : EuclideanSpace ℝ (Fin m) [⋀^Fin m]→L[ℝ] F) :
    integral (𝓡 m) (FlatTorus.orientation m) (fun _ : FlatTorus m => c) =
      c (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  rw [integral_flatTorus m (α := fun _ : FlatTorus m => c) continuous_const]
  show ∫ _ in {z : EuclideanSpace ℝ (Fin m) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
    c (fun i => EuclideanSpace.single i (1 : ℝ)) = _
  rw [setIntegral_const, measureReal_def, volume_unitCube, ENNReal.toReal_one, one_smul]

/-- **Stokes' formula on a closed manifold.**  On the flat torus the integral of the exterior
derivative of a smooth form is zero. -/
theorem integral_flatTorus_extDeriv {m k : ℕ}
    {β : (q : FlatTorus m) → TangentSpace (𝓡 m) q [⋀^Fin k]→L[ℝ] F}
    (hβ : IsSmoothForm (𝓡 m) β) :
    integral (𝓡 m) (FlatTorus.orientation m) (extDeriv (𝓡 m) β) = 0 := by
  by_cases hk : k + 1 = m
  · subst hk
    have hsm : ContDiff ℝ ∞ (FlatTorus.pullback β) := (FlatTorus.isSmoothForm_iff β).1 hβ
    have hcont : Continuous (FlatTorus.pullback (extDeriv (𝓡 (k + 1)) β)) := by
      rw [FlatTorus.pullback_extDeriv]
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ
        (EuclideanSpace ℝ (Fin (k + 1))) F).continuous.comp (hsm.continuous_fderiv (by simp))
    rw [integral_flatTorus (k + 1) hcont, FlatTorus.pullback_extDeriv]
    exact setIntegral_unitCube_extDeriv (hsm.of_le (by simp))
      (fun z j => FlatTorus.pullback_eq_of_proj_eq β (FlatTorus.proj_add_single_one z j)) _
  · exact integral_of_degree_ne (𝓡 m) _ _ (fun h => hk (h.trans finrank_euclideanSpace_fin))

end Torus

section Circle

/-- **The integral over the circle.**  Let `η` be a one-form on the unit circle, with the
counterclockwise orientation, whose value on the velocity of the rotation `t ↦ x * exp (i t)` is
a continuous function `f`, that is `η = f dθ`.  Then the integral of `η` over the circle is
`∫ t in -π..π, f (exp (i t))`. -/
theorem integral_circle (f : Circle → ℝ) (hf : Continuous f)
    (η : (x : Circle) → TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hη : ∀ x, η x (fun _ => Surface.circleTangent x) = f x) :
    integral (𝓡 1) Surface.circleOrientation η = ∫ t in (-π)..π, f (Circle.exp t) := by
  have hη' : η = fun x => f x • circleAngleForm x := by
    funext x
    rw [← hη x]
    exact eq_smul_circleAngleForm x (η x)
  have hk : 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1)) := finrank_euclideanSpace_fin.symm
  rw [hη']
  unfold integral
  rw [dif_pos hk]
  exact chartSum_circle f hf hk (finBasis ℝ (EuclideanSpace ℝ (Fin 1)))
    (chartPartition (𝓡 1) Circle).1.toPartitionOfUnity id (chartPartition_isSubordinate (𝓡 1))

/-- Value: the angular form `dθ` of the circle, which is `1` on the velocity of the rotation,
has integral `2π` for the counterclockwise orientation. -/
theorem integral_circle_angleForm (η : (x : Circle) → TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hη : ∀ x, η x (fun _ => Surface.circleTangent x) = 1) :
    integral (𝓡 1) Surface.circleOrientation η = 2 * π := by
  rw [integral_circle (fun _ => 1) continuous_const η hη]
  simp
  ring

/-- Value: for the clockwise orientation the integral of `dθ` is `-2π`. -/
theorem integral_circle_angleForm_neg
    (η : (x : Circle) → TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hη : ∀ x, η x (fun _ => Surface.circleTangent x) = 1) :
    integral (𝓡 1) (-Surface.circleOrientation) η = -(2 * π) := by
  rw [integral_neg_orientation, integral_circle_angleForm η hη]

/-- Value: a Fourier mode: the integral of `Re x · dθ = cos θ dθ` over the circle is zero. -/
theorem integral_circle_re (η : (x : Circle) → TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hη : ∀ x : Circle, η x (fun _ => Surface.circleTangent x) = (x : ℂ).re) :
    integral (𝓡 1) Surface.circleOrientation η = 0 := by
  rw [integral_circle (fun x : Circle => (x : ℂ).re)
    (Complex.continuous_re.comp continuous_subtype_val) η hη]
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

end Circle

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E H'}

/-- **Invariance under diffeomorphisms.**  For an orientation-preserving diffeomorphism `Φ` from
a manifold `N` without boundary onto `M` and a smooth form `α` of compact support on `M`, the
integral of the pull-back `Φ* α` over `N` is the integral of `α` over `M`. -/
theorem integral_pullback_diffeomorph [I.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    [SigmaCompactSpace N]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
    [SigmaCompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : N ≃ₘ^∞⟮I, I'⟯ M) {o : Orientation I N} {o' : Orientation I' M} (hΦ : o.Preserves o' Φ)
    {k : ℕ} {α : (x : M) → TangentSpace I' x [⋀^Fin k]→L[ℝ] F} (hα : IsSmoothForm I' α)
    (hc : IsCompact (closure {x | α x ≠ 0})) :
    integral I o (pullback I I' Φ α) = integral I' o' α :=
  integral_pullback_of_preserves_of_isCompact I.range_eq_univ Φ hΦ hα hc

/-- The integral over a disjoint union of two compact manifolds is the sum of the integrals over
the two. -/
theorem integral_disjointUnion
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M'] [T2Space M']
    [CompactSpace M'] (o : Orientation I M) (o' : Orientation I M') {k : ℕ}
    {α : (p : M ⊕ M') → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ} (hα : ContinuousInCharts I α) :
    integral I (o.sum o') α =
      integral I o (pullback I I Sum.inl α) + integral I o' (pullback I I Sum.inr α) :=
  integral_sum_pullback o o' hα

end Maps

section Helpers

/-- The sign of a basis for its own orientation is `1`. -/
theorem frameSign_orientation_self {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) : frameSign b.orientation b = 1 :=
  frameSign_basis_of_eq rfl

/-- The sign of a basis for the orientation opposite to its own is `-1`. -/
theorem frameSign_neg_orientation_self {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) : frameSign (-b.orientation) b = -1 := by
  rw [frameSign_neg_basis, frameSign_basis_of_eq rfl]

/-- The sign of the image of a basis under an invertible linear map is the sign of the basis
times the sign of the determinant. -/
theorem frameSign_comp {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (o : _root_.Orientation ℝ V ι) (b : Basis ι ℝ V)
    (T : V →ₗ[ℝ] V) (hT : LinearMap.det T ≠ 0) :
    frameSign o (⇑T ∘ ⇑b) = SignType.sign (LinearMap.det T) * frameSign o b :=
  frameSign_comp_basis o b T hT

/-- Junk value: a family of vectors which is not a basis has sign `-1`; the zero family of a
space of positive dimension is one. -/
theorem frameSign_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (o : _root_.Orientation ℝ V ι) :
    frameSign o (0 : ι → V) = -1 := by
  unfold frameSign
  refine if_neg ?_
  rintro ⟨b, hb, -⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact b.ne_zero i (congrFun hb i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At its centre the coordinate frame of a chart is the chosen basis of the model space. -/
theorem chartFrame_self (c : M) : chartFrame I c c = finBasis ℝ E := by
  funext i
  exact tangentCoordChange_self (I := I) (mem_extChartAt_source (I := I) c)

/-- On the domain of a chart its coordinate frame is a basis of the tangent space. -/
theorem exists_basis_eq_chartFrame {c x : M} (hx : x ∈ (extChartAt I c).source) :
    ∃ B : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), ⇑B = chartFrame I c x := by
  have hdet := det_tangentCoordChange_ne_zero I hx
  exact ⟨(finBasis ℝ E).map (LinearMap.equivOfDetNeZero
    ((tangentCoordChange I c x x : E →L[ℝ] E) : E →ₗ[ℝ] E) hdet), rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Smooth forms are continuous in charts. -/
theorem continuousInCharts_of_isSmoothForm {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : IsSmoothForm I α) :
    ContinuousInCharts I α :=
  hα.continuousInCharts

omit [FiniteDimensional ℝ E] in
/-- On a vector space, a form is continuous in charts exactly when all its coefficients are
continuous functions. -/
theorem continuousInCharts_modelSpace_iff {k : ℕ} {α : E → E [⋀^Fin k]→L[ℝ] F} :
    ContinuousInCharts 𝓘(ℝ, E) (M := E) α ↔ ∀ v : Fin k → E, Continuous fun x => α x v := by
  have key : ∀ (c x : E) (v : Fin k → E),
      α x (fun i => tangentCoordChange 𝓘(ℝ, E) c x x (v i)) = α x v := by
    intro c x v
    congr 1
    funext i
    rw [tangentCoordChange_modelSpace_eq_id]
    rfl
  constructor
  · intro h v
    have h1 := h (0 : E) v
    rw [extChartAt_source, chartAt_self_eq] at h1
    exact (continuousOn_univ.1 h1).congr fun x => key 0 x v
  · intro h c v
    exact ((h v).congr fun x => (key c x v).symm).continuousOn

/-- Something that fails: the form `sign x • dx` on the real line is not continuous in
charts. -/
theorem not_continuousInCharts_sign :
    ¬ ContinuousInCharts 𝓘(ℝ, ℝ) (M := ℝ) (fun x : ℝ =>
      (SignType.sign x : ℝ) • ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
        (ContinuousLinearMap.id ℝ ℝ)) := by
  intro h
  have h1 := continuousInCharts_modelSpace_iff.1 h (fun _ => 1)
  have h2 : Continuous fun x : ℝ => (SignType.sign x : ℝ) := by
    refine h1.congr fun x => ?_
    simp
  have h3 := (h2.tendsto 0).comp (tendsto_nhdsWithin_of_tendsto_nhds
    (f := fun x : ℝ => x) (s := Ioi (0 : ℝ)) Filter.tendsto_id)
  have h4 : Filter.Tendsto (fun x : ℝ => (SignType.sign x : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [sign_pos (mem_Ioi.1 hx)]
    rfl
  have h5 := tendsto_nhds_unique h3 h4
  simp at h5

end Helpers

section Points

/-- **Dimension zero.**  The integral of a function over two points, the first with the sign `+`
and the second with the sign `-`, is the difference of its values. -/
theorem integral_two_points
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)))
    (α : (p : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) →
      TangentSpace (𝓡 0) p [⋀^Fin 0]→L[ℝ] ℝ) :
    integral (𝓡 0) ((Orientation.ofModel (𝓡 0) b.orientation).sum
        (-Orientation.ofModel (𝓡 0) b.orientation)) α =
      α (Sum.inl 0) ![] - α (Sum.inr 0) ![] := by
  have hb : ∀ v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0))) → EuclideanSpace ℝ (Fin 0),
      v = b := fun v => funext fun i => Subsingleton.elim _ _
  let _ : Fintype (EuclideanSpace ℝ (Fin 0)) := Fintype.ofSubsingleton 0
  rw [integral_eq_sum_of_dim_zero, Fintype.sum_sum_type, Fintype.sum_subsingleton _ 0,
    Fintype.sum_subsingleton _ 0, sub_eq_add_neg]
  have h1 : frameSign b.orientation b = 1 := frameSign_orientation_self b
  have h2 : frameSign (-b.orientation) b = -1 := frameSign_neg_orientation_self b
  congr 1
  · refine Eq.trans ?_ (one_mul _)
    congr 1
    rw [← h1]
    exact congrArg (frameSign b.orientation) (hb _)
  · refine Eq.trans ?_ (neg_one_mul _)
    congr 1
    rw [← h2]
    exact congrArg (frameSign (-b.orientation)) (hb _)

end Points

end Manifold
