/-
Algebraic properties of sums of chart integrals of a differential form.
-/
import Canon.Lemmas.Manifold.Integral.Basic

/-!
# Linearity, orientation reversal and positivity for sums of chart integrals

* `Manifold.chartSum_neg_orientation`: reversing the orientation changes the sign.
* `Manifold.chartSum_smul`, `Manifold.chartSum_add`: linearity in the form.
* `Manifold.chartSum_eq_finsum_abs`, `Manifold.chartSum_nonneg`: for a real form which is
  nonnegative on the bases that define the orientation, the sum of chart integrals is the sum of
  the integrals of the absolute values of its coefficients, and is nonnegative.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

/-- Reversing the orientation changes the sign of a basis. -/
theorem frameSign_neg_basis {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    [DecidableEq ι] (o : _root_.Orientation ℝ V ι) (b : Basis ι ℝ V) :
    frameSign (-o) b = -frameSign o b := by
  have hne : b.orientation ≠ -b.orientation := Ray.ne_neg_self _
  rcases b.orientation_eq_or_eq_neg o with ho | ho
  · rw [frameSign_basis_of_eq (b := b) ho.symm,
      frameSign_basis_of_ne (b := b) (by rw [ho]; exact hne)]
  · rw [frameSign_basis_of_ne (b := b) (o := o) (by rw [ho]; exact hne),
      frameSign_basis_of_eq (b := b) (o := -o) (by rw [ho]; exact (neg_neg b.orientation).symm)]
    simp

/-- **A positive form is a density.**  Let `f` be an alternating form of top degree on a real
vector space of positive dimension, nonnegative on the bases that define the orientation `o`.
Then the sign of a family of vectors for `o` times the value of `f` on this family is the
absolute value of this value. -/
theorem frameSign_mul_eq_abs {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (hn : 0 < n) (hV : finrank ℝ V = n) (o : _root_.Orientation ℝ V (Fin n))
    (f : V [⋀^Fin n]→ₗ[ℝ] ℝ) (hf : ∀ b : Basis (Fin n) ℝ V, b.orientation = o → 0 ≤ f b)
    (v : Fin n → V) : frameSign o v * f v = |f v| := by
  by_cases hv : LinearIndependent ℝ v
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let b : Basis (Fin n) ℝ V := basisOfLinearIndependentOfCardEqFinrank hv (by simp [hV])
    have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hv _
    rw [← hb]
    by_cases ho : b.orientation = o
    · rw [frameSign_basis_of_eq ho, one_mul, abs_of_nonneg (hf b ho)]
    · rw [frameSign_basis_of_ne ho]
      have ho' : o = -b.orientation :=
        (b.orientation_eq_or_eq_neg o).resolve_left fun h => ho h.symm
      let i₀ : Fin n := ⟨0, hn⟩
      have h1 := hf (b.unitsSMul (Function.update 1 i₀ (-1)))
        (by rw [Basis.orientation_neg_single, ho'])
      have hcoe : ⇑(b.unitsSMul (Function.update 1 i₀ (-1))) =
          fun i => ((Function.update (1 : Fin n → ℝˣ) i₀ (-1) i : ℝˣ) : ℝ) • b i := by
        funext i
        exact Basis.unitsSMul_apply ..
      have hprod : ∏ i, ((Function.update (1 : Fin n → ℝˣ) i₀ (-1) i : ℝˣ) : ℝ) = -1 := by
        rw [Fintype.prod_eq_single i₀ fun j hj => by simp [Function.update_of_ne hj]]
        simp
      have h2 : f (b.unitsSMul (Function.update 1 i₀ (-1))) = -f b := by
        rw [hcoe]
        refine (f.toMultilinearMap.map_smul_univ _ _).trans ?_
        rw [hprod]
        simp
      rw [h2] at h1
      rw [abs_of_nonpos (by linarith)]
      ring
  · rw [f.map_linearDependent v hv, mul_zero, abs_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In the domain of a chart, reversing the orientation changes the sign of the coordinate frame
of the chart, for any basis of the model space. -/
theorem frameSign_neg_tangentCoordChange (o : Orientation I M)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) {c x : M} (hx : x ∈ (extChartAt I c).source) :
    frameSign ((-o).toFun x) (fun i => tangentCoordChange I c x x (b i)) =
      -frameSign (o.toFun x) (fun i => tangentCoordChange I c x x (b i)) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := b
  have hdet := det_tangentCoordChange_ne_zero I hx
  have h1 := frameSign_comp_basis (V := TangentSpace I x) (o.toFun x) b'
    ((tangentCoordChange I c x x : E →L[ℝ] E) : E →ₗ[ℝ] E) hdet
  have h2 := frameSign_comp_basis (V := TangentSpace I x) ((-o).toFun x) b'
    ((tangentCoordChange I c x x : E →L[ℝ] E) : E →ₗ[ℝ] E) hdet
  have h3 : frameSign ((-o).toFun x) b' = -frameSign (o.toFun x) b' :=
    frameSign_neg_basis (o.toFun x) b'
  exact (h2.trans (by rw [h3, mul_neg])).trans (congrArg Neg.neg h1.symm)

variable [MeasurableSpace E] [BorelSpace E]

/-- **Reversing the orientation changes the sign** of a sum of chart integrals. -/
theorem chartSum_neg_orientation (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) (μ : Measure E) {ι : Type*} (ρ : ι → M → ℝ)
    (c : ι → M) :
    chartSum I (-o) α h b μ ρ c = -chartSum I o α h b μ ρ c := by
  unfold chartSum
  rw [← finsum_neg_distrib]
  refine finsum_congr fun i => ?_
  rw [← MeasureTheory.integral_neg]
  refine setIntegral_congr_fun (measurableSet_extChartAt_target I (c i)) fun y hy => ?_
  have hx := (extChartAt I (c i)).map_target hy
  show (_ * frameSign ((-o).toFun _) _) • _ = -((_ * frameSign (o.toFun _) _) • _)
  rw [frameSign_neg_tangentCoordChange I o b hx, mul_neg, neg_smul]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A sum of chart integrals is homogeneous in the form. -/
theorem chartSum_smul (o : Orientation I M) {k : ℕ} (r : ℝ)
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) (μ : Measure E) {ι : Type*} (ρ : ι → M → ℝ)
    (c : ι → M) :
    chartSum I o (fun x => r • α x) h b μ ρ c = r • chartSum I o α h b μ ρ c := by
  unfold chartSum
  rw [smul_finsum]
  refine finsum_congr fun i => ?_
  rw [← MeasureTheory.integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact smul_comm _ _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The sum of two forms which are continuous in charts is continuous in charts. -/
theorem ContinuousInCharts.add {k : ℕ} {α β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F}
    (hα : ContinuousInCharts I α) (hβ : ContinuousInCharts I β) :
    ContinuousInCharts I (fun x => α x + β x) :=
  fun c v => (hα c v).add (hβ c v)

/-- **A sum of chart integrals over a partition of unity is additive** on forms of top degree
which are continuous in charts and vanish outside a compact set. -/
theorem chartSum_add (o : Orientation I M) {k : ℕ}
    {α β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (hαc : IsCompact (closure {x | α x ≠ 0})) (hβ : ContinuousInCharts I β)
    (hβc : IsCompact (closure {x | β x ≠ 0})) (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) {ι : Type*} (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source) :
    chartSum I o (fun x => α x + β x) h b b.addHaar (fun i => ⇑(ρ i)) c =
      chartSum I o α h b b.addHaar (fun i => ⇑(ρ i)) c +
        chartSum I o β h b b.addHaar (fun i => ⇑(ρ i)) c := by
  have hDα := hasCompactSupport_formDensity I o hαc h b
  have hDβ := hasCompactSupport_formDensity I o hβc h b
  have hcα := isContinuousDensity_formDensity I o hα h b
  have hcβ := isContinuousDensity_formDensity I o hβ h b
  rw [chartSum_eq_finsum_chartIntegral, chartSum_eq_finsum_chartIntegral,
    chartSum_eq_finsum_chartIntegral]
  have hfin : ∀ {D : M → F}, HasCompactSupport D →
      (support fun i => chartIntegral I b.addHaar D (c i) (ρ i)).Finite := by
    intro D hD
    refine (ρ.locallyFinite.finite_nonempty_inter_compact hD).subset fun i hi => ?_
    by_contra hne
    apply hi
    refine chartIntegral_eq_zero I b.addHaar D (c i) _ fun x => ?_
    by_contra hx
    push Not at hx
    exact hne ⟨x, hx.1, subset_tsupport D hx.2⟩
  rw [← finsum_add_distrib (hfin hDα) (hfin hDβ)]
  refine finsum_congr fun i => ?_
  unfold chartIntegral
  have hadd := MeasureTheory.integral_add
    (integrableOn_chart I b.addHaar hDα hcα (c i) (ρ i).continuous (hρ i))
    (integrableOn_chart I b.addHaar hDβ hcβ (c i) (ρ i).continuous (hρ i))
  refine Eq.trans ?_ hadd
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show _ • formDensity I o (fun x => α x + β x) h b _ = _ • _ + _ • _
  rw [← smul_add]
  congr 1
  simp only [formDensity]
  rw [← smul_add]
  rfl

omit [BorelSpace E] in
/-- **The integral of a positive form is the integral of its density.**  Let `α` be a real form
of top degree on a manifold of positive dimension which is nonnegative on the bases of the
tangent spaces that define the orientation.  Then a sum of chart integrals of `α` is the sum of
the integrals of the absolute values of its coefficients on the coordinate frames, in which the
orientation no longer appears. -/
theorem chartSum_eq_finsum_abs (o : Orientation I M) (hE : 0 < finrank ℝ E) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (h : k = finrank ℝ E)
    (hα : ∀ (x : M) (v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
      v.orientation = o.toFun x → 0 ≤ α x (fun i => v (Fin.cast h i)))
    (b : Basis (Fin (finrank ℝ E)) ℝ E) (μ : Measure E) {ι : Type*} (ρ : ι → M → ℝ)
    (c : ι → M) :
    chartSum I o α h b μ ρ c =
      ∑ᶠ i, ∫ y in (extChartAt I (c i)).target,
        ρ i ((extChartAt I (c i)).symm y) *
          |α ((extChartAt I (c i)).symm y) (fun j =>
            tangentCoordChange I (c i) ((extChartAt I (c i)).symm y)
              ((extChartAt I (c i)).symm y) (b (Fin.cast h j)))| ∂μ := by
  unfold chartSum
  refine finsum_congr fun i => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show (ρ i ((extChartAt I (c i)).symm y) * _) • α ((extChartAt I (c i)).symm y) _ =
    ρ i ((extChartAt I (c i)).symm y) * |α ((extChartAt I (c i)).symm y) _|
  generalize (extChartAt I (c i)).symm y = x
  have hfin : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have key := @frameSign_mul_eq_abs (TangentSpace I x) _ _ hfin (finrank ℝ E) hE rfl (o.toFun x)
    ((α x).toAlternatingMap.domDomCongr (finCongr h)) (fun v hv => hα x v hv)
    (fun j => tangentCoordChange I (c i) x x (b j))
  rw [smul_eq_mul, mul_assoc]
  exact congrArg (fun t : ℝ => ρ i x * t) key

omit [BorelSpace E] in
/-- A sum of chart integrals, with nonnegative weights, of a real form of top degree which is
nonnegative on the bases that define the orientation is nonnegative. -/
theorem chartSum_nonneg (o : Orientation I M) (hE : 0 < finrank ℝ E) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (h : k = finrank ℝ E)
    (hα : ∀ (x : M) (v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
      v.orientation = o.toFun x → 0 ≤ α x (fun i => v (Fin.cast h i)))
    (b : Basis (Fin (finrank ℝ E)) ℝ E) (μ : Measure E) {ι : Type*} (ρ : ι → M → ℝ)
    (hρ : ∀ i x, 0 ≤ ρ i x) (c : ι → M) :
    0 ≤ chartSum I o α h b μ ρ c := by
  rw [chartSum_eq_finsum_abs I o hE α h hα b μ ρ c]
  exact finsum_nonneg fun i => integral_nonneg fun y => mul_nonneg (hρ i _) (abs_nonneg _)

end Manifold
