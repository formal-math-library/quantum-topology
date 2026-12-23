/-
Contour integrals of the currents of a Yangian module.
-/
import Canon.Lemmas.Checks.QuantumGroup.YangianContours

/-!
# Contour integrals of the currents of a Yangian module

On a finite-dimensional module the generators `x^±_{i,r}` act by the integrals
`ħ⁻¹ ∮ u^r x^±_i(u) du` along closed curves that enclose the poles of `x^±_i(u)`.

The functor of Gautam and Toledano Laredo is given by integrals along curves that enclose the poles
of `x^±_i(u)` and none of their translates by nonzero integers.  There are such curves for every `i`
if and only if the module is non-congruent.

## Main results

* `QuantumGroup.Yangian.ContourModes.map_x_eq_curveIntegral`
* `QuantumGroup.Yangian.ContourModes.isNonCongruentModule_iff_exists_encloses`
-/

noncomputable section

open Filter Topology Finset LinearRecurrence
open Checks.PathResidues Checks.SeriesValue Checks.YangianContours QuantumGroup.GTL

namespace QuantumGroup.Yangian.ContourModes

/-- The terms of a rational series are the sums of the residues of `z ^ r` times its value. -/
theorem eventually_sum_circleIntegral {c : ℕ → ℂ} {Q : Finset ℂ} {K : ℕ} (hc : IsAdapted c Q K)
    (r : ℕ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ p ∈ Q, (2 * Real.pi * Complex.I)⁻¹ *
      ∮ z in C(p, ε), z ^ r * RationalSeries.value c z = c r := by
  have h (p : ℂ) (hp : p ∈ Q) := hc.eventually_circleIntegral_value (ContinuousLinearMap.mul ℂ ℂ)
    one_ne_zero hp (f := fun z => z ^ r) (analyticAt_id.fun_pow r)
  filter_upwards [Q.eventually_all.2 h] with ε hε
  rw [hc.apply_eq_sum r]
  refine sum_congr rfl fun p hp => ?_
  have := hε p hp
  simp only [one_mul, div_one, smul_eq_mul, ContinuousLinearMap.mul_apply'] at this
  rw [this]
  refine sum_congr rfl fun n _ => ?_
  have hj := jet_eval_smul (Polynomial.X ^ r) (1 : ℂ) p n
  simp only [Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, mul_one] at hj
  rw [hj, Polynomial.taylor_apply, Polynomial.X_pow_comp, Polynomial.coeff_X_add_C_pow, mul_comm,
    smul_eq_mul, mul_comm, mul_comm (p ^ _)]

/-- **The terms of a rational series are contour integrals.** The curves enclose the poles of the
series. -/
theorem map_eq_curveIntegral {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M}
    (hc : ∃ g : Polynomial ℂ, g ≠ 0 ∧ IsGeneratingPoly g c) {ι : Type*} [Fintype ι] {a : ι → ℂ}
    {γ : ∀ j, Path (a j) (a j)} {A B : Set ℂ} (h : Encloses γ A B)
    (hA : RationalSeries.poles c ⊆ A) (L : M →ₗ[ℂ] ℂ) (r : ℕ) :
    L (c r) = (2 * Real.pi * Complex.I)⁻¹ *
      ∑ j, ∫ᶜ z in γ j, form (fun z => z ^ r * L (RationalSeries.value c z)) z := by
  obtain ⟨P, K, had, hP⟩ := exists_isAdapted hc
  set F : ℂ → ℂ := fun z => z ^ r * L (RationalSeries.value c z)
  have hF : ∀ z ∉ RationalSeries.poles c, AnalyticAt ℂ F z := fun z hz =>
    (analyticAt_id.fun_pow r).fun_mul (analyticAt_map_value hc L hz)
  obtain ⟨ε, h₁, h₂, h₃⟩ := ((eventually_sum_circleIntegral (had.map L) r).and
    ((P.eventually_all.2 fun p _ => eventually_sphere_disjoint P p).and
      (h.eventually_finsum (F := F) (hP ▸ P.finite_toSet) Set.finite_empty hA (Set.empty_subset B)
        (fun z hz => (hF z fun h => hz (.inl h)).differentiableAt)
        fun z _ => (analyticAt_id.meromorphicAt.fun_pow r).fun_mul
          (meromorphicAt_map_value hc L z)))).exists
  rw [← h₃, ← h₁, ← hP, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p hp => congrArg _ ?_
  obtain ⟨h0, hε⟩ := h₂ p hp
  refine circleIntegral.integral_congr h0.le fun z hz => ?_
  have hzP := hε z (Metric.sphere_subset_closedBall hz) (Metric.ne_of_mem_sphere hz h0.ne')
  simp only [F]
  rw [had.value_eq hzP, map_evalSeq, (had.map L).value_eq hzP]

/-- **Curves and non-congruent sets.** A finite set is non-congruent if and only if there are closed
curves that enclose it and none of its translates by nonzero integers. -/
theorem isNonCongruent_iff_exists_encloses {P : Set ℂ} (hP : P.Finite) :
    Complex.IsNonCongruent P ↔
      ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (γ : ∀ j, Path (a j) (a j)),
        Encloses γ P {z | ∃ p ∈ P, ∃ n : ℤ, n ≠ 0 ∧ p + n = z} := by
  refine ⟨fun h => ?_, fun ⟨ι, _, a, γ, h⟩ p hp q hq n hn => by_contra fun h0 => ?_⟩
  · have hclosed : IsClosed {z : ℂ | ∃ p ∈ P, ∃ n : ℤ, n ≠ 0 ∧ p + n = z} := by
      have he : {z : ℂ | ∃ p ∈ P, ∃ n : ℤ, n ≠ 0 ∧ p + n = z} =
          ⋃ p ∈ P, Homeomorph.addLeft p '' ((↑) '' {n : ℤ | n ≠ 0}) := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_image, exists_exists_and_eq_and, exists_prop]
        rfl
      rw [he]
      exact hP.isClosed_biUnion fun p _ => (Homeomorph.addLeft p).isClosedMap _ <|
        Complex.isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete _)
    obtain ⟨ε, hε⟩ := (eventually_encloses (A := hP.toFinset) hclosed (by
      rw [Set.Finite.coe_toFinset]
      exact Set.disjoint_left.2 fun q hq ⟨p, hp, n, hn, e⟩ =>
        hn (h q hq p hp n (by rw [← e, add_sub_cancel_left])))).exists
    rw [Set.Finite.coe_toFinset] at hε
    exact ⟨_, inferInstance, _, _, hε⟩
  · have h1 := h.sum_eq p hp
    rw [h.sum_eq_zero p ⟨q, hq, n, h0, by rw [← hn, add_sub_cancel]⟩] at h1
    exact Complex.two_pi_I_ne_zero h1.symm

section Yangian

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]

/-- **The generator `x^±_{i,r}` is `ħ⁻¹ ∮ u^r x^±_i(u) du`**, along any closed curves that enclose
the poles of `x^±_i(u)`. -/
theorem map_x_eq_curveIntegral (hħ : ħ ≠ 0) {ι : Type*} [Fintype ι] {a : ι → ℂ}
    {γ : ∀ j, Path (a j) (a j)} {A B : Set ℂ} (h : Encloses γ A B) (L : Module.End ℂ V →ₗ[ℂ] ℂ)
    (r : ℕ) {s : Bool} {i : I} (hA : xPoles C ħ V s i ⊆ A) :
    L (xOp C ħ V s i r) = ħ⁻¹ * ((2 * Real.pi * Complex.I)⁻¹ *
      ∑ j, ∫ᶜ z in γ j, form (fun z => z ^ r * L (xField C ħ V s i z)) z) := by
  rw [xPoles, RationalSeries.poles_const_smul hħ] at hA
  have key := map_eq_curveIntegral (exists_isGeneratingPoly_xOp s i) h hA (ħ • L) r
  simp only [LinearMap.smul_apply, smul_eq_mul] at key
  simp only [xField, map_smul, smul_eq_mul]
  rw [← key, inv_mul_cancel_left₀ hħ]

/-- **The curves of the functor exist for the non-congruent modules.** These are the curves that
enclose the poles of `x^±_i(u)` and none of their translates by nonzero integers. -/
theorem isNonCongruentModule_iff_exists_encloses (hħ : ħ ≠ 0) :
    IsNonCongruentModule C ħ V ↔ ∀ s i,
      ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (γ : ∀ j, Path (a j) (a j)),
        Encloses γ (xPoles C ħ V s i)
          {z | ∃ p ∈ xPoles C ħ V s i, ∃ n : ℤ, n ≠ 0 ∧ p + n = z} := by
  refine (and_iff_right ‹FiniteDimensional ℂ V›).trans (forall₂_congr fun s i => ?_)
  refine isNonCongruent_iff_exists_encloses ?_
  rw [xPoles, RationalSeries.poles_const_smul hħ]
  exact finite_poles (exists_isGeneratingPoly_xOp s i)

end Yangian

end QuantumGroup.Yangian.ContourModes
