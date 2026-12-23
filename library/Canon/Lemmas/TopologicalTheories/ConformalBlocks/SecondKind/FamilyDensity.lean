/-
Smooth families of maps and of holomorphic functions in the plane.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Dependence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Families in the plane

The Wirtinger derivatives of a smooth family of maps of the plane are smooth in parameter and point
together, and such maps with invertible differential are injective on one disc for the nearby
parameters.  The derivatives in the variable of a smooth family of holomorphic functions form smooth
families again.

## Main results

* `FarTopology.Beltrami.contDiffOn_wirtinger_param`: the Wirtinger derivatives.
* `FarTopology.Beltrami.exists_injOn`: injectivity on one disc.
* `FarTopology.Beltrami.contDiffOn_iteratedDeriv_param`: the derivatives in the variable.
-/

namespace FarTopology.Beltrami

open Complex StableMappingClass.Moduli Set Filter Metric
open scoped ContDiff Topology

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The slices of a smooth family of maps of the plane. -/
theorem contDiffAt_slice {T : P → ℂ → ℂ} {p : P} {z : ℂ}
    (hT : ContDiffAt ℝ ∞ (fun q : P × ℂ => T q.1 q.2) (p, z)) : ContDiffAt ℝ ∞ (T p) z :=
  hT.comp z (contDiffAt_const.prodMk contDiffAt_id)

/-- The derivative of a slice is the partial derivative of the family. -/
theorem fderiv_slice {T : P → ℂ → ℂ} {p : P} {z : ℂ}
    (hT : DifferentiableAt ℝ (fun q : P × ℂ => T q.1 q.2) (p, z)) (v : ℂ) :
    fderiv ℝ (T p) z v = fderiv ℝ (fun q : P × ℂ => T q.1 q.2) (p, z) (0, v) := by
  have h : HasFDerivAt (T p) ((fderiv ℝ (fun q : P × ℂ => T q.1 q.2) (p, z)).comp
      (ContinuousLinearMap.inr ℝ P ℂ)) z :=
    hT.hasFDerivAt.comp z (hasFDerivAt_prodMk_right p z)
  rw [h.fderiv]
  rfl

/-- The Wirtinger derivatives of a smooth family of maps of the plane are smooth in parameter and
point together. -/
theorem contDiffOn_wirtinger_param {T : P → ℂ → ℂ} {W : Set (P × ℂ)} (hW : IsOpen W)
    (hT : ContDiffOn ℝ ∞ (fun q : P × ℂ => T q.1 q.2) W) :
    ContDiffOn ℝ ∞ (fun q : P × ℂ => wirtinger (T q.1) q.2) W ∧
      ContDiffOn ℝ ∞ (fun q : P × ℂ => wirtingerBar (T q.1) q.2) W := by
  have h : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun q : P × ℂ => fderiv ℝ (T q.1) q.2 v) W := fun v => by
    refine ((hT.fderiv_of_isOpen hW (m := ∞) le_rfl).clm_apply
      (contDiffOn_const (c := ((0 : P), v)))).congr fun q hq => ?_
    exact fderiv_slice ((hT.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)) v
  exact ⟨((h 1).sub (contDiffOn_const.mul (h I))).div_const 2,
    ((h 1).add (contDiffOn_const.mul (h I))).div_const 2⟩

omit [NormedSpace ℝ P] in
/-- A cut-off times a function smooth on an open set containing its support is smooth. -/
theorem contDiff_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ g : E → ℂ}
    {C W : Set E} (hρ : ContDiff ℝ ∞ ρ) (hC : IsClosed C) (hCW : C ⊆ W) (hW : IsOpen W)
    (h0 : ∀ x ∉ C, ρ x = 0) (hg : ContDiffOn ℝ ∞ g W) : ContDiff ℝ ∞ fun x => ρ x * g x :=
  contDiff_iff_contDiffAt.2 fun x => by
    by_cases h : x ∈ W
    · exact hρ.contDiffAt.mul (hg.contDiffAt (hW.mem_nhds h))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds fun hx => h (hCW hx)] with y hy
      simp [h0 y hy]

/-- A bump function vanishes off its outer closed ball. -/
theorem bump_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    {c : E} (f : ContDiffBump c) {x : E} (hx : x ∉ closedBall c f.rOut) : (f x : ℂ) = 0 := by
  have h0 : f x = 0 := Function.notMem_support.1 fun h => hx (by
    rw [f.support_eq] at h
    exact ball_subset_closedBall h)
  rw [h0, ofReal_zero]

variable [FiniteDimensional ℝ P]

/-- A smooth family of maps of the plane whose Jacobian is not zero at a point, taken with the
parameter, has an invertible strict derivative there. -/
theorem exists_hasStrictFDerivAt_prod {T : P → ℂ → ℂ} {p₀ : P} {z₀ : ℂ}
    (hT : ContDiffAt ℝ ∞ (fun q : P × ℂ => T q.1 q.2) (p₀, z₀))
    (hdet : (fderiv ℝ (T p₀) z₀).det ≠ 0) :
    ∃ A : (P × ℂ) ≃L[ℝ] P × ℂ, HasStrictFDerivAt (fun q : P × ℂ => (q.1, T q.1 q.2))
      (A : P × ℂ →L[ℝ] P × ℂ) (p₀, z₀) := by
  have hTd := hT.differentiableAt (by simp)
  set L := (ContinuousLinearMap.fst ℝ P ℂ).prod (fderiv ℝ (fun q : P × ℂ => T q.1 q.2) (p₀, z₀))
  have hinjL : Function.Injective (L : P × ℂ →ₗ[ℝ] P × ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    have h1 : q.1 = 0 := congrArg Prod.fst hq
    have h3 : fderiv ℝ (T p₀) z₀ q.2 = 0 := by
      rw [fderiv_slice hTd, ← h1]
      exact congrArg Prod.snd hq
    exact Prod.ext h1 ((injective_iff_map_eq_zero _).1
      (LinearMap.equivOfDetNeZero (fderiv ℝ (T p₀) z₀ : ℂ →ₗ[ℝ] ℂ) hdet).injective q.2 h3)
  refine ⟨(LinearEquiv.ofBijective (L : P × ℂ →ₗ[ℝ] P × ℂ)
    ⟨hinjL, LinearMap.surjective_of_injective hinjL⟩).toContinuousLinearEquiv, ?_⟩
  have h := ((contDiffAt_fst (𝕜 := ℝ) (n := ∞) (E := P) (F := ℂ) (p := (p₀, z₀))).prodMk
    hT).hasStrictFDerivAt (n := ∞) (by simp)
  have hfd : HasFDerivAt (fun q : P × ℂ => (q.1, T q.1 q.2)) L (p₀, z₀) :=
    (hasFDerivAt_fst (𝕜 := ℝ)).prodMk hTd.hasFDerivAt
  rw [hfd.fderiv] at h
  exact h

/-- Such maps are injective on one disc for all nearby parameters. -/
theorem exists_injOn {T : P → ℂ → ℂ} {p₀ : P} {z₀ : ℂ}
    (hT : ContDiffAt ℝ ∞ (fun q : P × ℂ => T q.1 q.2) (p₀, z₀))
    (hdet : (fderiv ℝ (T p₀) z₀).det ≠ 0) :
    ∃ V ∈ 𝓝 p₀, ∃ O ∈ 𝓝 z₀, ∀ p ∈ V, InjOn (T p) O := by
  obtain ⟨A, hA⟩ := exists_hasStrictFDerivAt_prod hT hdet
  obtain ⟨V, hV, O, hO, h⟩ := mem_nhds_prod_iff.1
    ((hA.toOpenPartialHomeomorph _).open_source.mem_nhds hA.mem_toOpenPartialHomeomorph_source)
  exact ⟨V, hV, O, hO, fun p hp w hw w' hw' e => congrArg Prod.snd
    ((hA.toOpenPartialHomeomorph _).injOn (h (mk_mem_prod hp hw)) (h (mk_mem_prod hp hw'))
      (Prod.ext rfl e))⟩

omit [FiniteDimensional ℝ P] in
/-- The derivatives in the variable of a smooth family of holomorphic functions are smooth in
parameter and variable together. -/
theorem contDiffOn_iteratedDeriv_param {F : P × ℂ → ℂ} {V : Set P} (hV : IsOpen V) {O : Set ℂ}
    (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F (V ×ˢ O))
    (hd : ∀ p ∈ V, DifferentiableOn ℂ (fun w => F (p, w)) O) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun q : P × ℂ => iteratedDeriv n (fun w => F (q.1, w)) q.2) (V ×ˢ O) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hF
  | succ n ih =>
    refine ((ih.fderiv_of_isOpen (hV.prod hO) (m := ∞) le_rfl).clm_apply
      (contDiffOn_const (c := ((0 : P), (1 : ℂ))))).congr fun q hq => ?_
    have h1 : DifferentiableAt ℂ (iteratedDeriv n fun w => F (q.1, w)) q.2 := by
      rw [iteratedDeriv_eq_iterate]
      exact ((((hd q.1 hq.1).analyticOnNhd hO).iterated_deriv n) q.2 hq.2).differentiableAt
    rw [iteratedDeriv_succ, ← fderiv_slice
        (T := fun p => iteratedDeriv n fun w => F (p, w))
        ((ih.contDiffAt ((hV.prod hO).mem_nhds hq)).differentiableAt (by simp)) 1,
      h1.hasDerivAt.complexToReal_fderiv.fderiv]
    simp

end

end FarTopology.Beltrami
