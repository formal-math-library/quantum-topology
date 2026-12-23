/-
Disjoint unions and opposites of non-degenerate triangulations.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Damped
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.DisjointUnion

/-!
# Disjoint unions and opposites of non-degenerate triangulations

The damped integral of a disjoint union is the product of the damped integrals of the summands, and
that of the opposite triangulation is the complex conjugate one.  Both pass to the limit.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.IsNondegenerate.disjointUnion`
* `QuantumTeichmuller.OrderedTriangulation.Shape.partitionFunction_disjointUnion_of_isNondegenerate`
* `QuantumTeichmuller.OrderedTriangulation.Shape.partitionFunction_reverse_of_isNondegenerate`
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped SchwartzMap ComplexConjugate

namespace QuantumTeichmuller

namespace OrderedTriangulation

variable {X Y : OrderedTriangulation}

/-- Face variables of a disjoint union come from those of the summands. -/
theorem exists_combineFaces_eq (n : (X.disjointUnion Y).Face → ℝ) :
    ∃ p : (X.Face → ℝ) × (Y.Face → ℝ), combineFaces p = n := by
  refine ⟨(fun a => n (unionFaceEquiv X Y (.inl a)), fun a => n (unionFaceEquiv X Y (.inr a))), ?_⟩
  funext a
  obtain ⟨a | a, rfl⟩ := (unionFaceEquiv X Y).surjective a <;> simp [combineFaces]

/-- The phase of a disjoint union is the sum of those of the summands. -/
theorem phaseForm_combineFaces (p q : (X.Face → ℝ) × (Y.Face → ℝ)) :
    (X.disjointUnion Y).phaseForm (combineFaces p) (combineFaces q) =
      X.phaseForm p.1 q.1 + Y.phaseForm p.2 q.2 := by
  simp only [phaseForm_apply, ← mul_add]
  exact congrArg (2 * Real.pi * ·) (Fintype.sum_sum_type _)

/-- A disjoint union of non-degenerate triangulations is non-degenerate. -/
theorem IsNondegenerate.disjointUnion (hX : X.IsNondegenerate) (hY : Y.IsNondegenerate) :
    (X.disjointUnion Y).IsNondegenerate := by
  refine ⟨faceForms_surjective_disjointUnion hX.1 hY.1, fun n h0 h1 h2 h3 => ?_⟩
  obtain ⟨p, rfl⟩ := exists_combineFaces_eq n
  rw [faceForms_combineFaces] at h0
  have hp : p.1 = 0 := hX.2 _ (funext fun t => congrFun h0 (.inl t))
    (funext fun s => congrFun h1 (boundaryFaceSum X Y (.inl s)))
    (funext fun t => congrFun h2 (.inl t)) fun v hv => by
      have := h3 (combineFaces (v, 0)) <| by
        rw [faceForms_combineFaces, hv, map_zero]
        funext t
        rcases t with t | t <;> rfl
      rwa [phaseForm_combineFaces, map_zero, add_zero] at this
  have hq : p.2 = 0 := hY.2 _ (funext fun t => congrFun h0 (.inr t))
    (funext fun s => congrFun h1 (boundaryFaceSum X Y (.inr s)))
    (funext fun t => congrFun h2 (.inr t)) fun v hv => by
      have := h3 (combineFaces (0, v)) <| by
        rw [faceForms_combineFaces, hv, map_zero]
        funext t
        rcases t with t | t <;> rfl
      rwa [phaseForm_combineFaces, map_zero, zero_add] at this
  funext a
  obtain ⟨a | a, rfl⟩ := (unionFaceEquiv X Y).surjective a <;> simp [combineFaces, hp, hq]

/-- The damping of a disjoint union is the product of the dampings. -/
theorem gaussianDamping_combineFaces (ε : ℝ) (p : (X.Face → ℝ) × (Y.Face → ℝ)) :
    gaussianDamping ε (combineFaces p) = gaussianDamping ε p.1 * gaussianDamping ε p.2 := by
  rw [gaussianDamping, gaussianDamping, gaussianDamping, ← Real.exp_add, ← mul_add,
    ← (unionFaceEquiv X Y).sum_comp, Fintype.sum_sum_type]
  simp [combineFaces]

/-- The phase of the opposite triangulation is the opposite one. -/
theorem phaseForm_reverse (n v : X.Face → ℝ) : X.reverse.phaseForm n v = -X.phaseForm n v := by
  show 2 * Real.pi * ∑ t : X.Tet, (((-X.sign t : ℤˣ) : ℤ) : ℝ) * (n (X.face t 0) * X.shearVar v t) =
    -(2 * Real.pi * ∑ t : X.Tet, ((X.sign t : ℤ) : ℝ) * (n (X.face t 0) * X.shearVar v t))
  simp

/-- The opposite of a non-degenerate triangulation is non-degenerate. -/
theorem IsNondegenerate.reverse (hX : X.IsNondegenerate) : X.reverse.IsNondegenerate :=
  ⟨hX.1, fun n h0 h1 h2 h3 => hX.2 n h0 h1 h2 fun v hv =>
    neg_eq_zero.1 ((phaseForm_reverse (X := X) n v).symm.trans (h3 v hv))⟩

variable {b : ℂ} {Q : ℝ}

/-- The integrand of the opposite triangulation is the complex conjugate one. -/
theorem Shape.integrand_reverse (α : X.Shape) (x : X.Face → ℝ) :
    α.reverse.integrand b x = conj (α.integrand b x) := by
  show ∏ t : X.Tet, tetrahedralFactor b (-X.sign t) (α.angle t 0 / Real.pi)
    (α.angle t 2 / Real.pi) (fun i => x (X.face t i)) = conj (α.integrand b x)
  rw [Shape.integrand, map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rcases Int.units_eq_one_or (X.sign t) with h | h <;>
    simp [tetrahedralFactor, h, show ((-1 : ℤˣ) ≠ 1) by decide]

variable (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
include hQ hb

/-- **The partition function of a disjoint union** of non-degenerate triangulations on a product is
the product of the values. -/
theorem Shape.partitionFunction_disjointUnion_of_isNondegenerate (hX : X.IsNondegenerate)
    (hY : Y.IsNondegenerate) (α : X.Shape) (β : Y.Shape)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ))
    (χ : 𝓢((X.disjointUnion Y).BoundaryFace → ℝ, ℂ))
    (h : ∀ z, χ z = φ (fun s => z (boundaryFaceSum X Y (.inl s))) *
      ψ (fun s => z (boundaryFaceSum X Y (.inr s)))) :
    (α.disjointUnion β).partitionFunction b χ =
      α.partitionFunction b φ * β.partitionFunction b ψ := by
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure hX.1
  obtain ⟨ν, hν⟩ := exists_isSliceMeasure hY.1
  have : SFinite X.constraintMeasure := (hμ.eq_constraintMeasure hX.1).symm ▸ hμ.sfinite
  have : SFinite Y.constraintMeasure := (hν.eq_constraintMeasure hY.1).symm ▸ hν.sfinite
  refine tendsto_nhds_unique ((α.disjointUnion β).tendsto_gaussianDamping hQ hb
    (hX.disjointUnion hY) χ) (((α.tendsto_gaussianDamping hQ hb hX φ).mul
      (β.tendsto_gaussianDamping hQ hb hY ψ)).congr fun ε => ?_)
  have hc : Continuous fun y => (α.disjointUnion β).integrand b y *
      χ ((X.disjointUnion Y).boundaryValues y) * gaussianDamping ε y :=
    (((α.disjointUnion β).continuous_integrand hQ hb).mul
      (χ.continuous.comp continuous_boundaryValues)).mul (by unfold gaussianDamping; fun_prop)
  rw [constraintMeasure_disjointUnion hX.1 hY.1,
    integral_map measurePreserving_combineFaces.measurable.aemeasurable hc.aestronglyMeasurable,
    ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [α.integrand_disjointUnion, h, boundaryValues_combineFaces_inl,
    boundaryValues_combineFaces_inr, gaussianDamping_combineFaces]
  push_cast
  ring

/-- **The partition function of the opposite** of a non-degenerate triangulation is the complex
conjugate one. -/
theorem Shape.partitionFunction_reverse_of_isNondegenerate (hX : X.IsNondegenerate) (α : X.Shape)
    (φ : 𝓢(X.reverse.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(X.BoundaryFace → ℝ, ℂ))
    (h : ∀ x, ψ x = conj (φ x)) :
    α.reverse.partitionFunction b φ = conj (α.partitionFunction b ψ) := by
  refine tendsto_nhds_unique (α.reverse.tendsto_gaussianDamping hQ hb hX.reverse φ)
    (((Complex.continuous_conj.tendsto _).comp
      (α.tendsto_gaussianDamping hQ hb hX ψ)).congr fun ε => ?_)
  rw [Function.comp_apply, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, h, Complex.conj_conj, Complex.conj_ofReal]
  exact congrArg (· * φ (X.boundaryValues x) * (gaussianDamping ε x : ℂ))
    (α.integrand_reverse x).symm

end OrderedTriangulation

end QuantumTeichmuller

end
