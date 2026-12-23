/-
Partition functions of isomorphic, opposite and disjoint triangulations.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.DisjointUnion
import Canon.StatementNotions.PartitionDistribution

/-!
# Operations on partition functions

The partition function of a shaped triangulation, as a tempered distribution, is unique.  It is
carried along by isomorphisms, conjugated by the opposite orientation, and multiplied by disjoint
unions.

## Main results

* `StatementNotions.IsPartitionDistribution.eq`
* `StatementNotions.IsPartitionDistribution.apply_of_isIsomorphism`
* `StatementNotions.IsPartitionDistribution.apply_reverse`
* `StatementNotions.IsPartitionDistribution.apply_disjointUnion`
-/

noncomputable section

open Filter MeasureTheory QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped SchwartzMap Topology ComplexConjugate

namespace StatementNotions

variable {X Y : OrderedTriangulation} {b : ℂ} {Q : ℝ} {α : X.Shape} {β : Y.Shape}
  {Z Z' : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ} {W : 𝓢(Y.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}

/-- The values are those of the partition function. -/
theorem IsPartitionDistribution.apply_eq (h : IsPartitionDistribution b α Z)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) : Z φ = α.partitionFunction b φ :=
  (h.2 φ).limUnder_eq.symm

/-- A shaped triangulation has at most one partition function. -/
theorem IsPartitionDistribution.eq (h : IsPartitionDistribution b α Z)
    (h' : IsPartitionDistribution b α Z') : Z = Z' :=
  ContinuousLinearMap.ext fun φ => by rw [h.apply_eq, h'.apply_eq]

/-- Isomorphisms preserve the partition function. -/
theorem IsPartitionDistribution.apply_of_isIsomorphism (hZ : IsPartitionDistribution b α Z)
    (hW : IsPartitionDistribution b β W) {e : X.Tet ≃ Y.Tet} {B : X.BoundaryFace ≃ Y.BoundaryFace}
    (h : α.IsIsomorphism β e B) {φ : 𝓢(X.BoundaryFace → ℝ, ℂ)} {ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ)}
    (hψ : ∀ y, ψ y = φ fun s => y (B s)) : W ψ = Z φ := by
  have hα : β.pullback e = α := by
    rcases α with ⟨angle, h₁, h₂⟩
    simp only [Shape.pullback, Shape.mk.injEq]
    exact funext fun t => (h.1 t).2
  rw [hW.apply_eq, hZ.apply_eq, Shape.partitionFunction_pullback e h.2.1 (fun t => (h.1 t).1) B
    h.2.2 β b hW.1 ψ, hα]
  congr 1
  funext x
  simp [hψ]

/-- The opposite orientation conjugates the integrand. -/
theorem integrand_reverse (α : X.Shape) (b : ℂ) (x : X.Face → ℝ) :
    α.reverse.integrand b x = conj (α.integrand b x) := by
  have hw : ∀ t (x : Fin 4 → ℝ) (a c : ℝ),
      tetrahedralFactor b (-X.sign t) a c x = conj (tetrahedralFactor b (X.sign t) a c x) := by
    intro t x a c
    rcases Int.units_eq_one_or (X.sign t) with h | h <;>
      simp [tetrahedralFactor, h, show ((-1 : ℤˣ) ≠ 1) by decide]
  show (∏ t, tetrahedralFactor b (-X.sign t) _ _ _) = _
  simp only [Shape.integrand, hw, map_prod]
  rfl

/-- The opposite orientation conjugates the partition function. -/
theorem IsPartitionDistribution.apply_reverse (hZ : IsPartitionDistribution b α Z)
    {Z' : 𝓢(X.reverse.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ} (hZ' : IsPartitionDistribution b α.reverse Z')
    {φ : 𝓢(X.reverse.BoundaryFace → ℝ, ℂ)} {ψ : 𝓢(X.BoundaryFace → ℝ, ℂ)}
    (hψ : ∀ x, ψ x = conj (φ x)) : Z' φ = conj (Z ψ) := by
  refine tendsto_nhds_unique (hZ'.2 φ) (((Complex.continuous_conj.tendsto _).comp
    (hZ.2 ψ)).congr fun ε => ?_)
  rw [Function.comp_apply, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show conj (_ * _ * _) = α.reverse.integrand b x * _ * _
  rw [integrand_reverse, hψ, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  rfl

/-- The damping of a disjoint union is the product of the dampings. -/
theorem gaussianDamping_combineFaces (ε : ℝ) (p : (X.Face → ℝ) × (Y.Face → ℝ)) :
    gaussianDamping ε (combineFaces p) = gaussianDamping ε p.1 * gaussianDamping ε p.2 := by
  simp only [gaussianDamping, ← Real.exp_add, ← mul_add]
  rw [← (unionFaceEquiv X Y).sum_comp, Fintype.sum_sum_type]
  simp [combineFaces]

/-- The partition function of a disjoint union is the product of the partition functions. -/
theorem IsPartitionDistribution.apply_disjointUnion (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hZ : IsPartitionDistribution b α Z) (hW : IsPartitionDistribution b β W)
    {V : 𝓢((X.disjointUnion Y).BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}
    (hV : IsPartitionDistribution b (α.disjointUnion β) V)
    {φ : 𝓢(X.BoundaryFace → ℝ, ℂ)} {ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ)}
    {χ : 𝓢((X.disjointUnion Y).BoundaryFace → ℝ, ℂ)}
    (hχ : ∀ z, χ z = φ (fun s => z (boundaryFaceSum X Y (.inl s))) *
      ψ (fun s => z (boundaryFaceSum X Y (.inr s)))) :
    V χ = Z φ * W ψ := by
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure hZ.1
  obtain ⟨ν, hν⟩ := exists_isSliceMeasure hW.1
  have : SFinite X.constraintMeasure := (hμ.eq_constraintMeasure hZ.1).symm ▸ hμ.sfinite
  have : SFinite Y.constraintMeasure := (hν.eq_constraintMeasure hW.1).symm ▸ hν.sfinite
  refine tendsto_nhds_unique (hV.2 χ) (((hZ.2 φ).mul (hW.2 ψ)).congr fun ε => ?_)
  have hc : Continuous fun y => (α.disjointUnion β).integrand b y *
      χ ((X.disjointUnion Y).boundaryValues y) * gaussianDamping ε y :=
    (((α.disjointUnion β).continuous_integrand hQ hb).mul
      (χ.continuous.comp continuous_boundaryValues)).mul
      (Complex.continuous_ofReal.comp (by unfold gaussianDamping; fun_prop))
  rw [constraintMeasure_disjointUnion hZ.1 hW.1,
    integral_map measurePreserving_combineFaces.measurable.aemeasurable hc.aestronglyMeasurable,
    ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [α.integrand_disjointUnion, hχ, boundaryValues_combineFaces_inl,
    boundaryValues_combineFaces_inr, gaussianDamping_combineFaces]
  push_cast
  ring

end StatementNotions

end
