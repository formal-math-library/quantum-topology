/-
The partition function of the two-tetrahedron complement of the figure-eight knot.
-/
import Canon.Lemmas.QuantumTeichmuller.Damping
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.SliceMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The value of the complement of the figure-eight knot

A positive and a negative tetrahedron with the side `i` of one glued to the side `i + 2` of the
other have two delta factors, which leave the variables of two faces free.  The partition function
is the product of the integral over the line `x₀ = x₃ - x₂` of the weight of the positive
tetrahedron and the complex conjugate of that of the negative one: the source's
`φ_{c₊,b₊} conj φ_{c₋,b₋}`.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.partitionFunction_figureEight`
-/

noncomputable section

open MeasureTheory
open scoped Real

namespace QuantumTeichmuller.OrderedTriangulation

variable (X : OrderedTriangulation) (e : Fin 2 ⊕ Fin 2 ≃ X.Face)

/-- The point of the zero set of the forms over two free variables. -/
def figureEightPoint (p : Fin 2 → ℝ) (f : X.Face) : ℝ :=
  Sum.elim p (fun _ : Fin 2 => p 0 + p 1) (e.symm f)

variable {X e}

/-- If each of the two forms is the sum of two free variables minus a variable of its own, the
constraint measure is Lebesgue measure of the free variables. -/
theorem constraintMeasure_eq_map_plane (τ : Fin 2 ≃ X.Tet)
    (hL : ∀ x j, X.faceForms x (τ j) = x (e (.inl 0)) + x (e (.inl 1)) - x (e (.inr j))) :
    X.constraintMeasure = Measure.map (X.figureEightPoint e) volume := by
  classical
  set s : (X.Tet → ℝ) →ₗ[ℝ] X.Face → ℝ := LinearMap.pi fun f =>
    Sum.elim (fun _ : Fin 2 => (0 : (X.Tet → ℝ) →ₗ[ℝ] ℝ)) (fun j => -LinearMap.proj (τ j))
      (e.symm f) with hsdef
  have hs : X.faceForms ∘ₗ s = LinearMap.id := LinearMap.ext fun u => funext fun t => by
    obtain ⟨j, rfl⟩ := τ.surjective t
    simp [hL, hsdef]
  have hpt : Continuous (X.figureEightPoint e) := continuous_pi fun f => by
    unfold figureEightPoint
    rcases e.symm f with i | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hsurj : Function.Surjective X.faceForms := fun u => ⟨s u, LinearMap.congr_fun hs u⟩
  refine IsSliceMeasure.eq_constraintMeasure hsurj (IsSliceMeasure.of_section ?_ hs ?_)
  · refine (ae_map_iff hpt.aemeasurable (measurableSet_eq_fun
      X.faceForms.continuous_of_finiteDimensional.measurable measurable_const)).2
        (.of_forall fun p => funext fun t => ?_)
    obtain ⟨j, rfl⟩ := τ.surjective t
    simp [hL, figureEightPoint]
  have hm : Measurable fun p : (X.Face → ℝ) × (X.Tet → ℝ) => p.1 + s p.2 :=
    measurable_fst.add (s.continuous_of_finiteDimensional.measurable.comp measurable_snd)
  have hg : MeasurePreserving
      (fun q : (Fin 2 → ℝ) × (X.Tet → ℝ) => (q.1, fun j => q.1 0 + q.1 1 + -q.2 (τ j)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (g := fun (p : Fin 2 → ℝ) (u : X.Tet → ℝ) (j : Fin 2) => p 0 + p 1 + -u (τ j)) (by fun_prop)
      (.of_forall fun p => (((measurePreserving_add_left volume (fun _ : Fin 2 => p 0 + p 1)).comp
        (Measure.measurePreserving_neg (volume : Measure (Fin 2 → ℝ)))).comp
        ((volume_measurePreserving_piCongrLeft (fun _ : X.Tet => ℝ) τ).symm
          (MeasurableEquiv.piCongrLeft (fun _ : X.Tet => ℝ) τ))).map_eq)
  have hF := ((volume_measurePreserving_piCongrLeft (fun _ : X.Face => ℝ) e).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).symm
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin 2 ⊕ Fin 2 => ℝ))).comp hg
  refine ⟨hm, ?_⟩
  rw [← Measure.map_id (μ := (volume : Measure (X.Tet → ℝ))),
    Measure.map_prod_map volume volume hpt.measurable measurable_id,
    Measure.map_map hm (hpt.measurable.prodMap measurable_id)]
  refine Eq.trans ?_ hF.map_eq
  congr 1
  funext q f
  obtain ⟨i, rfl⟩ := e.surjective f
  simp only [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rcases i with i | j <;>
    simp [figureEightPoint, hsdef, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

/-- **The complement of the figure-eight knot.**  For a positive tetrahedron `t₀` and a negative
one `t₁` with the side `i` of one glued to the side `i + 2` of the other, the partition function
is the product of `∫ W₊(u, u)` and the conjugate of `∫ W₋(u, u)`, `W(u, x₀)` being the positive
weight at `x₃ - x₂ = u` and `x₀`. -/
theorem partitionFunction_figureEight (τ : Fin 2 ≃ X.Tet) (hε₀ : X.sign (τ 0) = 1)
    (hε₁ : X.sign (τ 1) = -1)
    (he₀ : ∀ i, X.face (τ 0) i =
      e ((![.inl 0, .inr 0, .inl 1, .inr 1] : Fin 4 → Fin 2 ⊕ Fin 2) i))
    (he₁ : ∀ i, X.face (τ 1) i =
      e ((![.inl 1, .inr 1, .inl 0, .inr 0] : Fin 4 → Fin 2 ⊕ Fin 2) i))
    (α : X.Shape) (b : ℂ) (hi : Integrable (α.integrand b) X.constraintMeasure) :
    α.partitionFunction b 1 =
      (∫ u : ℝ, tetrahedralFactor b 1 (α.angle (τ 0) 0 / π) (α.angle (τ 0) 2 / π) ![u, u, 0, u]) *
        starRingEnd ℂ (∫ u : ℝ,
          tetrahedralFactor b 1 (α.angle (τ 1) 0 / π) (α.angle (τ 1) 2 / π) ![u, u, 0, u]) := by
  classical
  have hL : ∀ x j, X.faceForms x (τ j) = x (e (.inl 0)) + x (e (.inl 1)) - x (e (.inr j)) :=
    fun x j => by fin_cases j <;> simp [faceForms, he₀, he₁] <;> ring
  have hm : MeasurableEmbedding (X.figureEightPoint e) :=
    Continuous.measurableEmbedding (continuous_pi fun f => by
      unfold figureEightPoint
      rcases e.symm f with i | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
      fun p p' h => funext fun i => by
        simpa [figureEightPoint] using congrFun h (e (.inl i))
  set F : Fin 2 → ℝ → ℂ := fun j u =>
    tetrahedralFactor b 1 (α.angle (τ j) 0 / π) (α.angle (τ j) 2 / π) ![u, u, 0, u] with hF
  have hw : ∀ p, α.integrand b (X.figureEightPoint e p) *
      (1 : (X.BoundaryFace → ℝ) → ℂ) (X.boundaryValues (X.figureEightPoint e p)) =
      F 0 (p 0) * starRingEnd ℂ (F 1 (p 1)) := fun p => by
    rw [Pi.one_apply, mul_one, Shape.integrand, ← τ.prod_comp, Fin.prod_univ_two, hε₀, hε₁]
    congr 1
    · simp [F, tetrahedralFactor, he₀, figureEightPoint]
    · simp [F, tetrahedralFactor, he₁, figureEightPoint]
  rw [α.partitionFunction_eq_integral (φ := 1) (by simpa using hi),
    constraintMeasure_eq_map_plane τ hL, hm.integral_map]
  simp only [hw]
  rw [← ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow).integral_comp']
  simp only [MeasurableEquiv.finTwoArrow_symm_apply]
  rw [← integral_conj, ← integral_prod_mul]
  rfl

end QuantumTeichmuller.OrderedTriangulation

end
