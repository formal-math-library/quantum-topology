/-
Partition functions as the values of the functor of the Teichmüller TQFT.
-/
import Canon.Lemmas.QuantumTeichmuller.DeltaLimit
import Canon.Lemmas.StatementNotions.TeichmullerFunctor.Exists
import Canon.Lemmas.StatementNotions.TeichmullerFunctor.Unique

/-!
# Partition functions as values of a functor

The theorem of Andersen and Kashaev determines the partition functions of admissible triangulations
by the weight of one tetrahedron: up to the phase of the level they are the values of the only
`*`-functor with that weight, in which a gluing is an integral over the identified variables.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.functorValue_eq_partitionFunction`
* `QuantumTeichmuller.OrderedTriangulation.Shape.partitionFunction_oneTetrahedron`
-/

open Complex MeasureTheory StatementNotions
open Real (pi)
open scoped SchwartzMap

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation} {b : ℂ} {ħ : ℝ}

/-- Every `*`-functor of the Teichmüller TQFT with the given weight of one tetrahedron has as its
value on an admissible shaped triangulation of level `ℓ` the partition function times
`exp (iπℓ/(4ℏ))`. -/
theorem Shape.functorValue_eq_partitionFunction (hħ : 0 < ħ)
    (hb : b + b⁻¹ = ((Real.sqrt ħ)⁻¹ : ℝ))
    {F : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}
    (hF : IsTeichmullerFunctor b F) (hX : IsAdmissibleTriangulation X) (α : X.Shape) (ℓ : ℝ)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    F X α ℓ φ = α.partitionFunction b φ * exp (I * pi * (ℓ / (4 * ħ))) := by
  have hQ : 0 < (Real.sqrt ħ)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hħ)
  obtain ⟨G, hG, hGZ⟩ := exists_isTeichmullerFunctor hQ hb
  obtain ⟨Z, hZ⟩ := exists_isPartitionDistribution hQ hb (fun w => hX.eq_zero) α
  rw [hF.unique hG hQ hb hX, hGZ X α ℓ Z hX hZ, ← hZ.apply_eq, inv_pow, Real.sq_sqrt hħ.le,
    smul_apply, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- On one unglued tetrahedron the product of the delta factors is its delta factor. -/
theorem constraintMeasure_oneTetrahedron [Unique X.Tet] (hX : ∀ s, X.partner s = s)
    (e : Fin 4 ≃ X.Face) (he : ∀ i, e i = X.face default i) :
    X.constraintMeasure =
      deltaFactor.map (MeasurableEquiv.piCongrLeft (fun _ : X.Face => ℝ) e) := by
  set E := MeasurableEquiv.piCongrLeft (fun _ : X.Face => ℝ) e with hE
  have hv : ∀ x i, E x (X.face default i) = x i := fun x i => by
    rw [← he]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : X.Face => ℝ) _ x i
  have hc : Measurable fun y : Fin 3 → ℝ => ![y 0, y 0 + y 1, y 1, y 2] :=
    isClosedEmbedding_deltaFactorMap.continuous.measurable
  have hf : ∀ x t, X.faceForms x t = x (X.face default 0) - x (X.face default 1) +
      x (X.face default 2) := fun x t => by
    rw [Unique.eq_default t]
    rfl
  refine IsSliceMeasure.eq_constraintMeasure (faceForms_surjective_of_forall_boundary hX) ?_
  let s : (X.Tet → ℝ) →ₗ[ℝ] X.Face → ℝ := LinearMap.pi fun f =>
    if e.symm f = 1 then -LinearMap.proj default else 0
  have hs : ∀ u i, s u (X.face default i) = if i = 1 then -u default else 0 := fun u i => by
    rw [← he]
    by_cases h : i = 1 <;> simp [s, h]
  rw [deltaFactor, Measure.map_map E.measurable hc]
  refine IsSliceMeasure.of_section (s := s) ?_ ?_ ?_
  · refine (ae_map_iff (E.measurable.comp hc).aemeasurable (measurableSet_eq_fun
      X.faceForms.continuous_of_finiteDimensional.measurable measurable_const)).2
        (Filter.Eventually.of_forall fun y => funext fun t => ?_)
    rw [hf]
    simp [hv]
  · refine LinearMap.ext fun u => funext fun t => ?_
    rw [LinearMap.comp_apply, hf, hs, hs, hs, Unique.eq_default t]
    simp
  · have hu : ∀ [Fintype X.Tet], MeasurePreserving fun u : X.Tet → ℝ => u default := by
      intro i
      obtain rfl : i = Unique.fintype := Subsingleton.elim _ _
      exact volume_preserving_funUnique X.Tet ℝ
    have h := ((volume_measurePreserving_piCongrLeft (fun _ : X.Face => ℝ) e).comp
      measurePreserving_shear).comp ((MeasurePreserving.id volume).prod hu)
    have hm : Measurable fun p : (X.Face → ℝ) × (X.Tet → ℝ) => p.1 + s p.2 :=
      measurable_fst.add (s.continuous_of_finiteDimensional.measurable.comp measurable_snd)
    refine ⟨hm, ?_⟩
    rw [← Measure.map_id (μ := (volume : Measure (X.Tet → ℝ))),
      Measure.map_prod_map volume volume (E.measurable.comp hc) measurable_id,
      Measure.map_map hm ((E.measurable.comp hc).prodMap measurable_id)]
    refine Eq.trans (congrArg (Measure.map · _) (funext fun p => funext fun f => ?_)) h.map_eq
    obtain ⟨i, rfl⟩ := e.surjective f
    rw [he]
    refine (congrArg₂ (· + ·) (hv _ i) (hs _ i)).trans (Eq.trans ?_ (hv _ i).symm)
    fin_cases i <;> simp [sub_eq_add_neg]

/-- One positive tetrahedron `t` with free sides has the partition function
`δ(x₀ + x₂ - x₁) exp (2πi (x₃ - x₂)(x₀ + a₃/(2i√ℏ)) + πi φ/(4ℏ)) / Φ_b(x₃ - x₂ + (1 - a₁)/(2i√ℏ))`,
where `φ = a₁ a₃ + (a₁ - a₃)/3 - (2ℏ + 1)/6` and `π a₁`, `π a₃` are its angles. -/
theorem Shape.partitionFunction_oneTetrahedron (hħ : 0 < ħ) (hb : b + b⁻¹ = ((Real.sqrt ħ)⁻¹ : ℝ))
    {t : X.Tet} (ht : ∀ t', t' = t) (h₁ : X.sign t = 1) (hX : ∀ s, X.partner s = s)
    {α : X.Shape} {a₁ a₃ : ℝ} (ha₁ : α.angle t 0 = pi * a₁) (ha₃ : α.angle t 2 = pi * a₃)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    α.partitionFunction b φ = ∫ x, exp (2 * pi * I * (x 3 - x 2) *
        (x 0 + a₃ / (2 * I * Real.sqrt ħ)) +
          pi * I * (a₁ * a₃ + (a₁ - a₃) / 3 - (2 * ħ + 1) / 6) / (4 * ħ)) /
        faddeevPhiC b (x 3 - x 2 + (1 - a₁) / (2 * I * Real.sqrt ħ)) *
      φ (fun s => x s.1.2) ∂deltaFactor := by
  let _ : Unique X.Tet := ⟨⟨t⟩, ht⟩
  have hQ : 0 < (Real.sqrt ħ)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hħ)
  let g : X.Face → X.Tet × Fin 4 := Quot.lift id fun s s' h => (hX s).symm.trans h
  let e : Fin 4 ≃ X.Face := Equiv.ofBijective (X.face t)
    ⟨fun i j h => congrArg (fun f => (g f).2) h, Quot.ind fun s => ⟨s.2, by rw [← ht s.1]; rfl⟩⟩
  have hv : ∀ (x : Fin 4 → ℝ) t' i, MeasurableEquiv.piCongrLeft (fun _ : X.Face => ℝ) e x
      (X.face t' i) = x i := fun x t' i => by
    rw [ht t']
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : X.Face => ℝ) e x i
  rw [α.partitionFunction_eq_integral
    ((α.isAbsolutelyConvergent_of_forall_boundary hX hQ hb).2.1 φ),
    constraintMeasure_oneTetrahedron hX e fun _ => rfl, integral_map_equiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg₂ (· * ·) ?_
    (congrArg φ (funext fun s => hv x _ _)))
  have hħ' : ((b + b⁻¹) ^ 2)⁻¹ = ħ := by
    rw [hb, ← ofReal_pow, ← ofReal_inv, inv_pow, inv_inv, Real.sq_sqrt hħ.le]
  simp only [Shape.integrand, hv]
  rw [Fintype.prod_subsingleton _ t, h₁, ha₁, ha₃, mul_div_cancel_left₀ _ Real.pi_ne_zero,
    mul_div_cancel_left₀ _ Real.pi_ne_zero, tetrahedralFactor, if_pos rfl, hħ', hb]
  push_cast
  congr 3 <;> ring

end QuantumTeichmuller.OrderedTriangulation
