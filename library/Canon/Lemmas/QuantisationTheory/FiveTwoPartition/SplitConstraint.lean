import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.SliceMeasure

/-!
# The constraint measure in free variables

If the face variables split into free ones and pivots, one for each tetrahedron, and the forms of
the delta factors are solved for the pivots by a map of determinant of modulus one, the constraint
measure is Lebesgue measure of the free variables carried to the common zero set of the forms.

## Main results

* `QuantisationTheory.FiveTwo.isClosed_of_forall_exists_face`
* `QuantisationTheory.FiveTwo.constraintMeasure_eq_map_freePoint`
-/

noncomputable section

open MeasureTheory

open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation

namespace QuantisationTheory.FiveTwo

variable {X : OrderedTriangulation} {J P : Type*} [Fintype J] [Fintype P]

/-- A triangulation in which every face has two sides is closed. -/
theorem isClosed_of_forall_exists_face
    (h : ∀ s : X.Tet × Fin 4, ∃ s', s' ≠ s ∧ X.face s'.1 s'.2 = X.face s.1 s.2) :
    X.IsClosed := by
  intro s hs
  obtain ⟨s', hne, he⟩ := h s
  let f : X.Face → Prop := Quot.lift (fun a => a = s) fun a a' (ha : X.partner a = a') =>
    propext ⟨fun h1 => by rw [← ha, h1, hs], fun h1 =>
      X.partner_involutive.injective (by rw [ha, hs, h1])⟩
  exact hne ((congrArg f he).mpr rfl)

/-- The point of the zero set of the forms with the free variables `p`, the pivots being `g p`. -/
def freePoint (X : OrderedTriangulation) (e : J ⊕ P ≃ X.Face)
    (g : (J → ℝ) →ₗ[ℝ] P → ℝ) (p : J → ℝ) (f : X.Face) : ℝ :=
  Sum.elim p (g p) (e.symm f)

/-- The pivots solve the forms: if the forms at the free variables `p` and the pivots
`g p + M ℓ` are `ℓ`, then the constraint measure is Lebesgue measure of the free variables, and
the forms are independent. -/
theorem constraintMeasure_eq_map_freePoint (e : J ⊕ P ≃ X.Face) (τ : P ≃ X.Tet)
    (g : (J → ℝ) →ₗ[ℝ] P → ℝ) (M : (P → ℝ) →ₗ[ℝ] P → ℝ) (hM : |LinearMap.det M| = 1)
    (hL : ∀ p ℓ j, X.faceForms (fun f => Sum.elim p (g p + M ℓ) (e.symm f)) (τ j) = ℓ j) :
    Function.Surjective X.faceForms ∧
      X.constraintMeasure = Measure.map (freePoint X e g) volume ∧
      MeasurableEmbedding (freePoint X e g) := by
  classical
  let s : (X.Tet → ℝ) →ₗ[ℝ] X.Face → ℝ := LinearMap.pi fun f =>
    Sum.elim (fun _ : J => (0 : (X.Tet → ℝ) →ₗ[ℝ] ℝ))
      (fun j => LinearMap.proj j ∘ₗ M ∘ₗ LinearMap.funLeft ℝ ℝ τ) (e.symm f)
  have hs' : ∀ u, s u = fun f => Sum.elim (0 : J → ℝ) (g 0 + M (u ∘ τ)) (e.symm f) := fun u =>
    funext fun f => by
      simp only [s, LinearMap.pi_apply, map_zero, zero_add]
      rcases e.symm f with i | j <;> simp [LinearMap.funLeft]
  have hs : X.faceForms ∘ₗ s = LinearMap.id := LinearMap.ext fun u => funext fun t => by
    obtain ⟨j, rfl⟩ := τ.surjective t
    rw [LinearMap.comp_apply, hs', hL]
    rfl
  have hsurj : Function.Surjective X.faceForms := fun u => ⟨s u, LinearMap.congr_fun hs u⟩
  have hpt : Continuous (freePoint X e g) := continuous_pi fun f => by
    unfold freePoint
    rcases e.symm f with i | j <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · fun_prop
    · exact (continuous_apply j).comp g.continuous_of_finiteDimensional
  have hemb : MeasurableEmbedding (freePoint X e g) :=
    hpt.measurableEmbedding fun p p' h => funext fun i => by
      simpa [freePoint] using congrFun h (e (.inl i))
  refine ⟨hsurj, IsSliceMeasure.eq_constraintMeasure hsurj (IsSliceMeasure.of_section ?_ hs ?_),
    hemb⟩
  · refine (ae_map_iff hpt.aemeasurable (measurableSet_eq_fun
      X.faceForms.continuous_of_finiteDimensional.measurable measurable_const)).2
        (.of_forall fun p => funext fun t => ?_)
    obtain ⟨j, rfl⟩ := τ.surjective t
    have h := hL p 0 j
    rw [map_zero, add_zero] at h
    exact h
  have hm : Measurable fun p : (X.Face → ℝ) × (X.Tet → ℝ) => p.1 + s p.2 :=
    measurable_fst.add (s.continuous_of_finiteDimensional.measurable.comp measurable_snd)
  have hM0 : LinearMap.det M ≠ 0 := fun h => by simp [h] at hM
  have hMp : MeasurePreserving M volume volume := by
    refine ⟨M.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hM0, abs_inv, hM, inv_one, ENNReal.ofReal_one,
      one_smul]
  have hg : MeasurePreserving
      (fun q : (J → ℝ) × (X.Tet → ℝ) => (q.1, g q.1 + M (q.2 ∘ τ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (g := fun (p : J → ℝ) (u : X.Tet → ℝ) => g p + M (u ∘ τ))
      ((g.continuous_of_finiteDimensional.measurable.comp measurable_fst).add
        (M.continuous_of_finiteDimensional.measurable.comp
          ((measurable_pi_iff.2 fun j => measurable_pi_apply (τ j)).comp measurable_snd)))
      (.of_forall fun p => (((measurePreserving_add_left volume (g p)).comp hMp).comp
        ((volume_measurePreserving_piCongrLeft (fun _ : X.Tet => ℝ) τ).symm
          (MeasurableEquiv.piCongrLeft (fun _ : X.Tet => ℝ) τ))).map_eq)
  have hF := ((volume_measurePreserving_piCongrLeft (fun _ : X.Face => ℝ) e).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ P => ℝ)).symm
      (MeasurableEquiv.sumPiEquivProdPi fun _ : J ⊕ P => ℝ))).comp hg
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
    simp [freePoint, hs', MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

end QuantisationTheory.FiveTwo

end
